module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Twisted Critical Hecke $L$-Values, Kato Auxiliary Factors, and Rankin–Petersson Unfolding

This module develops imprimitive Euler-depleted twisted Hecke $L$-series $L_{N m}(f, \chi, s)$,
Kato's cyclotomic $(c, d)$-stabilization auxiliary factors, Rankin–Petersson unfolding at critical
integers $1 \le r \le k - 1$, and Shimura's critical-value period ratio and automorphism laws,
following K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*,
Astérisque 295 (2004), 117–290, Sections 5.1–5.6 and Theorems 5.6 and 6.6, and G. Shimura, *The
special values of the zeta functions associated with cusp forms*, Comm. Pure Appl. Math. 29 (1976),
783–804, Theorems 1–3.

## Main declarations

* Depleted twisted $L$-series: `depletedCoeff`, `depletedCoeff_zero`, `depletedCoeff_one`,
  `depletedCoeff_of_coprime`, `depletedCoeff_of_not_coprime`, `norm_depletedCoeff_le`,
  `mulChar_eq_zero_of_not_coprime`, `norm_mulChar_eq_one_of_coprime`, `norm_mulChar_le_one`,
  `twistedDepletedCoeff`, `twistedDepletedCoeff_zero`, `twistedDepletedCoeff_one`,
  `twistedDepletedCoeff_of_coprime`, `twistedDepletedCoeff_of_not_coprime`,
  `norm_twistedDepletedCoeff_le`, `partialDepletedLSeries`, `partialDepletedLSeries_zero`,
  `partialDepletedLSeries_succ`, `partialTwistedLSeries`, `depletedLSeries`,
  `twistedDepletedLSeries`, `coprime_iff_of_prime_dvd_iff`, `depletedCoeff_eq_of_prime_dvd_iff`,
  `partialDepletedLSeries_eq_of_prime_dvd_iff`, `depletedLSeries_eq_of_prime_dvd_iff`,
  `depletedLSeries_pow_eq`, `twistedDepletedLSeries_eq_of_prime_dvd_iff`,
  `twistedDepletedLSeries_pow_level_eq`, `tendsto_partialDepletedLSeries`,
  `tendsto_partialTwistedLSeries`, `lSeriesSummable_depleted_of_rpow_bound`,
  `lSeriesSummable_twisted_of_rpow_bound`, `norm_twistedDepletedLSeries_le_rpow_tsum`.
* Hecke multiplicativity and Euler depletion: `heckeEulerFactor`, `heckeEulerFactor_zero`,
  `heckeEulerFactor_cpow_eq`, `heckeEulerPoly`, `eval_heckeEulerPoly`, `IsHeckeMultiplicative`,
  `divisorPowSeq`, `divisorPowSeq_zero`, `divisorPowSeq_one`, `divisorPowSeq_mul_of_coprime`,
  `divisorPowSeq_prime_pow`, `divisorPowSeq_prime`, `isHeckeMultiplicative_divisorPowSeq`,
  `isHeckeMultiplicative_of_completelyMul`, `norm_divisorPowSeq_le_pow`,
  `lSeriesSummable_divisorPowSeq`, `depletedLSeries_mul_prime_eq`,
  `depletedLSeries_mul_prod_primes_eq`, `twistedDepletedLSeries_mul_prime_eq`.
* Kato auxiliary factors: `katoAuxFactor`, `katoAuxCharFactor`, `katoSecondAuxFactor`,
  `katoPairAuxFactor`, `katoPairAuxFactor_eq_mul`, `katoPairAuxCharFactor`,
  `katoAuxFactor_norm_lower_bound`, `katoAuxFactor_ne_zero`, `isUnit_katoAuxFactor`,
  `katoAuxCharFactor_norm_lower_bound`, `katoAuxCharFactor_ne_zero`, `katoAuxFactor_edge_eq`,
  `katoAuxFactor_edge_ne_zero`, `katoAuxCharFactor_edge_ne_zero`,
  `katoSecondAuxFactor_norm_lower_bound`, `katoSecondAuxFactor_ne_zero`,
  `katoSecondAuxFactor_one_eq`, `katoSecondAuxFactor_one_ne_zero`,
  `katoPairAuxFactor_ne_zero_interior`, `katoPairAuxCharFactor_ne_zero_interior`,
  `katoPairAuxFactor_ne_zero_lower_edge`, `katoPairAuxFactor_ne_zero_upper_edge`,
  `katoPairAuxFactor_ne_zero_weight_two`.
* Archimedean factor, Rankin–Petersson unfolding, and Shimura period ratios:
  `rankinArchimedeanFactor`, `gamma_nat_eq_factorial_sub_one`,
  `rankinArchimedeanFactor_eq_gamma_mul`, `two_pi_I_ne_zero`, `rankinArchimedeanFactor_ne_zero`,
  `mellin_exp_two_pi_mul_real`, `mellin_exp_two_pi_mul_eq_rankinArchimedean`,
  `cStabilizedRankinMode`, `pairStabilizedRankinMode`, `partialSingleRankinConv`,
  `partialPairRankinConv`, `singleRankinSeries`, `pairRankinSeries`, `partialSingleRankinConv_eq`,
  `partialPairRankinConv_eq`, `summable_singleRankinSeries`, `singleRankinSeries_eq_unfolded`,
  `summable_pairRankinSeries`, `pairRankinSeries_eq_unfolded`, `criticalPeriodRatio`,
  `criticalPeriodRatio_eq_factorial`, `singleRankinSeries_div_aux_mul_period_eq`,
  `singleRankinSeries_div_charAux_mul_period_eq`, `pairRankinSeries_div_pairAux_mul_period_eq`,
  `criticalPeriodRatio_mem_subfield`, `mulCharMap`, `mulCharMap_apply`, `map_katoAuxFactor`,
  `map_katoPairAuxFactor`, `map_partialTwistedLSeries_nat`,
  `map_criticalPeriodRatio_of_equivariant`.
* Ground evaluations and sharpness obstructions: `quadCharModFour`, `quadCharModFour_eval`,
  `gamma_eval_one_two`, `gamma_eval_three_four`, `rankinArchimedeanFactor_one_two_three_ne_zero`,
  `rankinArchimedeanFactor_eval_one_two_three`, `katoAuxFactor_ramanujan_eval_low`,
  `katoAuxFactor_ramanujan_eval_high`, `katoAuxFactor_ramanujan_ne_zero`,
  `katoAuxFactor_weight_two_mod_four_eval`, `katoAuxCharFactor_weight_two_quadCharModFour`,
  `primeFactors_six_eq_twelve`, `depletedLSeries_six_eq_twelve_divisorPowSeq`,
  `partialDepletedLSeries_six_twelve_eval`, `katoAuxFactor_edge_trivial_eq_zero`,
  `katoAuxFactor_one_eq_zero`, `katoAuxCharFactor_one_eq_zero`, `katoAuxCharFactor_of_not_coprime`,
  `katoAuxCharFactor_not_coprime_lt_bound`, `quadCharModFour_two_collapse`.
-/

open Complex Real Filter Finset MeasureTheory Set
open scoped Topology

@[expose] public section

namespace NumberTheory.LFunctions.TwistedRankinVal

/-! ### Section 1: Coprime Depletion Filters, Finite Cutoffs, and Twisted Hecke $L$-Series -/

/-- Level-$S$ coprime-depleted Dirichlet coefficient sequence, $0$ at $0$ and when $\gcd(n,S)>1$. -/
def depletedCoeff (a : ℕ → ℂ) (S n : ℕ) : ℂ :=
  if n = 0 then 0 else if Nat.Coprime n S then a n else 0

/-- `depletedCoeff` vanishes at $n = 0$. -/
@[scoped simp]
theorem depletedCoeff_zero (a : ℕ → ℂ) (S : ℕ) : depletedCoeff a S 0 = 0 := by simp [depletedCoeff]

/-- At $n = 1$, coprime depletion preserves $a(1)$ for every modulus $S$. -/
@[scoped simp]
theorem depletedCoeff_one (a : ℕ → ℂ) (S : ℕ) : depletedCoeff a S 1 = a 1 := by simp [depletedCoeff]

/-- For $n \ge 1$ coprime to $S$, `depletedCoeff` agrees with $a(n)$. -/
theorem depletedCoeff_of_coprime (a : ℕ → ℂ) {S n : ℕ} (hn : n ≠ 0) (hcop : Nat.Coprime n S) :
    depletedCoeff a S n = a n := by simp [depletedCoeff, hn, hcop]

/-- Whenever $\gcd(n, S) \ne 1$, `depletedCoeff` vanishes. -/
theorem depletedCoeff_of_not_coprime (a : ℕ → ℂ) {S n : ℕ} (hncop : ¬Nat.Coprime n S) :
    depletedCoeff a S n = 0 := by simp [depletedCoeff, hncop]

/-- Coprime depletion never increases coefficient norms. -/
theorem norm_depletedCoeff_le (a : ℕ → ℂ) (S n : ℕ) : ‖depletedCoeff a S n‖ ≤ ‖a n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [norm_nonneg]
  · by_cases hcop : Nat.Coprime n S
    · rw [depletedCoeff_of_coprime a hn hcop]
    · simp [depletedCoeff_of_not_coprime a hcop, norm_nonneg]

/-- Any multiplicative character modulo $m$ vanishes on integers not coprime to $m$. -/
theorem mulChar_eq_zero_of_not_coprime {m n : ℕ} (χ : MulChar (ZMod m) ℂ)
    (hncop : ¬Nat.Coprime n m) : χ (n : ZMod m) = 0 :=
  MulChar.map_nonunit χ ((ZMod.isUnit_iff_coprime n m).not.mpr hncop)

/-- Any complex multiplicative character modulo $m$ has unit norm on integers coprime to $m$. -/
theorem norm_mulChar_eq_one_of_coprime {m n : ℕ} (χ : MulChar (ZMod m) ℂ)
    (hcop : Nat.Coprime n m) : ‖χ (n : ZMod m)‖ = 1 := by
  rcases m with _ | d
  · rw [show n = 1 by simpa [Nat.Coprime] using hcop, Nat.cast_one, map_one, norm_one]
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n (d + 1)).mpr hcop
    rw [← hu]
    have hpow : (χ u) ^ Fintype.card (ZMod (d + 1))ˣ = 1 := by
      rw [← MulChar.pow_apply_coe, MulChar.pow_card_eq_one, MulChar.one_apply_coe]
    exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- Every complex multiplicative character modulo $m$ has values bounded in norm by $1$. -/
theorem norm_mulChar_le_one {m : ℕ} (χ : MulChar (ZMod m) ℂ) (n : ℕ) : ‖χ (n : ZMod m)‖ ≤ 1 := by
  by_cases hcop : Nat.Coprime n m
  · rw [norm_mulChar_eq_one_of_coprime χ hcop]
  · simp [mulChar_eq_zero_of_not_coprime χ hcop]

/-- Imprimitive $(N m)$-depleted $\chi$-twisted Hecke coefficient $a_{N m}(n, \chi)$. -/
def twistedDepletedCoeff {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ) (n : ℕ) : ℂ :=
  depletedCoeff (fun j ↦ a j * χ (j : ZMod m)) (N * m) n

/-- `twistedDepletedCoeff` vanishes at $n = 0$. -/
@[scoped simp]
theorem twistedDepletedCoeff_zero {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ) :
    twistedDepletedCoeff a N χ 0 = 0 := by simp [twistedDepletedCoeff]

/-- At $n = 1$, `twistedDepletedCoeff` evaluates to $a(1)$ since $\chi(1) = 1$. -/
@[scoped simp]
theorem twistedDepletedCoeff_one {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ) :
    twistedDepletedCoeff a N χ 1 = a 1 := by simp [twistedDepletedCoeff]

/-- On positive integers coprime to $N m$, `twistedDepletedCoeff` equals $a(n)\chi(n)$. -/
theorem twistedDepletedCoeff_of_coprime {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    {n : ℕ} (hn : n ≠ 0) (hcop : Nat.Coprime n (N * m)) :
    twistedDepletedCoeff a N χ n = a n * χ (n : ZMod m) :=
  depletedCoeff_of_coprime (fun j ↦ a j * χ (j : ZMod m)) hn hcop

/-- Whenever $\gcd(n, N m) \ne 1$, `twistedDepletedCoeff` vanishes. -/
theorem twistedDepletedCoeff_of_not_coprime {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    {n : ℕ} (hncop : ¬Nat.Coprime n (N * m)) :
    twistedDepletedCoeff a N χ n = 0 :=
  depletedCoeff_of_not_coprime (fun j ↦ a j * χ (j : ZMod m)) hncop

/-- Pointwise norm bound $\|a_{N m}(n, \chi)\| \le \|a(n)\|$ for all $n \in \mathbb{N}$. -/
theorem norm_twistedDepletedCoeff_le {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ) (n : ℕ) :
    ‖twistedDepletedCoeff a N χ n‖ ≤ ‖a n‖ := by
  refine (norm_depletedCoeff_le (fun j ↦ a j * χ (j : ZMod m)) (N * m) n).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (a n)) (norm_mulChar_le_one χ n)

/-- Finite partial Dirichlet sum $\sum_{1 \le n \le X} a_S(n) n^{-s}$ up to cutoff $X$. -/
noncomputable def partialDepletedLSeries (a : ℕ → ℂ) (S : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, depletedCoeff a S n * (n : ℂ) ^ (-s)

/-- At cutoff $X = 0$, `partialDepletedLSeries` vanishes. -/
@[scoped simp]
theorem partialDepletedLSeries_zero (a : ℕ → ℂ) (S : ℕ) (s : ℂ) :
    partialDepletedLSeries a S s 0 = 0 := by simp [partialDepletedLSeries]

/-- Step-by-step cutoff recurrence for `partialDepletedLSeries`. -/
theorem partialDepletedLSeries_succ (a : ℕ → ℂ) (S : ℕ) (s : ℂ) (X : ℕ) :
    partialDepletedLSeries a S s (X + 1) =
      partialDepletedLSeries a S s X + depletedCoeff a S (X + 1) * ((X + 1 : ℕ) : ℂ) ^ (-s) := by
  simp only [partialDepletedLSeries]
  have hIcc : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- Finite partial sum $\sum_{1 \le n \le X} a_{N m}(n, \chi) n^{-s}$ up to cutoff $X$. -/
noncomputable def partialTwistedLSeries {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    (s : ℂ) (X : ℕ) : ℂ :=
  partialDepletedLSeries (fun j ↦ a j * χ (j : ZMod m)) (N * m) s X

/-- Infinite level-$S$ Euler-depleted $L$-series $L_S(a, s) = \sum_{n = 1}^\infty a_S(n) n^{-s}$. -/
noncomputable def depletedLSeries (a : ℕ → ℂ) (S : ℕ) (s : ℂ) : ℂ :=
  LSeries (depletedCoeff a S) s

/-- Imprimitive $(N m)$-depleted twisted Hecke $L$-series
$L_{N m}(f, \chi, s) = \sum_{\gcd(n, N m) = 1} a(n)\chi(n) n^{-s}$ (Kato, Astérisque 295, §5.1). -/
noncomputable def twistedDepletedLSeries {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    (s : ℂ) : ℂ :=
  LSeries (twistedDepletedCoeff a N χ) s

/-- Two moduli $S_1, S_2$ with the same prime divisors define identical coprimality predicates. -/
theorem coprime_iff_of_prime_dvd_iff {S₁ S₂ : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ S₁ ↔ p ∣ S₂)) (n : ℕ) :
    Nat.Coprime n S₁ ↔ Nat.Coprime n S₂ := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  exact ⟨fun ⟨p, hp, hpn, hpS₁⟩ ↦ ⟨p, hp, hpn, (hprimes p hp).mp hpS₁⟩,
    fun ⟨p, hp, hpn, hpS₂⟩ ↦ ⟨p, hp, hpn, (hprimes p hp).mpr hpS₂⟩⟩

/-- Moduli sharing the same prime divisors produce identical depleted coefficient sequences. -/
theorem depletedCoeff_eq_of_prime_dvd_iff (a : ℕ → ℂ) {S₁ S₂ : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ S₁ ↔ p ∣ S₂)) :
    depletedCoeff a S₁ = depletedCoeff a S₂ := by
  ext n
  by_cases hn : n = 0
  · simp [depletedCoeff, hn]
  · simp [depletedCoeff, hn, coprime_iff_of_prime_dvd_iff hprimes n]

/-- Prime-support invariance for finite partial depleted Dirichlet sums. -/
theorem partialDepletedLSeries_eq_of_prime_dvd_iff (a : ℕ → ℂ) {S₁ S₂ : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ S₁ ↔ p ∣ S₂)) (s : ℂ) (X : ℕ) :
    partialDepletedLSeries a S₁ s X = partialDepletedLSeries a S₂ s X :=
  Finset.sum_congr rfl fun n _ ↦ by rw [depletedCoeff_eq_of_prime_dvd_iff a hprimes]

/-- Prime-support invariance for infinite depleted $L$-series. -/
theorem depletedLSeries_eq_of_prime_dvd_iff (a : ℕ → ℂ) {S₁ S₂ : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ S₁ ↔ p ∣ S₂)) (s : ℂ) :
    depletedLSeries a S₁ s = depletedLSeries a S₂ s := by
  simp only [depletedLSeries, depletedCoeff_eq_of_prime_dvd_iff a hprimes]

/-- Raising the depletion level $S$ to any power $e \ge 1$ leaves `depletedLSeries` unchanged. -/
theorem depletedLSeries_pow_eq (a : ℕ → ℂ) (S : ℕ) {e : ℕ} (he : 1 ≤ e) (s : ℂ) :
    depletedLSeries a (S ^ e) s = depletedLSeries a S s :=
  depletedLSeries_eq_of_prime_dvd_iff a
    (fun _ hp ↦ ⟨hp.dvd_of_dvd_pow, fun h ↦ dvd_pow h (by omega)⟩) s

/-- Level-invariance of `twistedDepletedLSeries` when $N_1 m$ and $N_2 m$ share the same primes. -/
theorem twistedDepletedLSeries_eq_of_prime_dvd_iff {m : ℕ} (a : ℕ → ℂ) {N₁ N₂ : ℕ}
    (χ : MulChar (ZMod m) ℂ) (hprimes : ∀ p : ℕ, p.Prime → (p ∣ N₁ * m ↔ p ∣ N₂ * m)) (s : ℂ) :
    twistedDepletedLSeries a N₁ χ s = twistedDepletedLSeries a N₂ χ s :=
  depletedLSeries_eq_of_prime_dvd_iff (fun j ↦ a j * χ (j : ZMod m)) hprimes s

/-- Kato's coprime-power level invariance: if $N_1 \mid N_2$ and $N_2 \mid (N_1 m)^e$, then
$L_{N_1 m}(f, \chi, s) = L_{N_2 m}(f, \chi, s)$. -/
theorem twistedDepletedLSeries_pow_level_eq {m : ℕ} (a : ℕ → ℂ) {N₁ N₂ e : ℕ}
    (χ : MulChar (ZMod m) ℂ) (hdvd₁ : N₁ ∣ N₂) (hdvd₂ : N₂ ∣ (N₁ * m) ^ e) (s : ℂ) :
    twistedDepletedLSeries a N₁ χ s = twistedDepletedLSeries a N₂ χ s := by
  apply twistedDepletedLSeries_eq_of_prime_dvd_iff
  intro p hp
  refine ⟨fun h ↦ (hp.dvd_mul.mp h).elim (fun hpN₁ ↦ dvd_mul_of_dvd_left (dvd_trans hpN₁ hdvd₁) m)
    (fun hpm ↦ dvd_mul_of_dvd_right hpm N₂), fun h ↦ ?_⟩
  rcases hp.dvd_mul.mp h with hpN₂ | hpm
  · rcases Nat.eq_zero_or_pos e with rfl | _
    · have hN₂1 : N₂ = 1 := Nat.eq_one_of_dvd_one (by simpa using hdvd₂)
      exact False.elim (hp.not_dvd_one (hN₂1 ▸ hpN₂))
    · exact hp.dvd_of_dvd_pow (dvd_trans hpN₂ hdvd₂)
  · exact dvd_mul_of_dvd_right hpm N₁

end NumberTheory.LFunctions.TwistedRankinVal

end

namespace NumberTheory.LFunctions.TwistedRankinVal

private theorem lSeriesTerm_eq_mul_cpow_neg (f : ℕ → ℂ) (h0 : f 0 = 0) (s : ℂ) (n : ℕ) :
    LSeries.term f s n = f n * (n : ℂ) ^ (-s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h0]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

end NumberTheory.LFunctions.TwistedRankinVal

@[expose] public section

namespace NumberTheory.LFunctions.TwistedRankinVal

/-- Whenever `depletedCoeff a S` is `LSeriesSummable` at $s$, its finite partial sums converge to
`depletedLSeries a S s` as $X \to \infty$. -/
theorem tendsto_partialDepletedLSeries {a : ℕ → ℂ} {S : ℕ} {s : ℂ}
    (hsum : LSeriesSummable (depletedCoeff a S) s) :
    Tendsto (partialDepletedLSeries a S s) atTop (nhds (depletedLSeries a S s)) := by
  have hrange : Tendsto (fun X : ℕ ↦ ∑ n ∈ Finset.range (X + 1),
      LSeries.term (depletedCoeff a S) s n) atTop (nhds (depletedLSeries a S s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  refine hrange.congr fun X ↦ ?_
  have hsplit : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
  exact Finset.sum_congr rfl fun n _ ↦
    lSeriesTerm_eq_mul_cpow_neg (depletedCoeff a S) (depletedCoeff_zero a S) s n

/-- Convergence of finite partial sums `partialTwistedLSeries` to `twistedDepletedLSeries`. -/
theorem tendsto_partialTwistedLSeries {m : ℕ} {a : ℕ → ℂ} {N : ℕ} {χ : MulChar (ZMod m) ℂ}
    {s : ℂ} (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) s) :
    Tendsto (partialTwistedLSeries a N χ s) atTop (nhds (twistedDepletedLSeries a N χ s)) :=
  tendsto_partialDepletedLSeries hsum

/-- Polynomial Fourier growth $\|a(n)\| \le C n^\alpha$ guarantees absolute convergence of
`depletedCoeff a S` on the right half-plane $\mathrm{Re}(s) > \alpha + 1$. -/
theorem lSeriesSummable_depleted_of_rpow_bound {a : ℕ → ℂ} {C α : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ α) (S : ℕ) (s : ℂ) (hs : α + 1 < s.re) :
    LSeriesSummable (depletedCoeff a S) s := by
  have hdom : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (α - s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    calc
      ‖depletedCoeff a S n‖ / (n : ℝ) ^ s.re
          ≤ (C * (n : ℝ) ^ α) / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right ((norm_depletedCoeff_le a S n).trans (ha n hn1))
              (by positivity)
      _ = C * (n : ℝ) ^ (α - s.re) := by rw [mul_div_assoc, ← Real.rpow_sub hnpos]

/-- Polynomial Fourier growth $\|a(n)\| \le C n^\alpha$ guarantees absolute convergence of
`twistedDepletedCoeff a N χ` on $\mathrm{Re}(s) > \alpha + 1$. -/
theorem lSeriesSummable_twisted_of_rpow_bound {m : ℕ} {a : ℕ → ℂ} {C α : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ α) (N : ℕ) (χ : MulChar (ZMod m) ℂ) (s : ℂ)
    (hs : α + 1 < s.re) :
    LSeriesSummable (twistedDepletedCoeff a N χ) s := by
  refine lSeriesSummable_depleted_of_rpow_bound (C := C) (fun n hn1 ↦ ?_) (N * m) s hs
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mulChar_le_one χ n)).trans (ha n hn1)

/-- Quantitative right-half-plane comparison bound on $\|L_{N m}(f, \chi, s)\|$ under polynomial
coefficient growth $\|a(n)\| \le C n^\alpha$ for $\mathrm{Re}(s) > \alpha + 1$. -/
theorem norm_twistedDepletedLSeries_le_rpow_tsum {m : ℕ} {a : ℕ → ℂ} {C α : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ α) (N : ℕ) (χ : MulChar (ZMod m) ℂ) (s : ℂ)
    (hs : α + 1 < s.re) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (α - s.re)) ∧
      ‖twistedDepletedLSeries a N χ s‖ ≤ C * ∑' n : ℕ, (n : ℝ) ^ (α - s.re) := by
  have hsum : Summable (LSeries.term (twistedDepletedCoeff a N χ) s) :=
    lSeriesSummable_twisted_of_rpow_bound ha N χ s hs
  have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (α - s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨hpow, ?_⟩
  calc
    ‖twistedDepletedLSeries a N χ s‖
        ≤ ∑' n : ℕ, ‖LSeries.term (twistedDepletedCoeff a N χ) s n‖ :=
          norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, C * (n : ℝ) ^ (α - s.re) := by
          refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) (hpow.mul_left C)
          rcases eq_or_ne n 0 with rfl | hn
          · rw [LSeries.term_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
            rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
            refine (div_le_div_of_nonneg_right
              ((norm_twistedDepletedCoeff_le a N χ n).trans (ha n hn1)) (by positivity)).trans_eq ?_
            rw [mul_div_assoc, ← Real.rpow_sub (Nat.cast_pos.mpr hn1)]
    _ = C * ∑' n : ℕ, (n : ℝ) ^ (α - s.re) := tsum_mul_left

/-! ### Section 2: Hecke Multiplicativity, Local Euler Polynomials, and Euler Depletion -/

/-- Value $1 - a(p)\chi_p X + \varepsilon(p)\chi_p^2 p^{k - 1} X^2$ of the local weight-$k$
twisted Hecke Euler polynomial at $X \in \mathbb{C}$. -/
def heckeEulerFactor (a ε : ℕ → ℂ) (k p : ℕ) (χp X : ℂ) : ℂ :=
  1 - a p * χp * X + ε p * χp ^ 2 * (p : ℂ) ^ (k - 1) * X ^ 2

/-- At $X = 0$, the local Hecke Euler factor evaluates to $1$. -/
@[scoped simp]
theorem heckeEulerFactor_zero (a ε : ℕ → ℂ) (k p : ℕ) (χp : ℂ) :
    heckeEulerFactor a ε k p χp 0 = 1 := by simp [heckeEulerFactor]

/-- At $X = p^{-s}$ for $k \ge 1$ and $p \ge 1$, the local Hecke Euler factor equals
$1 - a(p)\chi_p p^{-s} + \varepsilon(p)\chi_p^2 p^{(k - 1) - 2s}$. -/
theorem heckeEulerFactor_cpow_eq (a ε : ℕ → ℂ) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (χp s : ℂ) :
    heckeEulerFactor a ε k p χp ((p : ℂ) ^ (-s)) =
      1 - a p * χp * (p : ℂ) ^ (-s) +
        ε p * χp ^ 2 * (p : ℂ) ^ (((k - 1 : ℕ) : ℂ) - 2 * s) := by
  have _ := hk
  simp only [heckeEulerFactor]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-2 * s) := by
    rw [sq, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  rw [hsq, ← Complex.cpow_natCast (p : ℂ) (k - 1), mul_assoc (ε p * χp ^ 2),
    ← Complex.cpow_add _ _ hp0]
  congr 3
  ring

/-- Local weight-$k$ twisted Hecke Euler polynomial
$P_p(f, \chi, X) = 1 - a(p)\chi_p X + \varepsilon(p)\chi_p^2 p^{k - 1} X^2 \in \mathbb{C}[X]$. -/
noncomputable def heckeEulerPoly (a ε : ℕ → ℂ) (k p : ℕ) (χp : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C (a p * χp) * Polynomial.X +
    Polynomial.C (ε p * χp ^ 2 * (p : ℂ) ^ (k - 1)) * Polynomial.X ^ 2

/-- Evaluating `heckeEulerPoly` at $X \in \mathbb{C}$ recovers `heckeEulerFactor`. -/
@[scoped simp]
theorem eval_heckeEulerPoly (a ε : ℕ → ℂ) (k p : ℕ) (χp X : ℂ) :
    Polynomial.eval X (heckeEulerPoly a ε k p χp) = heckeEulerFactor a ε k p χp X := by
  simp [heckeEulerPoly, heckeEulerFactor]

/-- Normalized weight-$k$, level-$N$, nebentypus-$\varepsilon$ Hecke multiplicativity on a
Fourier sequence $a : \mathbb{N} \to \mathbb{C}$. -/
def IsHeckeMultiplicative (a ε : ℕ → ℂ) (N k : ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ (∀ u v : ℕ, Nat.Coprime u v → a (u * v) = a u * a v) ∧
    ∀ p e : ℕ, p.Prime → ¬(p ∣ N) →
      a (p ^ (e + 2)) = a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (k - 1) * a (p ^ e)

/-- Canonical weight-$k$ divisor-power Fourier–Hecke sequence
$\sigma_{k - 1}(n) = \sum_{d \mid n} d^{k - 1}$ ($0$ at $n = 0$). -/
def divisorPowSeq (k n : ℕ) : ℂ :=
  ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℂ)

/-- `divisorPowSeq` vanishes at $n = 0$. -/
@[scoped simp]
theorem divisorPowSeq_zero (k : ℕ) : divisorPowSeq k 0 = 0 := by simp [divisorPowSeq]

/-- `divisorPowSeq` is normalized to $1$ at $n = 1$. -/
@[scoped simp]
theorem divisorPowSeq_one (k : ℕ) : divisorPowSeq k 1 = 1 := by
  have h1 : ArithmeticFunction.sigma (k - 1) 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.1
  simp [divisorPowSeq, h1]

/-- Coprime multiplicativity of `divisorPowSeq`. -/
theorem divisorPowSeq_mul_of_coprime (k : ℕ) {u v : ℕ} (hcop : Nat.Coprime u v) :
    divisorPowSeq k (u * v) = divisorPowSeq k u * divisorPowSeq k v := by
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := k - 1) |>.2 hcop
  simp [divisorPowSeq, hmul]

/-- Prime-power geometric-sum evaluation of `divisorPowSeq` for $k \ge 1$. -/
theorem divisorPowSeq_prime_pow {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (e : ℕ) :
    divisorPowSeq k (p ^ e) = ∑ j ∈ Finset.range (e + 1), (p : ℂ) ^ (j * (k - 1)) := by
  have _ := hk
  simp [divisorPowSeq, ArithmeticFunction.sigma_apply_prime_pow hp]

/-- At any prime $p$ and weight $k \ge 1$, `divisorPowSeq k p = 1 + p ^ (k - 1)`. -/
theorem divisorPowSeq_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    divisorPowSeq k p = 1 + (p : ℂ) ^ (k - 1) := by
  have h := divisorPowSeq_prime_pow hk hp 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa using h

/-- `divisorPowSeq k` is a weight-$k$, trivial-nebentypus Hecke eigen-sequence for $k \ge 1$. -/
theorem isHeckeMultiplicative_divisorPowSeq {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    IsHeckeMultiplicative (divisorPowSeq k) (fun _ ↦ 1) N k := by
  refine ⟨divisorPowSeq_zero k, divisorPowSeq_one k,
    fun u v huv ↦ divisorPowSeq_mul_of_coprime k huv, fun p e hp _ ↦ ?_⟩
  rw [divisorPowSeq_prime_pow hk hp (e + 2), divisorPowSeq_prime hk hp,
    divisorPowSeq_prime_pow hk hp (e + 1), divisorPowSeq_prime_pow hk hp e, one_mul]
  set q : ℂ := (p : ℂ) ^ (k - 1)
  have hq : ∀ j : ℕ, (p : ℂ) ^ (j * (k - 1)) = q ^ j := fun j ↦ by rw [mul_comm, pow_mul]
  simp_rw [hq]
  have hshift : q * ∑ j ∈ Finset.range (e + 2), q ^ j =
      q * ∑ j ∈ Finset.range (e + 1), q ^ j + q ^ (e + 2) := by
    rw [Finset.sum_range_succ, mul_add, ← pow_succ']
  rw [add_mul, one_mul, hshift, Finset.sum_range_succ _ (e + 2)]
  ring

/-- Any completely multiplicative sequence normalized by $b(0) = 0, b(1) = 1$ satisfies
`IsHeckeMultiplicative` with degenerate nebentypus $0$. -/
theorem isHeckeMultiplicative_of_completelyMul {b : ℕ → ℂ} (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hbmul : ∀ u v : ℕ, b (u * v) = b u * b v) (N k : ℕ) :
    IsHeckeMultiplicative b (fun _ ↦ 0) N k := by
  refine ⟨hb0, hb1, fun u v _ ↦ hbmul u v, fun p e _ _ ↦ ?_⟩
  rw [pow_succ' p (e + 1), hbmul, zero_mul, zero_mul, sub_zero]

/-- Polynomial upper bound $\|\sigma_{k - 1}(n)\| \le n^k$ for $k \ge 1$ and $n \ge 1$. -/
theorem norm_divisorPowSeq_le_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ‖divisorPowSeq k n‖ ≤ (n : ℝ) ^ k := by
  have hcard : n.divisors.card ≤ n := by
    calc
      n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
      _ = n := by simp
  have hsum : ArithmeticFunction.sigma (k - 1) n ≤ n * n ^ (k - 1) := by
    rw [ArithmeticFunction.sigma_apply]
    calc
      ∑ d ∈ n.divisors, d ^ (k - 1) ≤ ∑ _d ∈ n.divisors, n ^ (k - 1) :=
        Finset.sum_le_sum fun d hd ↦
          Nat.pow_le_pow_left (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) (k - 1)
      _ = n.divisors.card * n ^ (k - 1) := by simp
      _ ≤ n * n ^ (k - 1) := Nat.mul_le_mul_right _ hcard
  have hpow : n * n ^ (k - 1) = n ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [divisorPowSeq, Complex.norm_natCast]
  exact_mod_cast (hpow ▸ hsum)

/-- `divisorPowSeq k` converges absolutely on $\mathrm{Re}(s) > k + 1$ for $k \ge 1$. -/
theorem lSeriesSummable_divisorPowSeq {k : ℕ} (hk : 1 ≤ k) (S : ℕ) (s : ℂ)
    (hs : (k : ℝ) + 1 < s.re) : LSeriesSummable (depletedCoeff (divisorPowSeq k) S) s := by
  refine lSeriesSummable_depleted_of_rpow_bound (C := 1) (α := (k : ℝ)) (fun n hn1 ↦ ?_) S s hs
  rw [one_mul, Real.rpow_natCast]
  exact norm_divisorPowSeq_le_pow hk hn1

end NumberTheory.LFunctions.TwistedRankinVal

end

namespace NumberTheory.LFunctions.TwistedRankinVal

private theorem mul_nat_cpow_neg {p m : ℕ} (s : ℂ) :
    ((p * m : ℕ) : ℂ) ^ (-s) = (p : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
  have hcast : ((p * m : ℕ) : ℂ) = ((p : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m) (-s)]
  simp

private theorem eulerDepletion_pointwise {a ε ψ : ℕ → ℂ} {N k S p : ℕ}
    (hH : IsHeckeMultiplicative a ε N k) (hNS : N ∣ S) (hp : p.Prime) (hpS : ¬(p ∣ S))
    (hψ1 : ψ 1 = 1) (hψ : ∀ u v : ℕ, ψ (u * v) = ψ u * ψ v) (s : ℂ) (n : ℕ) :
    LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s n -
      (if p ∣ n then (a p * ψ p * (p : ℂ) ^ (-s)) *
          LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s (n / p) else 0) +
      (if p ^ 2 ∣ n then (ε p * (ψ p) ^ 2 * (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (-s)) ^ 2) *
          LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s (n / p ^ 2) else 0) =
      LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) (S * p)) s n := by
  obtain ⟨_, _, hamul, harec⟩ := hH
  have hpN : ¬(p ∣ N) := fun h ↦ hpS (dvd_trans h hNS)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hcopS : Nat.Coprime n S
    · set e := n.factorization p
      set q := n / p ^ e
      have hnq : p ^ e * q = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hq0 : q ≠ 0 := fun hq ↦ hn0 (by rw [← hnq, hq, mul_zero])
      have hp_ndvd_q : ¬(p ∣ q) := Nat.not_dvd_ordCompl hp hn0
      have hcop_pq : ∀ j : ℕ, Nat.Coprime (p ^ j) q := fun j ↦
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).pow_left j
      have hcop_qS : Nat.Coprime q S := hcopS.coprime_dvd_left ⟨p ^ e, by rw [← hnq, mul_comm]⟩
      have hψ_pow : ∀ j : ℕ, ψ (p ^ j) = (ψ p) ^ j := fun j ↦ by
        induction j with
        | zero => simp [hψ1]
        | succ j ih => rw [pow_succ, pow_succ, hψ, ih]
      have hcpow_pow : ∀ j : ℕ, ((p ^ j : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ j := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, mul_nat_cpow_neg, ih, pow_succ]
      rcases e with _ | _ | d
      · have hp_ndvd_n : ¬(p ∣ n) := (by simpa using hnq : q = n) ▸ hp_ndvd_q
        have hp2_ndvd_n : ¬(p ^ 2 ∣ n) := fun h ↦
          hp_ndvd_n (dvd_trans (dvd_pow_self p (by decide)) h)
        have hcopSp : Nat.Coprime n (S * p) :=
          Nat.coprime_mul_iff_right.mpr ⟨hcopS, (hp.coprime_iff_not_dvd.mpr hp_ndvd_n).symm⟩
        simp only [hp_ndvd_n, hp2_ndvd_n, ↓reduceIte, sub_zero, add_zero]
        rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
          depletedCoeff_of_coprime _ hn0 hcopS, depletedCoeff_of_coprime _ hn0 hcopSp]
      · have hn_eq : n = p * q := by simpa using hnq.symm
        have hp_dvd_n : p ∣ n := ⟨q, hn_eq⟩
        have hp2_ndvd_n : ¬(p ^ 2 ∣ n) := by
          rw [hn_eq, sq]
          exact fun h ↦ hp_ndvd_q ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
        have hncopSp : ¬Nat.Coprime n (S * p) := fun h ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp_dvd_n, dvd_rfl⟩
            (Nat.coprime_mul_iff_right.mp h).2
        simp only [hp_dvd_n, hp2_ndvd_n, ↓reduceIte, add_zero,
          show n / p = q by rw [hn_eq, Nat.mul_div_right q hp.pos]]
        rw [lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s q,
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
          depletedCoeff_of_coprime _ hn0 hcopS, depletedCoeff_of_coprime _ hq0 hcop_qS,
          depletedCoeff_of_not_coprime _ hncopSp, zero_mul, hn_eq,
          hamul p q (hp.coprime_iff_not_dvd.mpr hp_ndvd_q), hψ p q, mul_nat_cpow_neg]
        ring
      · have hn_eq : n = p ^ (d + 2) * q := hnq.symm
        have hp_dvd_n : p ∣ n := hnq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
        have hp2_dvd_n : p ^ 2 ∣ n := hnq ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) q
        have hdiv_p : n / p = p ^ (d + 1) * q := by
          rw [← hnq, pow_succ', mul_assoc, Nat.mul_div_right _ hp.pos]
        have hdiv_p2 : n / p ^ 2 = p ^ d * q := by
          rw [← hnq, show p ^ (d + 2) = p ^ 2 * p ^ d by ring, mul_assoc,
            Nat.mul_div_right _ (pow_pos hp.pos 2)]
        have hn1_0 : p ^ (d + 1) * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq0
        have hn2_0 : p ^ d * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq0
        have hcop1 : Nat.Coprime (p ^ (d + 1) * q) S :=
          Nat.coprime_mul_iff_left.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpS).pow_left _, hcop_qS⟩
        have hcop2 : Nat.Coprime (p ^ d * q) S :=
          Nat.coprime_mul_iff_left.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpS).pow_left _, hcop_qS⟩
        have hncopSp : ¬Nat.Coprime n (S * p) := fun h ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp_dvd_n, dvd_rfl⟩
            (Nat.coprime_mul_iff_right.mp h).2
        simp only [hp_dvd_n, hp2_dvd_n, ↓reduceIte, hdiv_p, hdiv_p2]
        rw [lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s (p ^ (d + 1) * q),
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s (p ^ d * q),
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
          depletedCoeff_of_coprime _ hn0 hcopS, depletedCoeff_of_coprime _ hn1_0 hcop1,
          depletedCoeff_of_coprime _ hn2_0 hcop2, depletedCoeff_of_not_coprime _ hncopSp,
          zero_mul, hn_eq, hamul (p ^ (d + 2)) q (hcop_pq (d + 2)),
          hamul (p ^ (d + 1)) q (hcop_pq (d + 1)), hamul (p ^ d) q (hcop_pq d),
          hψ (p ^ (d + 2)) q, hψ (p ^ (d + 1)) q, hψ (p ^ d) q,
          hψ_pow (d + 2), hψ_pow (d + 1), hψ_pow d,
          mul_nat_cpow_neg s, mul_nat_cpow_neg s, mul_nat_cpow_neg s,
          hcpow_pow (d + 2), hcpow_pow (d + 1), hcpow_pow d, harec p d hp hpN]
        ring
    · have hncopSp : ¬Nat.Coprime n (S * p) := fun h ↦ hcopS (Nat.coprime_mul_iff_right.mp h).1
      have hdiv_zero : ∀ j : ℕ, p ^ j ∣ n →
          LSeries.term (depletedCoeff (fun l ↦ a l * ψ l) S) s (n / p ^ j) = 0 := by
        rintro j ⟨q, rfl⟩
        have hncopq : ¬Nat.Coprime q S := fun hcq ↦
          hcopS (Nat.coprime_mul_iff_left.mpr
            ⟨(hp.coprime_iff_not_dvd.mpr hpS).pow_left j, hcq⟩)
        rw [Nat.mul_div_right q (pow_pos hp.pos j),
          lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _),
          depletedCoeff_of_not_coprime _ hncopq, zero_mul]
      have hterm1 : (if p ∣ n then (a p * ψ p * (p : ℂ) ^ (-s)) *
          LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s (n / p) else 0) = 0 := by
        split_ifs with hpn
        · rw [show n / p = n / p ^ 1 by rw [pow_one], hdiv_zero 1 (by simpa using hpn), mul_zero]
        · rfl
      have hterm2 : (if p ^ 2 ∣ n then (ε p * (ψ p) ^ 2 * (p : ℂ) ^ (k - 1) *
          ((p : ℂ) ^ (-s)) ^ 2) *
          LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s (n / p ^ 2) else 0) = 0 := by
        split_ifs with hp2n
        · rw [hdiv_zero 2 hp2n, mul_zero]
        · rfl
      rw [lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
        depletedCoeff_of_not_coprime _ hcopS, zero_mul, hterm1, hterm2,
        lSeriesTerm_eq_mul_cpow_neg _ (depletedCoeff_zero _ _) s n,
        depletedCoeff_of_not_coprime _ hncopSp, zero_mul]
      ring

private theorem summable_div_indicator {g : ℕ → ℂ} {d : ℕ} (hd : 0 < d) (hg : Summable g)
    (c : ℂ) :
    Summable (fun n : ℕ ↦ if d ∣ n then c * g (n / d) else 0) ∧
      (∑' n : ℕ, if d ∣ n then c * g (n / d) else 0) = c * ∑' m : ℕ, g m := by
  have hinj : Function.Injective (fun m : ℕ ↦ d * m) := mul_right_injective₀ hd.ne'
  set F : ℕ → ℂ := fun n ↦ if d ∣ n then c * g (n / d) else 0
  have hcomp : F ∘ (fun m : ℕ ↦ d * m) = fun m ↦ c * g m := by
    ext m
    simp [F, Function.comp_apply, Nat.mul_div_right m hd]
  have hzero : ∀ n ∉ Set.range (fun m : ℕ ↦ d * m), F n = 0 := fun n hn ↦ by
    have hndvd : ¬(d ∣ n) := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [F, hndvd]
  have hsupp : Function.support F ⊆ Set.range (fun m : ℕ ↦ d * m) := fun n hn ↦ by
    by_contra hnr
    exact hn (hzero n hnr)
  have hsumF : Summable F := by
    rw [← hinj.summable_iff hzero, hcomp]
    exact hg.mul_left c
  have hcomp_app : (fun m : ℕ ↦ F (d * m)) = fun m ↦ c * g m := hcomp
  exact ⟨hsumF, by rw [← hinj.tsum_eq hsupp, hcomp_app, tsum_mul_left]⟩

end NumberTheory.LFunctions.TwistedRankinVal

@[expose] public section

namespace NumberTheory.LFunctions.TwistedRankinVal

/-- **Prime-by-Prime Euler Depletion Theorem**: for a normalized weight-$k$ Hecke eigen-sequence
$a$ of level $N \mid S$, a prime $p \nmid S$, and a completely multiplicative twist $\psi$,
adjoining $p$ multiplies $L_S(a \cdot \psi, s)$ by $P_p(f, \psi, p^{-s})$. -/
theorem depletedLSeries_mul_prime_eq {a ε ψ : ℕ → ℂ} {N k S p : ℕ}
    (hH : IsHeckeMultiplicative a ε N k) (hNS : N ∣ S) (hp : p.Prime) (hpS : ¬(p ∣ S))
    (hψ1 : ψ 1 = 1) (hψ : ∀ u v : ℕ, ψ (u * v) = ψ u * ψ v) {s : ℂ}
    (hsum : LSeriesSummable (depletedCoeff (fun j ↦ a j * ψ j) S) s) :
    LSeriesSummable (depletedCoeff (fun j ↦ a j * ψ j) (S * p)) s ∧
      depletedLSeries (fun j ↦ a j * ψ j) (S * p) s =
        heckeEulerFactor a ε k p (ψ p) ((p : ℂ) ^ (-s)) *
          depletedLSeries (fun j ↦ a j * ψ j) S s := by
  set g := LSeries.term (depletedCoeff (fun j ↦ a j * ψ j) S) s
  set α : ℂ := a p * ψ p * (p : ℂ) ^ (-s)
  set β : ℂ := ε p * (ψ p) ^ 2 * (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (-s)) ^ 2
  obtain ⟨hsum1, htsum1⟩ := summable_div_indicator hp.pos hsum α
  obtain ⟨hsum2, htsum2⟩ := summable_div_indicator (pow_pos hp.pos 2) hsum β
  have hpt := eulerDepletion_pointwise hH hNS hp hpS hψ1 hψ s
  refine ⟨((hsum.sub hsum1).add hsum2).congr hpt, ?_⟩
  simp only [depletedLSeries, LSeries]
  rw [← tsum_congr hpt, ((hsum.sub hsum1).tsum_add hsum2), hsum.tsum_sub hsum1, htsum1, htsum2]
  simp only [heckeEulerFactor, α, β]
  ring

/-- **Multi-Prime Finset Euler Depletion Formula**: depleting a finite set $P$ of distinct primes
coprime to $S$ multiplies $L_S(a \cdot \psi, s)$ by $\prod_{p \in P} P_p(f, \psi, p^{-s})$. -/
theorem depletedLSeries_mul_prod_primes_eq {a ε ψ : ℕ → ℂ} {N k S : ℕ}
    (hH : IsHeckeMultiplicative a ε N k) (hNS : N ∣ S) (hψ1 : ψ 1 = 1)
    (hψ : ∀ u v : ℕ, ψ (u * v) = ψ u * ψ v) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPS : ∀ p ∈ P, ¬(p ∣ S)) {s : ℂ}
    (hsum : LSeriesSummable (depletedCoeff (fun j ↦ a j * ψ j) S) s) :
    LSeriesSummable (depletedCoeff (fun j ↦ a j * ψ j) (S * ∏ p ∈ P, p)) s ∧
      depletedLSeries (fun j ↦ a j * ψ j) (S * ∏ p ∈ P, p) s =
        (∏ p ∈ P, heckeEulerFactor a ε k p (ψ p) ((p : ℂ) ^ (-s))) *
          depletedLSeries (fun j ↦ a j * ψ j) S s := by
  classical
  induction P using Finset.induction with
  | empty => simpa using hsum
  | @insert q Q hqQ ih =>
    have hq_prime : q.Prime := hPprime q (Finset.mem_insert_self q Q)
    have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp ↦ hPprime p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsumQ, heqQ⟩ := ih hQ_prime (fun p hp ↦ hPS p (Finset.mem_insert_of_mem hp))
    have hq_ndvd_prod : ¬(q ∣ S * ∏ p ∈ Q, p) := fun hdvd ↦
      (hq_prime.dvd_mul.mp hdvd).elim (hPS q (Finset.mem_insert_self q Q)) fun hqProd ↦ by
        obtain ⟨r, hrQ, hqr⟩ := Prime.exists_mem_finset_dvd hq_prime.prime hqProd
        exact hqQ (((Nat.prime_dvd_prime_iff_eq hq_prime (hQ_prime r hrQ)).mp hqr) ▸ hrQ)
    obtain ⟨hsumIns, heqIns⟩ :=
      depletedLSeries_mul_prime_eq hH (dvd_mul_of_dvd_left hNS _) hq_prime hq_ndvd_prod hψ1 hψ hsumQ
    rw [Finset.prod_insert hqQ, Finset.prod_insert hqQ,
      show S * (q * ∏ p ∈ Q, p) = (S * ∏ p ∈ Q, p) * q by ring]
    exact ⟨hsumIns, by rw [heqIns, heqQ, mul_assoc]⟩

/-- **Twisted Character Euler Depletion Identity** (Kato, Astérisque 295, §5.1): for $\chi \bmod m$,
weight $k \ge 1$, and a prime $p \nmid N m$, adjoining $p$ to the level multiplies
$L_{N m}(f, \chi, s)$ by $1 - a(p)\chi(p)p^{-s} + \varepsilon(p)\chi(p)^2 p^{(k - 1) - 2s}$. -/
theorem twistedDepletedLSeries_mul_prime_eq {m : ℕ} {a ε : ℕ → ℂ} {N k p : ℕ}
    (χ : MulChar (ZMod m) ℂ) (hk : 1 ≤ k) (hH : IsHeckeMultiplicative a ε N k) (hp : p.Prime)
    (hpNm : ¬(p ∣ N * m)) {s : ℂ}
    (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) s) :
    twistedDepletedLSeries a (N * p) χ s =
      (1 - a p * χ (p : ZMod m) * (p : ℂ) ^ (-s) +
        ε p * (χ (p : ZMod m)) ^ 2 * (p : ℂ) ^ (((k - 1 : ℕ) : ℂ) - 2 * s)) *
        twistedDepletedLSeries a N χ s := by
  have hχ1 : (fun j : ℕ ↦ χ (j : ZMod m)) 1 = 1 := by simp
  have hχmul : ∀ u v : ℕ, χ ((u * v : ℕ) : ZMod m) = χ (u : ZMod m) * χ (v : ZMod m) :=
    fun u v ↦ by rw [Nat.cast_mul, map_mul]
  obtain ⟨_, heq⟩ := depletedLSeries_mul_prime_eq hH (dvd_mul_right N m) hp hpNm hχ1 hχmul hsum
  have hprimes : ∀ q : ℕ, q.Prime → (q ∣ (N * p) * m ↔ q ∣ (N * m) * p) := fun _ _ ↦ by
    rw [show (N * p) * m = (N * m) * p by ring]
  rw [show twistedDepletedLSeries a (N * p) χ s =
      depletedLSeries (fun j ↦ a j * χ (j : ZMod m)) ((N * m) * p) s from
    depletedLSeries_eq_of_prime_dvd_iff _ hprimes s, heq, heckeEulerFactor_cpow_eq a ε hk hp.one_le]
  rfl

/-! ### Section 3: Kato's Cyclotomic Auxiliary Factors & Exact Nonvanishing Criteria -/

/-- Kato's single cyclotomic stabilization auxiliary factor $c^2 - c^{k + 1 - r}\chi_1$. -/
def katoAuxFactor (c k r : ℕ) (χ₁ : ℂ) : ℂ :=
  (c : ℂ) ^ 2 - (c : ℂ) ^ (k + 1 - r) * χ₁

/-- Character specialization $c^2 - c^{k + 1 - r}\chi(c)$ of `katoAuxFactor` for $\chi \bmod M$. -/
def katoAuxCharFactor {M : ℕ} (c k r : ℕ) (χ : MulChar (ZMod M) ℂ) : ℂ :=
  katoAuxFactor c k r (χ (c : ZMod M))

/-- Kato's second auxiliary factor $d^2 - d^{r + 1}\chi_2$ attached to parameter $d$. -/
def katoSecondAuxFactor (d r : ℕ) (χ₂ : ℂ) : ℂ :=
  (d : ℂ) ^ 2 - (d : ℂ) ^ (r + 1) * χ₂

/-- Kato's two-parameter Eisenstein pair auxiliary product
$(c^2 - c^{k + 1 - r}\chi_1)(d^2 - d^{r + 1}\chi_2)$ (Kato, Astérisque 295, Theorems 5.6 & 6.6). -/
def katoPairAuxFactor (c d k r : ℕ) (χ₁ χ₂ : ℂ) : ℂ :=
  katoAuxFactor c k r χ₁ * ((d : ℂ) ^ 2 - (d : ℂ) ^ (r + 1) * χ₂)

/-- Factorization of `katoPairAuxFactor` into `katoAuxFactor` and `katoSecondAuxFactor`. -/
@[scoped simp]
theorem katoPairAuxFactor_eq_mul (c d k r : ℕ) (χ₁ χ₂ : ℂ) :
    katoPairAuxFactor c d k r χ₁ χ₂ = katoAuxFactor c k r χ₁ * katoSecondAuxFactor d r χ₂ := rfl

/-- Character-specialized $(c, d)$ pair product for $\chi_1 \bmod M_1$ and $\chi_2 \bmod M_2$. -/
def katoPairAuxCharFactor {M₁ M₂ : ℕ} (c d k r : ℕ) (χ₁ : MulChar (ZMod M₁) ℂ)
    (χ₂ : MulChar (ZMod M₂) ℂ) : ℂ :=
  katoPairAuxFactor c d k r (χ₁ (c : ZMod M₁)) (χ₂ (d : ZMod M₂))

/-- **Reverse-Triangle Norm Lower Bound for `katoAuxFactor`**: when $c \ge 2$, $1 \le r$,
$r + 2 \le k$, and $\|\chi_1\| = 1$, $0 < c^{k + 1 - r} - c^2 \le \|c^2 - c^{k + 1 - r}\chi_1\|$. -/
theorem katoAuxFactor_norm_lower_bound {c k r : ℕ} {χ₁ : ℂ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hrk : r + 2 ≤ k) (hχ : ‖χ₁‖ = 1) :
    (0 : ℝ) < (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2 ∧
      (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2 ≤ ‖katoAuxFactor c k r χ₁‖ := by
  have _ := hr
  have hc1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  refine ⟨sub_pos.mpr (pow_lt_pow_right₀ hc1 (by omega)), ?_⟩
  rw [katoAuxFactor, norm_sub_rev]
  have hnorm1 : ‖(c : ℂ) ^ (k + 1 - r) * χ₁‖ = (c : ℝ) ^ (k + 1 - r) := by
    rw [norm_mul, hχ, mul_one, norm_pow, Complex.norm_natCast]
  have hnorm2 : ‖(c : ℂ) ^ 2‖ = (c : ℝ) ^ 2 := by rw [norm_pow, Complex.norm_natCast]
  linarith [norm_sub_norm_le ((c : ℂ) ^ (k + 1 - r) * χ₁) ((c : ℂ) ^ 2)]

/-- Strict nonvanishing of `katoAuxFactor` for $c \ge 2$, $1 \le r \le k - 2$, $\|\chi_1\| = 1$. -/
theorem katoAuxFactor_ne_zero {c k r : ℕ} {χ₁ : ℂ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hrk : r + 2 ≤ k) (hχ : ‖χ₁‖ = 1) : katoAuxFactor c k r χ₁ ≠ 0 := by
  obtain ⟨hpos, hle⟩ := katoAuxFactor_norm_lower_bound hc hr hrk hχ
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos hle)

/-- Invertibility (`IsUnit`) of `katoAuxFactor` in $\mathbb{C}$ across $1 \le r \le k - 2$ for
$c \ge 2$ and $\|\chi_1\| = 1$. -/
theorem isUnit_katoAuxFactor {c k r : ℕ} {χ₁ : ℂ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hrk : r + 2 ≤ k) (hχ : ‖χ₁‖ = 1) : IsUnit (katoAuxFactor c k r χ₁) :=
  (katoAuxFactor_ne_zero hc hr hrk hχ).isUnit

/-- Character reverse-triangle lower bound for $\chi \bmod M$ when $c \ge 2$, $\gcd(c, M) = 1$,
$1 \le r$, and $r + 2 \le k$. -/
theorem katoAuxCharFactor_norm_lower_bound {M c k r : ℕ} (χ : MulChar (ZMod M) ℂ) (hc : 2 ≤ c)
    (hcop : Nat.Coprime c M) (hr : 1 ≤ r) (hrk : r + 2 ≤ k) :
    (0 : ℝ) < (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2 ∧
      (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2 ≤ ‖katoAuxCharFactor c k r χ‖ :=
  katoAuxFactor_norm_lower_bound hc hr hrk (norm_mulChar_eq_one_of_coprime χ hcop)

/-- Strict nonvanishing of `katoAuxCharFactor` when $c \ge 2$, $\gcd(c, M) = 1$, $r + 2 \le k$. -/
theorem katoAuxCharFactor_ne_zero {M c k r : ℕ} (χ : MulChar (ZMod M) ℂ) (hc : 2 ≤ c)
    (hcop : Nat.Coprime c M) (hr : 1 ≤ r) (hrk : r + 2 ≤ k) : katoAuxCharFactor c k r χ ≠ 0 :=
  katoAuxFactor_ne_zero hc hr hrk (norm_mulChar_eq_one_of_coprime χ hcop)

/-- At the upper critical edge $r = k - 1$ ($k \ge 2$), `katoAuxFactor` equals $c^2(1 - \chi_1)$. -/
theorem katoAuxFactor_edge_eq (c : ℕ) {k : ℕ} (hk : 2 ≤ k) (χ₁ : ℂ) :
    katoAuxFactor c k (k - 1) χ₁ = (c : ℂ) ^ 2 * (1 - χ₁) := by
  simp only [katoAuxFactor, show k + 1 - (k - 1) = 2 by omega]
  ring

/-- Nonvanishing at $r = k - 1$ whenever $k \ge 2$, $c \ge 1$, and $\chi_1 \ne 1$. -/
theorem katoAuxFactor_edge_ne_zero {c k : ℕ} {χ₁ : ℂ} (hc : 1 ≤ c) (hk : 2 ≤ k) (hχ : χ₁ ≠ 1) :
    katoAuxFactor c k (k - 1) χ₁ ≠ 0 := by
  rw [katoAuxFactor_edge_eq c hk χ₁]
  exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (sub_ne_zero.mpr hχ.symm)

/-- Character nonvanishing at $r = k - 1$ whenever $c \ge 1$, $k \ge 2$, and $\chi(c) \ne 1$. -/
theorem katoAuxCharFactor_edge_ne_zero {M c k : ℕ} (χ : MulChar (ZMod M) ℂ) (hc : 1 ≤ c)
    (hk : 2 ≤ k) (hχ : χ (c : ZMod M) ≠ 1) : katoAuxCharFactor c k (k - 1) χ ≠ 0 :=
  katoAuxFactor_edge_ne_zero hc hk hχ

/-- Reverse-triangle lower bound for $d^2 - d^{r + 1}\chi_2$ when $d \ge 2$, $r \ge 2$, and
$\|\chi_2\| = 1$. -/
theorem katoSecondAuxFactor_norm_lower_bound {d r : ℕ} {χ₂ : ℂ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hχ : ‖χ₂‖ = 1) :
    (0 : ℝ) < (d : ℝ) ^ (r + 1) - (d : ℝ) ^ 2 ∧
      (d : ℝ) ^ (r + 1) - (d : ℝ) ^ 2 ≤ ‖katoSecondAuxFactor d r χ₂‖ := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨sub_pos.mpr (pow_lt_pow_right₀ hd1 (by omega)), ?_⟩
  rw [katoSecondAuxFactor, norm_sub_rev]
  have hnorm1 : ‖(d : ℂ) ^ (r + 1) * χ₂‖ = (d : ℝ) ^ (r + 1) := by
    rw [norm_mul, hχ, mul_one, norm_pow, Complex.norm_natCast]
  have hnorm2 : ‖(d : ℂ) ^ 2‖ = (d : ℝ) ^ 2 := by rw [norm_pow, Complex.norm_natCast]
  linarith [norm_sub_norm_le ((d : ℂ) ^ (r + 1) * χ₂) ((d : ℂ) ^ 2)]

/-- Strict nonvanishing of `katoSecondAuxFactor` for $d \ge 2$, $r \ge 2$, and $\|\chi_2\| = 1$. -/
theorem katoSecondAuxFactor_ne_zero {d r : ℕ} {χ₂ : ℂ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hχ : ‖χ₂‖ = 1) : katoSecondAuxFactor d r χ₂ ≠ 0 := by
  obtain ⟨hpos, hle⟩ := katoSecondAuxFactor_norm_lower_bound hd hr hχ
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos hle)

/-- At the lower critical edge $r = 1$, `katoSecondAuxFactor` factors as $d^2(1 - \chi_2)$. -/
theorem katoSecondAuxFactor_one_eq (d : ℕ) (χ₂ : ℂ) :
    katoSecondAuxFactor d 1 χ₂ = (d : ℂ) ^ 2 * (1 - χ₂) := by
  simp only [katoSecondAuxFactor]
  ring

/-- At the lower critical edge $r = 1$, `katoSecondAuxFactor` is nonzero for $d \ge 1$ and
$\chi_2 \ne 1$. -/
theorem katoSecondAuxFactor_one_ne_zero {d : ℕ} {χ₂ : ℂ} (hd : 1 ≤ d) (hχ : χ₂ ≠ 1) :
    katoSecondAuxFactor d 1 χ₂ ≠ 0 := by
  rw [katoSecondAuxFactor_one_eq]
  exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (sub_ne_zero.mpr hχ.symm)

/-- Full interior nonvanishing of Kato's $(c, d)$ pair product for $c, d \ge 2$, $2 \le r$,
$r + 2 \le k$, and unit-norm $\chi_1, \chi_2$. -/
theorem katoPairAuxFactor_ne_zero_interior {c d k r : ℕ} {χ₁ χ₂ : ℂ} (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hr : 2 ≤ r) (hrk : r + 2 ≤ k) (hχ₁ : ‖χ₁‖ = 1) (hχ₂ : ‖χ₂‖ = 1) :
    katoPairAuxFactor c d k r χ₁ χ₂ ≠ 0 :=
  mul_ne_zero (katoAuxFactor_ne_zero hc (by omega) hrk hχ₁)
    (katoSecondAuxFactor_ne_zero hd hr hχ₂)

/-- Character-pair nonvanishing across $2 \le r \le k - 2$ for arbitrary characters
$\chi_1 \bmod M_1$, $\chi_2 \bmod M_2$ and $c, d \ge 2$ coprime to $M_1, M_2$. -/
theorem katoPairAuxCharFactor_ne_zero_interior {M₁ M₂ c d k r : ℕ}
    (χ₁ : MulChar (ZMod M₁) ℂ) (χ₂ : MulChar (ZMod M₂) ℂ) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hcop₁ : Nat.Coprime c M₁) (hcop₂ : Nat.Coprime d M₂) (hr : 2 ≤ r) (hrk : r + 2 ≤ k) :
    katoPairAuxCharFactor c d k r χ₁ χ₂ ≠ 0 :=
  katoPairAuxFactor_ne_zero_interior hc hd hr hrk (norm_mulChar_eq_one_of_coprime χ₁ hcop₁)
    (norm_mulChar_eq_one_of_coprime χ₂ hcop₂)

/-- Lower-edge ($r = 1$, $k \ge 3$) nonvanishing of `katoPairAuxFactor` when $c \ge 2$, $d \ge 1$,
$\|\chi_1\| = 1$, and $\chi_2 \ne 1$. -/
theorem katoPairAuxFactor_ne_zero_lower_edge {c d k : ℕ} {χ₁ χ₂ : ℂ} (hc : 2 ≤ c) (hd : 1 ≤ d)
    (hk : 3 ≤ k) (hχ₁ : ‖χ₁‖ = 1) (hχ₂ : χ₂ ≠ 1) :
    katoPairAuxFactor c d k 1 χ₁ χ₂ ≠ 0 :=
  mul_ne_zero (katoAuxFactor_ne_zero hc le_rfl (by omega) hχ₁)
    (katoSecondAuxFactor_one_ne_zero hd hχ₂)

/-- Upper-edge ($r = k - 1$, $k \ge 3$) nonvanishing of `katoPairAuxFactor` when $c \ge 1$,
$d \ge 2$, $\chi_1 \ne 1$, and $\|\chi_2\| = 1$. -/
theorem katoPairAuxFactor_ne_zero_upper_edge {c d k : ℕ} {χ₁ χ₂ : ℂ} (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hk : 3 ≤ k) (hχ₁ : χ₁ ≠ 1) (hχ₂ : ‖χ₂‖ = 1) :
    katoPairAuxFactor c d k (k - 1) χ₁ χ₂ ≠ 0 :=
  mul_ne_zero (katoAuxFactor_edge_ne_zero hc (by omega) hχ₁)
    (katoSecondAuxFactor_ne_zero hd (by omega) hχ₂)

/-- Elliptic-curve weight-$2$ ($k = 2, r = 1$) nonvanishing of `katoPairAuxFactor` when $c \ge 1$,
$d \ge 1$, $\chi_1 \ne 1$, and $\chi_2 \ne 1$ (Kato, Astérisque 295, Theorem 6.6). -/
theorem katoPairAuxFactor_ne_zero_weight_two {c d : ℕ} {χ₁ χ₂ : ℂ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) : katoPairAuxFactor c d 2 1 χ₁ χ₂ ≠ 0 :=
  mul_ne_zero (by simpa using katoAuxFactor_edge_ne_zero hc (le_rfl : 2 ≤ 2) hχ₁)
    (katoSecondAuxFactor_one_ne_zero hd hχ₂)

/-! ### Section 4: Archimedean Rankin–Kato Factor & Mellin Strip-Mode Integral -/

/-- Archimedean Rankin–Kato critical factor $(r - 1)!\,(2\pi i)^{-r} \in \mathbb{C}$ (Shimura
1976, Theorem 1 and Kato 2004, Theorems 5.6 and 6.6). -/
noncomputable def rankinArchimedeanFactor (r : ℕ) : ℂ :=
  (Nat.factorial (r - 1) : ℂ) * (2 * Real.pi * Complex.I) ^ (-(r : ℤ))

/-- For every integer $r \ge 1$, $\Gamma(r) = (r - 1)!$ in $\mathbb{C}$. -/
theorem gamma_nat_eq_factorial_sub_one {r : ℕ} (hr : 1 ≤ r) :
    Complex.Gamma (r : ℂ) = (Nat.factorial (r - 1) : ℂ) := by
  have hr_eq : (r : ℂ) = ((r - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hr).symm
  rw [hr_eq, Complex.Gamma_nat_eq_factorial]

/-- Identification of `rankinArchimedeanFactor r` with $\Gamma(r)\,(2\pi i)^{-r}$ for $r \ge 1$. -/
theorem rankinArchimedeanFactor_eq_gamma_mul {r : ℕ} (hr : 1 ≤ r) :
    rankinArchimedeanFactor r =
      Complex.Gamma (r : ℂ) * (2 * Real.pi * Complex.I) ^ (-(r : ℤ)) := by
  rw [rankinArchimedeanFactor, gamma_nat_eq_factorial_sub_one hr]

/-- The fundamental period scalar $2\pi i \in \mathbb{C}$ is nonzero. -/
theorem two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Strict nonvanishing of `rankinArchimedeanFactor r` for every $r \in \mathbb{N}$. -/
theorem rankinArchimedeanFactor_ne_zero (r : ℕ) : rankinArchimedeanFactor r ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)))
    (zpow_ne_zero (-(r : ℤ)) two_pi_I_ne_zero)

/-- **Real Mellin–Rankin Strip Mode Integral**: for integers $r \ge 1$ and $n \ge 1$,
$\int_0^\infty e^{-2\pi n y} y^{r - 1}\,dy = (r - 1)!\,(2\pi n)^{-r}$. -/
theorem mellin_exp_two_pi_mul_real {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (∫ y : ℝ in Set.Ioi 0, Real.exp (-(2 * Real.pi * (n : ℝ) * y)) * y ^ (r - 1)) =
      (Nat.factorial (r - 1) : ℝ) / (2 * Real.pi * (n : ℝ)) ^ r := by
  set b : ℝ := 2 * Real.pi * (n : ℝ)
  have hb_pos : 0 < b := mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hn)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ ((r : ℝ) - 1)
  have hgamma : (∫ u : ℝ in Set.Ioi 0, g u) = (Nat.factorial (r - 1) : ℝ) := by
    rw [← Real.Gamma_eq_integral (Nat.cast_pos.mpr hr),
      show (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hr).symm,
      Real.Gamma_nat_eq_factorial]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 hb_pos
  rw [mul_zero, smul_eq_mul, hgamma] at hcomp
  have hcongr : (∫ y : ℝ in Set.Ioi 0, g (b * y)) =
      b ^ (r - 1) * ∫ y : ℝ in Set.Ioi 0, Real.exp (-(b * y)) * y ^ (r - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp [g]
    rw [show (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hr, Nat.cast_one],
      Real.rpow_natCast, mul_pow]
    ring
  rw [hcongr] at hcomp
  have hb_pow_ne : b ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hb_pos.ne'
  have hpow_succ : b * b ^ (r - 1) = b ^ r := by conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  apply mul_left_cancel₀ hb_pow_ne
  rw [hcomp]
  field_simp [hb_pos.ne', hb_pow_ne]
  exact hpow_succ.symm

/-- **Complex Archimedean Mellin–Rankin Mode Identity**: multiplying the Mellin mode integral by
$i^{-r}$ yields `rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ))` for $r \ge 1$ and $n \ge 1$. -/
theorem mellin_exp_two_pi_mul_eq_rankinArchimedean {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (((∫ y : ℝ in Set.Ioi 0,
        Real.exp (-(2 * Real.pi * (n : ℝ) * y)) * y ^ (r - 1)) : ℝ) : ℂ) *
      Complex.I ^ (-(r : ℤ)) =
      rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ)) := by
  rw [mellin_exp_two_pi_mul_real hr hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi0 : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (n : ℂ) ^ (-(r : ℂ)) = ((n : ℂ) ^ r)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  have hzpow : (2 * Real.pi * Complex.I : ℂ) ^ (-(r : ℤ)) =
      ((2 * Real.pi : ℂ) ^ r)⁻¹ * Complex.I ^ (-(r : ℤ)) := by
    rw [mul_zpow, zpow_neg, zpow_natCast]
  push_cast
  rw [rankinArchimedeanFactor, hcpow, hzpow, mul_pow]
  field_simp [hn0, h2pi0]

/-! ### Section 5: Rankin–Petersson Unfolding & Shimura's Critical-Value Period Ratio Law -/

/-- Kato's single-$c$ stabilized $\chi$-twisted Eisenstein Rankin–Mellin Fourier mode weight. -/
noncomputable def cStabilizedRankinMode {m : ℕ} (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if Nat.Coprime n (N * m) then
    ((c : ℂ) ^ 2 * (χ (n : ZMod m) * rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ))) -
      (c : ℂ) ^ (k + 1 - r) * χ₁ *
        (χ (n : ZMod m) * rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ))))
  else 0

/-- Kato's $(c, d)$-pair stabilized $\chi$-twisted Eisenstein Rankin–Mellin Fourier mode weight. -/
noncomputable def pairStabilizedRankinMode {m : ℕ} (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (n : ℕ) : ℂ :=
  (d : ℂ) ^ 2 * cStabilizedRankinMode c k r N χ₁ χ n -
    (d : ℂ) ^ (r + 1) * χ₂ * cStabilizedRankinMode c k r N χ₁ χ n

/-- Finite-cutoff Rankin–Petersson Fourier convolution sum against `cStabilizedRankinMode`. -/
noncomputable def partialSingleRankinConv {m : ℕ} (a : ℕ → ℂ) (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, a n * cStabilizedRankinMode c k r N χ₁ χ n

/-- Finite-cutoff Rankin–Petersson Fourier convolution sum against `pairStabilizedRankinMode`. -/
noncomputable def partialPairRankinConv {m : ℕ} (a : ℕ → ℂ) (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, a n * pairStabilizedRankinMode c d k r N χ₁ χ₂ χ n

/-- Infinite Mellin–Rankin convolution series $\sum_{n = 0}^\infty a(n) W_c(n)$. -/
noncomputable def singleRankinSeries {m : ℕ} (a : ℕ → ℂ) (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) : ℂ :=
  ∑' n : ℕ, a n * cStabilizedRankinMode c k r N χ₁ χ n

/-- Infinite Mellin–Rankin convolution series $\sum_{n = 0}^\infty a(n) W_{c, d}(n)$ (Kato,
Astérisque 295, Theorems 5.6 and 6.6). -/
noncomputable def pairRankinSeries {m : ℕ} (a : ℕ → ℂ) (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) : ℂ :=
  ∑' n : ℕ, a n * pairStabilizedRankinMode c d k r N χ₁ χ₂ χ n

private theorem mul_cStabilizedRankinMode_eq {m : ℕ} (a : ℕ → ℂ) (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (n : ℕ) :
    a n * cStabilizedRankinMode c k r N χ₁ χ n =
      (katoAuxFactor c k r χ₁ * rankinArchimedeanFactor r) *
        LSeries.term (twistedDepletedCoeff a N χ) (r : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [cStabilizedRankinMode]
  · by_cases hcop : Nat.Coprime n (N * m)
    · have hm : cStabilizedRankinMode c k r N χ₁ χ n = (c : ℂ) ^ 2 *
          (χ (n : ZMod m) * rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ))) -
          (c : ℂ) ^ (k + 1 - r) * χ₁ *
          (χ (n : ZMod m) * rankinArchimedeanFactor r * (n : ℂ) ^ (-(r : ℂ))) := by
        simp [cStabilizedRankinMode, hn0, hcop]
      rw [hm, katoAuxFactor, lSeriesTerm_eq_mul_cpow_neg _ (twistedDepletedCoeff_zero a N χ),
        twistedDepletedCoeff_of_coprime a N χ hn0 hcop]
      ring
    · have hm : cStabilizedRankinMode c k r N χ₁ χ n = 0 := by
        simp [cStabilizedRankinMode, hn0, hcop]
      rw [hm, mul_zero, LSeries.term_of_ne_zero hn0, twistedDepletedCoeff_of_not_coprime a N χ hcop,
        zero_div, mul_zero]

private theorem mul_pairStabilizedRankinMode_eq {m : ℕ} (a : ℕ → ℂ) (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (n : ℕ) :
    a n * pairStabilizedRankinMode c d k r N χ₁ χ₂ χ n =
      (katoPairAuxFactor c d k r χ₁ χ₂ * rankinArchimedeanFactor r) *
        LSeries.term (twistedDepletedCoeff a N χ) (r : ℂ) n := by
  have hd_sub : a n * pairStabilizedRankinMode c d k r N χ₁ χ₂ χ n =
      katoSecondAuxFactor d r χ₂ * (a n * cStabilizedRankinMode c k r N χ₁ χ n) := by
    simp only [pairStabilizedRankinMode, katoSecondAuxFactor]
    ring
  rw [hd_sub, mul_cStabilizedRankinMode_eq, katoPairAuxFactor_eq_mul]
  ring

/-- **Finite-Cutoff Single-$c$ Rankin–Selberg Unfolding Identity**. -/
theorem partialSingleRankinConv_eq {m : ℕ} (a : ℕ → ℂ) (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (X : ℕ) :
    partialSingleRankinConv a c k r N χ₁ χ X =
      katoAuxFactor c k r χ₁ *
        (rankinArchimedeanFactor r * partialTwistedLSeries a N χ (r : ℂ) X) := by
  simp only [partialSingleRankinConv, partialTwistedLSeries, partialDepletedLSeries]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_cStabilizedRankinMode_eq,
    lSeriesTerm_eq_mul_cpow_neg _ (twistedDepletedCoeff_zero a N χ) (r : ℂ) n,
    twistedDepletedCoeff, mul_assoc]

/-- **Finite-Cutoff $(c, d)$-Pair Rankin–Selberg Unfolding Identity**. -/
theorem partialPairRankinConv_eq {m : ℕ} (a : ℕ → ℂ) (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (X : ℕ) :
    partialPairRankinConv a c d k r N χ₁ χ₂ χ X =
      katoPairAuxFactor c d k r χ₁ χ₂ *
        (rankinArchimedeanFactor r * partialTwistedLSeries a N χ (r : ℂ) X) := by
  simp only [partialPairRankinConv, partialTwistedLSeries, partialDepletedLSeries]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pairStabilizedRankinMode_eq,
    lSeriesTerm_eq_mul_cpow_neg _ (twistedDepletedCoeff_zero a N χ) (r : ℂ) n,
    twistedDepletedCoeff, mul_assoc]

/-- Summability of the single-$c$ Mellin–Rankin convolution series. -/
theorem summable_singleRankinSeries {m : ℕ} {a : ℕ → ℂ} (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) :
    Summable (fun n : ℕ ↦ a n * cStabilizedRankinMode c k r N χ₁ χ n) :=
  (hsum.mul_left (katoAuxFactor c k r χ₁ * rankinArchimedeanFactor r)).congr fun n ↦
    (mul_cStabilizedRankinMode_eq a c k r N χ₁ χ n).symm

/-- **Infinite Single-$c$ Rankin–Selberg Unfolding Identity**: unfolding the convergent single-$c$
stabilized Rankin series yields
$(c^2 - c^{k + 1 - r}\chi_1)\,(r - 1)!\,(2\pi i)^{-r} L_{N m}(f, \chi, r)$. -/
theorem singleRankinSeries_eq_unfolded {m : ℕ} {a : ℕ → ℂ} (c k r N : ℕ) (χ₁ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) :
    singleRankinSeries a c k r N χ₁ χ =
      katoAuxFactor c k r χ₁ *
        (rankinArchimedeanFactor r * twistedDepletedLSeries a N χ (r : ℂ)) := by
  have _ := hsum
  simp only [singleRankinSeries, twistedDepletedLSeries, LSeries]
  rw [tsum_congr (mul_cStabilizedRankinMode_eq a c k r N χ₁ χ), tsum_mul_left, mul_assoc]

/-- Summability of Kato's $(c, d)$-pair Mellin–Rankin convolution series. -/
theorem summable_pairRankinSeries {m : ℕ} {a : ℕ → ℂ} (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) :
    Summable (fun n : ℕ ↦ a n * pairStabilizedRankinMode c d k r N χ₁ χ₂ χ n) :=
  (hsum.mul_left (katoPairAuxFactor c d k r χ₁ χ₂ * rankinArchimedeanFactor r)).congr fun n ↦
    (mul_pairStabilizedRankinMode_eq a c d k r N χ₁ χ₂ χ n).symm

/-- **Kato's $(c, d)$-Pair Rankin–Selberg Unfolding Formula** (Kato, Astérisque 295, Theorems 5.6
and 6.6). -/
theorem pairRankinSeries_eq_unfolded {m : ℕ} {a : ℕ → ℂ} (c d k r N : ℕ) (χ₁ χ₂ : ℂ)
    (χ : MulChar (ZMod m) ℂ) (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) :
    pairRankinSeries a c d k r N χ₁ χ₂ χ =
      katoPairAuxFactor c d k r χ₁ χ₂ *
        (rankinArchimedeanFactor r * twistedDepletedLSeries a N χ (r : ℂ)) := by
  have _ := hsum
  simp only [pairRankinSeries, twistedDepletedLSeries, LSeries]
  rw [tsum_congr (mul_pairStabilizedRankinMode_eq a c d k r N χ₁ χ₂ χ), tsum_mul_left, mul_assoc]

/-- Shimura's normalized critical $L$-value period ratio
$(r - 1)!\,(2\pi i)^{-r} L_{N m}(f, \chi, r) / \Omega$ (Shimura 1976, Theorem 1). -/
noncomputable def criticalPeriodRatio {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    (r : ℕ) (Ω : ℂ) : ℂ :=
  rankinArchimedeanFactor r * twistedDepletedLSeries a N χ (r : ℂ) / Ω

/-- Explicit factorial and $(2\pi i)^{-r}$ expansion of `criticalPeriodRatio` for $r \ge 1$ and
$\Omega \ne 0$. -/
theorem criticalPeriodRatio_eq_factorial {m : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : MulChar (ZMod m) ℂ)
    {r : ℕ} (hr : 1 ≤ r) {Ω : ℂ} (hΩ : Ω ≠ 0) :
    criticalPeriodRatio a N χ r Ω =
      (Nat.factorial (r - 1) : ℂ) * (2 * Real.pi * Complex.I) ^ (-(r : ℤ)) *
        twistedDepletedLSeries a N χ (r : ℂ) / Ω := by
  have _ := hr
  have _ := hΩ
  rw [criticalPeriodRatio, rankinArchimedeanFactor]

/-- **Shimura–Kato Single-$c$ Period Ratio Isolation**: whenever `katoAuxFactor c k r χ₁ ≠ 0` and
$\Omega \ne 0$, dividing `singleRankinSeries` by `katoAuxFactor c k r χ₁ * Ω` isolates
`criticalPeriodRatio a N χ r Ω`. -/
theorem singleRankinSeries_div_aux_mul_period_eq {m : ℕ} {a : ℕ → ℂ} {c k r N : ℕ} {χ₁ Ω : ℂ}
    (χ : MulChar (ZMod m) ℂ) (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ))
    (haux : katoAuxFactor c k r χ₁ ≠ 0) (hΩ : Ω ≠ 0) :
    singleRankinSeries a c k r N χ₁ χ / (katoAuxFactor c k r χ₁ * Ω) =
      criticalPeriodRatio a N χ r Ω := by
  rw [singleRankinSeries_eq_unfolded c k r N χ₁ χ hsum, criticalPeriodRatio]
  field_simp [haux, hΩ]

/-- Unconditional interior-strip character corollary: for $c \ge 2$ coprime to $M$, $1 \le r$,
$r + 2 \le k$, and $\Omega \ne 0$, dividing `singleRankinSeries` by
`katoAuxCharFactor c k r ψ * Ω` equals `criticalPeriodRatio a N χ r Ω`. -/
theorem singleRankinSeries_div_charAux_mul_period_eq {m M : ℕ} {a : ℕ → ℂ} {c k r N : ℕ}
    {Ω : ℂ} (ψ : MulChar (ZMod M) ℂ) (χ : MulChar (ZMod m) ℂ)
    (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) (hc : 2 ≤ c)
    (hcop : Nat.Coprime c M) (hr : 1 ≤ r) (hrk : r + 2 ≤ k) (hΩ : Ω ≠ 0) :
    singleRankinSeries a c k r N (ψ (c : ZMod M)) χ / (katoAuxCharFactor c k r ψ * Ω) =
      criticalPeriodRatio a N χ r Ω :=
  singleRankinSeries_div_aux_mul_period_eq χ hsum (katoAuxCharFactor_ne_zero ψ hc hcop hr hrk) hΩ

/-- **Kato $(c, d)$-Pair Period Ratio Isolation**: whenever `katoPairAuxFactor c d k r χ₁ χ₂ ≠ 0`
and $\Omega \ne 0$, dividing `pairRankinSeries` by `katoPairAuxFactor c d k r χ₁ χ₂ * Ω` isolates
`criticalPeriodRatio a N χ r Ω`. -/
theorem pairRankinSeries_div_pairAux_mul_period_eq {m : ℕ} {a : ℕ → ℂ} {c d k r N : ℕ}
    {χ₁ χ₂ Ω : ℂ} (χ : MulChar (ZMod m) ℂ)
    (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ))
    (hpair : katoPairAuxFactor c d k r χ₁ χ₂ ≠ 0) (hΩ : Ω ≠ 0) :
    pairRankinSeries a c d k r N χ₁ χ₂ χ / (katoPairAuxFactor c d k r χ₁ χ₂ * Ω) =
      criticalPeriodRatio a N χ r Ω := by
  rw [pairRankinSeries_eq_unfolded c d k r N χ₁ χ₂ χ hsum, criticalPeriodRatio]
  field_simp [hpair, hΩ]

/-- **Subfield Algebraicity Descent** (Shimura 1976, Theorem 1): for any subfield $F \subseteq
\mathbb{C}$ containing $\chi_1$ and `singleRankinSeries / Ω`, nonvanishing of `katoAuxFactor` and
$\Omega \ne 0$ imply `criticalPeriodRatio a N χ r Ω ∈ F`. -/
theorem criticalPeriodRatio_mem_subfield {m : ℕ} (F : Subfield ℂ) {a : ℕ → ℂ} {c k r N : ℕ}
    {χ₁ Ω : ℂ} (χ : MulChar (ZMod m) ℂ)
    (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ)) (hχ₁ : χ₁ ∈ F)
    (hpet : singleRankinSeries a c k r N χ₁ χ / Ω ∈ F)
    (haux : katoAuxFactor c k r χ₁ ≠ 0) (hΩ : Ω ≠ 0) :
    criticalPeriodRatio a N χ r Ω ∈ F := by
  have hc_mem : (c : ℂ) ∈ F := natCast_mem F c
  have haux_mem : katoAuxFactor c k r χ₁ ∈ F :=
    F.sub_mem (F.pow_mem hc_mem 2) (F.mul_mem (F.pow_mem hc_mem (k + 1 - r)) hχ₁)
  have hdiv_eq : criticalPeriodRatio a N χ r Ω =
      (singleRankinSeries a c k r N χ₁ χ / Ω) / katoAuxFactor c k r χ₁ := by
    rw [← singleRankinSeries_div_aux_mul_period_eq χ hsum haux hΩ, div_div, mul_comm Ω _]
  rw [hdiv_eq]
  exact F.div_mem hpet haux_mem

/-- Pushforward $\sigma \circ \chi$ of a complex multiplicative character modulo $m$ along a ring
homomorphism $\sigma : \mathbb{C} \to_{+*} \mathbb{C}$. -/
def mulCharMap (σ : ℂ →+* ℂ) {m : ℕ} (χ : MulChar (ZMod m) ℂ) : MulChar (ZMod m) ℂ where
  toFun x := σ (χ x)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' x hx := by simp [MulChar.map_nonunit χ hx]

/-- Pointwise evaluation of `mulCharMap σ χ`. -/
@[scoped simp]
theorem mulCharMap_apply (σ : ℂ →+* ℂ) {m : ℕ} (χ : MulChar (ZMod m) ℂ) (x : ZMod m) :
    mulCharMap σ χ x = σ (χ x) := rfl

/-- Every complex ring homomorphism commutes with `katoAuxFactor`. -/
theorem map_katoAuxFactor (σ : ℂ →+* ℂ) (c k r : ℕ) (χ₁ : ℂ) :
    σ (katoAuxFactor c k r χ₁) = katoAuxFactor c k r (σ χ₁) := by simp [katoAuxFactor]

/-- Every complex ring homomorphism commutes with `katoPairAuxFactor`. -/
theorem map_katoPairAuxFactor (σ : ℂ →+* ℂ) (c d k r : ℕ) (χ₁ χ₂ : ℂ) :
    σ (katoPairAuxFactor c d k r χ₁ χ₂) = katoPairAuxFactor c d k r (σ χ₁) (σ χ₂) := by
  simp [katoPairAuxFactor, map_katoAuxFactor]

/-- **Automorphism Equivariance on Finite Critical $L$-Sums**: at every integer $r \in \mathbb{N}$,
any $\sigma : \mathbb{C} \to_{+*} \mathbb{C}$ maps `partialTwistedLSeries a N χ r X` to
`partialTwistedLSeries (σ ∘ a) N (mulCharMap σ χ) r X`. -/
theorem map_partialTwistedLSeries_nat {m : ℕ} (σ : ℂ →+* ℂ) (a : ℕ → ℂ) (N : ℕ)
    (χ : MulChar (ZMod m) ℂ) (r X : ℕ) :
    σ (partialTwistedLSeries a N χ (r : ℂ) X) =
      partialTwistedLSeries (fun n ↦ σ (a n)) N (mulCharMap σ χ) (r : ℂ) X := by
  simp only [partialTwistedLSeries, partialDepletedLSeries, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  by_cases hcop : Nat.Coprime n (N * m)
  · simp [depletedCoeff_of_coprime _ hn0 hcop]
  · simp [depletedCoeff_of_not_coprime _ hcop]

/-- **Shimura's Automorphism-Equivariance Law** (Shimura 1976, Theorem 1). -/
theorem map_criticalPeriodRatio_of_equivariant {m : ℕ} (σ : ℂ →+* ℂ) {a : ℕ → ℂ}
    {c k r N : ℕ} {χ₁ Ω Ωσ : ℂ} (χ : MulChar (ZMod m) ℂ)
    (hsum : LSeriesSummable (twistedDepletedCoeff a N χ) (r : ℂ))
    (hsumσ : LSeriesSummable (twistedDepletedCoeff (fun n ↦ σ (a n)) N (mulCharMap σ χ)) (r : ℂ))
    (haux : katoAuxFactor c k r χ₁ ≠ 0) (hΩ : Ω ≠ 0) (hΩσ : Ωσ ≠ 0)
    (hequiv : σ (singleRankinSeries a c k r N χ₁ χ / Ω) =
      singleRankinSeries (fun n ↦ σ (a n)) c k r N (σ χ₁) (mulCharMap σ χ) / Ωσ) :
    σ (criticalPeriodRatio a N χ r Ω) =
      criticalPeriodRatio (fun n ↦ σ (a n)) N (mulCharMap σ χ) r Ωσ := by
  have haux_σ : katoAuxFactor c k r (σ χ₁) ≠ 0 := fun h0 ↦
    haux (σ.injective (by rw [map_zero, ← h0, map_katoAuxFactor]))
  have hdiv1 : criticalPeriodRatio a N χ r Ω =
      (singleRankinSeries a c k r N χ₁ χ / Ω) / katoAuxFactor c k r χ₁ := by
    rw [← singleRankinSeries_div_aux_mul_period_eq χ hsum haux hΩ, div_div, mul_comm Ω _]
  have hdiv2 : criticalPeriodRatio (fun n ↦ σ (a n)) N (mulCharMap σ χ) r Ωσ =
      (singleRankinSeries (fun n ↦ σ (a n)) c k r N (σ χ₁) (mulCharMap σ χ) / Ωσ) /
        katoAuxFactor c k r (σ χ₁) := by
    rw [← singleRankinSeries_div_aux_mul_period_eq (mulCharMap σ χ) hsumσ haux_σ hΩσ,
      div_div, mul_comm Ωσ _]
  rw [hdiv1, map_div₀, hequiv, map_katoAuxFactor, hdiv2]

/-! ### Section 6: Closed Ground Evaluations & Genuine Sharpness Obstructions -/

/-- Primitive quadratic multiplicative character $\chi_4$ modulo $4$, sending $1 \mapsto 1$,
$3 \mapsto -1$, and even residues $0, 2 \mapsto 0$. -/
def quadCharModFour : MulChar (ZMod 4) ℂ where
  toFun x := ((if x = 1 then (1 : ℤ) else if x = 3 then -1 else 0 : ℤ) : ℂ)
  map_one' := Int.cast_eq_one.mpr (by decide)
  map_mul' x y := by
    have hm : ∀ a b : ZMod 4,
        (if a * b = 1 then (1 : ℤ) else if a * b = 3 then -1 else 0) =
          (if a = 1 then (1 : ℤ) else if a = 3 then -1 else 0) *
            (if b = 1 then (1 : ℤ) else if b = 3 then -1 else 0) := by decide
    exact_mod_cast hm x y
  map_nonunit' x hx := by
    fin_cases x
    · exact Int.cast_eq_zero.mpr (by decide)
    · exact False.elim (hx isUnit_one)
    · exact Int.cast_eq_zero.mpr (by decide)
    · exact False.elim (hx ⟨⟨3, 3, by decide, by decide⟩, rfl⟩)

/-- Explicit closed values of `quadCharModFour` on the units $1, 3 \in \mathbb{Z}/4\mathbb{Z}$. -/
theorem quadCharModFour_eval :
    quadCharModFour (1 : ZMod 4) = 1 ∧ quadCharModFour (3 : ZMod 4) = -1 :=
  ⟨by simp [quadCharModFour], by simp [quadCharModFour, (by decide : (3 : ZMod 4) ≠ 1)]⟩

/-- Ground evaluation 1a: closed values $\Gamma(1) = 1$ and $\Gamma(2) = 1$ in $\mathbb{C}$. -/
theorem gamma_eval_one_two : Complex.Gamma 1 = 1 ∧ Complex.Gamma 2 = 1 :=
  ⟨Complex.Gamma_one, by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, gamma_nat_eq_factorial_sub_one (by decide)]
    norm_num⟩

/-- Ground evaluation 1b: closed values $\Gamma(3) = 2$ and $\Gamma(4) = 6$ in $\mathbb{C}$. -/
theorem gamma_eval_three_four : Complex.Gamma 3 = 2 ∧ Complex.Gamma 4 = 6 :=
  ⟨by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, gamma_nat_eq_factorial_sub_one (by decide)]
    norm_num [Nat.factorial], by
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, gamma_nat_eq_factorial_sub_one (by decide)]
    norm_num [Nat.factorial]⟩

/-- Ground evaluation 1c: nonvanishing of `rankinArchimedeanFactor` at $r = 1, 2, 3$. -/
theorem rankinArchimedeanFactor_one_two_three_ne_zero :
    rankinArchimedeanFactor 1 ≠ 0 ∧ rankinArchimedeanFactor 2 ≠ 0 ∧
      rankinArchimedeanFactor 3 ≠ 0 :=
  ⟨rankinArchimedeanFactor_ne_zero 1, rankinArchimedeanFactor_ne_zero 2,
    rankinArchimedeanFactor_ne_zero 3⟩

/-- Ground evaluation 1d: closed rational-period formulas for `rankinArchimedeanFactor` at
$r = 1, 2, 3$. -/
theorem rankinArchimedeanFactor_eval_one_two_three :
    rankinArchimedeanFactor 1 = (2 * Real.pi * Complex.I)⁻¹ ∧
      rankinArchimedeanFactor 2 = ((2 * Real.pi * Complex.I) ^ 2)⁻¹ ∧
      rankinArchimedeanFactor 3 = 2 * ((2 * Real.pi * Complex.I) ^ 3)⁻¹ :=
  ⟨by simp [rankinArchimedeanFactor], by simp [rankinArchimedeanFactor],
    by simp [rankinArchimedeanFactor, (by decide : Nat.factorial (3 - 1) = 2)]⟩

/-- Ground evaluation 2a: Ramanujan weight $k = 12$, auxiliary $c = 2$ at lower critical points
$r = 1$ ($4 - 4096 = -4092$) and $r = 2$ ($4 - 2048 = -2044$). -/
theorem katoAuxFactor_ramanujan_eval_low :
    katoAuxFactor 2 12 1 1 = -4092 ∧ katoAuxFactor 2 12 2 1 = -2044 :=
  ⟨by norm_num [show katoAuxFactor 2 12 1 1 = (2 : ℂ) ^ 2 - (2 : ℂ) ^ 12 * 1 from rfl],
   by norm_num [show katoAuxFactor 2 12 2 1 = (2 : ℂ) ^ 2 - (2 : ℂ) ^ 11 * 1 from rfl]⟩

/-- Ground evaluation 2b: Ramanujan weight $k = 12$, auxiliary $c = 2$ at central and upper-interior
critical points $r = 6$ ($4 - 128 = -124$) and $r = 10$ ($4 - 8 = -4$). -/
theorem katoAuxFactor_ramanujan_eval_high :
    katoAuxFactor 2 12 6 1 = -124 ∧ katoAuxFactor 2 12 10 1 = -4 :=
  ⟨by norm_num [show katoAuxFactor 2 12 6 1 = (2 : ℂ) ^ 2 - (2 : ℂ) ^ 7 * 1 from rfl],
   by norm_num [show katoAuxFactor 2 12 10 1 = (2 : ℂ) ^ 2 - (2 : ℂ) ^ 3 * 1 from rfl]⟩

/-- Ground evaluation 2c: nonvanishing of `katoAuxFactor 2 12 r 1` across $r = 1, 2, 6, 10$. -/
theorem katoAuxFactor_ramanujan_ne_zero :
    katoAuxFactor 2 12 1 1 ≠ 0 ∧ katoAuxFactor 2 12 2 1 ≠ 0 ∧
      katoAuxFactor 2 12 6 1 ≠ 0 ∧ katoAuxFactor 2 12 10 1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := katoAuxFactor_ramanujan_eval_low
  obtain ⟨h6, h10⟩ := katoAuxFactor_ramanujan_eval_high
  exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h6], by norm_num [h10]⟩

/-- Ground evaluation 3a: weight $k = 2$, critical point $r = 1$, $c = 3$ twisted by $-1$. -/
theorem katoAuxFactor_weight_two_mod_four_eval :
    katoAuxFactor 3 2 1 (-1) = 18 ∧ katoAuxFactor 3 2 1 (-1) ≠ 0 := by
  have heval : katoAuxFactor 3 2 1 (-1) = 18 := by
    norm_num [show katoAuxFactor 3 2 1 (-1) = (3 : ℂ) ^ 2 - (3 : ℂ) ^ 2 * (-1) from rfl]
  exact ⟨heval, by norm_num [heval]⟩

/-- Ground evaluation 3b: character specialization of weight $k = 2, r = 1$ at $c = 3$ for
`quadCharModFour`, yielding $18 \ne 0$. -/
theorem katoAuxCharFactor_weight_two_quadCharModFour :
    katoAuxCharFactor 3 2 1 quadCharModFour = 18 ∧
      katoAuxCharFactor 3 2 1 quadCharModFour ≠ 0 := by
  unfold katoAuxCharFactor
  rw [show ((3 : ℕ) : ZMod 4) = (3 : ZMod 4) from rfl, quadCharModFour_eval.2]
  exact katoAuxFactor_weight_two_mod_four_eval

private theorem primeFactors_eq_two_three {M e : ℕ} (hM : M ≠ 0) (hfac : M = 2 ^ e * 3)
    (he : 1 ≤ e) : Nat.primeFactors M = {2, 3} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, ?_⟩
  · rw [hfac] at hdvd
    exact (hp.dvd_mul.mp hdvd).elim
      (fun h2 ↦ Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)))
      (fun h3 ↦ Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, hfac ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) 3, hM⟩
    · exact ⟨Nat.prime_three, hfac ▸ dvd_mul_left 3 (2 ^ e), hM⟩

/-- Ground evaluation 4a: $\mathrm{primeFactors}(6) = \{2, 3\} = \mathrm{primeFactors}(12)$. -/
theorem primeFactors_six_eq_twelve :
    Nat.primeFactors 6 = {2, 3} ∧ Nat.primeFactors 12 = {2, 3} :=
  ⟨primeFactors_eq_two_three (e := 1) (by decide) (by decide) le_rfl,
    primeFactors_eq_two_three (e := 2) (by decide) (by decide) (by decide)⟩

private theorem prime_dvd_six_iff_twelve (p : ℕ) (hp : p.Prime) : p ∣ 6 ↔ p ∣ 12 := by
  obtain ⟨h6, h12⟩ := primeFactors_six_eq_twelve
  rw [← show (p ∈ Nat.primeFactors 6 ↔ p ∣ 6) by simp [Nat.mem_primeFactors, hp],
    ← show (p ∈ Nat.primeFactors 12 ↔ p ∣ 12) by simp [Nat.mem_primeFactors, hp], h6, h12]

/-- Ground evaluation 4b: level-$6$ and level-$12$ Euler-depleted $L$-series of `divisorPowSeq 12`
coincide identically at $s = 14$. -/
theorem depletedLSeries_six_eq_twelve_divisorPowSeq :
    depletedLSeries (divisorPowSeq 12) 6 14 = depletedLSeries (divisorPowSeq 12) 12 14 ∧
      partialDepletedLSeries (divisorPowSeq 12) 6 14 10 =
        partialDepletedLSeries (divisorPowSeq 12) 12 14 10 :=
  ⟨depletedLSeries_eq_of_prime_dvd_iff (divisorPowSeq 12) prime_dvd_six_iff_twelve 14,
    partialDepletedLSeries_eq_of_prime_dvd_iff (divisorPowSeq 12) prime_dvd_six_iff_twelve 14 10⟩

/-- Ground evaluation 4c: closed rational value $1 + 6/25 + 8/49$ of the level-$6$ and level-$12$
partial depleted sums of `divisorPowSeq 2` at $s = 2$ up to cutoff $X = 7$. -/
theorem partialDepletedLSeries_six_twelve_eval :
    partialDepletedLSeries (divisorPowSeq 2) 6 2 7 = 1 + 6 / 25 + 8 / 49 ∧
      partialDepletedLSeries (divisorPowSeq 2) 12 2 7 = 1 + 6 / 25 + 8 / 49 := by
  have heq := partialDepletedLSeries_eq_of_prime_dvd_iff (divisorPowSeq 2)
    prime_dvd_six_iff_twelve 2 7
  have hval : partialDepletedLSeries (divisorPowSeq 2) 6 2 7 = 1 + 6 / 25 + 8 / 49 := by
    simp only [partialDepletedLSeries, show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hc5 : depletedCoeff (divisorPowSeq 2) 6 5 = 6 := by
      rw [depletedCoeff_of_coprime _ (by decide) (by decide),
        divisorPowSeq_prime (by decide) (by decide)]
      norm_num
    have hc7 : depletedCoeff (divisorPowSeq 2) 6 7 = 8 := by
      rw [depletedCoeff_of_coprime _ (by decide) (by decide),
        divisorPowSeq_prime (by decide) (by decide)]
      norm_num
    have hcpow : ∀ n : ℕ, ((n : ℕ) : ℂ) ^ (-(2 : ℂ)) = (((n : ℕ) : ℂ) ^ 2)⁻¹ := fun n ↦ by
      rw [Complex.cpow_neg, ← Complex.cpow_natCast]
      norm_num
    rw [depletedCoeff_one, divisorPowSeq_one,
      depletedCoeff_of_not_coprime _ (by decide : ¬Nat.Coprime 2 6),
      depletedCoeff_of_not_coprime _ (by decide : ¬Nat.Coprime 3 6),
      depletedCoeff_of_not_coprime _ (by decide : ¬Nat.Coprime 4 6), hc5,
      depletedCoeff_of_not_coprime _ (by decide : ¬Nat.Coprime 6 6), hc7,
      hcpow 1, hcpow 5, hcpow 7]
    norm_num
  exact ⟨hval, heq.symm.trans hval⟩

/-- **Sharpness Obstruction 1 (Boundary Vanishing at $r = k - 1$ with Trivial Twist)**: for every
$k \ge 2$ and $c \in \mathbb{N}$, `katoAuxFactor c k (k - 1) 1 = 0`. -/
theorem katoAuxFactor_edge_trivial_eq_zero {k : ℕ} (hk : 2 ≤ k) (c : ℕ) :
    katoAuxFactor c k (k - 1) 1 = 0 := by rw [katoAuxFactor_edge_eq c hk 1, sub_self, mul_zero]

/-- **Sharpness Obstruction 2a (Degenerate $c = 1$ Collapse)**: for all $k, r \in \mathbb{N}$,
`katoAuxFactor 1 k r 1 = 0`, proving that $c \ge 2$ cannot be relaxed to $c = 1$. -/
theorem katoAuxFactor_one_eq_zero (k r : ℕ) : katoAuxFactor 1 k r 1 = 0 := by simp [katoAuxFactor]

/-- **Sharpness Obstruction 2b (Universal Character Collapse at $c = 1$)**: for every modulus
$M \in \mathbb{N}$, every character $\chi \bmod M$, and all $k, r \in \mathbb{N}$,
`katoAuxCharFactor 1 k r χ = 0`. -/
theorem katoAuxCharFactor_one_eq_zero {M : ℕ} (k r : ℕ) (χ : MulChar (ZMod M) ℂ) :
    katoAuxCharFactor 1 k r χ = 0 := by simp [katoAuxCharFactor, katoAuxFactor]

/-- **Sharpness Obstruction 3a (Non-Coprime Modulus Collapse)**: whenever $\gcd(c, M) > 1$,
$\chi(c) = 0$ and `katoAuxCharFactor c k r χ = c^2`, losing the Hecke-twist term. -/
theorem katoAuxCharFactor_of_not_coprime {M c k r : ℕ} (χ : MulChar (ZMod M) ℂ)
    (hncop : ¬Nat.Coprime c M) : katoAuxCharFactor c k r χ = (c : ℂ) ^ 2 := by
  rw [katoAuxCharFactor, katoAuxFactor, mulChar_eq_zero_of_not_coprime χ hncop, mul_zero, sub_zero]

/-- **Sharpness Obstruction 3b (Failure of Reverse-Triangle Lower Bound When $\gcd(c, M) > 1$)**:
whenever $\gcd(c, M) > 1$, $c \ge 2$, $1 \le r$, and $r + 3 \le k$,
`‖katoAuxCharFactor c k r χ‖ < (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2`. -/
theorem katoAuxCharFactor_not_coprime_lt_bound {M c k r : ℕ} (χ : MulChar (ZMod M) ℂ)
    (hncop : ¬Nat.Coprime c M) (hc : 2 ≤ c) (hr : 1 ≤ r) (hrk : r + 3 ≤ k) :
    ‖katoAuxCharFactor c k r χ‖ < (c : ℝ) ^ (k + 1 - r) - (c : ℝ) ^ 2 := by
  have _ := hr
  rw [katoAuxCharFactor_of_not_coprime χ hncop, norm_pow, Complex.norm_natCast]
  have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpow4 : (c : ℝ) ^ 4 ≤ (c : ℝ) ^ (k + 1 - r) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hc2 : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
  have hc4 : (4 : ℝ) * (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 4 := by
    have hsq : (c : ℝ) ^ 4 = (c : ℝ) ^ 2 * (c : ℝ) ^ 2 := by ring
    nlinarith
  linarith

/-- **Sharpness Obstruction 3c (Concrete Zero-Binder Mod-$4$ Non-Coprime Collapse at $c = 2$)**:
`quadCharModFour 2 = 0`, `katoAuxCharFactor 2 12 1 quadCharModFour = 4`, and its norm $4$ strictly
violates $2^{12} - 2^2 = 4092$. -/
theorem quadCharModFour_two_collapse :
    quadCharModFour (2 : ZMod 4) = 0 ∧ katoAuxCharFactor 2 12 1 quadCharModFour = 4 ∧
      ‖katoAuxCharFactor 2 12 1 quadCharModFour‖ < (2 : ℝ) ^ 12 - (2 : ℝ) ^ 2 := by
  have hncop : ¬Nat.Coprime 2 4 := by decide
  have h0 : quadCharModFour (2 : ZMod 4) = 0 := by
    simpa using mulChar_eq_zero_of_not_coprime quadCharModFour hncop
  have h4 : katoAuxCharFactor 2 12 1 quadCharModFour = 4 := by
    rw [katoAuxCharFactor_of_not_coprime quadCharModFour hncop]
    norm_num
  refine ⟨h0, h4, ?_⟩
  rw [h4]
  norm_num

end NumberTheory.LFunctions.TwistedRankinVal
