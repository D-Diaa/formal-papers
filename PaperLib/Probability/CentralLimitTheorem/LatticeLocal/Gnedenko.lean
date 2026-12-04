module

public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Shifted
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Gnedenko's Span-1 Lattice Local Central Limit Theorem

This module proves Gnedenko's span-1 lattice local central limit theorem for general i.i.d.
square-integrable integer-valued random variables on an arbitrary probability space `(Ω, P)`,
bridging directly to `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith` from
`PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Shifted`:

1. **Span-1 integer distributions (`ProbabilityTheory.IsSpanOneIntLaw`)**: defines aperiodic /
   maximal-step-1 integer laws via two distinct positive-mass atoms and non-concentration on any
   proper arithmetic progression `r + dℤ` (`d ≥ 2`), with `_def`, `isSpanOneIntLaw_iff`, and full
   equivalence `isSpanOneIntLaw_iff_span_le_one` with maximal real affine step `h ≤ 1`.
2. **Strict characteristic-function contraction (`norm_charFun_lt_one_of_isSpanOneIntLaw`)**:
   proves `‖charFun (ν.map (fun k : ℤ ↦ (k : ℝ))) t‖ < 1` for every `t ∈ (0, 2π)` whenever `ν`
   is a span-1 probability measure on `ℤ`.
3. **Second-moment characteristic-function convergence
   (`tendsto_charFun_centered_pow_of_memLp_two`)**:
   uses the second-order Taylor expansion of the characteristic function at `0` (`MemLp · 2 P`) to
   establish `exp(-i (s / √n) n m) φ_{S_n}(s / √n) → exp(-v s^2 / 2)`.
4. **Gnedenko's lattice local CLT (`satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw`)**:
   combines the local quadratic Taylor bound near `0` with compact spectral-gap contraction on
   `[δ, π]` and `satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail` to prove `0 < v` and
   `SatisfiesShiftedLatticeLocalCLTWith P (fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω) m v`.
5. **`[Nontrivial]` witnesses**: constructs concrete span-1 nonuniform and non-consecutive
   witnesses on `ℕ → Fin 3`.

## Main declarations

* `ProbabilityTheory.IsSpanOneIntLaw`, `ProbabilityTheory.isSpanOneIntLaw_def`,
  `ProbabilityTheory.isSpanOneIntLaw_iff`, `ProbabilityTheory.isSpanOneIntLaw_iff_span_le_one`,
  `ProbabilityTheory.isSpanOneIntLaw_of_consecutive_atoms`: span-1 integer law predicate,
  characterizations, and consecutive-atom criterion.
* `ProbabilityTheory.norm_charFun_lt_one_of_isSpanOneIntLaw`: strict characteristic-function
  modulus bound on `(0, 2π)` for span-1 probability measures on `ℤ`.
* `ProbabilityTheory.tendsto_charFun_centered_pow_of_memLp_two`: centered `√n`-rescaled
  characteristic-function convergence under finite second moment.
* `ProbabilityTheory.variance_pos_of_isSpanOneIntLaw`,
  `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw`,
  `ProbabilityTheory.satisfiesShiftedLatticeLocalCLT_of_isSpanOneIntLaw`: strict positivity of
  variance and Gnedenko's span-1 lattice local central limit theorem.
* `ProbabilityTheory.exists_satisfiesShiftedLatticeLocalCLTWith_spanOne_nonuniform`,
  `ProbabilityTheory.exists_satisfiesShiftedLatticeLocalCLTWith_spanOne_nonconsecutive`:
  concrete `[Nontrivial]` witnesses on `ℕ → Fin 3`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Span-1 Integer Laws -/

/-- A measure `ν` on `ℤ` has lattice span `1` if it assigns nonzero mass to at least two distinct
integers and is not concentrated on any shifted sublattice `r + dℤ` with `d ≥ 2`. -/
def IsSpanOneIntLaw (ν : Measure ℤ) : Prop :=
  (∃ k₁ k₂ : ℤ, k₁ ≠ k₂ ∧ ν {k₁} ≠ 0 ∧ ν {k₂} ≠ 0) ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ (r : ℤ), ∃ k : ℤ, ν {k} ≠ 0 ∧ ¬ ((d : ℤ) ∣ (k - r))

theorem isSpanOneIntLaw_def (ν : Measure ℤ) :
    IsSpanOneIntLaw ν =
      ((∃ k₁ k₂ : ℤ, k₁ ≠ k₂ ∧ ν {k₁} ≠ 0 ∧ ν {k₂} ≠ 0) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (r : ℤ), ∃ k : ℤ, ν {k} ≠ 0 ∧ ¬ ((d : ℤ) ∣ (k - r))) := rfl

@[simp, grind =]
theorem isSpanOneIntLaw_iff (ν : Measure ℤ) :
    IsSpanOneIntLaw ν ↔
      (∃ k₁ k₂ : ℤ, k₁ ≠ k₂ ∧ ν {k₁} ≠ 0 ∧ ν {k₂} ≠ 0) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (r : ℤ), ∃ k : ℤ, ν {k} ≠ 0 ∧ ¬ ((d : ℤ) ∣ (k - r)) := Iff.rfl

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with hz | hz <;> rw [hz] <;> simp

/-- Equivalence between `IsSpanOneIntLaw ν` and the maximal-step condition: every real arithmetic
progression `a + hℤ` (`0 < h`) containing every positive-measure atom of `ν` satisfies `h ≤ 1`. -/
theorem isSpanOneIntLaw_iff_span_le_one (ν : Measure ℤ) :
    IsSpanOneIntLaw ν ↔
      ∀ (a : ℝ) (h : ℝ), 0 < h →
        (∀ k : ℤ, ν {k} ≠ 0 → ∃ m : ℤ, (k : ℝ) = h * m + a) → h ≤ 1 := by
  constructor
  · rintro ⟨⟨k₁, k₂, hk₁₂, hk₁, hk₂⟩, hd⟩ a h hh hprog
    by_contra! hh1
    obtain ⟨m₁, hm₁⟩ := hprog k₁ hk₁
    obtain ⟨m₂, hm₂⟩ := hprog k₂ hk₂
    have hdiff : ((k₁ - k₂ : ℤ) : ℝ) = h * ((m₁ - m₂ : ℤ) : ℝ) := by
      push_cast; linarith
    have hk₁₂_sub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk₁₂
    have hm₁₂_sub : m₁ - m₂ ≠ 0 := by
      intro hm0
      rw [hm0, Int.cast_zero, mul_zero, Int.cast_eq_zero] at hdiff
      exact hk₁₂_sub hdiff
    let n₀ : ℕ := (k₁ - k₂).natAbs
    let m₀ : ℕ := (m₁ - m₂).natAbs
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk₁₂_sub)
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm₁₂_sub)
    have habs_eq : (n₀ : ℝ) = h * (m₀ : ℝ) := by
      have habs := congrArg abs hdiff
      rw [abs_mul, abs_of_pos hh, abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at habs
      exact habs
    have hm₀_lt_n₀ : m₀ < n₀ := by
      have hm₀_real : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
      have hlt_real : (m₀ : ℝ) < (n₀ : ℝ) := by nlinarith
      exact Nat.cast_lt.mp hlt_real
    let g : ℕ := Nat.gcd m₀ n₀
    let p : ℕ := m₀ / g
    let q : ℕ := n₀ / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m₀ hn₀_pos
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hp_mul : g * p = m₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₀ n₀)
    have hq_mul : g * q = n₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₀ n₀)
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
    have hp_lt_q : p < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := g)
      rw [hp_mul, hq_mul]
      exact hm₀_lt_n₀
    have hp_pos : 0 < p := by
      by_contra hp0
      have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
      rw [hpz, mul_zero] at hp_mul
      exact hm₀_pos.ne' hp_mul.symm
    have hq_ge : 2 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt hp_pos hp_lt_q)
    have hq_eq_hp : (q : ℝ) = h * (p : ℝ) := by
      have hcast : ((g * q : ℕ) : ℝ) = h * ((g * p : ℕ) : ℝ) := by
        rw [hq_mul, hp_mul]; exact habs_eq
      push_cast at hcast
      exact mul_left_cancel₀ hg_ne (by linarith)
    obtain ⟨k, hk, hndvd⟩ := hd q hq_ge k₁
    obtain ⟨m, hm⟩ := hprog k hk
    have hdiff_k : ((k - k₁ : ℤ) : ℝ) = h * ((m - m₁ : ℤ) : ℝ) := by
      push_cast; linarith
    have hmul_real : (p : ℝ) * ((k - k₁ : ℤ) : ℝ) = (q : ℝ) * ((m - m₁ : ℤ) : ℝ) := by
      calc (p : ℝ) * ((k - k₁ : ℤ) : ℝ)
          = (p : ℝ) * (h * ((m - m₁ : ℤ) : ℝ)) := by rw [hdiff_k]
        _ = (h * (p : ℝ)) * ((m - m₁ : ℤ) : ℝ) := by ring
        _ = (q : ℝ) * ((m - m₁ : ℤ) : ℝ) := by rw [hq_eq_hp]
    have hmul_int : (p : ℤ) * (k - k₁) = (q : ℤ) * (m - m₁) := by
      exact_mod_cast hmul_real
    have hmul_nat : p * (k - k₁).natAbs = q * (m - m₁).natAbs := by
      have h := congrArg Int.natAbs hmul_int
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hdvd_nat : q ∣ (k - k₁).natAbs :=
      hcop.symm.dvd_of_dvd_mul_left ⟨(m - m₁).natAbs, hmul_nat⟩
    exact hndvd (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hdvd_nat))
  · intro hmax
    refine ⟨?_, ?_⟩
    · by_contra! hsingle
      classical
      let a : ℝ := if h : ∃ k₀ : ℤ, ν {k₀} ≠ 0 then (h.choose : ℝ) else 0
      have h2_le : (2 : ℝ) ≤ 1 := by
        refine hmax a 2 zero_lt_two fun k hk ↦ ?_
        refine ⟨0, ?_⟩
        dsimp only [a]
        split_ifs with hex
        · have hk_eq : k = hex.choose := by
            by_contra hne
            exact hex.choose_spec (hsingle k hex.choose hne hk)
          simp [hk_eq]
        · exact False.elim (hex ⟨k, hk⟩)
      linarith
    · intro d hd r
      by_contra! hall
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_le : (d : ℝ) ≤ 1 := by
        refine hmax (r : ℝ) (d : ℝ) hd_pos fun k hk ↦ ?_
        obtain ⟨m, hm⟩ := hall k hk
        refine ⟨m, ?_⟩
        have hk_eq : k = (d : ℤ) * m + r := by linarith
        exact_mod_cast hk_eq
      have hd_le_nat : d ≤ 1 := by exact_mod_cast hd_le
      omega

/-- If `ν` assigns nonzero measure to two consecutive integers `c` and `c + 1`, then
`IsSpanOneIntLaw ν`. -/
theorem isSpanOneIntLaw_of_consecutive_atoms {ν : Measure ℤ} {c : ℤ}
    (hc₁ : ν {c} ≠ 0) (hc₂ : ν {c + 1} ≠ 0) : IsSpanOneIntLaw ν := by
  refine ⟨⟨c, c + 1, by omega, hc₁, hc₂⟩, fun d hd r ↦ ?_⟩
  by_cases h1 : (d : ℤ) ∣ (c - r)
  · refine ⟨c + 1, hc₂, fun h2 ↦ ?_⟩
    have hdvd1 : (d : ℤ) ∣ 1 := by
      have hsub := dvd_sub h2 h1
      simpa [sub_sub_sub_cancel_right] using hsub
    have hd_le : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  · exact ⟨c, hc₁, h1⟩

/-! ### Strict Characteristic-Function Contraction on `(0, 2π)` -/

private lemma norm_cexp_I_mul_real_gn (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- For a span-1 probability measure `ν` on `ℤ`, the characteristic function of its real
pushforward satisfies `‖charFun (ν.map (fun k : ℤ ↦ (k : ℝ))) t‖ < 1` for every `t ∈ (0, 2π)`. -/
theorem norm_charFun_lt_one_of_isSpanOneIntLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : IsSpanOneIntLaw ν)
    (t : ℝ) (ht₀ : 0 < t) (ht₂ : t < 2 * Real.pi) :
    ‖charFun (ν.map (fun k : ℤ ↦ (k : ℝ))) t‖ < 1 := by
  let castR : ℤ → ℝ := fun k ↦ (k : ℝ)
  have hcast_meas : Measurable castR := measurable_of_countable castR
  have : IsProbabilityMeasure (ν.map castR) :=
    (Measure.isProbabilityMeasure_map_iff hcast_meas.aemeasurable).mpr inferInstance
  refine lt_of_le_of_ne (norm_charFun_le_one t) fun heq ↦ ?_
  set z : ℂ := charFun (ν.map castR) t
  have hz : ‖z‖ = 1 := heq
  let e : ℤ → ℂ := fun k ↦ Complex.exp ((t : ℂ) * (k : ℂ) * Complex.I)
  have he_norm : ∀ k : ℤ, ‖e k‖ = 1 := fun k ↦ by
    dsimp only [e]
    rw [show (t : ℂ) * (k : ℂ) * Complex.I = Complex.I * ((t * (k : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_I_mul_real_gn]
  have hz_int : z = ∫ k : ℤ, e k ∂ν := by
    dsimp only [z]
    rw [charFun_apply_real, integral_map hcast_meas.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun k ↦ by simp [e, castR])
  let g : ℤ → ℝ := fun k ↦ 1 - (starRingEnd ℂ z * e k).re
  have hze_norm : ∀ k : ℤ, ‖starRingEnd ℂ z * e k‖ = 1 := fun k ↦ by
    rw [norm_mul, RCLike.norm_conj, hz, he_norm, mul_one]
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := fun k ↦ by
    dsimp only [g]
    linarith [(Complex.re_le_norm (starRingEnd ℂ z * e k)).trans_eq (hze_norm k)]
  have hg_int : Integrable g ν := by
    refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 2
      (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    have hre : |(starRingEnd ℂ z * e k).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (hze_norm k)
    exact (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
  have he_int : Integrable e ν :=
    Integrable.of_bound (measurable_of_countable e).aestronglyMeasurable 1
      (ae_of_all _ fun k ↦ (he_norm k).le)
  have hze_int : Integrable (fun k : ℤ ↦ starRingEnd ℂ z * e k) ν :=
    he_int.const_mul (starRingEnd ℂ z)
  have hg_integral : ∫ k : ℤ, g k ∂ν = 0 := by
    have hre_int : ∫ k : ℤ, (starRingEnd ℂ z * e k).re ∂ν = 1 := by
      have hcomm := Complex.reCLM.integral_comp_comm hze_int
      change ∫ k : ℤ, (starRingEnd ℂ z * e k).re ∂ν =
        (∫ k : ℤ, starRingEnd ℂ z * e k ∂ν).re at hcomm
      rw [hcomm, integral_const_mul, ← hz_int]
      have hsq : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      simp [Complex.mul_re, hsq]
    have hre_integrable : Integrable (fun k : ℤ ↦ (starRingEnd ℂ z * e k).re) ν :=
      Complex.reCLM.integrable_comp hze_int
    dsimp only [g]
    rw [integral_sub (integrable_const (1 : ℝ)) hre_integrable, integral_const, probReal_univ,
      smul_eq_mul, mul_one, hre_int, sub_self]
  have hae : ∀ᵐ k ∂ν, g k = 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_integral
  have hatom_eq : ∀ k : ℤ, ν {k} ≠ 0 → e k = z := fun k hk ↦ by
    have hgk : g k = 0 := by
      by_contra hne
      have hsub : ({k} : Set ℤ) ⊆ {j : ℤ | g j ≠ 0} := fun j hj ↦ by
        rw [Set.mem_singleton_iff] at hj; rwa [hj]
      have hle := measure_mono (μ := ν) hsub
      rw [ae_iff.mp hae] at hle
      exact hk (nonpos_iff_eq_zero.mp hle)
    let w : ℂ := starRingEnd ℂ z * e k
    have hw_re : w.re = 1 := by dsimp only [g] at hgk; linarith
    have hw_norm : ‖w‖ = 1 := hze_norm k
    have hw_im : w.im = 0 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw_norm, one_pow]
      nlinarith
    have hw_one : w = 1 := Complex.ext hw_re hw_im
    have hzz : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    calc e k = 1 * e k := (one_mul _).symm
      _ = (z * starRingEnd ℂ z) * e k := by rw [hzz]
      _ = z * w := by dsimp only [w]; ring
      _ = z * 1 := by rw [hw_one]
      _ = z := mul_one z
  obtain ⟨⟨k₁, k₂, hk₁₂, hk₁, hk₂⟩, hspan⟩ := hν
  have hexp_diff_one : ∀ a b : ℤ, ν {a} ≠ 0 → ν {b} ≠ 0 →
      ∃ m : ℤ, t * ((a - b : ℤ) : ℝ) = (m : ℝ) * (2 * Real.pi) := fun a b ha hb ↦ by
    have hexp1 : Complex.exp ((t : ℂ) * ((a - b : ℤ) : ℂ) * Complex.I) = 1 := by
      apply mul_right_cancel₀ (Complex.exp_ne_zero ((t : ℂ) * (b : ℂ) * Complex.I))
      rw [one_mul, ← Complex.exp_add]
      have harg : (t : ℂ) * ((a - b : ℤ) : ℂ) * Complex.I + (t : ℂ) * (b : ℂ) * Complex.I =
          (t : ℂ) * (a : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      exact (hatom_eq a ha).trans (hatom_eq b hb).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨m, Complex.ofReal_injective ?_⟩
    have hm' := mul_right_cancel₀ Complex.I_ne_zero
      (hm.trans (by ring : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I))
    simpa [Complex.ofReal_mul, Complex.ofReal_intCast] using hm'
  obtain ⟨m, hm⟩ := hexp_diff_one k₁ k₂ hk₁ hk₂
  have hk₁₂_sub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk₁₂
  let n₀ : ℕ := (k₁ - k₂).natAbs
  let m₀ : ℕ := m.natAbs
  have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk₁₂_sub)
  have habs_eq : t * (n₀ : ℝ) = (m₀ : ℝ) * (2 * Real.pi) := by
    have habs := congrArg abs hm
    rw [abs_mul, abs_mul, abs_of_pos ht₀, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at habs
    exact habs
  have hm₀_pos : 0 < m₀ := by
    by_contra hm0
    have hmz : m₀ = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hmz, Nat.cast_zero, zero_mul] at habs_eq
    have hn₀_real : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
    linarith [mul_pos ht₀ hn₀_real]
  have hm₀_lt_n₀ : m₀ < n₀ := by
    have hn₀_real : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
    have hlt_real : (m₀ : ℝ) * (2 * Real.pi) < (n₀ : ℝ) * (2 * Real.pi) := by
      rw [← habs_eq, mul_comm (n₀ : ℝ)]; exact mul_lt_mul_of_pos_right ht₂ hn₀_real
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt_real (by positivity))
  let g₀ : ℕ := Nat.gcd m₀ n₀
  let p : ℕ := m₀ / g₀
  let q : ℕ := n₀ / g₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right m₀ hn₀_pos
  have hg₀_ne : (g₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg₀_pos.ne'
  have hp_mul : g₀ * p = m₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₀ n₀)
  have hq_mul : g₀ * q = n₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₀ n₀)
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hp_lt_q : p < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := g₀)
    rw [hp_mul, hq_mul]
    exact hm₀_lt_n₀
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
    rw [hpz, mul_zero] at hp_mul
    exact hm₀_pos.ne' hp_mul.symm
  have hq_ge : 2 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt hp_pos hp_lt_q)
  have htq : t * (q : ℝ) = (p : ℝ) * (2 * Real.pi) := by
    have hcast : t * ((g₀ * q : ℕ) : ℝ) = ((g₀ * p : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hq_mul, hp_mul]; exact habs_eq
    push_cast at hcast
    exact mul_left_cancel₀ hg₀_ne (by linarith)
  obtain ⟨k, hk, hndvd⟩ := hspan q hq_ge k₁
  obtain ⟨j, hj⟩ := hexp_diff_one k k₁ hk hk₁
  have hmul_real : (p : ℝ) * ((k - k₁ : ℤ) : ℝ) = (q : ℝ) * (j : ℝ) := by
    have h1 : ((p : ℝ) * ((k - k₁ : ℤ) : ℝ)) * (2 * Real.pi) =
        ((q : ℝ) * (j : ℝ)) * (2 * Real.pi) := by
      calc ((p : ℝ) * ((k - k₁ : ℤ) : ℝ)) * (2 * Real.pi)
          = (t * (q : ℝ)) * ((k - k₁ : ℤ) : ℝ) := by rw [htq]; ring
        _ = (q : ℝ) * (t * ((k - k₁ : ℤ) : ℝ)) := by ring
        _ = (q : ℝ) * ((j : ℝ) * (2 * Real.pi)) := by rw [hj]
        _ = ((q : ℝ) * (j : ℝ)) * (2 * Real.pi) := by ring
    exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h1
  have hmul_int : (p : ℤ) * (k - k₁) = (q : ℤ) * j := by
    exact_mod_cast hmul_real
  have hmul_nat : p * (k - k₁).natAbs = q * j.natAbs := by
    have h := congrArg Int.natAbs hmul_int
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd_nat : q ∣ (k - k₁).natAbs :=
    hcop.symm.dvd_of_dvd_mul_left ⟨j.natAbs, hmul_nat⟩
  exact hndvd (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hdvd_nat))

/-! ### Second-Moment Characteristic-Function Convergence -/

private lemma charFun_centered_sub_one_sub_sq_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hLp : MemLp X 2 P)
    {m v : ℝ} (hm : m = ∫ ω, X ω ∂P) (hv : v = ProbabilityTheory.variance X P) :
    (fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) * charFun (P.map X) t -
          (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))) =o[𝓝 0]
      fun t : ℝ ↦ t ^ 2 := by
  let Z : Ω → ℝ := fun ω ↦ X ω - m
  have hZ_aem : AEMeasurable Z P := hX.sub aemeasurable_const
  have hZ_Lp : MemLp Z 2 P := hLp.sub (memLp_const m)
  have hZ_map_Lp : MemLp id 2 (P.map Z) :=
    (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hZ_aem).mpr hZ_Lp
  have hZ_cd : ContDiff ℝ 2 (charFun (P.map Z)) := contDiff_charFun hZ_map_Lp
  have hX_int : Integrable X P := hLp.integrable one_le_two
  have hZ_mean : P[Z] = 0 := by
    change ∫ ω, (X ω - m) ∂P = 0
    rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← hm, sub_self]
  have hZ_sq : P[Z ^ 2] = v := by
    rw [hv, variance_eq_integral hX, ← hm]
    simp [Pi.pow_apply, Z]
  have hchar_Z : ∀ t : ℝ,
      charFun (P.map Z) t =
        Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) * charFun (P.map X) t := fun t ↦ by
    have hcomp : Z = (· + (-m)) ∘ X := by ext ω; simp [Z, sub_eq_add_neg]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, charFun_map_add_const,
      mul_comm]
    congr 2
    simp [inner, mul_comm]; ring
  have htaylor_eval : ∀ t : ℝ,
      taylorWithinEval (charFun (P.map Z)) 2 Set.univ 0 t =
        1 - ((v * t ^ 2 / 2 : ℝ) : ℂ) := fun t ↦ by
    rw [MeasureTheory.taylorWithinEval_charFun_two_zero hZ_aem hZ_map_Lp t, hZ_mean, hZ_sq]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    push_cast; ring
  have hlo := taylor_isLittleO_univ hZ_cd (x₀ := 0) (n := 2)
  refine hlo.congr (fun t ↦ by rw [hchar_Z t, htaylor_eval t]) (fun t ↦ by simp)

/-- Pointwise convergence of the centered, `√n`-rescaled characteristic functions of i.i.d.
square-integrable integer-valued random variables to `exp(-v s^2 / 2)`. -/
theorem tendsto_charFun_centered_pow_of_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℤ} (hindep : iIndepFun Y P)
    (hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P P)
    (hLp : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P)
    {m v : ℝ} (hm : m = ∫ ω, (Y 0 ω : ℝ) ∂P)
    (hv : v = ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P) :
    ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦
          Complex.exp (-Complex.I * ((s / Real.sqrt n : ℝ) : ℂ) * ((n : ℝ) * m : ℂ)) *
            charFun (P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y k ω : ℤ) : ℝ)))
              (s / Real.sqrt n))
        atTop (𝓝 (Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)))) := by
  intro s
  let castR : ℤ → ℝ := fun k ↦ (k : ℝ)
  have hcast_meas : Measurable castR := measurable_of_countable castR
  let X : ℕ → Ω → ℝ := fun k ω ↦ (Y k ω : ℝ)
  have hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp hcast_meas
  have hX_aem : ∀ k : ℕ, AEMeasurable (X k) P :=
    fun k ↦ (hX_ident k).aemeasurable_fst
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ k ↦ (k : ℝ)) (fun _ ↦ hcast_meas)
  let φ₀ : ℝ → ℂ := fun t ↦
    Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) * charFun (P.map (X 0)) t
  have hφ₀_pow : ∀ n : ℕ,
      Complex.exp (-Complex.I * ((s / Real.sqrt n : ℝ) : ℂ) * ((n : ℝ) * m : ℂ)) *
          charFun (P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y k ω : ℤ) : ℝ)))
            (s / Real.sqrt n) =
        (φ₀ (s / Real.sqrt n)) ^ n := fun n ↦ by
    have hsum_cast : (fun ω : Ω ↦ ((∑ k ∈ Finset.range n, Y k ω : ℤ) : ℝ)) =
        fun ω ↦ ∑ k ∈ Finset.range n, X k ω := by
      ext ω; simp [X]
    have hprod_fn := congrFun
      ((hX_indep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun k _ ↦ hX_aem k)) (s / Real.sqrt n)
    rw [hsum_cast, hprod_fn, Finset.prod_apply]
    have hprod : (∏ k ∈ Finset.range n, charFun (P.map (X k)) (s / Real.sqrt n)) =
        (charFun (P.map (X 0)) (s / Real.sqrt n)) ^ n := by
      rw [Finset.prod_congr rfl (fun k _ ↦ by rw [(hX_ident k).map_eq]),
        Finset.prod_const, Finset.card_range]
    rw [hprod]
    dsimp only [φ₀]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hlo : (fun t : ℝ ↦ φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))) =o[𝓝 0]
      fun t : ℝ ↦ t ^ 2 :=
    charFun_centered_sub_one_sub_sq_isLittleO (hX_aem 0) hLp hm hv
  have ht_lim : Tendsto (fun n : ℕ ↦ s / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hlo_n :
      (fun n : ℕ ↦ φ₀ (s / Real.sqrt (n : ℝ)) -
        (1 + (-((v * s ^ 2 / 2 : ℝ) : ℂ)) / (n : ℂ))) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℂ) := by
    have hcomp : (fun n : ℕ ↦ φ₀ (s / Real.sqrt (n : ℝ)) -
        (1 - ((v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ))) =o[atTop]
        fun n : ℕ ↦ s ^ 2 * (1 / (n : ℝ)) := by
      refine (hlo.comp_tendsto ht_lim).congr_right fun n ↦ ?_
      dsimp only [Function.comp_def]
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    have hnorm_eq : (fun n : ℕ ↦ ‖(1 : ℂ) / (n : ℂ)‖) = fun n : ℕ ↦ ‖(1 : ℝ) / (n : ℝ)‖ := by
      ext n; simp
    rw [← Asymptotics.isLittleO_norm_right, hnorm_eq, Asymptotics.isLittleO_norm_right]
    refine hcomp.of_const_mul_right.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : (v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) = (v * s ^ 2 / 2) / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hsq]; push_cast; ring
  exact (Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
    (-((v * s ^ 2 / 2 : ℝ) : ℂ)) hlo_n).congr fun n ↦ (hφ₀_pow n).symm

/-! ### Gnedenko's Span-1 Lattice Local Central Limit Theorem -/

/-- The variance of a square-integrable integer-valued random variable with a span-1 law is
strictly positive. -/
theorem variance_pos_of_isSpanOneIntLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (hLp : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P)
    (hspan : IsSpanOneIntLaw (P.map Y)) :
    0 < ProbabilityTheory.variance (fun ω ↦ (Y ω : ℝ)) P := by
  let X : Ω → ℝ := fun ω ↦ (Y ω : ℝ)
  refine lt_of_le_of_ne (variance_nonneg X P) fun hv0 ↦ ?_
  have hae : ∀ᵐ ω ∂P, X ω = ∫ ω', X ω' ∂P :=
    ae_eq_integral_of_variance_eq_zero hLp hv0.symm
  obtain ⟨⟨k₁, k₂, hk₁₂, hk₁, hk₂⟩, _⟩ := hspan
  have hatom_eq : ∀ k : ℤ, (P.map Y) {k} ≠ 0 → (k : ℝ) = ∫ ω', X ω' ∂P := fun k hk ↦ by
    by_contra hkne
    have hsub : {ω : Ω | Y ω = k} ⊆ {ω : Ω | X ω ≠ ∫ ω', X ω' ∂P} := fun ω hω hmean ↦ by
      simp only [Set.mem_ofPred_eq, X] at hω hmean
      exact hkne (by rw [← hω, hmean])
    have hle := measure_mono (μ := P) hsub
    have hpre : Y ⁻¹' {k} = {ω : Ω | Y ω = k} := rfl
    rw [ae_iff.mp hae, ← hpre, ← Measure.map_apply hY (measurableSet_singleton k)] at hle
    exact hk (nonpos_iff_eq_zero.mp hle)
  have h1 := hatom_eq k₁ hk₁
  have h2 := hatom_eq k₂ hk₂
  exact hk₁₂ (Int.cast_injective (h1.trans h2.symm))

private lemma satisfiesShiftedLatticeLocalCLTWith_congr_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S S' : ℕ → Ω → ℤ} {m v : ℝ}
    (h : ∀ n : ℕ, S n =ᵐ[μ] S' n) :
    SatisfiesShiftedLatticeLocalCLTWith μ S' m v ↔
      SatisfiesShiftedLatticeLocalCLTWith μ S m v := by
  have heq : ∀ n : ℕ, (⨆ x : ℤ,
      |Real.sqrt (n : ℝ) * μ.real {ω | S' n ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))|) =
      ⨆ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))| := fun n ↦ by
    refine iSup_congr fun x ↦ ?_
    have hset : ({ω : Ω | S' n ω = x} : Set Ω) =ᵐ[μ] {ω : Ω | S n ω = x} := by
      filter_upwards [h n] with ω hω
      simp [hω]
    rw [measureReal_congr hset]
  simp only [satisfiesShiftedLatticeLocalCLTWith_iff, heq]

private lemma tendsto_setIntegral_tail_exp_neg_mul_sq_gn {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) atTop (𝓝 0) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(a * s ^ 2))) :=
    (integrable_exp_neg_mul_sq ha).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hmeas : ∀ M : ℝ, MeasurableSet {s : ℝ | M ≤ |s|} :=
    fun _ ↦ measurableSet_le measurable_const continuous_abs.measurable
  have hrew : (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) =
      fun M : ℝ ↦ ∫ s : ℝ, ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s :=
    funext fun M ↦ (integral_indicator (hmeas M)).symm
  rw [hrew, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ Real.exp (-(a * s ^ 2)))
      (Eventually.of_forall fun M ↦ hint.aestronglyMeasurable.indicator (hmeas M))
      (Eventually.of_forall fun M ↦ ae_of_all _ fun s ↦ by
        have hpos : 0 ≤ ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s :=
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
        rw [Real.norm_eq_abs, abs_of_nonneg hpos]
        exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s) hint ?_
  refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop |s|] with M hM
  exact (Set.indicator_of_notMem (show s ∉ {s : ℝ | M ≤ |s|} from not_le.mpr hM) _).symm

/-- **Gnedenko's span-1 lattice local central limit theorem**: if `Y : ℕ → Ω → ℤ` are i.i.d.
random variables on a probability space `(Ω, P)` with `MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P` and
span-1 distribution `IsSpanOneIntLaw (P.map (Y 0))`, then `0 < v` and the partial sums
`S n ω = ∑ k ∈ Finset.range n, Y k ω` satisfy `SatisfiesShiftedLatticeLocalCLTWith P S m v` with
mean `m = ∫ ω, (Y 0 ω : ℝ) ∂P` and
variance `v = ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P`. -/
theorem satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℤ} (hindep : iIndepFun Y P)
    (hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P P)
    (hY0 : Measurable (Y 0)) (hLp : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P)
    (hspan : IsSpanOneIntLaw (P.map (Y 0)))
    {m v : ℝ} (hm : m = ∫ ω, (Y 0 ω : ℝ) ∂P)
    (hv : v = ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P) :
    SatisfiesShiftedLatticeLocalCLTWith P (fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω) m v := by
  have hv_pos : 0 < v := hv ▸ variance_pos_of_isSpanOneIntLaw hY0 hLp hspan
  let castR : ℤ → ℝ := fun k ↦ (k : ℝ)
  have hcast_meas : Measurable castR := measurable_of_countable castR
  let X : ℕ → Ω → ℝ := fun k ω ↦ (Y k ω : ℝ)
  have hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp hcast_meas
  have hX_aem : ∀ k : ℕ, AEMeasurable (X k) P :=
    fun k ↦ (hX_ident k).aemeasurable_fst
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ k ↦ (k : ℝ)) (fun _ ↦ hcast_meas)
  let Y' : ℕ → Ω → ℤ := fun k ↦ (hident k).aemeasurable_fst.mk (Y k)
  have hY'_meas : ∀ k : ℕ, Measurable (Y' k) :=
    fun k ↦ (hident k).aemeasurable_fst.measurable_mk
  have hYY' : ∀ k : ℕ, Y k =ᵐ[P] Y' k :=
    fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk
  have hS'_meas : ∀ n : ℕ, Measurable (fun ω ↦ ∑ k ∈ Finset.range n, Y' k ω) :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ hY'_meas k
  have hSS' : ∀ n : ℕ, (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) =ᵐ[P]
      (fun ω ↦ ∑ k ∈ Finset.range n, Y' k ω) := by
    intro n
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      filter_upwards [ih, hYY' n] with ω h1 h2
      simp [Finset.sum_range_succ, h1, h2]
  rw [← satisfiesShiftedLatticeLocalCLTWith_congr_ae hSS']
  have hchar_eq : ∀ n : ℕ, ∀ t : ℝ,
      charFun (P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y' k ω : ℤ) : ℝ))) t =
        (charFun (P.map (X 0)) t) ^ n := fun n t ↦ by
    have hmap_eq : P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y' k ω : ℤ) : ℝ)) =
        P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) := by
      refine Measure.map_congr ?_
      filter_upwards [hSS' n] with ω hω
      simp [X, ← hω]
    have hprod_fn := congrFun
      ((hX_indep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun k _ ↦ hX_aem k)) t
    rw [hmap_eq, hprod_fn, Finset.prod_apply,
      Finset.prod_congr rfl (fun k _ ↦ by rw [(hX_ident k).map_eq]),
      Finset.prod_const, Finset.card_range]
  refine satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail hS'_meas hv_pos ?_ ?_
  · intro s
    refine (tendsto_charFun_centered_pow_of_memLp_two hindep hident hLp hm hv s).congr fun n ↦ ?_
    have hmap_eq : P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y' k ω : ℤ) : ℝ)) =
        P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y k ω : ℤ) : ℝ)) := by
      refine Measure.map_congr ?_
      filter_upwards [hSS' n] with ω hω
      simp [hω]
    rw [hmap_eq]
    congr 2; push_cast; rfl
  · let φ : ℝ → ℂ := charFun (P.map (X 0))
    let φ₀ : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) * φ t
    have hφ_norm : ∀ t : ℝ, ‖φ t‖ = ‖φ₀ t‖ := fun t ↦ by
      dsimp only [φ₀]
      rw [norm_mul, show -Complex.I * (t : ℂ) * (m : ℂ) =
          Complex.I * ((-(t * m) : ℝ) : ℂ) by push_cast; ring,
        norm_cexp_I_mul_real_gn, one_mul]
    have hlo : (fun t : ℝ ↦ φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))) =o[𝓝 0]
        fun t : ℝ ↦ t ^ 2 :=
      charFun_centered_sub_one_sub_sq_isLittleO (hX_aem 0) hLp hm hv
    obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := Metric.eventually_nhds_iff.mp
      (hlo.bound (by positivity : 0 < v / 4))
    let δ : ℝ := min (min (δ₁ / 2) (1 / Real.sqrt v)) (Real.pi / 2)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      positivity
    have hδ_lt_δ₁ : δ < δ₁ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
    have hδ_le_sqrt : δ ≤ 1 / Real.sqrt v :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_pi_half : δ ≤ Real.pi / 2 := min_le_right _ _
    have hnear : ∀ t : ℝ, |t| ≤ δ → ‖φ t‖ ≤ Real.exp (-(v / 4) * t ^ 2) := fun t ht ↦ by
      have hdist : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero]
        exact ht.trans_lt hδ_lt_δ₁
      have hbd := hδ₁_bd hdist
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hbd
      have hvt_le : v * t ^ 2 / 2 ≤ 1 / 2 := by
        have ht_sq : t ^ 2 ≤ (1 / Real.sqrt v) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg t) (ht.trans hδ_le_sqrt) 2
        rw [div_pow, one_pow, Real.sq_sqrt hv_pos.le] at ht_sq
        have hmul := mul_le_mul_of_nonneg_left ht_sq hv_pos.le
        rw [mul_one_div_cancel hv_pos.ne'] at hmul
        linarith
      have hquad_nonneg : 0 ≤ 1 - v * t ^ 2 / 2 := by linarith
      have hquad_norm : ‖(1 : ℂ) - ((v * t ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - v * t ^ 2 / 2 := by
        rw [show (1 : ℂ) - ((v * t ^ 2 / 2 : ℝ) : ℂ) = ((1 - v * t ^ 2 / 2 : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_of_nonneg hquad_nonneg]
      have htri : ‖φ₀ t‖ ≤ ‖(1 : ℂ) - ((v * t ^ 2 / 2 : ℝ) : ℂ)‖ +
          ‖φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))‖ := by
        calc ‖φ₀ t‖ = ‖(φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))) +
              (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))‖ := by ring_nf
          _ ≤ ‖φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))‖ +
              ‖(1 : ℂ) - ((v * t ^ 2 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖(1 : ℂ) - ((v * t ^ 2 / 2 : ℝ) : ℂ)‖ +
              ‖φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))‖ := add_comm _ _
      have hlin : ‖φ t‖ ≤ -(v / 4) * t ^ 2 + 1 := by
        rw [hφ_norm]
        linarith [htri, hquad_norm, hbd]
      exact hlin.trans (Real.add_one_le_exp _)
    let K : Set ℝ := Set.Icc (-Real.pi) Real.pi ∩ (Set.Ioo (-δ) δ)ᶜ
    have hK_compact : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
    have hK_nonempty : K.Nonempty := ⟨δ, by
      refine ⟨⟨by linarith [Real.pi_pos, hδ_le_pi_half],
        by linarith [Real.pi_pos, hδ_le_pi_half]⟩, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt]
      exact Or.inr le_rfl⟩
    have hφ_cont : Continuous (fun t : ℝ ↦ ‖φ t‖) := continuous_charFun.norm
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty hφ_cont.continuousOn
    let ρ : ℝ := ‖φ t₀‖
    have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
    have hρ_lt_one : ρ < 1 := by
      have hmap_cast : P.map (X 0) = (P.map (Y 0)).map castR := by
        change P.map (castR ∘ Y 0) = (P.map (Y 0)).map castR
        exact (Measure.map_map hcast_meas hY0).symm
      have ht₀_abs_ge : δ ≤ |t₀| := by
        have hnot := ht₀_mem.2
        simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · exact h2.trans (le_abs_self t₀)
      have ht₀_ne : t₀ ≠ 0 := by
        intro h0; rw [h0, abs_zero] at ht₀_abs_ge; linarith
      rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
      · have hneg_pos : 0 < -t₀ := neg_pos.mpr ht₀_neg
        have hneg_lt : -t₀ < 2 * Real.pi := by
          have : -t₀ ≤ Real.pi := by linarith [ht₀_mem.1.1]
          linarith [Real.pi_pos]
        have hsymm : ‖φ t₀‖ = ‖φ (-t₀)‖ := by
          dsimp only [φ]
          rw [charFun_neg, RCLike.norm_conj]
        dsimp only [ρ]
        rw [hsymm]
        dsimp only [φ]
        rw [hmap_cast]
        exact norm_charFun_lt_one_of_isSpanOneIntLaw (P.map (Y 0)) hspan (-t₀) hneg_pos hneg_lt
      · have hpos_lt : t₀ < 2 * Real.pi := by
          have : t₀ ≤ Real.pi := ht₀_mem.1.2
          linarith [Real.pi_pos]
        dsimp only [ρ, φ]
        rw [hmap_cast]
        exact norm_charFun_lt_one_of_isSpanOneIntLaw (P.map (Y 0)) hspan t₀ ht₀_pos hpos_lt
    intro ε hε
    have hc_pos : 0 < v / 4 := by positivity
    obtain ⟨M₀, hM₀⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_setIntegral_tail_exp_neg_mul_sq_gn hc_pos))
        (ε / 2) (half_pos hε)
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_gauss : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(v / 4 * s ^ 2)) ≤ ε / 2 := by
      have hdist := hM₀ M (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hdist
      exact ((le_abs_self _).trans_lt hdist).le
    have hgeom_lim : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ)) * ρ ^ n) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_self_mul_const_pow_of_lt_one hρ_nonneg hρ_lt_one).const_mul
        (2 * Real.pi)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom_lim) (ε / 2) (half_pos hε)
    refine ⟨M, hM_pos, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn_ge_N : N ≤ n := (le_max_left _ _).trans hn
    have hn_ge_1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let r : ℝ := Real.sqrt (n : ℝ)
    let I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
    let B : Set ℝ := {s ∈ I | M ≤ |s|}
    let B₁ : Set ℝ := {s ∈ B | |s / r| ≤ δ}
    let B₂ : Set ℝ := {s ∈ B | δ < |s / r|}
    have hI_meas : MeasurableSet I := measurableSet_Icc
    have hB_meas : MeasurableSet B :=
      hI_meas.inter (measurableSet_le measurable_const continuous_abs.measurable)
    have hB₂_meas : MeasurableSet B₂ :=
      hB_meas.inter (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_id.div_const r)))
    have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt.mpr hs1.2 hs2.2
    have hunion : B₁ ∪ B₂ = B := by
      ext s; simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
        fun h ↦ (le_or_gt |s / r| δ).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
    have hf_cont : Continuous (fun s : ℝ ↦ ‖φ (s / r)‖ ^ n) :=
      ((continuous_charFun.comp (continuous_id.div_const r)).norm).pow n
    have hf_intB : IntegrableOn (fun s : ℝ ↦ ‖φ (s / r)‖ ^ n) B :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have hsplit : ∫ s in B, ‖φ (s / r)‖ ^ n =
        (∫ s in B₁, ‖φ (s / r)‖ ^ n) + ∫ s in B₂, ‖φ (s / r)‖ ^ n := by
      rw [← hunion, setIntegral_union hdisj hB₂_meas
        (hf_intB.mono_set fun s hs ↦ hs.1) (hf_intB.mono_set fun s hs ↦ hs.1)]
    have hB₁_le : ∫ s in B₁, ‖φ (s / r)‖ ^ n ≤ ε / 2 := by
      have hg_int_all : Integrable (fun s : ℝ ↦ Real.exp (-(v / 4 * s ^ 2))) :=
        (integrable_exp_neg_mul_sq hc_pos).congr (ae_of_all _ fun s ↦ by ring_nf)
      have hB₁_meas : MeasurableSet B₁ :=
        hB_meas.inter (measurableSet_le
          (continuous_abs.measurable.comp (measurable_id.div_const r)) measurable_const)
      have hpt₁ : ∀ s ∈ B₁, ‖φ (s / r)‖ ^ n ≤ Real.exp (-(v / 4 * s ^ 2)) := fun s hs ↦ by
        calc ‖φ (s / r)‖ ^ n
            ≤ (Real.exp (-(v / 4) * (s / r) ^ 2)) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) (hnear (s / r) hs.2) n
          _ = Real.exp (-(v / 4 * s ^ 2)) := by
              rw [← Real.exp_nat_mul]; congr 1
              dsimp only [r]
              rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      exact ((setIntegral_mono_on (hf_intB.mono_set (s := B₁) fun s hs ↦ hs.1)
        hg_int_all.integrableOn hB₁_meas hpt₁).trans
          (setIntegral_mono_set hg_int_all.integrableOn
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall fun _ (hs : _ ∈ B₁) ↦ hs.1.2))).trans hM_gauss
    have hB₂_le : ∫ s in B₂, ‖φ (s / r)‖ ^ n ≤ ε / 2 := by
      have hpt₂ : ∀ s ∈ B₂, ‖φ (s / r)‖ ^ n ≤ ρ ^ n := fun s hs ↦ by
        have hmemK : s / r ∈ K := by
          refine ⟨?_, ?_⟩
          · rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
            exact abs_le.mpr ⟨by linarith [hs.1.1.1], hs.1.1.2⟩
          · simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt]
            have hsr_ne : s / r ≠ 0 := by
              intro h0
              have h2 := hs.2
              rw [h0, abs_zero] at h2
              linarith
            rcases lt_or_gt_of_ne hsr_ne with hneg | hpos
            · exact Or.inl (by linarith [abs_of_neg hneg, hs.2])
            · exact Or.inr (by linarith [abs_of_pos hpos, hs.2])
        exact pow_le_pow_left₀ (norm_nonneg _) (ht₀_max hmemK) n
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ρ ^ n) I :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hI_eval : ∫ _ : ℝ in I, ρ ^ n = (2 * Real.pi * r) * ρ ^ n := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos, hr_pos]), smul_eq_mul]
        ring
      have hr_le_n : r ≤ (n : ℝ) := by
        dsimp only [r]
        rw [Real.sqrt_le_iff]
        refine ⟨Nat.cast_nonneg n, ?_⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1
        nlinarith
      have hgeom_n : (2 * Real.pi * (n : ℝ)) * ρ ^ n ≤ ε / 2 := by
        have hdist := hN n hn_ge_N
        rw [Real.dist_eq, sub_zero] at hdist
        exact ((le_abs_self _).trans_lt hdist).le
      calc ∫ s in B₂, ‖φ (s / r)‖ ^ n
          ≤ ∫ _ : ℝ in B₂, ρ ^ n :=
            setIntegral_mono_on (hf_intB.mono_set (s := B₂) fun s hs ↦ hs.1)
              (hconst_int.mono_set (s := B₂) fun s hs ↦ hs.1.1) hB₂_meas hpt₂
        _ ≤ ∫ _ : ℝ in I, ρ ^ n :=
            setIntegral_mono_set hconst_int (ae_of_all _ fun _ ↦ pow_nonneg hρ_nonneg n)
              (Eventually.of_forall fun _ (hs : _ ∈ B₂) ↦ hs.1.1)
        _ = (2 * Real.pi * r) * ρ ^ n := hI_eval
        _ ≤ (2 * Real.pi * (n : ℝ)) * ρ ^ n := by
            gcongr
        _ ≤ ε / 2 := hgeom_n
    have hnorm_eq : (fun s : ℝ ↦
        ‖charFun (P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y' k ω : ℤ) : ℝ))) (s / r)‖) =
        fun s : ℝ ↦ ‖φ (s / r)‖ ^ n := by
      ext s; rw [hchar_eq n (s / r), norm_pow]
    change ∫ s in B,
      ‖charFun (P.map (fun ω ↦ ((∑ k ∈ Finset.range n, Y' k ω : ℤ) : ℝ))) (s / r)‖ ≤ ε
    rw [hnorm_eq, hsplit]
    linarith [hB₁_le, hB₂_le]

/-- Existential corollary of `satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw`. -/
theorem satisfiesShiftedLatticeLocalCLT_of_isSpanOneIntLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℤ} (hindep : iIndepFun Y P)
    (hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P P)
    (hY0 : Measurable (Y 0)) (hLp : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P)
    (hspan : IsSpanOneIntLaw (P.map (Y 0))) :
    SatisfiesShiftedLatticeLocalCLT P (fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω) :=
  ⟨_, _, satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw hindep hident hY0 hLp hspan rfl rfl⟩

/-! ### Concrete `[Nontrivial]` Witnesses on `ℕ → Fin 3` -/

private noncomputable def fin3NonuniformMeasure : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 2

private lemma fin3NonuniformMeasure_apply (s : Set (Fin 3)) :
    fin3NonuniformMeasure s =
      ENNReal.ofReal (1 / 2) * Measure.dirac 0 s +
        ENNReal.ofReal (1 / 4) * Measure.dirac 1 s +
        ENNReal.ofReal (1 / 4) * Measure.dirac 2 s := by
  rw [fin3NonuniformMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

private lemma fin3NonuniformMeasure_isProbability :
    IsProbabilityMeasure fin3NonuniformMeasure := by
  constructor
  rw [fin3NonuniformMeasure_apply, measure_univ, measure_univ, measure_univ]
  simp only [mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma fin3NonuniformMeasure_singleton_ne_zero (i : Fin 3) :
    fin3NonuniformMeasure {i} ≠ 0 := by
  rw [fin3NonuniformMeasure_apply, Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  fin_cases i <;> simp

private lemma integral_fin3NonuniformMeasure (f : Fin 3 → ℝ) :
    ∫ a : Fin 3, f a ∂fin3NonuniformMeasure =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 + (1 / 4 : ℝ) * f 2 := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3)) :=
    (Measure.dirac 0).smul_finite ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 / 4) • Measure.dirac (1 : Fin 3)) :=
    (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
  have h3 : IsFiniteMeasure (ENNReal.ofReal (1 / 4) • Measure.dirac (2 : Fin 3)) :=
    (Measure.dirac 2).smul_finite ENNReal.ofReal_ne_top
  have h12 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal (1 / 4) • Measure.dirac 1) := by infer_instance
  have hf_int : ∀ μ : Measure (Fin 3), IsFiniteMeasure μ → Integrable f μ :=
    fun μ _ ↦ Integrable.of_finite
  dsimp only [fin3NonuniformMeasure]
  rw [integral_add_measure (hf_int _ h12) (hf_int _ h3),
    integral_add_measure (hf_int _ h1) (hf_int _ h2),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

/-- Concrete `[Nontrivial]` witness on `ℕ → Fin 3`: i.i.d. steps with values `0 ↦ 0, 1 ↦ 1, 2 ↦ 2`
and nonuniform probabilities `1/2, 1/4, 1/4` have a span-1 law and satisfy the shifted lattice
local central limit theorem with mean `3 / 4` and variance `11 / 16`. -/
theorem exists_satisfiesShiftedLatticeLocalCLTWith_spanOne_nonuniform :
    Nontrivial (ℕ → Fin 3) ∧
      ∃ (μ : Measure (ℕ → Fin 3)) (_ : IsProbabilityMeasure μ) (Y : ℕ → (ℕ → Fin 3) → ℤ),
        (∀ k, Measurable (Y k)) ∧
        IsSpanOneIntLaw (μ.map (Y 0)) ∧
        SatisfiesShiftedLatticeLocalCLTWith μ
          (fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω) (3 / 4) (11 / 16) := by
  let ρ : Measure (Fin 3) := fin3NonuniformMeasure
  have : IsProbabilityMeasure ρ := fin3NonuniformMeasure_isProbability
  let μ : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let ξ : Fin 3 → ℤ := fun a ↦ (a : ℤ)
  have hξ_meas : Measurable ξ := fun _ _ ↦ trivial
  let Y : ℕ → (ℕ → Fin 3) → ℤ := fun k ω ↦ ξ (ω k)
  have hY_meas : ∀ k : ℕ, Measurable (Y k) := fun k ↦ hξ_meas.comp (measurable_pi_apply k)
  have hindep : iIndepFun Y μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ a ↦ ξ a) (fun _ ↦ hξ_meas)
  have heval_ident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → Fin 3 ↦ ω k)
      (fun ω : ℕ → Fin 3 ↦ ω 0) μ μ := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) μ μ := fun k ↦ (heval_ident k).comp hξ_meas
  have hmap_Y0 : μ.map (Y 0) = ρ.map ξ := by
    change μ.map (ξ ∘ fun ω : ℕ → Fin 3 ↦ ω 0) = ρ.map ξ
    rw [← Measure.map_map hξ_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  have hspan : IsSpanOneIntLaw (μ.map (Y 0)) := by
    rw [hmap_Y0]
    refine isSpanOneIntLaw_of_consecutive_atoms (c := 0) ?_ ?_
    · rw [Measure.map_apply hξ_meas (measurableSet_singleton 0)]
      have hpre : ξ ⁻¹' {0} = {(0 : Fin 3)} := by ext a; fin_cases a <;> simp [ξ]
      rw [hpre]
      exact fin3NonuniformMeasure_singleton_ne_zero 0
    · rw [Measure.map_apply hξ_meas (measurableSet_singleton (0 + 1))]
      have hpre : ξ ⁻¹' {0 + 1} = {(1 : Fin 3)} := by ext a; fin_cases a <;> simp [ξ]
      rw [hpre]
      exact fin3NonuniformMeasure_singleton_ne_zero 1
  have hcast_meas : Measurable (fun k : ℤ ↦ (k : ℝ)) := measurable_of_countable _
  have hLp : MemLp (fun ω : ℕ → Fin 3 ↦ (Y 0 ω : ℝ)) 2 μ := by
    refine MemLp.of_bound (hcast_meas.comp (hY_meas 0)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Y, ξ]
    have hle : ((ω 0 : Fin 3) : ℤ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (ω 0).isLt
    have hge : (0 : ℤ) ≤ ((ω 0 : Fin 3) : ℤ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by exact_mod_cast (by linarith : (-2 : ℤ) ≤ ((ω 0 : Fin 3) : ℤ)),
      by exact_mod_cast hle⟩
  have hmean : (3 / 4 : ℝ) = ∫ ω, (Y 0 ω : ℝ) ∂μ := by
    let g : Fin 3 → ℝ := fun a ↦ ((ξ a : ℤ) : ℝ)
    have hg : AEStronglyMeasurable g (μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) :=
      Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    have hmap_int : ∫ a, g a ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, g (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hg
    change (3 / 4 : ℝ) = ∫ ω, g (ω 0) ∂μ
    rw [← hmap_int, Measure.infinitePi_map_eval]
    dsimp only [ρ]
    rw [integral_fin3NonuniformMeasure]
    simp [g, ξ]
    norm_num
  have hvar : (11 / 16 : ℝ) = ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) μ := by
    rw [variance_eq_integral (X := fun ω ↦ (Y 0 ω : ℝ))
      (hcast_meas.comp (hY_meas 0)).aemeasurable, ← hmean]
    let g : Fin 3 → ℝ := fun a ↦ (((ξ a : ℤ) : ℝ) - 3 / 4) ^ 2
    have hg : AEStronglyMeasurable g (μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) :=
      Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    have hmap_int : ∫ a, g a ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, g (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hg
    change (11 / 16 : ℝ) = ∫ ω, g (ω 0) ∂μ
    rw [← hmap_int, Measure.infinitePi_map_eval]
    dsimp only [ρ]
    rw [integral_fin3NonuniformMeasure]
    simp [g, ξ]
    norm_num
  exact ⟨inferInstance, μ, inferInstance, Y, hY_meas, hspan,
    satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw
      hindep hident (hY_meas 0) hLp hspan hmean hvar⟩

/-- Concrete `[Nontrivial]` non-consecutive span-1 witness on `ℕ → Fin 3`: i.i.d. steps with
values `0 ↦ 0, 1 ↦ 2, 2 ↦ 5` and probabilities `1/2, 1/4, 1/4` have no consecutive positive-mass
atoms, yet satisfy `IsSpanOneIntLaw` and `SatisfiesShiftedLatticeLocalCLTWith` with mean `7 / 4`
and variance `67 / 16`. -/
theorem exists_satisfiesShiftedLatticeLocalCLTWith_spanOne_nonconsecutive :
    Nontrivial (ℕ → Fin 3) ∧
      ∃ (μ : Measure (ℕ → Fin 3)) (_ : IsProbabilityMeasure μ) (Y : ℕ → (ℕ → Fin 3) → ℤ),
        (∀ k, Measurable (Y k)) ∧
        (∀ c : ℤ, ¬ ((μ.map (Y 0)) {c} ≠ 0 ∧ (μ.map (Y 0)) {c + 1} ≠ 0)) ∧
        IsSpanOneIntLaw (μ.map (Y 0)) ∧
        SatisfiesShiftedLatticeLocalCLTWith μ
          (fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω) (7 / 4) (67 / 16) := by
  let ρ : Measure (Fin 3) := fin3NonuniformMeasure
  have : IsProbabilityMeasure ρ := fin3NonuniformMeasure_isProbability
  let μ : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let ξ : Fin 3 → ℤ := fun a ↦ if a = 0 then 0 else if a = 1 then 2 else 5
  have hξ_meas : Measurable ξ := fun _ _ ↦ trivial
  let Y : ℕ → (ℕ → Fin 3) → ℤ := fun k ω ↦ ξ (ω k)
  have hY_meas : ∀ k : ℕ, Measurable (Y k) := fun k ↦ hξ_meas.comp (measurable_pi_apply k)
  have hindep : iIndepFun Y μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ a ↦ ξ a) (fun _ ↦ hξ_meas)
  have heval_ident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → Fin 3 ↦ ω k)
      (fun ω : ℕ → Fin 3 ↦ ω 0) μ μ := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) μ μ := fun k ↦ (heval_ident k).comp hξ_meas
  have hmap_Y0 : μ.map (Y 0) = ρ.map ξ := by
    change μ.map (ξ ∘ fun ω : ℕ → Fin 3 ↦ ω 0) = ρ.map ξ
    rw [← Measure.map_map hξ_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  have hpre0 : ξ ⁻¹' {0} = {(0 : Fin 3)} := by
    ext a; fin_cases a <;> simp [ξ]
  have hpre2 : ξ ⁻¹' {2} = {(1 : Fin 3)} := by
    ext a; fin_cases a <;> simp [ξ]
  have hpre5 : ξ ⁻¹' {5} = {(2 : Fin 3)} := by
    ext a; fin_cases a <;> simp [ξ]
  have hm0 : (ρ.map ξ) {0} ≠ 0 := by
    rw [Measure.map_apply hξ_meas (measurableSet_singleton 0), hpre0]
    exact fin3NonuniformMeasure_singleton_ne_zero 0
  have hm2 : (ρ.map ξ) {2} ≠ 0 := by
    rw [Measure.map_apply hξ_meas (measurableSet_singleton 2), hpre2]
    exact fin3NonuniformMeasure_singleton_ne_zero 1
  have hm5 : (ρ.map ξ) {5} ≠ 0 := by
    rw [Measure.map_apply hξ_meas (measurableSet_singleton 5), hpre5]
    exact fin3NonuniformMeasure_singleton_ne_zero 2
  have hsupp : ∀ k : ℤ, (ρ.map ξ) {k} ≠ 0 → k = 0 ∨ k = 2 ∨ k = 5 := fun k hk ↦ by
    by_contra hnot
    have hpre_emp : ξ ⁻¹' {k} = ∅ := by
      ext a; fin_cases a <;> simp only [Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, ξ] <;> omega
    rw [Measure.map_apply hξ_meas (measurableSet_singleton k), hpre_emp, measure_empty] at hk
    exact hk rfl
  have hnoconsec : ∀ c : ℤ, ¬ ((μ.map (Y 0)) {c} ≠ 0 ∧ (μ.map (Y 0)) {c + 1} ≠ 0) := by
    rw [hmap_Y0]
    rintro c ⟨hc1, hc2⟩
    rcases hsupp c hc1 with rfl | rfl | rfl <;>
      rcases hsupp _ hc2 with h | h | h <;> omega
  have hspan : IsSpanOneIntLaw (μ.map (Y 0)) := by
    rw [hmap_Y0]
    refine ⟨⟨0, 2, by omega, hm0, hm2⟩, fun d hd r ↦ ?_⟩
    by_cases h0 : (d : ℤ) ∣ (0 - r)
    · by_cases h2 : (d : ℤ) ∣ (2 - r)
      · refine ⟨5, hm5, fun h5 ↦ ?_⟩
        have hd2 : (d : ℤ) ∣ 2 := by
          simpa [sub_sub_sub_cancel_right] using dvd_sub h2 h0
        have hd5 : (d : ℤ) ∣ 5 := by
          simpa [sub_sub_sub_cancel_right] using dvd_sub h5 h0
        have hd1 : (d : ℤ) ∣ 1 := by
          have hlin : (d : ℤ) ∣ (5 - 2 * 2) := dvd_sub hd5 (dvd_mul_of_dvd_right hd2 2)
          simpa using hlin
        have hd_le : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
        omega
      · exact ⟨2, hm2, h2⟩
    · exact ⟨0, hm0, h0⟩
  have hcast_meas : Measurable (fun k : ℤ ↦ (k : ℝ)) := measurable_of_countable _
  have hLp : MemLp (fun ω : ℕ → Fin 3 ↦ (Y 0 ω : ℝ)) 2 μ := by
    refine MemLp.of_bound (hcast_meas.comp (hY_meas 0)).aestronglyMeasurable 5
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Y]
    have hval : ξ (ω 0) = 0 ∨ ξ (ω 0) = 2 ∨ ξ (ω 0) = 5 := by
      have ha : ω 0 = 0 ∨ ω 0 = 1 ∨ ω 0 = 2 := by
        match ω 0 with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr rfl)
      rcases ha with ha | ha | ha <;> simp [ξ, ha]
    rcases hval with h | h | h <;> rw [h] <;> norm_num
  have hmean : (7 / 4 : ℝ) = ∫ ω, (Y 0 ω : ℝ) ∂μ := by
    let g : Fin 3 → ℝ := fun a ↦ ((ξ a : ℤ) : ℝ)
    have hg : AEStronglyMeasurable g (μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) :=
      Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    have hmap_int : ∫ a, g a ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, g (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hg
    change (7 / 4 : ℝ) = ∫ ω, g (ω 0) ∂μ
    rw [← hmap_int, Measure.infinitePi_map_eval]
    dsimp only [ρ]
    rw [integral_fin3NonuniformMeasure]
    simp [g, ξ]
    norm_num
  have hvar : (67 / 16 : ℝ) = ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) μ := by
    rw [variance_eq_integral (X := fun ω ↦ (Y 0 ω : ℝ))
      (hcast_meas.comp (hY_meas 0)).aemeasurable, ← hmean]
    let g : Fin 3 → ℝ := fun a ↦ (((ξ a : ℤ) : ℝ) - 7 / 4) ^ 2
    have hg : AEStronglyMeasurable g (μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) :=
      Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    have hmap_int : ∫ a, g a ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, g (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hg
    change (67 / 16 : ℝ) = ∫ ω, g (ω 0) ∂μ
    rw [← hmap_int, Measure.infinitePi_map_eval]
    dsimp only [ρ]
    rw [integral_fin3NonuniformMeasure]
    simp [g, ξ]
    norm_num
  exact ⟨inferInstance, μ, inferInstance, Y, hY_meas, hnoconsec, hspan,
    satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw
      hindep hident (hY_meas 0) hLp hspan hmean hvar⟩

end ProbabilityTheory
