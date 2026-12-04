/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Semigroups.C0Semigroup.YosidaPerturbation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import TauCeti.Data.EReal.Operations

/-!
# Essential Growth Bounds, Compact Perturbations, and Spectral-Radius Stability of `C₀`-Semigroups

This module develops the Fredholm essential-spectrum and Calkin-algebra growth-bound theory for
complex strongly continuous operator semigroups `OperatorSemigroup.C0Semigroup ℂ E` on Banach
spaces under standard Lean axioms:

1. **Extended-real logarithm and Fekete submultiplicativity**: defines `erealLog : ℝ → EReal`
   (`erealLog r = ⊥` for `r ≤ 0`, `Real.log r` for `r > 0`) and proves Fekete's submultiplicative
   exponential-abscissa theorem `iInf_erealLog_div_and_tendsto_of_submultiplicative` in `EReal`.
2. **Calkin homomorphism and compact-difference Weyl/Nussbaum invariance**: establishes the
   Calkin quotient homomorphism properties along `T.op`, the supremum formula
   `A.essentialSpectralRadius = ⨆ μ ∈ essentialSpectrum ℂ A, ‖μ‖₊`, and invariance of essential
   spectrum, Weyl spectrum, essential norm, and essential spectral radius under compact differences
   `IsCompactOperator (A - B)`.
3. **Essential growth bound and exponential spectral-radius formulas**: defines
   `HasEssentialGrowthBound T M ω` and `essentialGrowthBound T : EReal`, proves Fekete limit and
   infimum representations together with `r_ess(T(t)) = exp(t * ω_ess(T))` and
   `r(T(t)) = exp(t * ω_0(T))` (`t > 0`), and establishes compact-perturbation invariance of
   `essentialGrowthBound` via Duhamel's formula and Mazur's theorem.
4. **Point Spectrum Mapping Theorem and Engel–Nagel growth-bound formula**: proves that boundary
   spectral points outside the essential spectrum are eigenvalues, establishes the Point Spectrum
   Mapping Theorem (`exists_eigenvalue_generator_of_eigenvalue_op`), and derives
   `ω_0(T) = max (essentialGrowthBound T) (discreteSpectralAbscissaAt T t)` and
   `ω_0(T) = max (essentialGrowthBound T) (complexSpectralBound T.generatorPMap)`, characterizing
   uniform exponential stability by `essentialGrowthBound T < 0` and
   `complexSpectralBound T.generatorPMap < 0`.

## Main definitions

- `PaperLib.Analysis.Fredholm.erealLog`: extended-real logarithm `ℝ → EReal` mapping `r ≤ 0` to `⊥`
  and `r > 0` to `(Real.log r : EReal)`.
- `PaperLib.Analysis.Fredholm.HasEssentialGrowthBound`: exponential essential-norm bound
  `∀ t ≥ 0, (T.op t).essentialNorm ≤ M * Real.exp (ω * t)`.
- `PaperLib.Analysis.Fredholm.essentialGrowthBound`: essential growth abscissa `ω_ess(T) : EReal`.
- `PaperLib.Analysis.Fredholm.discreteSpectralAbscissaAt`: outside-essential spectral growth
  abscissa `⨆ μ ∈ spectrum ℂ (T.op t) \ essentialSpectrum ℂ (T.op t), erealLog ‖μ‖ / t`.

## Main results

- `PaperLib.Analysis.Fredholm.iInf_erealLog_div_and_tendsto_of_submultiplicative`: Fekete's
  submultiplicative infimum and limit formula in `EReal`.
- `PaperLib.Analysis.Fredholm.essentialGrowthBound_from_essentialSpectralRadius`,
  `PaperLib.Analysis.Fredholm.growthBound_from_spectralRadius`: Fekete limits and exponential
  spectral-radius laws `r_ess(T(t)) = exp(t * ω_ess(T))` and `r(T(t)) = exp(t * ω_0(T))`.
- `PaperLib.Analysis.Fredholm.isCompactOperator_sub_of_duhamel_compact`,
  `PaperLib.Analysis.Fredholm.essentialGrowthBound_eq_of_isCompactOperator_sub`,
  `PaperLib.Analysis.Fredholm.exists_c0Semigroup_compactPerturbation_essentialGrowthBound`:
  compactness of Duhamel differences and compact-perturbation invariance of `essentialGrowthBound`.
- `PaperLib.Analysis.Fredholm.hasEigenvalue_of_mem_frontier_spectrum_diff_essentialSpectrum`,
  `PaperLib.Analysis.Fredholm.exists_eigenvalue_generator_of_eigenvalue_op`: Fredholm boundary
  eigenvalues and Engel–Nagel Point Spectrum Mapping Theorem.
- `PaperLib.Analysis.Fredholm.growthBound_eq_max_essentialGrowthBound_discreteSpectralAbscissa`,
  `PaperLib.Analysis.Fredholm.growthBound_eq_max_essentialGrowthBound_complexSpectralBound`,
  `PaperLib.Analysis.Fredholm.isUniformlyExponentiallyStable_iff_essentialGrowthBound_lt_zero`:
  Engel–Nagel growth-bound decomposition and uniform exponential stability criterion.

## References

- K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer, New York, 2000, Chapter IV, Sections 2–3,
  doi:10.1007/b97696.
- R. D. Nussbaum, *The radius of the essential spectrum*, Duke Math. J. 37 (1970), 473–478,
  doi:10.1215/s0012-7094-70-03759-2.
- T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, Berlin,
  1995, Chapter IV, doi:10.1007/978-3-642-66282-9.

## Tags

essential growth bound, essential spectrum, Calkin algebra, Fekete lemma, point spectrum mapping,
compact perturbation, exponential stability
-/

public section

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped NNReal ENNReal Topology

namespace PaperLib.Analysis.Fredholm

open PaperLib.Analysis.Semigroups

/-! ### 1. Extended-Real Logarithm and Submultiplicative Fekete Lemma -/

section ERealLogAndFekete

/-- Extended-real logarithm sending nonpositive reals to `⊥` (`-∞`) and positive `r` to
`(Real.log r : EReal)`. -/
def erealLog (r : ℝ) : EReal :=
  if r ≤ 0 then ⊥ else (Real.log r : EReal)

/-- `erealLog r = ⊥` whenever `r ≤ 0`. -/
@[grind =]
theorem erealLog_of_nonpos {r : ℝ} (hr : r ≤ 0) : erealLog r = ⊥ := by
  simp [erealLog, hr]

/-- `erealLog r = (Real.log r : EReal)` whenever `0 < r`. -/
@[grind =]
theorem erealLog_of_pos {r : ℝ} (hr : 0 < r) : erealLog r = (Real.log r : EReal) := by
  simp [erealLog, not_le.mpr hr]

/-- `erealLog 0 = ⊥`. -/
@[simp]
theorem erealLog_zero : erealLog 0 = ⊥ := erealLog_of_nonpos le_rfl

/-- `erealLog 1 = 0`. -/
@[simp]
theorem erealLog_one : erealLog 1 = 0 := by
  rw [erealLog_of_pos zero_lt_one, Real.log_one, EReal.coe_zero]

/-- `erealLog (Real.exp x) = (x : EReal)`. -/
@[simp]
theorem erealLog_exp (x : ℝ) : erealLog (Real.exp x) = (x : EReal) := by
  rw [erealLog_of_pos (Real.exp_pos x), Real.log_exp]

/-- `erealLog r = ⊥` if and only if `r ≤ 0`. -/
@[simp, grind =]
theorem erealLog_eq_bot_iff {r : ℝ} : erealLog r = ⊥ ↔ r ≤ 0 := by
  by_cases hr : r ≤ 0 <;> simp [hr, erealLog_of_nonpos, erealLog_of_pos, lt_of_not_ge]

/-- Monotonicity of `erealLog`. -/
theorem erealLog_mono : Monotone erealLog := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [erealLog_of_nonpos ha]; exact bot_le
  · have ha' : 0 < a := lt_of_not_ge ha
    rw [erealLog_of_pos ha', erealLog_of_pos (lt_of_lt_of_le ha' hab), EReal.coe_le_coe_iff]
    exact Real.log_le_log ha' hab

/-- `erealLog` is always strictly less than `⊤`. -/
theorem erealLog_lt_top (r : ℝ) : erealLog r < ⊤ := by
  by_cases hr : r ≤ 0
  · rw [erealLog_of_nonpos hr]; exact bot_lt_top
  · rw [erealLog_of_pos (lt_of_not_ge hr)]; exact EReal.coe_lt_top _

private theorem ereal_bot_div_coe_pos {t : ℝ} (ht : 0 < t) :
    (⊥ : EReal) / (t : EReal) = ⊥ :=
  EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)

private theorem erealLog_div_of_pos {r t : ℝ} (hr : 0 < r) :
    erealLog r / (t : EReal) = ((Real.log r / t : ℝ) : EReal) := by
  rw [erealLog_of_pos hr, EReal.coe_div]

private theorem ereal_toReal_lt_toReal {a b : EReal} (hab : a < b) (ha : a ≠ ⊥) (hb : b ≠ ⊤) :
    a.toReal < b.toReal := by
  have ha' : a ≠ ⊤ := (lt_of_lt_of_le hab le_top).ne
  have hb' : b ≠ ⊥ := (lt_of_le_of_lt bot_le hab).ne'
  rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal ha' ha, EReal.coe_toReal hb hb']
  exact hab

private theorem submul_natCast_mul_le {α : ℝ → ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hsubmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → α (s + t) ≤ α s * α t)
    {s : ℝ} (hs : 0 ≤ s) :
    ∀ k : ℕ, 1 ≤ k → α ((k : ℝ) * s) ≤ α s ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := submul_natCast_mul_le hnonneg hsubmul hs (k + 1) (by omega)
      have hcast : (((k + 2 : ℕ) : ℝ) * s) = ((k + 1 : ℕ) : ℝ) * s + s := by push_cast; ring
      rw [hcast, pow_succ]
      exact (hsubmul _ _ (by positivity) hs).trans
        (mul_le_mul_of_nonneg_right ih (hnonneg s hs))

private theorem submul_log_natCast_mul_le {α : ℝ → ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hpos : ∀ t : ℝ, 0 < t → 0 < α t)
    (hsubmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → α (s + t) ≤ α s * α t)
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (α ((k : ℝ) * s)) ≤ (k : ℝ) * Real.log (α s) := by
  calc
    Real.log (α ((k : ℝ) * s)) ≤ Real.log (α s ^ k) :=
      Real.log_le_log (hpos _ (by positivity)) (submul_natCast_mul_le hnonneg hsubmul hs.le k hk)
    _ = (k : ℝ) * Real.log (α s) := Real.log_pow _ _

private theorem fekete_exp_bound_extend {α : ℝ → ℝ} {M₀ ω₀ t₁ ω : ℝ}
    (hM₀ : 0 ≤ M₀) (hb₀ : ∀ t : ℝ, 0 ≤ t → α t ≤ M₀ * Real.exp (ω₀ * t))
    (htail : ∀ t : ℝ, t₁ < t → α t ≤ Real.exp (ω * t)) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → α t ≤ M * Real.exp (ω * t) := by
  let C : ℝ := M₀ * Real.exp (max ω₀ 0 * t₁)
  let M : ℝ := max 1 (C * Real.exp (-(min ω 0 * t₁)))
  refine ⟨M, fun t ht ↦ ?_⟩
  by_cases hlt : t ≤ t₁
  · have h1 : α t ≤ C := (hb₀ t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans
        (mul_le_mul_of_nonneg_left hlt (le_max_right _ _)))) hM₀)
    have h2 : min ω 0 * t₁ ≤ ω * t :=
      (mul_le_mul_of_nonpos_left hlt (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)
    have h3 : C ≤ (C * Real.exp (-(min ω 0 * t₁))) * Real.exp (ω * t) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  · exact (htail t (lt_of_not_ge hlt)).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _))

private theorem fekete_submultiplicative_summary {α : ℝ → ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hsubmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → α (s + t) ≤ α s * α t)
    (hbdd : ∃ M ω : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → α t ≤ M * Real.exp (ω * t)) :
    let L : EReal :=
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → α t ≤ M * Real.exp (ω * t)})
    L < ⊤ ∧
    L = (⨅ t : {t : ℝ // 0 < t}, erealLog (α t.1) / (t.1 : EReal)) ∧
    Tendsto (fun t : ℝ ↦ erealLog (α t) / (t : EReal)) atTop (𝓝 L) ∧
    (∀ {t r : ℝ}, 0 < t → 0 ≤ r →
      Tendsto (fun n : ℕ ↦ (α ((n : ℝ) * t)) ^ (1 / (n : ℝ))) atTop (𝓝 r) →
      (r = 0 ↔ L = ⊥) ∧
      (L ≠ ⊥ → r = Real.exp (t * L.toReal)) ∧
      erealLog r / (t : EReal) = L) := by
  intro L
  obtain ⟨M₀, ω₀, hM₀, hb₀⟩ := hbdd
  have hL_lt_top : L < ⊤ := lt_of_le_of_lt (sInf_le ⟨ω₀, ⟨M₀, hb₀⟩, rfl⟩) (EReal.coe_lt_top ω₀)
  let I : EReal := ⨅ t : {t : ℝ // 0 < t}, erealLog (α t.1) / (t.1 : EReal)
  by_cases hzero : ∃ t₀ : ℝ, 0 < t₀ ∧ α t₀ = 0
  · obtain ⟨t₀, ht₀, hα0⟩ := hzero
    have hα_zero_ge : ∀ {t : ℝ}, t₀ ≤ t → α t = 0 := fun {t} ht ↦ by
      have hle : α t ≤ 0 := by
        rw [show t = t₀ + (t - t₀) by ring]
        exact (hsubmul t₀ (t - t₀) ht₀.le (sub_nonneg.mpr ht)).trans_eq (by rw [hα0, zero_mul])
      exact le_antisymm hle (hnonneg t (ht₀.le.trans ht))
    have hI_bot : I = ⊥ := le_antisymm
      ((iInf_le (fun t : {t : ℝ // 0 < t} ↦ erealLog (α t.1) / (t.1 : EReal)) ⟨t₀, ht₀⟩).trans_eq
        (by rw [hα0, erealLog_zero, ereal_bot_div_coe_pos ht₀])) bot_le
    have hL_bot : L = ⊥ := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_) bot_le
      induction b using EReal.rec with
      | bot => exact absurd hb (lt_irrefl _)
      | top => exact le_top
      | coe ω =>
        exact sInf_le ⟨ω, fekete_exp_bound_extend hM₀ hb₀ (t₁ := t₀) (ω := ω) fun t ht ↦ by
          rw [hα_zero_ge ht.le]; exact Real.exp_nonneg _, rfl⟩
    have htend : Tendsto (fun t : ℝ ↦ erealLog (α t) / (t : EReal)) atTop (𝓝 L) := by
      rw [hL_bot]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [hα_zero_ge ht, erealLog_zero, ereal_bot_div_coe_pos (lt_of_lt_of_le ht₀ ht)]
    refine ⟨hL_lt_top, hL_bot.trans hI_bot.symm, htend, fun {t r} ht _ hlim ↦ ?_⟩
    have hzero_ev : ∀ᶠ n : ℕ in atTop, (α ((n : ℝ) * t)) ^ (1 / (n : ℝ)) = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (t₀ / t)
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      rw [hα_zero_ge ((div_lt_iff₀ ht).mp (lt_of_lt_of_le hN hnN)).le]
      exact Real.zero_rpow (by positivity)
    have hr0 : r = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))
    exact ⟨by simp [hr0, hL_bot], fun hne ↦ absurd hL_bot hne,
      by rw [hr0, erealLog_zero, ereal_bot_div_coe_pos ht, hL_bot]⟩
  · push Not at hzero
    have hpos : ∀ t : ℝ, 0 < t → 0 < α t := fun t ht ↦
      lt_of_le_of_ne (hnonneg t ht.le) (Ne.symm (hzero t ht))
    have hI_lt_top : I < ⊤ := lt_of_le_of_lt
      (iInf_le (fun t : {t : ℝ // 0 < t} ↦ erealLog (α t.1) / (t.1 : EReal)) ⟨1, zero_lt_one⟩)
      (by rw [erealLog_div_of_pos (hpos 1 zero_lt_one)]; exact EReal.coe_lt_top _)
    have hupper : ∀ b : ℝ, I < (b : EReal) →
        ∀ᶠ t : ℝ in atTop, erealLog (α t) / (t : EReal) < (b : EReal) := by
      intro b hb
      have hex : ∃ s : {s : ℝ // 0 < s}, erealLog (α s.1) / (s.1 : EReal) < (b : EReal) := by
        by_contra hall; push Not at hall; exact not_le_of_gt hb (le_iInf hall)
      obtain ⟨⟨s, hs⟩, hsb⟩ := hex
      rw [erealLog_div_of_pos (hpos s hs), EReal.coe_lt_coe_iff] at hsb
      let q : ℝ := Real.log (α s) / s
      let ε : ℝ := (b - q) / 2
      have hε : 0 < ε := by dsimp only [ε, q]; linarith
      let C_s : ℝ := Real.log (max 1 (M₀ * Real.exp (max ω₀ 0 * s)))
      have hCs_bound : ∀ {r : ℝ}, 0 < r → r ≤ s → Real.log (α r) ≤ C_s := fun {r} hr hrs ↦
        Real.log_le_log (hpos r hr) (((hb₀ r hr.le).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans
            (mul_le_mul_of_nonneg_left hrs (le_max_right _ _)))) hM₀)).trans (le_max_right _ _))
      let K_s : ℝ := max 1 (C_s + s * |q|)
      filter_upwards [eventually_gt_atTop (max s (K_s / ε))] with t ht
      have hts : s < t := lt_of_le_of_lt (le_max_left _ _) ht
      have htK : K_s / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
      have htpos : 0 < t := lt_trans hs hts
      rw [erealLog_div_of_pos (hpos t htpos), EReal.coe_lt_coe_iff]
      let m : ℕ := Nat.ceil (t / s)
      have hm2 : 2 ≤ m := by
        have h2 : 1 < m := by
          exact_mod_cast lt_of_lt_of_le ((one_lt_div hs).mpr hts) (Nat.le_ceil _)
        omega
      let k : ℕ := m - 1
      have hk1 : 1 ≤ k := by omega
      have hk_cast : (k : ℝ) = (m : ℝ) - 1 := by
        dsimp only [k]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      let r : ℝ := t - (k : ℝ) * s
      have hr_pos : 0 < r := by
        have h1 : (k : ℝ) < t / s := by
          rw [hk_cast]; linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t / s by positivity)]
        dsimp only [r]; linarith [(lt_div_iff₀ hs).mp h1]
      have hr_le : r ≤ s := by
        have h1 : t / s ≤ (k : ℝ) + 1 := by
          rw [show (k : ℝ) + 1 = (m : ℝ) by rw [hk_cast]; ring]; exact Nat.le_ceil _
        dsimp only [r]; linarith [(div_le_iff₀ hs).mp h1]
      have hlog_t : Real.log (α t) ≤ (k : ℝ) * Real.log (α s) + C_s := by
        have hks_pos : 0 < (k : ℝ) * s := by positivity
        have h2 : Real.log (α t) ≤ Real.log (α ((k : ℝ) * s)) + Real.log (α r) := by
          rw [← Real.log_mul (hpos _ hks_pos).ne' (hpos r hr_pos).ne']
          exact Real.log_le_log (hpos t htpos) (by
            rw [show t = (k : ℝ) * s + r by dsimp only [r]; ring]
            exact hsubmul _ _ hks_pos.le hr_pos.le)
        linarith [submul_log_natCast_mul_le hnonneg hpos hsubmul hs hk1, hCs_bound hr_pos hr_le]
      have hks_eq : (k : ℝ) * Real.log (α s) = (t - r) * q := by
        dsimp only [q, r]; field_simp [hs.ne']; ring
      have hrem : C_s - r * q ≤ K_s := le_trans (by
        have h1 : -(r * q) ≤ s * |q| := (neg_le_abs _).trans (by
          rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_mul_of_nonneg_right hr_le (abs_nonneg q))
        linarith) (le_max_right _ _)
      have hdiv : Real.log (α t) / t ≤ q + K_s / t := by
        rw [div_le_iff₀ htpos]
        have hrew : (q + K_s / t) * t = t * q + K_s := by field_simp [htpos.ne']
        linarith
      have hKt : K_s / t < ε := (div_lt_iff₀ htpos).mpr (by linarith [(div_lt_iff₀ hε).mp htK])
      dsimp only [ε] at hKt; linarith
    have htendI : Tendsto (fun t : ℝ ↦ erealLog (α t) / (t : EReal)) atTop (𝓝 I) := by
      rcases eq_or_ne I ⊥ with hI_bot | hI_ne_bot
      · rw [hI_bot, EReal.tendsto_nhds_bot_iff_real]
        exact fun b ↦ hupper b (by rw [hI_bot]; exact EReal.bot_lt_coe b)
      · obtain ⟨ω, hI_eq⟩ : ∃ ω : ℝ, I = (ω : EReal) :=
          ⟨I.toReal, (EReal.coe_toReal hI_lt_top.ne hI_ne_bot).symm⟩
        rw [hI_eq, tendsto_order]
        refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have haI : a < I := by rwa [hI_eq]
          exact lt_of_lt_of_le haI
            (iInf_le (fun u : {u : ℝ // 0 < u} ↦ erealLog (α u.1) / (u.1 : EReal)) ⟨t, ht⟩)
        · induction b using EReal.rec with
          | bot => exact absurd hb not_lt_bot
          | coe b => exact hupper b (hI_eq ▸ hb)
          | top =>
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [erealLog_div_of_pos (hpos t ht)]; exact EReal.coe_lt_top _
    have hL_eq_I : L = I := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
        induction b using EReal.rec with
        | bot => exact absurd hb not_lt_bot
        | top => exact le_top
        | coe ω =>
          obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (htendI.eventually (Iio_mem_nhds hb))
          let t₂ : ℝ := max t₁ 1
          have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          exact sInf_le ⟨ω, fekete_exp_bound_extend hM₀ hb₀ (t₁ := t₂) (ω := ω) fun t ht ↦ by
            have ht_pos : 0 < t := lt_trans ht₂_pos ht
            have hlt' := ht₁ t (le_trans (le_max_left _ _) ht.le)
            rw [erealLog_div_of_pos (hpos t ht_pos), EReal.coe_lt_coe_iff] at hlt'
            rw [← Real.exp_log (hpos t ht_pos)]
            exact Real.exp_le_exp.mpr ((div_lt_iff₀ ht_pos).mp hlt').le, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨ω, ⟨M, hbM⟩, rfl⟩
        have hM_pos : 0 < M := by
          have := hbM 1 zero_le_one; have := hpos 1 zero_lt_one; have := Real.exp_pos (ω * 1)
          nlinarith
        have hle_ev : ∀ᶠ t : ℝ in atTop,
            erealLog (α t) / (t : EReal) ≤ ((Real.log M / t + ω : ℝ) : EReal) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [erealLog_div_of_pos (hpos t ht), EReal.coe_le_coe_iff, div_le_iff₀ ht]
          have h1 : Real.log (α t) ≤ Real.log M + ω * t :=
            (Real.log_le_log (hpos t ht) (hbM t ht.le)).trans_eq
              (by rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
          have hrew : (Real.log M / t + ω) * t = Real.log M + ω * t := by field_simp [ht.ne']
          linarith
        have hreal : Tendsto (fun t : ℝ ↦ Real.log M / t + ω) atTop (𝓝 ω) := by
          simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := ω))
        exact le_of_tendsto_of_tendsto htendI
          ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal) hle_ev
    refine ⟨hL_lt_top, hL_eq_I, hL_eq_I ▸ htendI, fun {t r} ht _ hlim ↦ ?_⟩
    have hsub : Tendsto (fun n : ℕ ↦ erealLog (α ((n : ℝ) * t)) / (((n : ℝ) * t : ℝ) : EReal))
        atTop (𝓝 L) :=
      (hL_eq_I ▸ htendI).comp (Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop)
    have hr_exp : ∀ᶠ n : ℕ in atTop,
        (α ((n : ℝ) * t)) ^ (1 / (n : ℝ)) =
          Real.exp (t * (Real.log (α ((n : ℝ) * t)) / ((n : ℝ) * t))) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Real.rpow_def_of_pos (hpos _ (mul_pos hn_pos ht))]
      congr 1; field_simp [hn_pos.ne', ht.ne']
    rcases eq_or_ne L ⊥ with hL_bot | hL_ne_bot
    · have hreal_bot : Tendsto (fun n : ℕ ↦ Real.log (α ((n : ℝ) * t)) / ((n : ℝ) * t))
          atTop atBot := by
        rw [hL_bot] at hsub; rw [tendsto_atBot]; intro b
        filter_upwards [EReal.tendsto_nhds_bot_iff_real.mp hsub b,
          eventually_ge_atTop (1 : ℕ)] with n hn hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [erealLog_div_of_pos (hpos _ (mul_pos hn_pos ht)), EReal.coe_lt_coe_iff] at hn
        exact hn.le
      have hr0 : r = 0 := tendsto_nhds_unique hlim
        ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot ht hreal_bot)).congr'
          (hr_exp.mono fun _ h ↦ h.symm))
      exact ⟨by simp [hr0, hL_bot], fun hne ↦ absurd hL_bot hne,
        by rw [hr0, erealLog_zero, ereal_bot_div_coe_pos ht, hL_bot]⟩
    · set ω : ℝ := L.toReal
      have hL_coe : L = (ω : EReal) := (EReal.coe_toReal hL_lt_top.ne hL_ne_bot).symm
      have hreal_lim : Tendsto (fun n : ℕ ↦ Real.log (α ((n : ℝ) * t)) / ((n : ℝ) * t))
          atTop (𝓝 ω) := by
        rw [hL_coe] at hsub
        refine EReal.tendsto_coe.mp (hsub.congr' ?_)
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        exact erealLog_div_of_pos (hpos _ (mul_pos hn_pos ht))
      have hr_eq : r = Real.exp (t * ω) := tendsto_nhds_unique hlim
        (((Real.continuous_exp.tendsto (t * ω)).comp (hreal_lim.const_mul t)).congr'
          (hr_exp.mono fun _ h ↦ h.symm))
      exact ⟨⟨fun hr0 ↦ absurd (hr_eq.symm.trans hr0) (Real.exp_ne_zero _),
        fun hbot ↦ absurd hbot hL_ne_bot⟩, fun _ ↦ hr_eq,
        by rw [hr_eq, erealLog_exp, ← EReal.coe_div, mul_div_cancel_left₀ ω ht.ne', hL_coe]⟩

/-- **Fekete's submultiplicative exponential-abscissa theorem in `EReal`**: for any nonnegative
submultiplicative function `α : ℝ → ℝ` on `[0, ∞)` admitting an exponential upper bound
`α t ≤ M₀ * exp(ω₀ * t)`, the infimum `L` of all exponential growth exponents `ω ∈ ℝ` satisfies
`L < ⊤`, equals `⨅ t : {t : ℝ // 0 < t}, erealLog (α t.1) / t.1`, and is the limit of
`erealLog (α t) / t` in `EReal` as `t → +∞`. -/
theorem iInf_erealLog_div_and_tendsto_of_submultiplicative {α : ℝ → ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hsubmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → α (s + t) ≤ α s * α t)
    (hbdd : ∃ M ω : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → α t ≤ M * Real.exp (ω * t)) :
    let L : EReal :=
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → α t ≤ M * Real.exp (ω * t)})
    L < ⊤ ∧
    L = (⨅ t : {t : ℝ // 0 < t}, erealLog (α t.1) / (t.1 : EReal)) ∧
    Tendsto (fun t : ℝ ↦ erealLog (α t) / (t : EReal)) atTop (𝓝 L) := by
  have h := fekete_submultiplicative_summary hnonneg hsubmul hbdd
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ERealLogAndFekete

/-! ### 2. Calkin Semigroup Homomorphism and Compact-Difference Invariance -/

section CalkinAndCompactDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Calkin quotient homomorphism sends `T.op 0` to `1`. -/
theorem calkinMk_c0Semigroup_op_zero (T : OperatorSemigroup.C0Semigroup ℂ E) :
    calkinMk ℂ E (T.op 0) = 1 := by
  rw [T.op_zero]
  exact map_one (calkinMk ℂ E)

/-- Multiplicativity of the Calkin projection along nonnegative semigroup times:
`calkinMk ℂ E (T.op (s + t)) = calkinMk ℂ E (T.op s) * calkinMk ℂ E (T.op t)`. -/
theorem calkinMk_c0Semigroup_op_add (T : OperatorSemigroup.C0Semigroup ℂ E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    calkinMk ℂ E (T.op (s + t)) = calkinMk ℂ E (T.op s) * calkinMk ℂ E (T.op t) := by
  rw [T.op_add hs ht]
  exact map_mul (calkinMk ℂ E) (T.op s) (T.op t)

/-- The `ℝ≥0∞`-valued essential spectral radius equals `⨆ μ ∈ essentialSpectrum ℂ A, ‖μ‖₊`. -/
theorem essentialSpectralRadius_eq_biSup_essentialSpectrum [CompleteSpace E] (A : E →L[ℂ] E) :
    A.essentialSpectralRadius = ⨆ μ ∈ essentialSpectrum ℂ A, (‖μ‖₊ : ℝ≥0∞) := by
  rw [essentialSpectralRadius_def, essentialSpectrum_eq_spectrum_calkinMk,
    spectralRadius_eq_of_unital]

/-- Invariance of `essentialSpectrum` when `A - B` is compact. -/
theorem essentialSpectrum_eq_of_isCompactOperator_sub [CompleteSpace E] {A B : E →L[ℂ] E}
    (hAB : IsCompactOperator (A - B)) :
    essentialSpectrum ℂ A = essentialSpectrum ℂ B := by
  have heq : A = B + (A - B) := by abel
  simpa only [← heq] using essentialSpectrum_add_of_isCompactOperator B hAB

/-- Invariance of `weylSpectrum` when `A - B` is compact. -/
theorem weylSpectrum_eq_of_isCompactOperator_sub [CompleteSpace E] {A B : E →L[ℂ] E}
    (hAB : IsCompactOperator (A - B)) :
    weylSpectrum ℂ A = weylSpectrum ℂ B := by
  have heq : A = B + (A - B) := by abel
  simpa only [← heq] using weylSpectrum_add_of_isCompactOperator B hAB

/-- Invariance of `essentialNorm` when `A - B` is compact. -/
theorem essentialNorm_eq_of_isCompactOperator_sub {A B : E →L[ℂ] E}
    (hAB : IsCompactOperator (A - B)) :
    A.essentialNorm = B.essentialNorm := by
  have heq : A = B + (A - B) := by abel
  simpa only [← heq] using essentialNorm_add_of_isCompactOperator B hAB

/-- Invariance of `essentialSpectralRadiusReal` when `A - B` is compact. -/
theorem essentialSpectralRadiusReal_eq_of_isCompactOperator_sub {A B : E →L[ℂ] E}
    (hAB : IsCompactOperator (A - B)) :
    A.essentialSpectralRadiusReal = B.essentialSpectralRadiusReal := by
  have heq : A = B + (A - B) := by abel
  simpa only [← heq] using essentialSpectralRadiusReal_add_of_isCompactOperator B hAB

/-- Invariance of `essentialSpectralRadius` when `A - B` is compact. -/
theorem essentialSpectralRadius_eq_of_isCompactOperator_sub [CompleteSpace E] {A B : E →L[ℂ] E}
    (hAB : IsCompactOperator (A - B)) :
    A.essentialSpectralRadius = B.essentialSpectralRadius := by
  rw [essentialSpectralRadius_eq_ofReal, essentialSpectralRadius_eq_ofReal,
    essentialSpectralRadiusReal_eq_of_isCompactOperator_sub hAB]

end CalkinAndCompactDifference

/-! ### 3. Essential Growth Bound and Exponential Spectral-Radius Relations -/

section EssentialGrowthBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `T` has essential growth bound `(M, ω)` if `(T.op t).essentialNorm ≤ M * Real.exp (ω * t)`
for all `t ≥ 0`. -/
def HasEssentialGrowthBound (T : OperatorSemigroup.C0Semigroup ℂ E) (M ω : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (T.op t).essentialNorm ≤ M * Real.exp (ω * t)

/-- Logical unfolding of `HasEssentialGrowthBound`. -/
theorem hasEssentialGrowthBound_iff (T : OperatorSemigroup.C0Semigroup ℂ E) (M ω : ℝ) :
    HasEssentialGrowthBound T M ω ↔
      ∀ t : ℝ, 0 ≤ t → (T.op t).essentialNorm ≤ M * Real.exp (ω * t) := by
  rw [HasEssentialGrowthBound]

/-- Monotonicity of `HasEssentialGrowthBound` in both `M` and `ω`. -/
theorem HasEssentialGrowthBound.mono {T : OperatorSemigroup.C0Semigroup ℂ E}
    {M ω M' ω' : ℝ} (hb : HasEssentialGrowthBound T M ω) (hM : M ≤ M') (hω : ω ≤ ω') :
    HasEssentialGrowthBound T M' ω' := by
  rw [hasEssentialGrowthBound_iff] at hb ⊢
  intro t ht
  have hM0 : 0 ≤ M := by
    have h0 := hb 0 le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (essentialNorm_nonneg _) h0
  exact (hb t ht).trans
    (mul_le_mul hM (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω ht))
      (Real.exp_nonneg _) (hM0.trans hM))

/-- Every uniform exponential growth bound `T.HasGrowthBound M ω` implies the corresponding
essential growth bound `HasEssentialGrowthBound T M ω`. -/
theorem HasEssentialGrowthBound.of_hasGrowthBound {T : OperatorSemigroup.C0Semigroup ℂ E}
    {M ω : ℝ} (hb : T.HasGrowthBound M ω) :
    HasEssentialGrowthBound T M ω := by
  rw [hasEssentialGrowthBound_iff]
  exact fun t ht ↦ (essentialNorm_le_opNorm (T.op t)).trans (hb.norm_op_le ht)

/-- The essential growth bound `ω_ess(T) ∈ [-∞, +∞]` of a complex `C₀`-semigroup `T`, defined as
the infimum of all exponential essential growth exponents `ω ∈ ℝ`. -/
def essentialGrowthBound (T : OperatorSemigroup.C0Semigroup ℂ E) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, HasEssentialGrowthBound T M ω})

/-- Any essential growth bound `(M, ω)` upper-bounds `essentialGrowthBound T`. -/
theorem essentialGrowthBound_le_of_hasEssentialGrowthBound
    {T : OperatorSemigroup.C0Semigroup ℂ E} {M ω : ℝ} (hb : HasEssentialGrowthBound T M ω) :
    essentialGrowthBound T ≤ (ω : EReal) := by
  rw [essentialGrowthBound]
  exact sInf_le ⟨ω, ⟨M, hb⟩, rfl⟩

/-- If `essentialGrowthBound T < ω`, then there exists `M : ℝ` such that
`HasEssentialGrowthBound T M ω`. -/
theorem exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt
    {T : OperatorSemigroup.C0Semigroup ℂ E} {ω : ℝ} (h : essentialGrowthBound T < (ω : EReal)) :
    ∃ M : ℝ, HasEssentialGrowthBound T M ω := by
  rw [essentialGrowthBound, sInf_lt_iff] at h
  obtain ⟨_, ⟨ω', ⟨M, hb⟩, rfl⟩, hlt⟩ := h
  exact ⟨M, hb.mono le_rfl (EReal.coe_lt_coe_iff.mp hlt).le⟩

/-- The essential growth bound never exceeds the uniform growth bound:
`essentialGrowthBound T ≤ T.toStronglyContinuousSemigroup.growthBound`. -/
theorem essentialGrowthBound_le_growthBound (T : OperatorSemigroup.C0Semigroup ℂ E) :
    essentialGrowthBound T ≤ T.toStronglyContinuousSemigroup.growthBound := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  exact essentialGrowthBound_le_of_hasEssentialGrowthBound
    (HasEssentialGrowthBound.of_hasGrowthBound
      ((hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hb.one_le).mpr hb))

/-- On a Banach space `E`, every `C₀`-semigroup has `essentialGrowthBound T < ⊤`. -/
theorem essentialGrowthBound_lt_top [CompleteSpace E] (T : OperatorSemigroup.C0Semigroup ℂ E) :
    essentialGrowthBound T < ⊤ :=
  lt_of_le_of_lt (essentialGrowthBound_le_growthBound T)
    T.toStronglyContinuousSemigroup.growthBound_lt_top

/-- Rescaling `T` by `a : ℝ` shifts `essentialGrowthBound` by `-a`. -/
theorem essentialGrowthBound_rescale (T : OperatorSemigroup.C0Semigroup ℂ E) (a : ℝ) :
    essentialGrowthBound (T.rescale a) = essentialGrowthBound T - (a : EReal) := by
  have hnorm : ∀ t : ℝ, ((T.rescale a).op t).essentialNorm =
      Real.exp (-(a * t)) * (T.op t).essentialNorm := fun t ↦ by
    rw [OperatorSemigroup.C0Semigroup.rescale_op, essentialNorm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.exp_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))]
    refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    have hb_res : HasEssentialGrowthBound (T.rescale a) M (ω - a) := fun t ht ↦ by
      rw [hnorm t]
      calc
        Real.exp (-(a * t)) * (T.op t).essentialNorm ≤
            Real.exp (-(a * t)) * (M * Real.exp (ω * t)) :=
          mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_nonneg _)
        _ = M * Real.exp ((ω - a) * t) := by
          rw [show (ω - a) * t = -(a * t) + ω * t by ring, Real.exp_add]; ring
    exact (add_le_add (essentialGrowthBound_le_of_hasEssentialGrowthBound hb_res)
      le_rfl).trans_eq (by rw [← EReal.coe_add, sub_add_cancel])
  · refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    refine EReal.sub_le_of_le_add ?_
    have hb_T : HasEssentialGrowthBound T M (ω + a) := fun t ht ↦ by
      have h1 := hb t ht
      rw [hnorm t] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (a * t))
      have hL : Real.exp (a * t) * (Real.exp (-(a * t)) * (T.op t).essentialNorm) =
          (T.op t).essentialNorm := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have hR : Real.exp (a * t) * (M * Real.exp (ω * t)) = M * Real.exp ((ω + a) * t) := by
        rw [show (ω + a) * t = a * t + ω * t by ring, Real.exp_add]; ring
      rwa [hL, hR] at h2
    have hle := essentialGrowthBound_le_of_hasEssentialGrowthBound hb_T
    rwa [EReal.coe_add] at hle

/-- Phase shifting `T` by `b : ℝ` preserves `essentialGrowthBound`. -/
theorem essentialGrowthBound_phaseShift (T : OperatorSemigroup.C0Semigroup ℂ E) (b : ℝ) :
    essentialGrowthBound (T.phaseShift b) = essentialGrowthBound T := by
  have hnorm : ∀ t : ℝ, ((T.phaseShift b).op t).essentialNorm = (T.op t).essentialNorm := fun t ↦ by
    rw [OperatorSemigroup.C0Semigroup.phaseShift_op, essentialNorm_smul, ← Complex.exp_eq_exp_ℂ]
    change ‖Complex.exp (Complex.ofReal (-(b * t)) * Complex.I)‖ * (T.op t).essentialNorm = _
    rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [essentialGrowthBound, HasEssentialGrowthBound, hnorm]

/-- If `T.op t₀` is compact for some `t₀ > 0`, then `essentialGrowthBound T = ⊥`. -/
theorem essentialGrowthBound_eq_bot_of_isCompactOperator [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcomp : IsCompactOperator (T.op t₀)) :
    essentialGrowthBound T = ⊥ := by
  obtain ⟨M₀, ω₀, _, hb₀⟩ := T.exists_growthBound
  have hsum := fekete_submultiplicative_summary
    (α := fun t ↦ (T.op t).essentialNorm)
    (fun t _ ↦ essentialNorm_nonneg _)
    (fun s t hs ht ↦ by rw [T.op_add hs ht]; exact essentialNorm_comp_le_mul (T.op s) (T.op t))
    ⟨M₀, ω₀, by linarith, fun t ht ↦ (essentialNorm_le_opNorm _).trans (hb₀.norm_op_le ht)⟩
  rw [show essentialGrowthBound T =
      ⨅ t : {t : ℝ // 0 < t}, erealLog (T.op t.1).essentialNorm / (t.1 : EReal) from hsum.2.1]
  refine le_antisymm ?_ bot_le
  exact (iInf_le (fun t : {t : ℝ // 0 < t} ↦ erealLog (T.op t.1).essentialNorm / (t.1 : EReal))
    ⟨t₀, ht₀⟩).trans_eq
    (by rw [essentialNorm_eq_zero_of_isCompactOperator hcomp, erealLog_zero,
      ereal_bot_div_coe_pos ht₀])

/-- Fekete subadditivity and exact exponential relation between `essentialGrowthBound T` and
`(T.op t).essentialSpectralRadiusReal` (`r_ess(T(t)) = exp(t * ω_ess(T))` for `t > 0`). -/
theorem essentialGrowthBound_from_essentialSpectralRadius [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) :
    (essentialGrowthBound T =
        ⨅ t : {t : ℝ // 0 < t}, erealLog ‖calkinMk ℂ E (T.op t.1)‖ / (t.1 : EReal)) ∧
    Tendsto (fun t : ℝ ↦ erealLog ‖calkinMk ℂ E (T.op t)‖ / (t : EReal)) atTop
      (𝓝 (essentialGrowthBound T)) ∧
    (∀ {t : ℝ}, 0 < t →
      ((T.op t).essentialSpectralRadiusReal = 0 ↔ essentialGrowthBound T = ⊥) ∧
      (essentialGrowthBound T ≠ ⊥ →
        (T.op t).essentialSpectralRadiusReal =
          Real.exp (t * (essentialGrowthBound T).toReal)) ∧
      erealLog (T.op t).essentialSpectralRadiusReal / (t : EReal) = essentialGrowthBound T ∧
      (T.op t).essentialSpectralRadius =
        if essentialGrowthBound T = ⊥ then 0
        else ENNReal.ofReal (Real.exp (t * (essentialGrowthBound T).toReal))) := by
  obtain ⟨M₀, ω₀, _, hb₀⟩ := T.exists_growthBound
  have hsum := fekete_submultiplicative_summary
    (α := fun t ↦ (T.op t).essentialNorm)
    (fun t _ ↦ essentialNorm_nonneg _)
    (fun s t hs ht ↦ by rw [T.op_add hs ht]; exact essentialNorm_comp_le_mul (T.op s) (T.op t))
    ⟨M₀, ω₀, by linarith, fun t ht ↦ (essentialNorm_le_opNorm _).trans (hb₀.norm_op_le ht)⟩
  have hdef : essentialGrowthBound T =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → (T.op t).essentialNorm ≤ M * Real.exp (ω * t)}) := by
    rw [essentialGrowthBound]; simp only [hasEssentialGrowthBound_iff]
  rw [← hdef] at hsum
  simp only [norm_calkinMk]
  refine ⟨hsum.2.1, hsum.2.2.1, fun {t} ht ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ (T.op ((n : ℝ) * t)).essentialNorm ^ (1 / (n : ℝ)))
      atTop (𝓝 (T.op t).essentialSpectralRadiusReal) :=
    (tendsto_essentialNorm_pow_rpow_one_div (T.op t)).congr fun n ↦ by
      rw [T.op_natCast_mul n ht.le]
  obtain ⟨h0, hexp, hlog⟩ := hsum.2.2.2 ht (essentialSpectralRadiusReal_nonneg (T.op t)) hlim
  refine ⟨h0, hexp, hlog, ?_⟩
  rw [essentialSpectralRadius_eq_ofReal]
  split_ifs with hbot
  · rw [h0.mpr hbot, ENNReal.ofReal_zero]
  · rw [hexp hbot]

/-- Parallel Fekete subadditivity and Hille–Phillips spectral-radius formula for the uniform
growth bound `T.toStronglyContinuousSemigroup.growthBound`:
`t⁻¹ erealLog ‖T(t)‖ → ω_0(T)` and `r(T(t)) = exp(t * ω_0(T))` for all `t > 0`. -/
theorem growthBound_from_spectralRadius [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) :
    (T.toStronglyContinuousSemigroup.growthBound =
        ⨅ t : {t : ℝ // 0 < t}, erealLog ‖T.op t.1‖ / (t.1 : EReal)) ∧
    Tendsto (fun t : ℝ ↦ erealLog ‖T.op t‖ / (t : EReal)) atTop
      (𝓝 T.toStronglyContinuousSemigroup.growthBound) ∧
    (∀ {t : ℝ}, 0 < t →
      (gelfandRadius (T.op t) = 0 ↔ T.toStronglyContinuousSemigroup.growthBound = ⊥) ∧
      (T.toStronglyContinuousSemigroup.growthBound ≠ ⊥ →
        gelfandRadius (T.op t) =
          Real.exp (t * T.toStronglyContinuousSemigroup.growthBound.toReal)) ∧
      erealLog (gelfandRadius (T.op t)) / (t : EReal) =
        T.toStronglyContinuousSemigroup.growthBound ∧
      spectralRadius ℂ (T.op t) =
        if T.toStronglyContinuousSemigroup.growthBound = ⊥ then 0
        else ENNReal.ofReal
          (Real.exp (t * T.toStronglyContinuousSemigroup.growthBound.toReal))) := by
  obtain ⟨M₀, ω₁, _, hb₀⟩ := T.exists_growthBound
  have hsum := fekete_submultiplicative_summary
    (α := fun t ↦ ‖T.op t‖)
    (fun t _ ↦ norm_nonneg _)
    (fun s t hs ht ↦ T.norm_op_add_le hs ht)
    ⟨M₀, ω₁, by linarith, fun t ht ↦ hb₀.norm_op_le ht⟩
  have hω_eq : T.toStronglyContinuousSemigroup.growthBound =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (ω * t)}) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.growthBound_def]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ω, ⟨M, hb⟩, rfl⟩
      have hb' := (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hb.one_le).mpr hb
      exact ⟨ω, ⟨M, (OperatorSemigroup.C0Semigroup.hasGrowthBound_iff T M ω).mp hb'⟩, rfl⟩
    · rintro ⟨ω, ⟨M, hb⟩, rfl⟩
      have hb' : T.HasGrowthBound (max M 1) ω :=
        ((OperatorSemigroup.C0Semigroup.hasGrowthBound_iff T M ω).mpr hb).mono
          (le_max_left M 1) le_rfl
      exact ⟨ω, ⟨max M 1,
        (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T
          (le_max_right M 1)).mp hb'⟩, rfl⟩
  rw [← hω_eq] at hsum
  refine ⟨hsum.2.1, hsum.2.2.1, fun {t} ht ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ‖T.op ((n : ℝ) * t)‖ ^ (1 / (n : ℝ)))
      atTop (𝓝 (gelfandRadius (T.op t))) :=
    (tendsto_gelfandRadius (T.op t)).congr fun n ↦ by rw [T.op_natCast_mul n ht.le, one_div]
  obtain ⟨h0, hexp, hlog⟩ := hsum.2.2.2 ht (gelfandRadius_nonneg (T.op t)) hlim
  refine ⟨h0, hexp, hlog, ?_⟩
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  split_ifs with hbot
  · rw [h0.mpr hbot, ENNReal.ofReal_zero]
  · rw [hexp hbot]

end EssentialGrowthBound

/-! ### 4. Compactness of Duhamel Differences and Compact-Perturbation Invariance of `ω_ess` -/

section CompactPerturbationInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If `B : E →L[ℂ] E` is compact and `T_B` satisfies Duhamel's variation-of-constants equation
`T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t` for `t ≥ 0`, then
`T_B.op t - T₀.op t` is a compact operator for every `t ≥ 0`. -/
theorem isCompactOperator_sub_of_duhamel_compact
    (T₀ T_B : OperatorSemigroup.C0Semigroup ℂ E) {B : E →L[ℂ] E} (hB : IsCompactOperator B)
    (hdu : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    IsCompactOperator (T_B.op t - T₀.op t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [T_B.op_zero, T₀.op_zero, sub_self]
    exact isCompactOperator_zero
  · change IsCompactOperator (T_B.op t - T₀.op t).toLinearMap
    rw [isCompactOperator_iff_image_closedBall_subset_compact (T_B.op t - T₀.op t).toLinearMap
      zero_lt_one]
    obtain ⟨M_B, ω_B, _, hbB⟩ := T_B.exists_growthBound
    let R : ℝ := M_B * Real.exp (max ω_B 0 * t) + 1
    have hR : 0 < R := by positivity
    obtain ⟨K, hK_comp, hK_sub⟩ :=
      (isCompactOperator_iff_image_closedBall_subset_compact B.toLinearMap hR).mp hB
    let Φ : ℝ × E → E := fun p ↦ T₀.op (t - p.1) p.2
    have hΦ_cont : ContinuousOn Φ (Icc 0 t ×ˢ K) :=
      T₀.continuousOn_apply.comp
        ((continuous_const.sub continuous_fst).continuousOn.prodMk continuous_snd.continuousOn)
        (fun ⟨_, _⟩ ⟨⟨_, hst⟩, _⟩ ↦ ⟨sub_nonneg.mpr hst, trivial⟩)
    have hK'_comp : IsCompact (Φ '' (Icc 0 t ×ˢ K)) :=
      (isCompact_Icc.prod hK_comp).image_of_continuousOn hΦ_cont
    let C : Set E := closure (convexHull ℝ (Φ '' (Icc 0 t ×ˢ K)))
    have hC_comp : IsCompact C := by
      rw [isCompact_iff_totallyBounded_isComplete]
      exact ⟨hK'_comp.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
    refine ⟨(fun y : E ↦ t • y) '' C, hC_comp.image (continuous_const.smul continuous_id), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hdiff_eq : (T_B.op t - T₀.op t) x =
        ∫ s in (0 : ℝ)..t, T₀.op (t - s) (B (T_B.op s x)) := by
      have h1 := hdu x ht_pos.le
      rw [OperatorSemigroup.C0Semigroup.mildSolution_apply] at h1
      change T_B.op t x - T₀.op t x = _
      rw [h1, add_sub_cancel_left]
    have hf_cont : ContinuousOn (fun s ↦ B (T_B.op s x)) (Icc 0 t) :=
      B.continuous.comp_continuousOn ((T_B.continuousOn_orbit x).mono fun _ hs ↦ hs.1)
    have hg_cont : ContinuousOn (fun s ↦ T₀.op (t - s) (B (T_B.op s x))) (Icc 0 t) :=
      T₀.continuousOn_convolution_integrand hf_cont ⟨ht_pos.le, le_rfl⟩
    have hg_int : IntegrableOn (fun s ↦ T₀.op (t - s) (B (T_B.op s x))) (Ioc 0 t) volume :=
      hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hg_mem : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        T₀.op (t - s) (B (T_B.op s x)) ∈ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hTB_norm : ‖T_B.op s x‖ ≤ R := by
        calc
          ‖T_B.op s x‖ ≤ ‖T_B.op s‖ * ‖x‖ := le_opNorm _ _
          _ ≤ M_B * Real.exp (max ω_B 0 * t) * 1 :=
            mul_le_mul (hbB.norm_op_le_on_Icc hs.1.le hs.2) hx_norm (norm_nonneg _)
              (by positivity)
          _ ≤ R := by dsimp only [R]; linarith
      have hB_mem : B (T_B.op s x) ∈ K :=
        hK_sub ⟨T_B.op s x, by simpa [Metric.mem_closedBall, dist_zero_right] using hTB_norm, rfl⟩
      exact subset_closure (subset_convexHull ℝ _
        ⟨(s, B (T_B.op s x)), ⟨⟨hs.1.le, hs.2⟩, hB_mem⟩, rfl⟩)
    have hvol0 : volume (Ioc 0 t) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have hvol_top : volume (Ioc 0 t) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have havg_mem : (⨍ s in Ioc 0 t, T₀.op (t - s) (B (T_B.op s x))) ∈ C :=
      (convex_convexHull ℝ _).closure.set_average_mem isClosed_closure hvol0 hvol_top hg_mem hg_int
    refine ⟨⨍ s in Ioc 0 t, T₀.op (t - s) (B (T_B.op s x)), havg_mem, ?_⟩
    change t • (⨍ s in Ioc 0 t, T₀.op (t - s) (B (T_B.op s x))) = (T_B.op t - T₀.op t) x
    rw [hdiff_eq, intervalIntegral.integral_of_le ht_pos.le, setAverage_eq,
      Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le,
      smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- If `T₁, T₂ : C0Semigroup ℂ E` have compact difference `IsCompactOperator (T₁.op t₀ - T₂.op t₀)`
at a single positive time `t₀ > 0`, then `essentialGrowthBound T₁ = essentialGrowthBound T₂`. -/
theorem essentialGrowthBound_eq_of_isCompactOperator_sub
    (T₁ T₂ : OperatorSemigroup.C0Semigroup ℂ E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcomp : IsCompactOperator (T₁.op t₀ - T₂.op t₀)) :
    essentialGrowthBound T₁ = essentialGrowthBound T₂ := by
  have h1 := ((essentialGrowthBound_from_essentialSpectralRadius T₁).2.2 ht₀).2.2.1
  have h2 := ((essentialGrowthBound_from_essentialSpectralRadius T₂).2.2 ht₀).2.2.1
  rw [← h1, ← h2, essentialSpectralRadiusReal_eq_of_isCompactOperator_sub hcomp]

/-- Compact bounded generator perturbation of a complex `C₀`-semigroup preserves
`essentialGrowthBound` and yields compact differences `T_B.op t - T₀.op t` for all `t ≥ 0`. -/
theorem exists_c0Semigroup_compactPerturbation_essentialGrowthBound
    (T₀ : OperatorSemigroup.C0Semigroup ℂ E) {M ω : ℝ} (hM : 1 ≤ M)
    (hb : T₀.HasGrowthBound M ω) {B : E →L[ℂ] E} (hB : IsCompactOperator B) :
    ∃ T_B : OperatorSemigroup.C0Semigroup ℂ E,
      T_B.generatorPMap = (B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap ∧
      T_B.HasGrowthBound M (ω + M * ‖B‖) ∧
      (∀ t : ℝ, 0 ≤ t → IsCompactOperator (T_B.op t - T₀.op t)) ∧
      essentialGrowthBound T_B = essentialGrowthBound T₀ := by
  obtain ⟨T_B, hgen, hhb, hdu⟩ := exists_complex_c0Semigroup_boundedPerturbation T₀ hM hb B
  have hcomp : ∀ t : ℝ, 0 ≤ t → IsCompactOperator (T_B.op t - T₀.op t) :=
    fun t ht ↦ isCompactOperator_sub_of_duhamel_compact T₀ T_B hB hdu ht
  exact ⟨T_B, hgen, hhb, hcomp,
    essentialGrowthBound_eq_of_isCompactOperator_sub T_B T₀ zero_lt_one (hcomp 1 zero_le_one)⟩

end CompactPerturbationInvariance

/-! ### 5. Spectral-Radius Criteria `ω_0 = max(ω_ess, s_disc)` and `ω_0 = max(ω_ess, s(A))` -/

section SpectralRadiusCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The outside-essential discrete spectral growth abscissa of `T` at time `t > 0`, defined as
`⨆ μ ∈ spectrum ℂ (T.op t) \ essentialSpectrum ℂ (T.op t), erealLog ‖μ‖ / t`. -/
def discreteSpectralAbscissaAt (T : OperatorSemigroup.C0Semigroup ℂ E) (t : ℝ) : EReal :=
  ⨆ μ ∈ spectrum ℂ (T.op t) \ essentialSpectrum ℂ (T.op t), erealLog ‖μ‖ / (t : EReal)

/-- Every boundary point of the spectrum outside the essential spectrum is an eigenvalue. -/
theorem hasEigenvalue_of_mem_frontier_spectrum_diff_essentialSpectrum [CompleteSpace E]
    (A : E →L[ℂ] E) {μ : ℂ} (hfront : μ ∈ frontier (spectrum ℂ A))
    (hnot_ess : μ ∉ essentialSpectrum ℂ A) :
    Module.End.HasEigenvalue (A : Module.End ℂ E) μ := by
  have hfred : (A - μ • (1 : E →L[ℂ] E)).IsFredholm := by
    rwa [mem_essentialSpectrum_iff, not_not] at hnot_ess
  have hap : μ ∈ A.approximatePointSpectrum :=
    frontier_spectrum_subset_approximatePointSpectrum A hfront
  rw [mem_approximatePointSpectrum_iff] at hap
  obtain ⟨x, hx_norm, hx_tend⟩ := hap
  have hnot_inj : ¬ Function.Injective (A - μ • (1 : E →L[ℂ] E)) := by
    intro hinj
    have hce : Topology.IsClosedEmbedding (A - μ • (1 : E →L[ℂ] E)) :=
      ((Function.Injective.isFredholm_iff _ hinj).mp hfred).1
    have hx_tend' : Tendsto ((A - μ • (1 : E →L[ℂ] E)) ∘ x) atTop
        (𝓝 ((A - μ • (1 : E →L[ℂ] E)) 0)) := by
      simpa [Function.comp_def, map_zero, sub_apply, smul_apply, one_apply_eq_self] using hx_tend
    have hx0 : Tendsto x atTop (𝓝 0) := hce.isInducing.tendsto_nhds_iff.mpr hx_tend'
    have hnorm0 : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 (0 : ℝ)) := by simpa using hx0.norm
    have hnorm1 : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr fun n ↦ (hx_norm n).symm
    exact zero_ne_one (tendsto_nhds_unique hnorm0 hnorm1)
  have hker_ne : LinearMap.ker (A - μ • (1 : E →L[ℂ] E)).toLinearMap ≠ ⊥ := fun hbot ↦
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  rw [Submodule.ne_bot_iff] at hker_ne
  obtain ⟨v, hv_ker, hv_ne⟩ := hker_ne
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨v, ?_, hv_ne⟩
  rw [Module.End.mem_eigenspace_iff]
  have hv0 : A v - μ • v = 0 := by
    simpa [LinearMap.mem_ker, sub_apply, smul_apply, one_apply_eq_self] using hv_ker
  exact sub_eq_zero.mp hv0

/-- **Point Spectrum Mapping Theorem for complex `C₀`-semigroups** (Engel–Nagel Theorem IV.3.7):
if `t₀ > 0`, `μ ≠ 0`, and `v ≠ 0` satisfy `T.op t₀ v = μ • v`, then there exist `lam : ℂ` and
`w : T.genDomain` with `(w : E) ≠ 0`, `T.generator w = lam • (w : E)`, and
`Complex.exp (t₀ * lam) = μ`. -/
theorem exists_eigenvalue_generator_of_eigenvalue_op [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {μ : ℂ} (hμ : μ ≠ 0) {v : E} (hv : v ≠ 0) (heig : T.op t₀ v = μ • v) :
    ∃ (lam : ℂ) (w : T.genDomain),
      (w : E) ≠ 0 ∧ T.generator w = lam • (w : E) ∧ Complex.exp ((t₀ : ℂ) * lam) = μ := by
  let lam₀ : ℂ := Complex.log μ / (t₀ : ℂ)
  have ht₀C : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hexp_lam₀ : Complex.exp ((t₀ : ℂ) * lam₀) = μ := by
    dsimp only [lam₀]; rw [mul_div_cancel₀ _ ht₀C]; exact Complex.exp_log hμ
  let S : OperatorSemigroup.C0Semigroup ℂ E := (T.rescale lam₀.re).phaseShift lam₀.im
  have hS_op : ∀ t : ℝ, S.op t = Complex.exp (-((t : ℂ) * lam₀)) • T.op t := by
    intro t
    dsimp only [S]
    rw [OperatorSemigroup.C0Semigroup.phaseShift_op, OperatorSemigroup.C0Semigroup.rescale_op,
      smul_smul]
    congr 1
    rw [← Complex.exp_eq_exp_ℂ]
    change Complex.exp (Complex.ofReal (-(lam₀.im * t)) * Complex.I) *
        Complex.ofReal (Real.exp (-(lam₀.re * t))) = Complex.exp (-((t : ℂ) * lam₀))
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hsplit : lam₀ = (lam₀.re : ℂ) + (lam₀.im : ℂ) * Complex.I := (Complex.re_add_im lam₀).symm
    conv_rhs => rw [hsplit]
    push_cast; ring
  have hS_t₀ : S.op t₀ v = v := by
    rw [hS_op t₀, smul_apply, heig, smul_smul, Complex.exp_neg, hexp_lam₀,
      inv_mul_cancel₀ hμ, one_smul]
  let instPosPeriod : Fact (0 < t₀) := ⟨ht₀⟩
  let Ffun : AddCircle t₀ → E := AddCircle.liftIco t₀ 0 (fun s ↦ S.op s v)
  have hF_cont : Continuous Ffun :=
    AddCircle.liftIco_zero_continuous (by rw [S.op_zero_apply, hS_t₀])
      ((S.continuousOn_orbit v).mono fun _ hs ↦ hs.1)
  have hcoe_nat_mul : ∀ (n : ℕ), (((n : ℝ) * t₀ : ℝ) : AddCircle t₀) = 0 := fun n ↦ by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
  have hF_coe : ∀ s : ℝ, 0 ≤ s → Ffun (s : AddCircle t₀) = S.op s v := by
    have hper : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → S.op (r + (n : ℝ) * t₀) v = S.op r v := by
      intro n
      induction n with
      | zero => intro r _; simp
      | succ n ih =>
        intro r hr
        rw [show r + ((n + 1 : ℕ) : ℝ) * t₀ = (r + (n : ℝ) * t₀) + t₀ by push_cast; ring,
          S.op_add_apply (by positivity) ht₀.le, hS_t₀, ih hr]
    intro s hs
    let n : ℕ := Nat.floor (s / t₀)
    let r : ℝ := s - (n : ℝ) * t₀
    have hr0 : 0 ≤ r := by
      dsimp only [r, n]
      linarith [(le_div_iff₀ ht₀).mp (Nat.floor_le (show (0 : ℝ) ≤ s / t₀ by positivity))]
    have hrt : r < t₀ := by
      dsimp only [r, n]
      linarith [(div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one (s / t₀))]
    have hs_eq : s = r + (n : ℝ) * t₀ := by dsimp only [r]; ring
    have hcoe_eq : (s : AddCircle t₀) = (r : AddCircle t₀) := by
      rw [hs_eq, QuotientAddGroup.mk_add, hcoe_nat_mul n, add_zero]
    rw [hcoe_eq]
    dsimp only [Ffun]
    rw [AddCircle.liftIco_zero_coe_apply ⟨hr0, hrt⟩, hs_eq, hper n hr0]
  have hF_int : Integrable Ffun (AddCircle.haarAddCircle (T := t₀)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hex_k : ∃ k : ℤ, fourierCoeff Ffun k ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨φ, _, hφv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
    let g : C(AddCircle t₀, ℂ) := ⟨fun u ↦ φ (Ffun u), φ.continuous.comp hF_cont⟩
    have hg0 : ∀ k : ℤ, fourierCoeff (⇑g) k = 0 := fun k ↦ by
      simpa [g, Function.comp_def, hall k] using φ.fourierCoeff_comp hF_int k
    have hg_zero : g = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero g hg0
    have h0 : g (0 : AddCircle t₀) = 0 := by rw [hg_zero]; rfl
    have h0' : g (0 : AddCircle t₀) = φ v := by
      change φ (Ffun ((0 : ℝ) : AddCircle t₀)) = φ v
      rw [hF_coe 0 le_rfl, S.op_zero_apply]
    rw [h0', hφv] at h0
    exact (norm_ne_zero_iff.mpr hv) (Complex.ofReal_eq_zero.mp h0)
  obtain ⟨k, hxk_ne⟩ := hex_k
  let w : E := fourierCoeff Ffun k
  have hSw : ∀ {t : ℝ}, 0 ≤ t → S.op t w = fourier (T := t₀) k (t : AddCircle t₀) • w := by
    intro t ht
    have hcomp := (S.op t).fourierCoeff_comp hF_int k
    have hshift : (S.op t) ∘ Ffun = fun u : AddCircle t₀ ↦ Ffun (u + (t : AddCircle t₀)) := by
      ext u
      induction u using QuotientAddGroup.induction_on with
      | H r =>
        let m : ℕ := Nat.ceil (max (-r) 0 / t₀)
        let r' : ℝ := r + (m : ℝ) * t₀
        have hr' : 0 ≤ r' := by
          dsimp only [r', m]
          linarith [(div_le_iff₀ ht₀).mp (Nat.le_ceil (max (-r) 0 / t₀)), le_max_left (-r) 0]
        have hr_eq : (r : AddCircle t₀) = (r' : AddCircle t₀) := by
          dsimp only [r']; rw [QuotientAddGroup.mk_add, hcoe_nat_mul m, add_zero]
        rw [Function.comp_apply, hr_eq, hF_coe r' hr', ← QuotientAddGroup.mk_add,
          hF_coe (r' + t) (add_nonneg hr' ht), add_comm r' t, S.op_add_apply ht hr']
    rw [show S.op t w = fourierCoeff ((S.op t) ∘ Ffun) k from hcomp.symm, hshift]
    dsimp only [w]
    rw [fourierCoeff_eq_intervalIntegral (fun u ↦ Ffun (u + (t : AddCircle t₀))) k 0,
      fourierCoeff_eq_intervalIntegral Ffun k t]
    have hfactor : ∀ s : ℝ,
        fourier (T := t₀) (-k) (s : AddCircle t₀) • Ffun ((s : AddCircle t₀) + (t : AddCircle t₀)) =
          fourier (T := t₀) k (t : AddCircle t₀) •
            (fourier (T := t₀) (-k) ((s + t : ℝ) : AddCircle t₀) •
              Ffun ((s + t : ℝ) : AddCircle t₀)) := by
      intro s
      rw [smul_smul, QuotientAddGroup.mk_add]
      congr 1
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1
      push_cast; field_simp [ht₀C]; ring
    calc
      (1 / t₀) • ∫ s in (0 : ℝ)..0 + t₀,
          fourier (T := t₀) (-k) (s : AddCircle t₀) •
            Ffun ((s : AddCircle t₀) + (t : AddCircle t₀))
        = (1 / t₀) • ∫ s in (0 : ℝ)..0 + t₀,
            fourier (T := t₀) k (t : AddCircle t₀) •
              (fourier (T := t₀) (-k) ((s + t : ℝ) : AddCircle t₀) •
                Ffun ((s + t : ℝ) : AddCircle t₀)) := by
            congr 1; exact intervalIntegral.integral_congr fun s _ ↦ hfactor s
      _ = fourier (T := t₀) k (t : AddCircle t₀) • ((1 / t₀) •
            ∫ s in (0 : ℝ)..0 + t₀,
              fourier (T := t₀) (-k) ((s + t : ℝ) : AddCircle t₀) •
                Ffun ((s + t : ℝ) : AddCircle t₀)) := by
            rw [intervalIntegral.integral_smul, smul_comm]
      _ = fourier (T := t₀) k (t : AddCircle t₀) • ((1 / t₀) •
            ∫ s in t..t + t₀,
              fourier (T := t₀) (-k) (s : AddCircle t₀) • Ffun (s : AddCircle t₀)) := by
            congr 2
            simpa [zero_add, add_comm] using
              intervalIntegral.integral_comp_add_right
                (fun s : ℝ ↦ fourier (T := t₀) (-k) (s : AddCircle t₀) • Ffun (s : AddCircle t₀)) t
                (a := (0 : ℝ)) (b := t₀)
  let μ_k : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / (t₀ : ℂ)
  let lam : ℂ := lam₀ + μ_k
  have hTw : ∀ {t : ℝ}, 0 ≤ t → T.op t w = Complex.exp ((t : ℂ) * lam) • w := by
    intro t ht
    have h2 : T.op t w = Complex.exp ((t : ℂ) * lam₀) • (S.op t w) := by
      rw [hS_op t, smul_apply, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        one_smul]
    rw [h2, hSw ht, smul_smul, fourier_coe_apply, ← Complex.exp_add]
    congr 2
    dsimp only [lam, μ_k]; field_simp [ht₀C]
  have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * lam) • w) (lam • w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * lam) lam 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const lam
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * lam)) (1 * lam) 0 := by
      simpa [Complex.exp_zero] using h1.cexp
    simpa [one_mul] using h2.smul_const w
  have htend_gen : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (T.op t w - w))
      (𝓝[>] (0 : ℝ)) (𝓝 (lam • w)) := by
    have hslope := hderiv.hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Ioi (0 : ℝ) \ {(0 : ℝ)} = Ioi (0 : ℝ) from Set.sdiff_singleton_eq_self (lt_irrefl 0)]
      at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_module, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hTw ht.le, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  obtain ⟨hw_mem, hw_gen⟩ := T.generator_eq_of_tendsto htend_gen
  refine ⟨lam, ⟨w, hw_mem⟩, hxk_ne, hw_gen, ?_⟩
  dsimp only [lam, μ_k]
  rw [mul_add, Complex.exp_add, hexp_lam₀]
  have h2pi : (t₀ : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑t₀) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [ht₀C]
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem exists_frontier_max_norm_spectrum [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) {t : ℝ} (ht : 0 < t)
    (hlt : essentialGrowthBound T < T.toStronglyContinuousSemigroup.growthBound) :
    ∃ μ : ℂ, μ ∈ spectrum ℂ (T.op t) ∧
      ‖μ‖ = gelfandRadius (T.op t) ∧
      0 < ‖μ‖ ∧
      μ ∉ essentialSpectrum ℂ (T.op t) ∧
      μ ∈ frontier (spectrum ℂ (T.op t)) := by
  have hω₀_ne_bot : T.toStronglyContinuousSemigroup.growthBound ≠ ⊥ := ne_bot_of_gt hlt
  have hω₀_lt_top : T.toStronglyContinuousSemigroup.growthBound < ⊤ :=
    T.toStronglyContinuousSemigroup.growthBound_lt_top
  have hr_full := (growthBound_from_spectralRadius T).2.2 ht
  have hr_ess := (essentialGrowthBound_from_essentialSpectralRadius T).2.2 ht
  have hr_pos : 0 < gelfandRadius (T.op t) := by
    rw [hr_full.2.1 hω₀_ne_bot]; exact Real.exp_pos _
  have hr_lt : (T.op t).essentialSpectralRadiusReal < gelfandRadius (T.op t) := by
    by_cases hbot : essentialGrowthBound T = ⊥
    · rw [hr_ess.1.mpr hbot]; exact hr_pos
    · rw [hr_ess.2.1 hbot, hr_full.2.1 hω₀_ne_bot]
      exact Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_left (ereal_toReal_lt_toReal hlt hbot hω₀_lt_top.ne) ht)
  have hspec_ne : (spectrum ℂ (T.op t)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : spectralRadius ℂ (T.op t) = 0 := by
      rw [spectralRadius_eq_of_unital, hempty]; simp
    rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨μ, hμ_mem, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
  have hμ_norm : ‖μ‖ = gelfandRadius (T.op t) := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hμ_rad
    have h1 := congrArg ENNReal.toReal hμ_rad
    simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] using h1
  have hμ_pos : 0 < ‖μ‖ := hμ_norm ▸ hr_pos
  have hμ_not_ess : μ ∉ essentialSpectrum ℂ (T.op t) :=
    notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt (hμ_norm ▸ hr_lt)
  have hμ_front : μ ∈ frontier (spectrum ℂ (T.op t)) := by
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure hμ_mem, fun hint ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    let μ' : ℂ := ((1 + ε / (2 * ‖μ‖) : ℝ) : ℂ) * μ
    have hdist : dist μ' μ < ε := by
      rw [dist_eq_norm, show μ' - μ = ((ε / (2 * ‖μ‖) : ℝ) : ℂ) * μ by
        dsimp only [μ']; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        ε / (2 * ‖μ‖) * ‖μ‖ = ε / 2 := by field_simp [hμ_pos.ne']
        _ < ε := by linarith
    have hμ'_mem : μ' ∈ spectrum ℂ (T.op t) := hball hdist
    have hμ'_le : (‖μ'‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (T.op t) := by
      rw [spectralRadius_eq_of_unital]
      exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hμ'_mem
    have hμ'_norm_le : ‖μ'‖ ≤ ‖μ‖ := by
      rw [← hμ_rad] at hμ'_le
      exact_mod_cast hμ'_le
    have hμ'_gt : ‖μ‖ < ‖μ'‖ := by
      dsimp only [μ']
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ε / (2 * ‖μ‖))]
      have hpos : 0 < ε / (2 * ‖μ‖) := by positivity
      nlinarith
    linarith
  exact ⟨μ, hμ_mem, hμ_norm, hμ_pos, hμ_not_ess, hμ_front⟩

/-- Spectral-radius growth-bound criterion in terms of the essential growth bound and the
outside-essential discrete spectral abscissa at any time `t > 0`:
`ω_0(T) = max (essentialGrowthBound T) (discreteSpectralAbscissaAt T t)`. -/
theorem growthBound_eq_max_essentialGrowthBound_discreteSpectralAbscissa [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) {t : ℝ} (ht : 0 < t) :
    T.toStronglyContinuousSemigroup.growthBound =
      max (essentialGrowthBound T) (discreteSpectralAbscissaAt T t) := by
  have hle_ess : essentialGrowthBound T ≤ T.toStronglyContinuousSemigroup.growthBound :=
    essentialGrowthBound_le_growthBound T
  have hr_full := (growthBound_from_spectralRadius T).2.2 ht
  have hle_disc :
      discreteSpectralAbscissaAt T t ≤ T.toStronglyContinuousSemigroup.growthBound := by
    rw [discreteSpectralAbscissaAt]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hμ_le : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (T.op t) := by
      rw [spectralRadius_eq_of_unital]; exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hμ.1
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hμ_le
    have hnorm_le : ‖μ‖ ≤ gelfandRadius (T.op t) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
      simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] using h1
    rw [← hr_full.2.2.1]
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le) (erealLog_mono hnorm_le)
  refine le_antisymm ?_ (max_le hle_ess hle_disc)
  by_cases hlt : essentialGrowthBound T < T.toStronglyContinuousSemigroup.growthBound
  · obtain ⟨μ, hμ_mem, hμ_norm, _, hμ_not_ess, _⟩ :=
      exists_frontier_max_norm_spectrum T ht hlt
    have hle_max :
        T.toStronglyContinuousSemigroup.growthBound ≤ discreteSpectralAbscissaAt T t := by
      rw [← hr_full.2.2.1, ← hμ_norm, discreteSpectralAbscissaAt]
      exact le_biSup (fun z : ℂ ↦ erealLog ‖z‖ / (t : EReal)) ⟨hμ_mem, hμ_not_ess⟩
    exact hle_max.trans (le_max_right _ _)
  · exact (le_of_not_gt hlt).trans (le_max_left _ _)

/-- **Engel–Nagel Corollary IV.2.11**: for every complex `C₀`-semigroup `T` on a Banach space `E`,
the uniform growth bound equals the maximum of the essential growth bound and the complex spectral
bound of the generator:
`ω_0(T) = max (essentialGrowthBound T) (complexSpectralBound T.generatorPMap)`. -/
theorem growthBound_eq_max_essentialGrowthBound_complexSpectralBound [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup ℂ E) :
    T.toStronglyContinuousSemigroup.growthBound =
      max (essentialGrowthBound T) (TauCeti.Semigroups.complexSpectralBound T.generatorPMap) := by
  have hle_ess : essentialGrowthBound T ≤ T.toStronglyContinuousSemigroup.growthBound :=
    essentialGrowthBound_le_growthBound T
  have hle_spec : TauCeti.Semigroups.complexSpectralBound T.generatorPMap ≤
      T.toStronglyContinuousSemigroup.growthBound := by
    rw [T.generatorPMap_eq_complexGenerator]
    exact T.toStronglyContinuousSemigroup.complexSpectralBound_complexGenerator_le_growthBound
      T.toStronglyContinuousSemigroup_isComplexLinear
  refine le_antisymm ?_ (max_le hle_ess hle_spec)
  by_cases hlt : essentialGrowthBound T < T.toStronglyContinuousSemigroup.growthBound
  · obtain ⟨μ, _, hμ_norm, hμ_pos, hμ_not_ess, hμ_front⟩ :=
      exists_frontier_max_norm_spectrum T zero_lt_one hlt
    have heig_op :=
      hasEigenvalue_of_mem_frontier_spectrum_diff_essentialSpectrum (T.op 1) hμ_front hμ_not_ess
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig_op
    obtain ⟨v, hv_eig, hv_ne⟩ := heig_op
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    obtain ⟨lam, w, hw_ne, hw_gen, hexp_lam⟩ :=
      exists_eigenvalue_generator_of_eigenvalue_op T zero_lt_one
        (norm_ne_zero_iff.mp hμ_pos.ne') hv_ne hv_eig
    have hlam_spec : lam ∈ LinearPMap.spectrum T.generatorPMap := by
      rw [LinearPMap.mem_spectrum_iff]
      intro hres
      let w' : T.generatorPMap.domain :=
        ⟨(w : E), by rw [OperatorSemigroup.C0Semigroup.generatorPMap_domain]; exact w.2⟩
      have hw'_eig : T.generatorPMap w' = lam • (w' : E) := by
        rw [OperatorSemigroup.C0Semigroup.generatorPMap_apply]; exact hw_gen
      exact hw_ne (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres w' hw'_eig))
    have hre_eq : (lam.re : EReal) = T.toStronglyContinuousSemigroup.growthBound := by
      have hnorm_exp : ‖μ‖ = Real.exp lam.re := by
        rw [← hexp_lam, Complex.ofReal_one, one_mul, Complex.norm_exp]
      have h1 := ((growthBound_from_spectralRadius T).2.2 zero_lt_one).2.2.1
      rw [← hμ_norm, hnorm_exp, erealLog_exp, EReal.coe_one, div_one] at h1
      exact h1
    have hle_s : T.toStronglyContinuousSemigroup.growthBound ≤
        TauCeti.Semigroups.complexSpectralBound T.generatorPMap := by
      rw [← hre_eq]
      exact TauCeti.Semigroups.le_complexSpectralBound_of_mem_spectrum hlam_spec
    exact hle_s.trans (le_max_right _ _)
  · exact (le_of_not_gt hlt).trans (le_max_left _ _)

/-- Uniform exponential stability criterion via essential growth bound and generator spectral bound:
`T` is uniformly exponentially stable if and only if `essentialGrowthBound T < 0` and
`complexSpectralBound T.generatorPMap < 0`. -/
theorem isUniformlyExponentiallyStable_iff_essentialGrowthBound_lt_zero
    [CompleteSpace E] (T : OperatorSemigroup.C0Semigroup ℂ E) :
    T.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      essentialGrowthBound T < 0 ∧
        TauCeti.Semigroups.complexSpectralBound T.generatorPMap < 0 := by
  have hstab :=
    T.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero
  rw [hstab, growthBound_eq_max_essentialGrowthBound_complexSpectralBound T, max_lt_iff]

end SpectralRadiusCriteria

section NonVacuity

private theorem witness_l2Complex_rankOne_perturbation :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let u : H := lp.single 2 0 (1 : ℂ)
    let T₀ : OperatorSemigroup.C0Semigroup ℂ H :=
      OperatorSemigroup.C0Semigroup.ofBounded ((-2 : ℂ) • ContinuousLinearMap.id ℂ H)
    let B : H →L[ℂ] H := (3 : ℂ) • rankOneProj u
    let T_B : OperatorSemigroup.C0Semigroup ℂ H :=
      OperatorSemigroup.C0Semigroup.ofBounded (((-2 : ℂ) • ContinuousLinearMap.id ℂ H) + B)
    let T_ℂ : OperatorSemigroup.C0Semigroup ℂ ℂ :=
      OperatorSemigroup.C0Semigroup.ofBounded ((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (essentialGrowthBound T₀ = (-2 : EReal) ∧
      T₀.toStronglyContinuousSemigroup.growthBound = (-2 : EReal) ∧
      T₀.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
      IsCompactOperator B ∧
      T_B.generatorPMap = (B : H →ₗ[ℂ] H) +ᵥ T₀.generatorPMap ∧
      (∀ t : ℝ, 0 ≤ t → IsCompactOperator (T_B.op t - T₀.op t)) ∧
      essentialGrowthBound T_B = (-2 : EReal) ∧
      (1 : EReal) ≤ TauCeti.Semigroups.complexSpectralBound T_B.generatorPMap ∧
      (1 : EReal) ≤ T_B.toStronglyContinuousSemigroup.growthBound ∧
      ¬ T_B.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable) ∧
    (essentialGrowthBound T_ℂ = ⊥ ∧
      T_ℂ.toStronglyContinuousSemigroup.growthBound = (-1 : EReal)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hH_inf : ¬ FiniteDimensional ℂ H :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  let u : H := lp.single 2 0 (1 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  have hu_ne : u ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hu_norm)
  let instNontrivialH : Nontrivial H := ⟨⟨u, 0, hu_ne⟩⟩
  let A₀ : H →L[ℂ] H := (-2 : ℂ) • ContinuousLinearMap.id ℂ H
  let T₀ : OperatorSemigroup.C0Semigroup ℂ H := OperatorSemigroup.C0Semigroup.ofBounded A₀
  let B : H →L[ℂ] H := (3 : ℂ) • rankOneProj u
  let T_B : OperatorSemigroup.C0Semigroup ℂ H := OperatorSemigroup.C0Semigroup.ofBounded (A₀ + B)
  have hT₀_op : ∀ {t : ℝ}, 0 ≤ t →
      T₀.op t = (Real.exp (-2 * t) : ℂ) • ContinuousLinearMap.id ℂ H := by
    intro t ht
    let T_res := (OperatorSemigroup.C0Semigroup.id ℂ H).rescale 2
    have heq : T₀.op t = T_res.op t := by
      refine OperatorSemigroup.C0Semigroup.eqOn_nonneg_of_generator_eq ?_ ?_ ht
      · rw [OperatorSemigroup.C0Semigroup.genDomain_ofBounded,
          OperatorSemigroup.C0Semigroup.genDomain_rescale,
          OperatorSemigroup.C0Semigroup.genDomain_id]
      · intro x _
        rw [OperatorSemigroup.C0Semigroup.generator_ofBounded,
          OperatorSemigroup.C0Semigroup.generator_rescale,
          OperatorSemigroup.C0Semigroup.generator_id, zero_sub]
        simp [A₀]
    rw [heq, OperatorSemigroup.C0Semigroup.rescale_op, OperatorSemigroup.C0Semigroup.id_op]
    congr 1
    change Complex.ofReal (Real.exp (-(2 * t))) = Complex.ofReal (Real.exp (-2 * t))
    rw [show -(2 * t) = -2 * t by ring]
  have hT₀_ess_r : (T₀.op 1).essentialSpectralRadiusReal = Real.exp (-2) := by
    rw [hT₀_op zero_le_one, essentialSpectralRadiusReal_smul, essentialSpectralRadiusReal_id hH_inf,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_one]
  have hT₀_ess : essentialGrowthBound T₀ = (-2 : EReal) := by
    have h1 := ((essentialGrowthBound_from_essentialSpectralRadius T₀).2.2 zero_lt_one).2.2.1
    rw [hT₀_ess_r, erealLog_exp, EReal.coe_one, div_one] at h1; exact h1.symm
  have hT₀_hb : T₀.HasGrowthBound 1 (-2) := by
    rw [OperatorSemigroup.C0Semigroup.hasGrowthBound_iff]
    intro t ht
    rw [hT₀_op ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ContinuousLinearMap.norm_id, mul_one, one_mul]
  have hT₀_grow : T₀.toStronglyContinuousSemigroup.growthBound = (-2 : EReal) := by
    refine le_antisymm ?_ (hT₀_ess ▸ essentialGrowthBound_le_growthBound T₀)
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.growthBound_def]
    exact sInf_le ⟨-2, ⟨1,
      (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T₀ le_rfl).mp hT₀_hb⟩, rfl⟩
  have hT₀_stable : T₀.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
    rw [T₀.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
      hT₀_grow]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hB_comp : IsCompactOperator B := (isCompactOperator_rankOneProj u).smul (3 : ℂ)
  have hTB_gen : T_B.generatorPMap = (B : H →ₗ[ℂ] H) +ᵥ T₀.generatorPMap := by
    apply LinearPMap.ext
    · simp only [OperatorSemigroup.C0Semigroup.generatorPMap_domain, LinearPMap.vadd_domain,
        T_B, T₀, OperatorSemigroup.C0Semigroup.genDomain_ofBounded]
    · intro x _ _
      rw [OperatorSemigroup.C0Semigroup.generatorPMap_apply, LinearPMap.vadd_apply,
        OperatorSemigroup.C0Semigroup.generatorPMap_apply]
      change (OperatorSemigroup.C0Semigroup.ofBounded (A₀ + B)).generator _ =
        B x + (OperatorSemigroup.C0Semigroup.ofBounded A₀).generator _
      rw [OperatorSemigroup.C0Semigroup.generator_ofBounded,
        OperatorSemigroup.C0Semigroup.generator_ofBounded, add_apply, add_comm]
  obtain ⟨T_B', hgen', _, hcomp', _⟩ :=
    exists_c0Semigroup_compactPerturbation_essentialGrowthBound T₀ le_rfl hT₀_hb hB_comp
  have hTB_eq : ∀ {t : ℝ}, 0 ≤ t → T_B.op t = T_B'.op t := fun {t} ht ↦ by
    have hgen_eq : T_B.generatorPMap = T_B'.generatorPMap := hTB_gen.trans hgen'.symm
    refine OperatorSemigroup.C0Semigroup.eqOn_nonneg_of_generator_eq
      (by rw [← T_B.generatorPMap_domain, ← T_B'.generatorPMap_domain, hgen_eq]) (fun x hx ↦ ?_) ht
    have hx' : x ∈ T_B.generatorPMap.domain := T_B.generatorPMap_domain.symm ▸ hx
    have h1 : T_B.generatorPMap ⟨x, hx'⟩ = T_B'.generatorPMap ⟨x, hgen_eq ▸ hx'⟩ :=
      (LinearPMap.ext_iff.mp hgen_eq).2 (hf := hx') (hg := hgen_eq ▸ hx')
    simpa [OperatorSemigroup.C0Semigroup.generatorPMap_apply] using h1
  have hTB_comp : ∀ t : ℝ, 0 ≤ t → IsCompactOperator (T_B.op t - T₀.op t) := fun t ht ↦ by
    rw [hTB_eq ht]; exact hcomp' t ht
  have hTB_ess : essentialGrowthBound T_B = (-2 : EReal) := by
    rw [essentialGrowthBound_eq_of_isCompactOperator_sub T_B T₀ zero_lt_one
      (hTB_comp 1 zero_le_one), hT₀_ess]
  have hTB_eig : (A₀ + B) u = (1 : ℂ) • u := by
    have hproj : rankOneProj u u = u := by
      rw [rankOneProj_apply, inner_self_eq_norm_sq_to_K, hu_norm]; simp
    simp only [A₀, B, add_apply, smul_apply, ContinuousLinearMap.id_apply, hproj]
    rw [← add_smul]; norm_num
  have h1_spec : (1 : ℂ) ∈ LinearPMap.spectrum T_B.generatorPMap := by
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    have hu_dom : u ∈ T_B.generatorPMap.domain := by
      rw [OperatorSemigroup.C0Semigroup.generatorPMap_domain,
        OperatorSemigroup.C0Semigroup.genDomain_ofBounded]; trivial
    have hu_eig : T_B.generatorPMap ⟨u, hu_dom⟩ = (1 : ℂ) • u := by
      rw [OperatorSemigroup.C0Semigroup.generatorPMap_apply]
      change (OperatorSemigroup.C0Semigroup.ofBounded (A₀ + B)).generator _ = (1 : ℂ) • u
      rw [OperatorSemigroup.C0Semigroup.generator_ofBounded, hTB_eig]
    exact hu_ne (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨u, hu_dom⟩ hu_eig))
  have h1_le_spec : (1 : EReal) ≤ TauCeti.Semigroups.complexSpectralBound T_B.generatorPMap := by
    simpa using TauCeti.Semigroups.le_complexSpectralBound_of_mem_spectrum h1_spec
  have h1_le_grow : (1 : EReal) ≤ T_B.toStronglyContinuousSemigroup.growthBound :=
    h1_le_spec.trans ((le_max_right _ _).trans_eq
      (growthBound_eq_max_essentialGrowthBound_complexSpectralBound T_B).symm)
  have hTB_not_stable : ¬ T_B.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
    rw [T_B.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero]
    exact not_lt_of_ge (le_trans (EReal.coe_le_coe_iff.mpr zero_le_one) h1_le_grow)
  let T_ℂ : OperatorSemigroup.C0Semigroup ℂ ℂ :=
    OperatorSemigroup.C0Semigroup.ofBounded ((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  have hTℂ_op : ∀ t : ℝ, T_ℂ.op t = (Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ ℂ := fun t ↦ by
    apply ContinuousLinearMap.ext; intro z
    rw [OperatorSemigroup.C0Semigroup.ofBounded_smul_id_op_apply (𝕜 := ℂ)]
    simp [Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hTℂ_comp : IsCompactOperator (T_ℂ.op 1) := by
    have hid : ContinuousLinearMap.id ℂ ℂ = rankOneProj (1 : ℂ) := by
      apply ContinuousLinearMap.ext; intro z; simp [rankOneProj_apply]
    rw [hTℂ_op 1, hid]
    simpa only [FunLike.coe_smul] using
      (isCompactOperator_rankOneProj (1 : ℂ)).smul (Real.exp (-1) : ℂ)
  have hTℂ_ess : essentialGrowthBound T_ℂ = ⊥ :=
    essentialGrowthBound_eq_bot_of_isCompactOperator T_ℂ zero_lt_one hTℂ_comp
  have hTℂ_grow : T_ℂ.toStronglyContinuousSemigroup.growthBound = (-1 : EReal) := by
    have h1 := ((growthBound_from_spectralRadius T_ℂ).2.2 zero_lt_one).2.2.1
    have hgr : gelfandRadius (T_ℂ.op 1) = Real.exp (-1) := by
      have h1op : T_ℂ.op 1 = (Real.exp (-1) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := hTℂ_op 1
      rw [h1op, gelfandRadius_smul, gelfandRadius_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hgr, erealLog_exp, EReal.coe_one, div_one] at h1; exact h1.symm
  exact ⟨⟨hT₀_ess, hT₀_grow, hT₀_stable, hB_comp, hTB_gen, hTB_comp, hTB_ess, h1_le_spec,
    h1_le_grow, hTB_not_stable⟩, hTℂ_ess, hTℂ_grow⟩

end NonVacuity

end PaperLib.Analysis.Fredholm
