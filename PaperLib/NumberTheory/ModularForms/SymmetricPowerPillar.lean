module

public import PaperLib.NumberTheory.LFunctions.CompletedPartialFraction
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import PaperLib.NumberTheory.ModularForms.DeligneRamanujan
public import PaperLib.NumberTheory.ModularForms.SymmetricPower

import PaperLib.NumberTheory.ModularForms.SymmetricPowerAutomorphy
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Newton–Thorne Symmetric-Power Automorphy Pillar and Hadamard Partial Fractions

This module formalizes symmetric-power functoriality (Newton and Thorne 2021) for holomorphic
newforms `f : HeckeRing.GL2.Newform N k` of squarefree positive level `N`, even integer weight
`k ≥ 2`, and trivial nebentypus `f.χ = 1` as a canonical `PaperLib` missing-pillar
`megatheorem`, together with:

1. **Unmarked declarations strictly under standard Lean axioms**:
   - Explicit evaluations and nonnegativity of the archimedean shifts `symmPowerGammaR` and
     `symmPowerGammaC` (for `0 < k`), right-half-plane nonvanishing of
     `(f.symmPowerLData m).gammaFactor`, and explicit digamma formulas for
     `(logDeriv (f.symmPowerLData m).gammaFactor s).re` including `m = 1, 2, 3, 4`.
   - Unconditional base case `m = 1` (`0 < k`, `f.χ = 1`): individual analytic projections of
     `symmPowerLData_one_analytic_props`, global holomorphy of `(f.symmPowerLData 1).lFunction`,
     and the explicit Hadamard partial fraction `neg_re_logDeriv_symmPower_one_LSeries_eq_tsum` on
     `1 < s.re` without invoking Deligne's theorem.
   - Hypothesis-sharpness counterexamples at `m = 0`: simple pole of
     `(f.symmPowerLData 0).completed` and non-analyticity of `(f.symmPowerLData 0).completed` and
     `(f.symmPowerLData 0).lFunction` at `s = 1`, instantiated concretely on `discriminantNewform`
     (showing `1 ≤ m` is essential).
2. **Canonical megatheorem pillar**:
   `HeckeRing.GL2.Newform.newton_thorne_symmPower_automorphy`, asserting Dirichlet agreement,
   entire meromorphic continuation, the functional equation, and growth order at most `1` for
   `f.symmPowerLData m` (`Squarefree N`, `2 ≤ k`, `Even k`, `f.χ = 1`, `1 ≤ m`).
3. **Standard `@[megatheorem_corollary]` consequences**:
   - Deligne-driven unitary Satake norms, Dirichlet-series summability, Euler products,
     nonvanishing, and `-L'/L` expansion on `1 < s.re` for arbitrary `[NeZero N]`, `2 ≤ k`, and
     `m : ℕ`.
   - Entirety of `completed` and `lFunction`, root-number sign dichotomy `±1`, nonvanishing on
     `1 < s.re` (including `s = 2`), critical-strip confinement `0 ≤ ρ.re ≤ 1`, zero equivalence on
     `0 < s.re`, and the explicit Hadamard partial-fraction formula
     `neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum` (with specializations at `m = 2, 3, 4`).

## Main declarations

- `HeckeRing.GL2.Newform.symmPowerGammaR_two`,
  `HeckeRing.GL2.Newform.symmPowerGammaR_three`,
  `HeckeRing.GL2.Newform.symmPowerGammaR_four`,
  `HeckeRing.GL2.Newform.symmPowerGammaC_two`,
  `HeckeRing.GL2.Newform.symmPowerGammaC_three`,
  `HeckeRing.GL2.Newform.symmPowerGammaC_four`,
  `HeckeRing.GL2.Newform.symmPowerLData_gammaFactor_ne_zero_of_re_pos`,
  `HeckeRing.GL2.Newform.re_logDeriv_symmPowerLData_gammaFactor_eq`,
  `HeckeRing.GL2.Newform.re_logDeriv_symmPowerLData_gammaFactor_one`,
  `HeckeRing.GL2.Newform.re_logDeriv_symmPowerLData_gammaFactor_two`,
  `HeckeRing.GL2.Newform.re_logDeriv_symmPowerLData_gammaFactor_three`,
  `HeckeRing.GL2.Newform.re_logDeriv_symmPowerLData_gammaFactor_four`:
  archimedean shift evaluations and digamma logarithmic derivatives (under standard Lean axioms).
- `HeckeRing.GL2.Newform.symmPowerLData_one_hasDirichletAgreement`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_hasMeromorphicContinuation`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_hasFunctionalEquation`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_orderLE`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_completed_two_ne_zero`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_zero_strip`,
  `HeckeRing.GL2.Newform.differentiable_symmPowerLData_one_lFunction`,
  `HeckeRing.GL2.Newform.neg_re_logDeriv_symmPower_one_LSeries_eq_tsum`:
  unconditional `m = 1` base case and Hadamard partial fraction (under standard Lean axioms).
- `HeckeRing.GL2.Newform.meromorphicOrderAt_symmPowerLData_zero_completed_one`,
  `HeckeRing.GL2.Newform.not_analyticAt_symmPowerLData_zero_completed_one`,
  `HeckeRing.GL2.Newform.not_analyticAt_symmPowerLData_zero_lFunction_one`,
  `HeckeRing.GL2.Newform.not_analyticAt_discriminantNewform_symmPower_zero_one`:
  `m = 0` sharpness counterexamples at `s = 1` (under standard Lean axioms).
- `HeckeRing.GL2.Newform.newton_thorne_symmPower_automorphy`:
  canonical Newton–Thorne symmetric-power automorphy megatheorem pillar.
- `HeckeRing.GL2.Newform.LSeriesSummable_symmPowerCoeff_of_two_le`,
  `HeckeRing.GL2.Newform.LSeries_eulerProduct_hasProd_symmPowerCoeff_of_two_le`,
  `HeckeRing.GL2.Newform.LSeries_symmPowerCoeff_ne_zero_of_two_le`,
  `HeckeRing.GL2.Newform.neg_logDeriv_LSeries_symmPowerCoeff_eq_of_two_le`,
  `HeckeRing.GL2.Newform.differentiable_symmPowerLData_completed`,
  `HeckeRing.GL2.Newform.differentiable_symmPowerLData_lFunction`,
  `HeckeRing.GL2.Newform.symmPowerLData_lFunction_eq_LSeries`,
  `HeckeRing.GL2.Newform.symmPowerLData_rootNumber_eq_one_or_neg_one`,
  `HeckeRing.GL2.Newform.symmPowerLData_completed_ne_zero_of_one_lt_re`,
  `HeckeRing.GL2.Newform.symmPowerLData_completed_two_ne_zero`,
  `HeckeRing.GL2.Newform.symmPowerLData_zero_mem_strip`,
  `HeckeRing.GL2.Newform.symmPowerLData_lFunction_zero_iff_completed_zero_of_re_pos`,
  `HeckeRing.GL2.Newform.neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum`,
  `HeckeRing.GL2.Newform.neg_re_logDeriv_LSeries_symmPowerCoeff_two_eq_tsum`,
  `HeckeRing.GL2.Newform.neg_re_logDeriv_LSeries_symmPowerCoeff_three_eq_tsum`,
  `HeckeRing.GL2.Newform.neg_re_logDeriv_LSeries_symmPowerCoeff_four_eq_tsum`:
  `@[megatheorem_corollary]` consequences.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology UpperHalfPlane
open PaperLib.LSeries TauCeti.LFunctions

namespace HeckeRing.GL2.Newform

/-! ### 1. Archimedean Shifts, Base Case (`m = 1`), and Sharpness (`m = 0`) -/

/-- At `m = 2`, the real symmetric-power gamma shift multiset is `{1}`. -/
@[simp]
theorem symmPowerGammaR_two : symmPowerGammaR 2 = {1} := by
  rw [symmPowerGammaR_def]
  simp

/-- At `m = 3`, the real symmetric-power gamma shift multiset is empty. -/
@[simp]
theorem symmPowerGammaR_three : symmPowerGammaR 3 = 0 := by
  rw [symmPowerGammaR_def]
  decide

/-- At `m = 4`, the real symmetric-power gamma shift multiset is `{0}`. -/
@[simp]
theorem symmPowerGammaR_four : symmPowerGammaR 4 = {0} := by
  have he4 : Even 4 := by decide
  have he2 : Even (4 / 2) := by decide
  rw [symmPowerGammaR_def, ite_eq_left he4, ite_eq_left he2]

/-- At `m = 2`, the complex symmetric-power gamma shift multiset is `{(k : ℂ) - 1}`. -/
@[simp]
theorem symmPowerGammaC_two (k : ℤ) : symmPowerGammaC k 2 = {(k : ℂ) - 1} := by
  have he2 : Even 2 := by decide
  rw [symmPowerGammaC_def, ite_eq_left he2]
  simp [show (2 : ℕ) / 2 = 1 from rfl]

/-- At `m = 3`, the complex symmetric-power gamma shift multiset consists of `((k : ℂ) - 1) / 2`
and `3 / 2 * ((k : ℂ) - 1)`. -/
theorem symmPowerGammaC_three (k : ℤ) :
    symmPowerGammaC k 3 = {((k : ℂ) - 1) / 2, 3 / 2 * ((k : ℂ) - 1)} := by
  have hodd : ¬ Even 3 := by decide
  rw [symmPowerGammaC_def, ite_eq_right hodd, show (3 : ℕ) / 2 + 1 = 2 from rfl,
    show (Finset.range 2).val = (0 : ℕ) ::ₘ {1} by decide]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.insert_eq_cons]
  congr 1
  · norm_num
    ring
  · congr 1
    norm_num

/-- At `m = 4`, the complex symmetric-power gamma shift multiset consists of `(k : ℂ) - 1` and
`2 * ((k : ℂ) - 1)`. -/
theorem symmPowerGammaC_four (k : ℤ) :
    symmPowerGammaC k 4 = {(k : ℂ) - 1, 2 * ((k : ℂ) - 1)} := by
  have he4 : Even 4 := by decide
  rw [symmPowerGammaC_def, ite_eq_left he4, show (4 : ℕ) / 2 = 2 from rfl,
    show (Finset.Icc 1 2).val = (1 : ℕ) ::ₘ {2} by decide]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.insert_eq_cons]
  norm_num

/-- Every shift in `symmPowerGammaR m` has nonnegative real part. -/
theorem re_nonneg_of_mem_symmPowerGammaR {m : ℕ} {μ : ℂ} (hμ : μ ∈ symmPowerGammaR m) :
    0 ≤ μ.re := by
  rw [symmPowerGammaR_def] at hμ
  split_ifs at hμ <;> simp_all

/-- For `0 < k`, every shift in `symmPowerGammaC k m` has nonnegative real part. -/
theorem re_nonneg_of_mem_symmPowerGammaC {k : ℤ} (hk : 0 < k) {m : ℕ} {ν : ℂ}
    (hν : ν ∈ symmPowerGammaC k m) : 0 ≤ ν.re := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [symmPowerGammaC_def] at hν
  split_ifs at hν
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.mp hν
    have hre : ((l : ℂ) * ((k : ℂ) - 1)).re = (l : ℝ) * ((k : ℝ) - 1) := by simp
    rw [hre]
    exact mul_nonneg (Nat.cast_nonneg l) hk1
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.mp hν
    have hre : (((l : ℂ) + 1 / 2) * ((k : ℂ) - 1)).re = ((l : ℝ) + 1 / 2) * ((k : ℝ) - 1) := by
      have heq : ((l : ℂ) + 1 / 2) * ((k : ℂ) - 1) =
          ((((l : ℝ) + 1 / 2) * ((k : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, ofReal_re]
    rw [hre]
    exact mul_nonneg (by positivity) hk1

section BaseAndSharpness

variable {N : ℕ} [NeZero N] {k : ℤ}

private lemma add_gammaR_re_pos {m : ℕ} {s μ : ℂ} (hs : 0 < s.re) (hμ : μ ∈ symmPowerGammaR m) :
    0 < (s + μ).re := by
  rw [add_re]
  linarith [re_nonneg_of_mem_symmPowerGammaR hμ]

private lemma add_gammaC_re_pos (hk : 0 < k) {m : ℕ} {s ν : ℂ} (hs : 0 < s.re)
    (hν : ν ∈ symmPowerGammaC k m) : 0 < (s + ν).re := by
  rw [add_re]
  linarith [re_nonneg_of_mem_symmPowerGammaC hk hν]

/-- For positive weight `0 < k` and `0 < s.re`, the archimedean gamma factor of `f.symmPowerLData m`
does not vanish at `s`. -/
theorem symmPowerLData_gammaFactor_ne_zero_of_re_pos (f : Newform N k) (hk : 0 < k) (m : ℕ)
    {s : ℂ} (hs : 0 < s.re) : (f.symmPowerLData m).gammaFactor s ≠ 0 := by
  rw [Ne, AnalyticLFunctionData.gammaFactor_eq_zero_iff, symmPowerLData_gammaR,
    symmPowerLData_gammaC]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · have hpos := add_gammaR_re_pos hs hμ
    have hre := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hpos := add_gammaC_re_pos hk hs hν
    have hre := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Explicit digamma expansion for `(logDeriv (f.symmPowerLData m).gammaFactor s).re` when `0 < k`
and `0 < s.re`. -/
theorem re_logDeriv_symmPowerLData_gammaFactor_eq (f : Newform N k) (hk : 0 < k) (m : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (f.symmPowerLData m).gammaFactor s).re =
      ((symmPowerGammaR m).map fun μ ↦
          (Complex.digamma ((s + μ) / 2)).re / 2 - Real.log Real.pi / 2).sum +
        ((symmPowerGammaC k m).map fun ν ↦
          (Complex.digamma (s + ν)).re - Real.log (2 * Real.pi)).sum := by
  rw [AnalyticLFunctionData.re_logDeriv_gammaFactor_eq
    (fun μ hμ ↦ add_gammaR_re_pos hs (by simpa using hμ))
    (fun ν hν ↦ add_gammaC_re_pos hk hs (by simpa using hν)),
    symmPowerLData_gammaR, symmPowerLData_gammaC]

/-- Digamma expansion for `(logDeriv (f.symmPowerLData 1).gammaFactor s).re` on `0 < s.re`. -/
theorem re_logDeriv_symmPowerLData_gammaFactor_one (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (f.symmPowerLData 1).gammaFactor s).re =
      (Complex.digamma (s + ((k : ℂ) - 1) / 2)).re - Real.log (2 * Real.pi) := by
  rw [f.re_logDeriv_symmPowerLData_gammaFactor_eq hk 1 hs]
  simp

/-- Digamma expansion for `(logDeriv (f.symmPowerLData 2).gammaFactor s).re` on `0 < s.re`. -/
theorem re_logDeriv_symmPowerLData_gammaFactor_two (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (f.symmPowerLData 2).gammaFactor s).re =
      (Complex.digamma ((s + 1) / 2)).re / 2 - Real.log Real.pi / 2 +
        ((Complex.digamma (s + ((k : ℂ) - 1))).re - Real.log (2 * Real.pi)) := by
  rw [f.re_logDeriv_symmPowerLData_gammaFactor_eq hk 2 hs]
  simp

/-- Digamma expansion for `(logDeriv (f.symmPowerLData 3).gammaFactor s).re` on `0 < s.re`. -/
theorem re_logDeriv_symmPowerLData_gammaFactor_three (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (f.symmPowerLData 3).gammaFactor s).re =
      (Complex.digamma (s + ((k : ℂ) - 1) / 2)).re +
        (Complex.digamma (s + 3 / 2 * ((k : ℂ) - 1))).re - 2 * Real.log (2 * Real.pi) := by
  rw [f.re_logDeriv_symmPowerLData_gammaFactor_eq hk 3 hs, symmPowerGammaR_three,
    symmPowerGammaC_three]
  simp only [Multiset.map_zero, Multiset.sum_zero, zero_add, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  ring

/-- Digamma expansion for `(logDeriv (f.symmPowerLData 4).gammaFactor s).re` on `0 < s.re`. -/
theorem re_logDeriv_symmPowerLData_gammaFactor_four (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (f.symmPowerLData 4).gammaFactor s).re =
      (Complex.digamma (s / 2)).re / 2 - Real.log Real.pi / 2 +
        ((Complex.digamma (s + ((k : ℂ) - 1))).re +
          (Complex.digamma (s + 2 * ((k : ℂ) - 1))).re - 2 * Real.log (2 * Real.pi)) := by
  rw [f.re_logDeriv_symmPowerLData_gammaFactor_eq hk 4 hs, symmPowerGammaR_four,
    symmPowerGammaC_four]
  simp only [Multiset.map_singleton, add_zero, Multiset.sum_singleton, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons]
  ring

/-- Unconditional base case (`m = 1`): `f.symmPowerLData 1` satisfies Dirichlet agreement for any
newform `f` with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_hasDirichletAgreement (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    (f.symmPowerLData 1).HasDirichletAgreement :=
  (f.symmPowerLData_one_analytic_props hk hχ).1

/-- Unconditional base case (`m = 1`): `f.symmPowerLData 1` satisfies meromorphic continuation for
any newform `f` with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_hasMeromorphicContinuation (f : Newform N k) (hk : 0 < k)
    (hχ : f.χ = 1) : (f.symmPowerLData 1).HasMeromorphicContinuation :=
  (f.symmPowerLData_one_analytic_props hk hχ).2.1

/-- Unconditional base case (`m = 1`): `f.symmPowerLData 1` satisfies the functional equation for
any newform `f` with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_hasFunctionalEquation (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    (f.symmPowerLData 1).HasFunctionalEquation :=
  (f.symmPowerLData_one_analytic_props hk hχ).2.2.1

/-- Unconditional base case (`m = 1`): `(f.symmPowerLData 1).entireCompletion` has growth order at
most `1` for any newform `f` with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_orderLE (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    TauCeti.OrderLE (f.symmPowerLData 1).entireCompletion 1 :=
  (f.symmPowerLData_one_analytic_props hk hχ).2.2.2.1

/-- Unconditional base case (`m = 1`): `(f.symmPowerLData 1).completed 2 ≠ 0` for any newform `f`
with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_completed_two_ne_zero (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    (f.symmPowerLData 1).completed 2 ≠ 0 :=
  (f.symmPowerLData_one_analytic_props hk hχ).2.2.2.2.1

/-- Unconditional base case (`m = 1`): all zeros of `(f.symmPowerLData 1).completed` lie in the
closed critical strip `0 ≤ ρ.re ≤ 1` for any newform `f` with `0 < k` and `f.χ = 1`. -/
theorem symmPowerLData_one_zero_strip (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    ∀ ρ : ℂ, (f.symmPowerLData 1).completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 :=
  (f.symmPowerLData_one_analytic_props hk hχ).2.2.2.2.2

/-- Unconditional base case (`m = 1`): the uncompleted symmetric-first-power `L`-function
`(f.symmPowerLData 1).lFunction` is entire on `ℂ` for any newform `f` with `0 < k` and
`f.χ = 1`. -/
theorem differentiable_symmPowerLData_one_lFunction (f : Newform N k) (hk : 0 < k)
    (hχ : f.χ = 1) : Differentiable ℂ (lFunction (f.symmPowerLData 1)) := fun s ↦ by
  have hM := f.symmPowerLData_one_hasMeromorphicContinuation hk hχ
  exact (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
    hM (by simp)).differentiableAt

private lemma LSeries_symmPowerCoeff_one_eq_shift (f : Newform N k) (s : ℂ) :
    LSeries (f.symmPowerCoeff 1) s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (s + ((k : ℂ) - 1) / 2) := by
  have hc : f.symmPowerCoeff 1 =
      fun n ↦ (qExpansion 1 f.toCuspForm).coeff n * (n : ℂ) ^ (-(((k : ℂ) - 1) / 2)) := by
    ext n
    rw [f.symmPowerCoeff_one_eq_unitary n, Complex.cpow_neg, div_eq_mul_inv]
    congr 2
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [hc]
  exact TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ _ s

/-- Unconditional summability of the real-part zero sum for `f.symmPowerLData 1` on `1 < s.re`
(`0 < k`, `f.χ = 1`), proved under standard Lean axioms. -/
theorem summable_symmPowerLData_one_completedZeroMult_mul_re_inv_sub (f : Newform N k)
    (hk : 0 < k) (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : (f.symmPowerLData 1).completedZeroSupport ↦
      ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) :=
  AnalyticLFunctionData.summable_completedZeroMult_mul_re_inv_sub (by simp)
    (PaperLib.LSeries.IsSelfDual.isSelfDualOffZero (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ 1))
    (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ)
    (f.symmPowerLData_one_hasFunctionalEquation hk hχ)
    (f.symmPowerLData_one_orderLE hk hχ)
    (f.symmPowerLData_one_zero_strip hk hχ) hs

/-- **Unconditional Hadamard partial fraction at `m = 1`**: for any newform `f` with `0 < k`,
`f.χ = 1`, and `1 < s.re`, `-(logDeriv (LSeries (f.symmPowerCoeff 1)) s).re` expands into its
conductor, digamma, and nontrivial-zero terms under standard Lean axioms (without Deligne's
theorem). -/
theorem neg_re_logDeriv_symmPower_one_LSeries_eq_tsum (f : Newform N k) (hk : 0 < k)
    (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (LSeries (f.symmPowerCoeff 1)) s).re =
      Real.log N / 2 + (Complex.digamma (s + ((k : ℂ) - 1) / 2)).re - Real.log (2 * Real.pi) -
        ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
          ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm
  have hL_diff : DifferentiableOn ℂ (LSeries (f.symmPowerLData 1).coeff) {z | 1 < z.re} := by
    rw [symmPowerLData_coeff, funext f.LSeries_symmPowerCoeff_one_eq_shift]
    intro z hz
    have hgt : ((k : ℝ) + 1) / 2 < (z + ((k : ℂ) - 1) / 2).re := by
      simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]
      linarith [Set.mem_ofPred_eq.mp hz]
    have han := LSeries_analyticOnNhd (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n)
      (z + ((k : ℂ) - 1) / 2) (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hgt))
    exact (han.differentiableAt.comp z
      (differentiableAt_id.add_const (((k : ℂ) - 1) / 2))).differentiableWithinAt
  have hL_ne : LSeries (f.symmPowerLData 1).coeff s ≠ 0 := by
    rw [symmPowerLData_coeff, f.LSeries_symmPowerCoeff_one_eq_shift s]
    exact f.LSeries_ne_zero_of_lt_re (by
      simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith)
  have hpf := AnalyticLFunctionData.neg_re_logDeriv_LSeries_eq_tsum
    (d := f.symmPowerLData 1) (by simp)
    (PaperLib.LSeries.IsSelfDual.isSelfDualOffZero (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ 1))
    (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ)
    (f.symmPowerLData_one_hasFunctionalEquation hk hχ)
    (f.symmPowerLData_one_orderLE hk hχ)
    (f.symmPowerLData_one_hasDirichletAgreement hk hχ)
    (f.symmPowerLData_one_zero_strip hk hχ)
    hs hL_diff hL_ne (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1 (by linarith))
  rw [symmPowerLData_coeff, symmPowerLData_conductor, symmPowerConductor_one,
    PNat.mk_coe, f.re_logDeriv_symmPowerLData_gammaFactor_one hk (by linarith)] at hpf
  linarith

private lemma symmPowerLData_zero_hasMeromorphicContinuation (f : Newform N k) :
    (f.symmPowerLData 0).HasMeromorphicContinuation := by
  rw [f.symmPowerLData_zero_eq]
  refine ⟨meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [meromorphicOrderAt_congr
      (TauCeti.meromorphic_completedRiemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ p)), ← riemannZetaData_completed]
    exact riemannZetaData_hasMeromorphicContinuation.meromorphicOrderAt_eq p hp
  · have han := riemannZetaData_hasMeromorphicContinuation.analyticAt p hp
    rw [riemannZetaData_completed] at han
    have hnf := meromorphicNFOn_toMeromorphicNFOn completedRiemannZeta Set.univ (Set.mem_univ p)
    exact han.congr ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds han.meromorphicNFAt).mp
      (TauCeti.meromorphic_completedRiemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ p))).symm

/-- Sharpness at `m = 0`: `(f.symmPowerLData 0).completed` has a simple pole
(`meromorphicOrderAt = -1`) at `s = 1`. -/
theorem meromorphicOrderAt_symmPowerLData_zero_completed_one (f : Newform N k) :
    meromorphicOrderAt (f.symmPowerLData 0).completed 1 = (-1 : ℤ) := by
  have hp : (f.symmPowerLData 0).polarOrder 1 ≠ 0 := by simp
  simpa using (f.symmPowerLData_zero_hasMeromorphicContinuation).meromorphicOrderAt_eq 1 hp

/-- Sharpness at `m = 0`: `(f.symmPowerLData 0).completed` is not analytic at `s = 1`, showing
that `1 ≤ m` is essential for entire continuation of the completed symmetric-power `L`-function. -/
theorem not_analyticAt_symmPowerLData_zero_completed_one (f : Newform N k) :
    ¬ AnalyticAt ℂ (f.symmPowerLData 0).completed 1 := by
  intro han
  have hord := f.meromorphicOrderAt_symmPowerLData_zero_completed_one
  rw [han.meromorphicOrderAt_eq] at hord
  cases h : analyticOrderAt (f.symmPowerLData 0).completed 1 with
  | top =>
    simp only [h, ENat.map_top] at hord
    exact WithTop.top_ne_coe hord
  | coe n =>
    simp only [h, ENat.map_natCast] at hord
    exact absurd (WithTop.coe_inj.mp hord) (by omega)

/-- Sharpness at `m = 0`: the uncompleted symmetric-zeroth-power `L`-function
`(f.symmPowerLData 0).lFunction` is not analytic at `s = 1`. -/
theorem not_analyticAt_symmPowerLData_zero_lFunction_one (f : Newform N k) :
    ¬ AnalyticAt ℂ (lFunction (f.symmPowerLData 0)) 1 := by
  rw [PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_iff
    (f.symmPowerLData_zero_hasMeromorphicContinuation)]
  have hγ : (f.symmPowerLData 0).invGammaFactor 1 ≠ 0 := by
    rw [Ne, AnalyticLFunctionData.invGammaFactor_eq_zero_iff, AnalyticLFunctionData.gammaFactor_def,
      symmPowerLData_gammaR, symmPowerLData_gammaC, symmPowerGammaR_zero, symmPowerGammaC_zero]
    simp only [Multiset.map_singleton, add_zero, Multiset.prod_singleton, Multiset.map_zero,
      Multiset.prod_zero, mul_one]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have ho : analyticOrderNatAt (f.symmPowerLData 0).invGammaFactor 1 = 0 := by
    rw [analyticOrderNatAt,
      ((f.symmPowerLData 0).analyticAt_invGammaFactor 1).analyticOrderAt_eq_zero.mpr hγ,
      ENat.toNat_zero]
  simp [ho]

end BaseAndSharpness

/-- Concrete sharpness witness on `TauCeti.discriminantNewform`: although
`TauCeti.discriminantNewform` satisfies `Squarefree 1`, `2 ≤ 12`, `Even 12`, and
`TauCeti.discriminantNewform.χ = 1`, dropping `1 ≤ m` to `m = 0` produces a pole at `s = 1`
where `(TauCeti.discriminantNewform.symmPowerLData 0).lFunction` fails to be analytic. -/
theorem not_analyticAt_discriminantNewform_symmPower_zero_one :
    ¬ AnalyticAt ℂ (lFunction (TauCeti.discriminantNewform.symmPowerLData 0)) 1 :=
  TauCeti.discriminantNewform.not_analyticAt_symmPowerLData_zero_lFunction_one

/-! ### 2. Newton–Thorne Squarefree Specialization (from General Symmetric-Power Automorphy) -/

/-- **Newton–Thorne symmetric-power functoriality** (Newton and Thorne 2021, *Symmetric power
functoriality for holomorphic modular forms, I & II*, Publ. Math. IHÉS 134, 1–116 and 117–152;
with Godement–Jacquet entire order bound): for every holomorphic newform `f` of squarefree positive
level `N`, even integer weight `k ≥ 2`, and trivial nebentypus `f.χ = 1`, and every integer
`m ≥ 1`, `f` is non-CM and its `m`-th symmetric power corresponds to a cuspidal automorphic
representation of `GL_{m + 1}(𝔸_ℚ)` of conductor `N ^ m`, so `f.symmPowerLData m` satisfies
Dirichlet agreement, entire meromorphic continuation (`polarOrder = 0`), the functional equation,
and growth order at most `1`. -/
@[megatheorem_corollary]
theorem newton_thorne_symmPower_automorphy {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (hk : 2 ≤ k) (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).HasDirichletAgreement ∧
      (f.symmPowerLData m).HasMeromorphicContinuation ∧
      (f.symmPowerLData m).HasFunctionalEquation ∧
      TauCeti.OrderLE (f.symmPowerLData m).entireCompletion 1 := by
  obtain ⟨L, -, -, hD, hM, hF, hOrd, hEq⟩ :=
    PaperLib.ModularForm.newform_symmPower_automorphy hk f hm
  rw [← hEq hN hkeven hχ]
  exact ⟨hD, hM, hF, hOrd⟩

/-! ### 3. Standard `@[megatheorem_corollary]` Consequences -/

section DeligneCorollaries

variable {N : ℕ} [NeZero N] {k : ℤ}

@[megatheorem_corollary]
private lemma hasDeligneGoodPrimeBound_of_two_le (hk : 2 ≤ k) (f : Newform N k) :
    ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  exact f.hasDeligneGoodPrimeBound (by exact_mod_cast hk)

/-- Every unitary Satake parameter of a weight-`k ≥ 2` newform at a good prime has norm `1`. -/
@[megatheorem_corollary]
theorem norm_mem_unitarySatakeParameters_eq_one_of_two_le (hk : 2 ≤ k) (f : Newform N k)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) {α : ℂ}
    (hα : α ∈ f.unitarySatakeParameters p) : ‖α‖ = 1 :=
  f.norm_mem_unitarySatakeParameters_eq_one (f.hasDeligneGoodPrimeBound_of_two_le hk) hp hpN hα

/-- Every unitary Satake parameter of a weight-`k ≥ 2` newform at any prime has norm `≤ 1`. -/
@[megatheorem_corollary]
theorem norm_mem_unitarySatakeParameters_le_one_of_two_le (hk : 2 ≤ k) (f : Newform N k)
    {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ∈ f.unitarySatakeParameters p) : ‖α‖ ≤ 1 :=
  f.norm_mem_unitarySatakeParameters_le_one (f.hasDeligneGoodPrimeBound_of_two_le hk) hp hα

/-- For any newform `f` of weight `k ≥ 2` and any `m : ℕ`, `LSeries (f.symmPowerCoeff m) s`
converges absolutely on `1 < s.re`. -/
@[megatheorem_corollary]
theorem LSeriesSummable_symmPowerCoeff_of_two_le (hk : 2 ≤ k) (f : Newform N k) (m : ℕ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (f.symmPowerCoeff m) s :=
  f.LSeriesSummable_symmPowerCoeff (f.hasDeligneGoodPrimeBound_of_two_le hk) m hs

/-- For any newform `f` of weight `k ≥ 2` and any `m : ℕ`, `LSeries (f.symmPowerCoeff m) s` equals
its Satake Euler product over primes on `1 < s.re`. -/
@[megatheorem_corollary]
theorem LSeries_eulerProduct_hasProd_symmPowerCoeff_of_two_le (hk : 2 ≤ k) (f : Newform N k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (symmPowerLocalFactor m (f.unitarySatakeParameters p.val) ((p.val : ℂ) ^ (-s)))⁻¹)
      (LSeries (f.symmPowerCoeff m) s) :=
  f.LSeries_eulerProduct_hasProd_symmPowerCoeff (f.hasDeligneGoodPrimeBound_of_two_le hk) m hs

/-- For any newform `f` of weight `k ≥ 2` and any `m : ℕ`, `LSeries (f.symmPowerCoeff m) s` does
not vanish on `1 < s.re`. -/
@[megatheorem_corollary]
theorem LSeries_symmPowerCoeff_ne_zero_of_two_le (hk : 2 ≤ k) (f : Newform N k) (m : ℕ)
    {s : ℂ} (hs : 1 < s.re) : LSeries (f.symmPowerCoeff m) s ≠ 0 :=
  f.LSeries_symmPowerCoeff_ne_zero (f.hasDeligneGoodPrimeBound_of_two_le hk) m hs

/-- For any newform `f` of weight `k ≥ 2` and any `m : ℕ`, the von Mangoldt weighted
symmetric-power `LSeries` converges absolutely on `1 < s.re`. -/
@[megatheorem_corollary]
theorem LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt_of_two_le (hk : 2 ≤ k)
    (f : Newform N k) (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ f.symmPowerLogDerivCoeff m n * ArithmeticFunction.vonMangoldt n) s :=
  f.LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt
    (f.hasDeligneGoodPrimeBound_of_two_le hk) m hs

/-- For any newform `f` of weight `k ≥ 2` and any `m : ℕ`,
`-logDeriv (LSeries (f.symmPowerCoeff m))` equals the von Mangoldt weighted symmetric-power
`LSeries` on `1 < s.re`. -/
@[megatheorem_corollary]
theorem neg_logDeriv_LSeries_symmPowerCoeff_eq_of_two_le (hk : 2 ≤ k) (f : Newform N k) (m : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (LSeries (f.symmPowerCoeff m)) s =
      LSeries (fun n ↦ f.symmPowerLogDerivCoeff m n * ArithmeticFunction.vonMangoldt n) s :=
  f.neg_logDeriv_LSeries_symmPowerCoeff_eq (f.hasDeligneGoodPrimeBound_of_two_le hk) m hs

end DeligneCorollaries

section NewtonThorneCorollaries

variable {N : ℕ} [NeZero N] {k : ℤ}

private lemma polarOrder_symmPowerLData_of_one_le (f : Newform N k) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).polarOrder = 0 := by
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

private lemma polarOrder_symmPowerLData_apply_of_one_le (f : Newform N k) {m : ℕ} (hm : 1 ≤ m)
    (s : ℂ) : (f.symmPowerLData m).polarOrder s = 0 := by
  rw [f.polarOrder_symmPowerLData_of_one_le hm]
  rfl

/-- Dirichlet agreement for `f.symmPowerLData m` (`Squarefree N`, `2 ≤ k`, `Even k`, `f.χ = 1`,
`1 ≤ m`). -/
@[megatheorem_corollary]
theorem symmPowerLData_hasDirichletAgreement (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).HasDirichletAgreement :=
  (newton_thorne_symmPower_automorphy hN hk hkeven f hχ hm).1

/-- Meromorphic continuation for `f.symmPowerLData m` (`Squarefree N`, `2 ≤ k`, `Even k`,
`f.χ = 1`, `1 ≤ m`). -/
@[megatheorem_corollary]
theorem symmPowerLData_hasMeromorphicContinuation (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).HasMeromorphicContinuation :=
  (newton_thorne_symmPower_automorphy hN hk hkeven f hχ hm).2.1

/-- Functional equation for `f.symmPowerLData m` (`Squarefree N`, `2 ≤ k`, `Even k`, `f.χ = 1`,
`1 ≤ m`). -/
@[megatheorem_corollary]
theorem symmPowerLData_hasFunctionalEquation (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).HasFunctionalEquation :=
  (newton_thorne_symmPower_automorphy hN hk hkeven f hχ hm).2.2.1

/-- Growth order at most `1` for `(f.symmPowerLData m).entireCompletion` (`Squarefree N`, `2 ≤ k`,
`Even k`, `f.χ = 1`, `1 ≤ m`). -/
@[megatheorem_corollary]
theorem symmPowerLData_orderLE (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.OrderLE (f.symmPowerLData m).entireCompletion 1 :=
  (newton_thorne_symmPower_automorphy hN hk hkeven f hχ hm).2.2.2

/-- For `1 ≤ m`, `(f.symmPowerLData m).entireCompletion` equals `(f.symmPowerLData m).completed`
identically on `ℂ`. -/
@[megatheorem_corollary]
theorem symmPowerLData_entireCompletion_eq_completed (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).entireCompletion = (f.symmPowerLData m).completed :=
  (f.symmPowerLData m).entireCompletion_eq_completed_of_polarOrder_eq_zero
    (f.polarOrder_symmPowerLData_of_one_le hm)
    (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)

/-- For `1 ≤ m`, the completed symmetric-power `L`-function `(f.symmPowerLData m).completed` is
entire on `ℂ`. -/
@[megatheorem_corollary]
theorem differentiable_symmPowerLData_completed (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (f.symmPowerLData m).completed := by
  rw [← f.symmPowerLData_entireCompletion_eq_completed hN hk hkeven hχ hm]
  exact (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ
    hm).differentiable_entireCompletion

/-- For `1 ≤ m`, the uncompleted symmetric-power `L`-function `(f.symmPowerLData m).lFunction` is
entire on `ℂ`. -/
@[megatheorem_corollary]
theorem differentiable_symmPowerLData_lFunction (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (lFunction (f.symmPowerLData m)) := fun s ↦
  (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
    (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)
    (f.polarOrder_symmPowerLData_apply_of_one_le hm s)).differentiableAt

/-- On `1 < s.re`, `(f.symmPowerLData m).lFunction s` agrees with `LSeries (f.symmPowerCoeff m) s`
for `1 ≤ m`. -/
@[megatheorem_corollary]
theorem symmPowerLData_lFunction_eq_LSeries (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    lFunction (f.symmPowerLData m) s = LSeries (f.symmPowerCoeff m) s := by
  simpa only [symmPowerLData_coeff] using
    PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries
      (f.symmPowerLData_hasDirichletAgreement hN hk hkeven hχ hm)
      (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm) hs
      (f.polarOrder_symmPowerLData_apply_of_one_le hm s)
      (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos (by omega) m (by linarith))

/-- Root-number sign dichotomy: for `1 ≤ m`, `(f.symmPowerLData m).rootNumber` is `1` or `-1`. -/
@[megatheorem_corollary]
theorem symmPowerLData_rootNumber_eq_one_or_neg_one (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).rootNumber = 1 ∨ (f.symmPowerLData m).rootNumber = -1 :=
  rootNumber_eq_one_or_neg_one
    (PaperLib.LSeries.IsSelfDual.isSelfDualOffZero (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ m))
    (f.symmPowerLData_hasFunctionalEquation hN hk hkeven hχ hm)

/-- On `1 < s.re`, `(f.symmPowerLData m).completed s` does not vanish for `1 ≤ m`. -/
@[megatheorem_corollary]
theorem symmPowerLData_completed_ne_zero_of_one_lt_re (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m)
    {s : ℂ} (hs : 1 < s.re) : (f.symmPowerLData m).completed s ≠ 0 := by
  rw [(f.symmPowerLData_hasDirichletAgreement hN hk hkeven hχ hm).completed_eq s hs,
    symmPowerLData_coeff]
  have hpow : (((f.symmPowerLData m).conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr (f.symmPowerLData m).conductor.ne_zero))
  exact mul_ne_zero
    (mul_ne_zero hpow (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos (by omega) m (by linarith)))
    (f.LSeries_symmPowerCoeff_ne_zero_of_two_le hk m hs)

/-- At `s = 2`, `(f.symmPowerLData m).completed 2 ≠ 0` for `1 ≤ m`. -/
@[megatheorem_corollary]
theorem symmPowerLData_completed_two_ne_zero (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    (f.symmPowerLData m).completed 2 ≠ 0 :=
  f.symmPowerLData_completed_ne_zero_of_one_lt_re hN hk hkeven hχ hm (by norm_num)

/-- Critical-strip confinement: every zero `ρ` of `(f.symmPowerLData m).completed` (`1 ≤ m`)
satisfies `0 ≤ ρ.re ≤ 1`. -/
@[megatheorem_corollary]
theorem symmPowerLData_zero_mem_strip (hN : Squarefree N) (hk : 2 ≤ k) (hkeven : Even k)
    (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∀ ρ : ℂ, (f.symmPowerLData m).completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  intro ρ hρ
  have hF := f.symmPowerLData_hasFunctionalEquation hN hk hkeven hχ hm
  by_contra hnot
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · have hne := f.symmPowerLData_completed_ne_zero_of_one_lt_re hN hk hkeven hχ hm
      (s := 1 - conj ρ) (by simp; linarith)
    have hfeq := hF.completed_eq ρ
      (f.polarOrder_symmPowerLData_apply_of_one_le hm ρ)
      (f.polarOrder_symmPowerLData_apply_of_one_le hm (1 - conj ρ))
    rw [hρ, AnalyticLFunctionData.dual_completed_apply] at hfeq
    have heps : (f.symmPowerLData m).rootNumber ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hF.norm_rootNumber]; exact one_ne_zero)
    have h0 := (mul_eq_zero.mp hfeq.symm).resolve_left heps
    rw [map_eq_zero, map_sub, map_one] at h0
    exact hne h0
  · exact f.symmPowerLData_completed_ne_zero_of_one_lt_re hN hk hkeven hχ hm hgt hρ

/-- On the open right half-plane `0 < s.re`, the uncompleted and completed `m`-th symmetric-power
`L`-functions (`1 ≤ m`) have the exact same zeros. -/
@[megatheorem_corollary]
theorem symmPowerLData_lFunction_zero_iff_completed_zero_of_re_pos (hN : Squarefree N)
    (hk : 2 ≤ k) (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m)
    {s : ℂ} (hs : 0 < s.re) :
    lFunction (f.symmPowerLData m) s = 0 ↔ (f.symmPowerLData m).completed s = 0 := by
  have hγ := f.symmPowerLData_gammaFactor_ne_zero_of_re_pos (by omega) m hs
  have hpow : (((f.symmPowerLData m).conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr (f.symmPowerLData m).conductor.ne_zero))
  rw [PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction
      (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)
      (f.polarOrder_symmPowerLData_apply_of_one_le hm s) hγ,
    mul_eq_zero, or_iff_right (mul_ne_zero hpow hγ)]

/-- Summability of the real-part zero sum `∑' ρ, m(ρ) * Re(1 / (s - ρ))` for `f.symmPowerLData m`
on `1 < s.re`. -/
@[megatheorem_corollary]
theorem summable_symmPowerLData_completedZeroMult_mul_re_inv_sub (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : (f.symmPowerLData m).completedZeroSupport ↦
      ((f.symmPowerLData m).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) :=
  AnalyticLFunctionData.summable_completedZeroMult_mul_re_inv_sub
    (f.polarOrder_symmPowerLData_of_one_le hm)
    (PaperLib.LSeries.IsSelfDual.isSelfDualOffZero (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ m))
    (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)
    (f.symmPowerLData_hasFunctionalEquation hN hk hkeven hχ hm)
    (f.symmPowerLData_orderLE hN hk hkeven hχ hm)
    (f.symmPowerLData_zero_mem_strip hN hk hkeven hχ hm) hs

/-- **Hadamard partial-fraction expansion for symmetric-power `L`-functions** (`1 ≤ m`, `1 < s.re`):
`-(logDeriv (LSeries (f.symmPowerCoeff m)) s).re` equals `(m / 2) * log N` plus the explicit
digamma archimedean sum minus the sum over nontrivial zeros of `(f.symmPowerLData m).completed`. -/
@[megatheorem_corollary]
theorem neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {m : ℕ} (hm : 1 ≤ m)
    {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (LSeries (f.symmPowerCoeff m)) s).re =
      (m : ℝ) / 2 * Real.log N +
        (((symmPowerGammaR m).map fun μ ↦
            (Complex.digamma ((s + μ) / 2)).re / 2 - Real.log Real.pi / 2).sum +
          ((symmPowerGammaC k m).map fun ν ↦
            (Complex.digamma (s + ν)).re - Real.log (2 * Real.pi)).sum) -
        ∑' ρ : (f.symmPowerLData m).completedZeroSupport,
          ((f.symmPowerLData m).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have habsc : LSeries.abscissaOfAbsConv (f.symmPowerCoeff m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      f.LSeriesSummable_symmPowerCoeff_of_two_le hk m (by simpa using hy)
  have hL_diff : DifferentiableOn ℂ (LSeries (f.symmPowerLData m).coeff) {z | 1 < z.re} := by
    rw [symmPowerLData_coeff]
    exact ((LSeries_analyticOnNhd _).mono fun z hz ↦
      habsc.trans_lt (EReal.coe_lt_coe_iff.mpr (Set.mem_ofPred_eq.mp hz))).differentiableOn
  have hpf := AnalyticLFunctionData.neg_re_logDeriv_LSeries_eq_tsum
    (d := f.symmPowerLData m) (f.polarOrder_symmPowerLData_of_one_le hm)
    (PaperLib.LSeries.IsSelfDual.isSelfDualOffZero (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ m))
    (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)
    (f.symmPowerLData_hasFunctionalEquation hN hk hkeven hχ hm)
    (f.symmPowerLData_orderLE hN hk hkeven hχ hm)
    (f.symmPowerLData_hasDirichletAgreement hN hk hkeven hχ hm)
    (f.symmPowerLData_zero_mem_strip hN hk hkeven hχ hm)
    hs hL_diff
    (by simpa only [symmPowerLData_coeff] using f.LSeries_symmPowerCoeff_ne_zero_of_two_le hk m hs)
    (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos (by omega) m (by linarith))
  have hcond : Real.log (((f.symmPowerLData m).conductor : ℕ) : ℝ) / 2 =
      (m : ℝ) / 2 * Real.log N := by
    rw [symmPowerLData_conductor, coe_symmPowerConductor, Nat.cast_pow, Real.log_pow]
    ring
  rw [symmPowerLData_coeff, hcond,
    f.re_logDeriv_symmPowerLData_gammaFactor_eq (by omega) m (by linarith)] at hpf
  exact hpf

/-- Explicit Hadamard partial fraction for `Sym² f` on `1 < s.re`. -/
@[megatheorem_corollary]
theorem neg_re_logDeriv_LSeries_symmPowerCoeff_two_eq_tsum (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (LSeries (f.symmPowerCoeff 2)) s).re =
      Real.log N +
        ((Complex.digamma ((s + 1) / 2)).re / 2 - Real.log Real.pi / 2 +
          ((Complex.digamma (s + ((k : ℂ) - 1))).re - Real.log (2 * Real.pi))) -
        ∑' ρ : (f.symmPowerLData 2).completedZeroSupport,
          ((f.symmPowerLData 2).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have h := f.neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum hN hk hkeven hχ
    (by norm_num : 1 ≤ 2) hs
  rw [symmPowerGammaR_two, symmPowerGammaC_two] at h
  simp only [Nat.cast_ofNat, Multiset.map_singleton, Multiset.sum_singleton] at h
  exact h.trans (by ring)

/-- Explicit Hadamard partial fraction for `Sym³ f` on `1 < s.re`. -/
@[megatheorem_corollary]
theorem neg_re_logDeriv_LSeries_symmPowerCoeff_three_eq_tsum (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (LSeries (f.symmPowerCoeff 3)) s).re =
      (3 : ℝ) / 2 * Real.log N +
        ((Complex.digamma (s + ((k : ℂ) - 1) / 2)).re +
          (Complex.digamma (s + 3 / 2 * ((k : ℂ) - 1))).re - 2 * Real.log (2 * Real.pi)) -
        ∑' ρ : (f.symmPowerLData 3).completedZeroSupport,
          ((f.symmPowerLData 3).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have h := f.neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum hN hk hkeven hχ
    (by norm_num : 1 ≤ 3) hs
  rw [symmPowerGammaR_three, symmPowerGammaC_three] at h
  simp only [Nat.cast_ofNat, Multiset.map_zero, Multiset.sum_zero, zero_add,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] at h
  exact h.trans (by ring)

/-- Explicit Hadamard partial fraction for `Sym⁴ f` on `1 < s.re`. -/
@[megatheorem_corollary]
theorem neg_re_logDeriv_LSeries_symmPowerCoeff_four_eq_tsum (hN : Squarefree N) (hk : 2 ≤ k)
    (hkeven : Even k) (f : Newform N k) (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (LSeries (f.symmPowerCoeff 4)) s).re =
      2 * Real.log N +
        ((Complex.digamma (s / 2)).re / 2 - Real.log Real.pi / 2 +
          ((Complex.digamma (s + ((k : ℂ) - 1))).re +
            (Complex.digamma (s + 2 * ((k : ℂ) - 1))).re - 2 * Real.log (2 * Real.pi))) -
        ∑' ρ : (f.symmPowerLData 4).completedZeroSupport,
          ((f.symmPowerLData 4).completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have h := f.neg_re_logDeriv_LSeries_symmPowerCoeff_eq_tsum hN hk hkeven hχ
    (by norm_num : 1 ≤ 4) hs
  rw [symmPowerGammaR_four, symmPowerGammaC_four] at h
  simp only [Nat.cast_ofNat, Multiset.map_singleton, add_zero, Multiset.sum_singleton,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons] at h
  exact h.trans (by ring)

end NewtonThorneCorollaries

end HeckeRing.GL2.Newform

end
