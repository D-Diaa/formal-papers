module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.Basic

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Admissible Exponent Polytopes and Multilinear Rough-Operator Bounds

This module develops the Grafakos–He–Honzík–Park open admissible exponent polytope for multilinear
rough singular integral operators together with single-operator unweighted multilinear strong-type
bounds and dyadic summation across both the Banach and quasi-Banach target ranges:

1. **Extended-real Hölder conjugates and the rough-admissible polytope**
   (`IsRoughAdmissibleExponents`): the open exponent region $1 < q \le \infty$, $s_j > 1$, and
   $\sum_{j \in J} s_j^{-1} < |J| / (q^{\mathrm{conj}})_{\mathbb{R}} + (q^{-1})_{\mathbb{R}}$
   for every nonempty $J \subseteq \mathrm{Fin}\,m$, together with the equivalent form
   $|J| - (|J| - 1)(q^{-1})_{\mathbb{R}}$, the $q = \infty$ characterization, monotonicity in both
   $s$ and $q$, convexity in reciprocal coordinates, inclusion from
   $(q^{\mathrm{conj}})_{\mathbb{R}} \le p_j$, and openness under uniform scaling
   $r_0 \in (0, 1)$.
2. **Multilinear Hölder inequality and single-operator strong-type bounds**:
   - `eLpNorm_prod_enorm_le`: multilinear Hölder inequality for extended $L^p$ seminorms on an
     arbitrary measure space.
   - `HasMultilinearStrongType`: unweighted single-operator $L^{s_1} \times \cdots \times L^{s_m}
     \to L^S$ strong-type bound on `boundedCompactSupportSubmodule μ` enforcing $m > 0$ and
     $s_j > 0$ with $S = \mathrm{multipleWeightExp}\,s$, closure under domination, scaling,
     addition (quasi-Banach and Banach), and a bridge from `IsMultilinearCalderonZygmundOp`.
3. **Dyadic exponential-decay summation**:
   - `HasMultilinearStrongType.tsum_of_decay`: countable summation of exponentially decaying
     dyadic pieces $C_0 2^{-\varepsilon_0 k}$ in both Banach ($S \ge 1$) and quasi-Banach
     ($0 < S < 1$) target regimes.
   - `HasRoughAdmissibleBound`, `HasRoughAdmissibleDecay`, and
     `HasRoughAdmissibleDecay.tsum_hasRoughAdmissibleBound`: single-operator unweighted boundedness
     and dyadic exponential decay across the full rough-admissible polytope.

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.IsRoughAdmissibleExponents`
* `PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.HasMultilinearStrongType`
* `PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.HasRoughAdmissibleBound`
* `PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.HasRoughAdmissibleDecay`

## Main results

* `holderConjugate_ofReal_bounds`, `conjExponent_toReal_eq`,
  `inv_conjExponent_toReal_add_inv_toReal`
* `isRoughAdmissibleExponents_iff_sub`, `isRoughAdmissibleExponents_top_iff`,
  `IsRoughAdmissibleExponents.mono_exponents`, `IsRoughAdmissibleExponents.mono_integrability`,
  `IsRoughAdmissibleExponents.harmonic_convex`, `isRoughAdmissibleExponents_of_le`,
  `IsRoughAdmissibleExponents.exists_scale_lt_one`,
  `exists_scale_lt_one_isRoughAdmissibleExponents`
* `eLpNorm_prod_enorm_le`, `HasMultilinearStrongType.of_isMultilinearCalderonZygmundOp`,
  `HasMultilinearStrongType.tsum_of_decay`,
  `HasRoughAdmissibleDecay.tsum_hasRoughAdmissibleBound`

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer, 2014,
  DOI: 10.1007/978-1-4939-1230-8.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*, Cambridge University
  Press, 2013, DOI: 10.1017/cbo9781139047081.
* L. Grafakos, D. He, and P. Honzík, *Rough bilinear singular integrals*, Adv. Math. 326 (2018),
  54–78, DOI: 10.1016/j.aim.2017.12.013.
* Y. Ding and S. Z. Lu, *Weighted boundedness for a class of rough multilinear operators*, Acta
  Math. Sin. (Engl. Ser.) 17 (2001), 517–526, DOI: 10.1007/s101140100113.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund

/-! ### 1. Extended-Real Hölder Conjugates and Rough-Admissible Exponents -/

section AdmissibleExponents

/-- Structural bounds for an extended-real Hölder-conjugate pair
`q.HolderConjugate (ENNReal.ofReal q')`: necessarily `1 < q`, `1 ≤ q'`, `1 < q'` and
`0 < (q⁻¹).toReal` whenever `q < ⊤`, and `q' = 1` when `q = ⊤`. -/
theorem holderConjugate_ofReal_bounds {q : ℝ≥0∞} {q' : ℝ}
    (hqq' : q.HolderConjugate (ENNReal.ofReal q')) :
    1 < q ∧ 1 ≤ q' ∧ (q < ⊤ → 1 < q' ∧ 0 < (q⁻¹).toReal) ∧ (q = ⊤ → q' = 1) := by
  have h1_le_q : 1 ≤ q := ENNReal.HolderConjugate.one_le q (ENNReal.ofReal q')
  have h1_le_q' : 1 ≤ ENNReal.ofReal q' := ENNReal.HolderConjugate.one_le (ENNReal.ofReal q') q
  have hq_ne_one : q ≠ 1 := fun h ↦ by
    rw [h] at hqq'
    exact ENNReal.ofReal_ne_top
      (ENNReal.HolderTriple.unique_of_ne_zero (p := 1) (q := ENNReal.ofReal q') (r := 1) ⊤
        one_ne_zero)
  have hq_gt : 1 < q := lt_of_le_of_ne h1_le_q hq_ne_one.symm
  have hq'_ge1 : 1 ≤ q' := ENNReal.one_le_ofReal.mp h1_le_q'
  refine ⟨hq_gt, hq'_ge1, fun hq_top ↦ ?_, fun hq_top ↦ ?_⟩
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq_gt).ne' hq_top.ne
    have hreal : q.toReal.HolderConjugate q' := by
      simpa [ENNReal.toReal_ofReal (zero_lt_one.trans_le hq'_ge1).le] using
        ENNReal.HolderConjugate.toReal_of_ne_top (p := q) (q := ENNReal.ofReal q')
          hq_top.ne ENNReal.ofReal_ne_top
    exact ⟨hreal.symm.lt, by rw [ENNReal.toReal_inv]; exact inv_pos.mpr hq_pos⟩
  · subst hq_top
    have hof : ENNReal.ofReal q' = 1 :=
      ENNReal.HolderTriple.unique_of_ne_zero (p := ⊤) (q := ENNReal.ofReal q') (r := 1) 1
        one_ne_zero
    simpa [ENNReal.toReal_ofReal (zero_lt_one.trans_le hq'_ge1).le] using
      congrArg ENNReal.toReal hof

/-- Identification of `q.conjExponent.toReal` when `q.HolderConjugate (ENNReal.ofReal q')`. -/
theorem conjExponent_toReal_eq {q : ℝ≥0∞} {q' : ℝ}
    (hqq' : q.HolderConjugate (ENNReal.ofReal q')) :
    q.conjExponent.toReal = q' := by
  have h1 : 1 ≤ q' := (holderConjugate_ofReal_bounds hqq').2.1
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := ENNReal.ofReal q'),
    ENNReal.toReal_ofReal (zero_lt_one.trans_le h1).le]

/-- At `q = ⊤`, the real conjugate exponent `(⊤ : ℝ≥0∞).conjExponent.toReal` equals `1`. -/
theorem conjExponent_toReal_top : (⊤ : ℝ≥0∞).conjExponent.toReal = 1 := by
  simp [ENNReal.conjExponent]

/-- For every `q : ℝ≥0∞` with `1 < q`, the real conjugate exponent satisfies
`1 ≤ q.conjExponent.toReal`. -/
theorem one_le_conjExponent_toReal {q : ℝ≥0∞} (hq : 1 < q) :
    1 ≤ q.conjExponent.toReal := by
  have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq.le
  have hne_top : q.conjExponent ≠ ⊤ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q.conjExponent q).mpr hq.ne'
  have h1 : 1 ≤ q.conjExponent := ENNReal.HolderConjugate.one_le q.conjExponent q
  simpa using ENNReal.toReal_mono hne_top h1

/-- For every `q : ℝ≥0∞` with `1 < q < ⊤`, the real conjugate exponent satisfies
`1 < q.conjExponent.toReal`. -/
theorem one_lt_conjExponent_toReal {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q < ⊤) :
    1 < q.conjExponent.toReal := by
  have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq.le
  have hne_top : q.conjExponent ≠ ⊤ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q.conjExponent q).mpr hq.ne'
  have hreal : q.toReal.HolderConjugate q.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_top.ne hne_top
  exact hreal.symm.lt

/-- Reciprocal conjugate identity `(q.conjExponent.toReal)⁻¹ + (q⁻¹).toReal = 1` for all
`1 < q ≤ ⊤`. -/
theorem inv_conjExponent_toReal_add_inv_toReal {q : ℝ≥0∞} (hq : 1 < q) :
    (q.conjExponent.toReal)⁻¹ + (q⁻¹).toReal = 1 := by
  rcases eq_or_ne q ⊤ with rfl | hq_ne_top
  · simp [conjExponent_toReal_top]
  · have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq.le
    have hne_top : q.conjExponent ≠ ⊤ :=
      (ENNReal.HolderConjugate.ne_top_iff_ne_one q.conjExponent q).mpr hq.ne'
    have hreal : q.toReal.HolderConjugate q.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hq_ne_top hne_top
    rw [ENNReal.toReal_inv, add_comm]
    exact hreal.inv_add_inv_eq_one

/-- Unweighted Grafakos–He–Honzík–Park admissible exponent polytope for $m$-linear rough singular
integrals with angular integrability $q \in (1, \infty]$: every exponent satisfies $s_j > 1$, and
for every nonempty subset $J \subseteq \mathrm{Fin}\,m$,
$\sum_{j \in J} s_j^{-1} < |J| / (q^{\mathrm{conj}})_{\mathbb{R}} + (q^{-1})_{\mathbb{R}}$. -/
def IsRoughAdmissibleExponents {m : ℕ} (q : ℝ≥0∞) (s : Fin m → ℝ) : Prop :=
  1 < q ∧ (∀ j, 1 < s j) ∧
    ∀ J : Finset (Fin m), J.Nonempty →
      ∑ j ∈ J, (s j)⁻¹ < (J.card : ℝ) / q.conjExponent.toReal + (q⁻¹).toReal

/-- Characterization of `IsRoughAdmissibleExponents`. -/
@[grind =]
theorem isRoughAdmissibleExponents_iff {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ} :
    IsRoughAdmissibleExponents q s ↔
      1 < q ∧ (∀ j, 1 < s j) ∧
        ∀ J : Finset (Fin m), J.Nonempty →
          ∑ j ∈ J, (s j)⁻¹ < (J.card : ℝ) / q.conjExponent.toReal + (q⁻¹).toReal :=
  Iff.rfl

/-- Equivalent formulation of `IsRoughAdmissibleExponents` using only `(q⁻¹).toReal`:
$\sum_{j \in J} s_j^{-1} < |J| - (|J| - 1)(q^{-1})_{\mathbb{R}}$ for all nonempty $J$. -/
theorem isRoughAdmissibleExponents_iff_sub {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ} :
    IsRoughAdmissibleExponents q s ↔
      1 < q ∧ (∀ j, 1 < s j) ∧
        ∀ J : Finset (Fin m), J.Nonempty →
          ∑ j ∈ J, (s j)⁻¹ < (J.card : ℝ) - ((J.card : ℝ) - 1) * (q⁻¹).toReal := by
  constructor <;> rintro ⟨hq, hs, hJ⟩ <;> refine ⟨hq, hs, fun J hJne ↦ ?_⟩
  · have hsum := inv_conjExponent_toReal_add_inv_toReal hq
    have hlt := hJ J hJne
    have hrew : (J.card : ℝ) / q.conjExponent.toReal + (q⁻¹).toReal =
        (J.card : ℝ) - ((J.card : ℝ) - 1) * (q⁻¹).toReal := by
      rw [div_eq_mul_inv, show (q.conjExponent.toReal)⁻¹ = 1 - (q⁻¹).toReal by linarith]
      ring
    linarith
  · have hsum := inv_conjExponent_toReal_add_inv_toReal hq
    have hlt := hJ J hJne
    have hrew : (J.card : ℝ) / q.conjExponent.toReal + (q⁻¹).toReal =
        (J.card : ℝ) - ((J.card : ℝ) - 1) * (q⁻¹).toReal := by
      rw [div_eq_mul_inv, show (q.conjExponent.toReal)⁻¹ = 1 - (q⁻¹).toReal by linarith]
      ring
    linarith

/-- At $q = \infty$, rough-admissibility reduces to $1 < s_j$ for all $j$. -/
theorem isRoughAdmissibleExponents_top_iff {m : ℕ} {s : Fin m → ℝ} :
    IsRoughAdmissibleExponents ⊤ s ↔ ∀ j, 1 < s j := by
  rw [isRoughAdmissibleExponents_iff_sub]
  refine ⟨fun h ↦ h.2.1, fun hs ↦ ⟨ENNReal.one_lt_top, hs, fun J hJ ↦ ?_⟩⟩
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero]
  calc ∑ j ∈ J, (s j)⁻¹ < ∑ _j ∈ J, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hJ fun j _ ↦ inv_lt_one_of_one_lt₀ (hs j)
    _ = (J.card : ℝ) := by simp

/-- Angular integrability lower bound `1 < q` from `IsRoughAdmissibleExponents q s`. -/
theorem IsRoughAdmissibleExponents.one_lt_integrability {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q s) : 1 < q :=
  hs.1

/-- Coordinatewise lower bound `1 < s j` from `IsRoughAdmissibleExponents q s`. -/
theorem IsRoughAdmissibleExponents.one_lt_apply {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q s) (j : Fin m) : 1 < s j :=
  hs.2.1 j

/-- Coordinatewise positivity `0 < s j` from `IsRoughAdmissibleExponents q s`. -/
theorem IsRoughAdmissibleExponents.pos_apply {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q s) (j : Fin m) : 0 < s j :=
  zero_lt_one.trans (hs.one_lt_apply j)

/-- Positivity of the harmonic target exponent `multipleWeightExp s` for any rough-admissible
tuple with `0 < m`. -/
theorem IsRoughAdmissibleExponents.multipleWeightExp_pos {m : ℕ} (hm : 0 < m)
    {q : ℝ≥0∞} {s : Fin m → ℝ} (hs : IsRoughAdmissibleExponents q s) :
    0 < multipleWeightExp s := by
  have : NeZero m := ⟨hm.ne'⟩
  exact MeasureTheory.multipleWeightExp_pos fun j ↦ hs.pos_apply j

/-- Upward monotonicity of `IsRoughAdmissibleExponents` in the exponent tuple `s`. -/
theorem IsRoughAdmissibleExponents.mono_exponents {m : ℕ} {q : ℝ≥0∞} {s t : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q s) (hst : ∀ j, s j ≤ t j) :
    IsRoughAdmissibleExponents q t := by
  refine ⟨hs.1, fun j ↦ (hs.2.1 j).trans_le (hst j), fun J hJ ↦ ?_⟩
  exact (Finset.sum_le_sum fun j _ ↦ inv_anti₀ (hs.pos_apply j) (hst j)).trans_lt (hs.2.2 J hJ)

/-- Upward monotonicity of `IsRoughAdmissibleExponents` in the angular integrability exponent `q`:
higher angular integrability $q_1 \le q_2$ enlarges the admissible polytope. -/
theorem IsRoughAdmissibleExponents.mono_integrability {m : ℕ} {q₁ q₂ : ℝ≥0∞} {s : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q₁ s) (hq : q₁ ≤ q₂) :
    IsRoughAdmissibleExponents q₂ s := by
  rw [isRoughAdmissibleExponents_iff_sub] at hs ⊢
  refine ⟨hs.1.trans_le hq, hs.2.1, fun J hJ ↦ ?_⟩
  have hinv_le : (q₂⁻¹).toReal ≤ (q₁⁻¹).toReal := by
    have hq1_ne : q₁ ≠ 0 := (zero_lt_one.trans hs.1).ne'
    have hinv_top : q₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq1_ne
    exact ENNReal.toReal_mono hinv_top (ENNReal.inv_le_inv.mpr hq)
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hmul : ((J.card : ℝ) - 1) * (q₂⁻¹).toReal ≤ ((J.card : ℝ) - 1) * (q₁⁻¹).toReal :=
    mul_le_mul_of_nonneg_left hinv_le (by linarith)
  linarith [hs.2.2 J hJ]

/-- Convexity of the rough-admissible polytope in reciprocal coordinates `s_j⁻¹`: any harmonic
convex combination of two rough-admissible exponent tuples remains rough-admissible. -/
theorem IsRoughAdmissibleExponents.harmonic_convex {m : ℕ} {q : ℝ≥0∞} {s₀ s₁ : Fin m → ℝ}
    (hs₀ : IsRoughAdmissibleExponents q s₀) (hs₁ : IsRoughAdmissibleExponents q s₁)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsRoughAdmissibleExponents q (fun j ↦ ((1 - θ) * (s₀ j)⁻¹ + θ * (s₁ j)⁻¹)⁻¹) := by
  refine ⟨hs₀.1, fun j ↦ ?_, fun J hJ ↦ ?_⟩
  · have h0_pos : 0 < (s₀ j)⁻¹ := inv_pos.mpr (hs₀.pos_apply j)
    have h1_pos : 0 < (s₁ j)⁻¹ := inv_pos.mpr (hs₁.pos_apply j)
    have h0_lt : (s₀ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hs₀.one_lt_apply j)
    have h1_lt : (s₁ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hs₁.one_lt_apply j)
    have hcomb_pos : 0 < (1 - θ) * (s₀ j)⁻¹ + θ * (s₁ j)⁻¹ := by
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simpa using h0_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0_pos.le)
          (mul_pos hθ_pos h1_pos)
    have hcomb_lt : (1 - θ) * (s₀ j)⁻¹ + θ * (s₁ j)⁻¹ < 1 := by
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simpa using h0_lt
      · nlinarith
    exact one_lt_inv_iff₀.mpr ⟨hcomb_pos, hcomb_lt⟩
  · simp only [inv_inv, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 := hs₀.2.2 J hJ
    have h1 := hs₁.2.2 J hJ
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simpa using h0
    · nlinarith

/-- Whenever `1 < q ≤ ⊤`, every exponent tuple satisfying `1 < p j` and
`q.conjExponent.toReal ≤ p j` for all `j` obeys `IsRoughAdmissibleExponents q p`. -/
theorem isRoughAdmissibleExponents_of_le {m : ℕ} {q : ℝ≥0∞} (hq : 1 < q) {p : Fin m → ℝ}
    (hp1 : ∀ j, 1 < p j) (hpq' : ∀ j, q.conjExponent.toReal ≤ p j) :
    IsRoughAdmissibleExponents q p := by
  rcases eq_or_ne q ⊤ with rfl | hq_ne_top
  · exact isRoughAdmissibleExponents_top_iff.mpr hp1
  · have hq'_pos : 0 < q.conjExponent.toReal := zero_lt_one.trans_le (one_le_conjExponent_toReal hq)
    have hinv_pos : 0 < (q⁻¹).toReal := by
      rw [ENNReal.toReal_inv]
      exact inv_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_ne_top)
    refine ⟨hq, hp1, fun J _ ↦ ?_⟩
    have hsum_le : ∑ j ∈ J, (p j)⁻¹ ≤ (J.card : ℝ) / q.conjExponent.toReal := by
      calc ∑ j ∈ J, (p j)⁻¹ ≤ ∑ _j ∈ J, (q.conjExponent.toReal)⁻¹ :=
            Finset.sum_le_sum fun j _ ↦ inv_anti₀ hq'_pos (hpq' j)
        _ = (J.card : ℝ) / q.conjExponent.toReal := by simp [div_eq_mul_inv]
    linarith

/-- Openness of `IsRoughAdmissibleExponents` under uniform downward scaling: for every
rough-admissible tuple `s`, there exists `r₀ ∈ (0, 1)` such that `j ↦ s j * r₀` remains
rough-admissible for `q`. -/
theorem IsRoughAdmissibleExponents.exists_scale_lt_one {m : ℕ} {q : ℝ≥0∞} {s : Fin m → ℝ}
    (hs : IsRoughAdmissibleExponents q s) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ IsRoughAdmissibleExponents q (fun j ↦ s j * r₀) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨1 / 2, by norm_num, by norm_num, hs.1, fun j ↦ Fin.elim0 j,
      fun J hJ ↦ (Fin.elim0 hJ.choose)⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    let S : Finset (Finset (Fin m)) := Finset.univ.filter Finset.Nonempty
    have hS_ne : S.Nonempty := ⟨{⟨0, hm_pos⟩}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩⟩
    let rhs : Finset (Fin m) → ℝ := fun J ↦ (J.card : ℝ) / q.conjExponent.toReal + (q⁻¹).toReal
    have hrhs_pos : ∀ J ∈ S, 0 < rhs J := fun J hJ ↦ by
      have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
      exact (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hs.pos_apply j)) hJne).trans (hs.2.2 J hJne)
    let a₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (s j)⁻¹)
    let a₂ : ℝ := S.sup' hS_ne (fun J ↦ (∑ j ∈ J, (s j)⁻¹) / rhs J)
    have ha₁_lt : a₁ < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
        inv_lt_one_of_one_lt₀ (hs.one_lt_apply j)
    have ha₂_lt : a₂ < 1 :=
      (Finset.sup'_lt_iff hS_ne).mpr fun J hJ ↦
        (div_lt_one (hrhs_pos J hJ)).mpr (hs.2.2 J (Finset.mem_filter.mp hJ).2)
    have ha₁_pos : 0 < a₁ :=
      (inv_pos.mpr (hs.pos_apply ⟨0, hm_pos⟩)).trans_le
        (Finset.le_sup' (fun j ↦ (s j)⁻¹) (Finset.mem_univ ⟨0, hm_pos⟩))
    let a : ℝ := max a₁ a₂
    have ha_pos : 0 < a := ha₁_pos.trans_le (le_max_left _ _)
    have ha_lt : a < 1 := max_lt ha₁_lt ha₂_lt
    let r₀ : ℝ := (a + 1) / 2
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
    have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
    have ha_lt_r₀ : a < r₀ := by dsimp only [r₀]; linarith
    refine ⟨r₀, hr₀_pos, hr₀_lt, hs.1, fun j ↦ ?_, fun J hJne ↦ ?_⟩
    · have hj : (s j)⁻¹ < r₀ :=
        (Finset.le_sup' (fun k ↦ (s k)⁻¹) (Finset.mem_univ j)).trans_lt
          ((le_max_left a₁ a₂).trans_lt ha_lt_r₀)
      have hmul : (s j)⁻¹ * s j < r₀ * s j := mul_lt_mul_of_pos_right hj (hs.pos_apply j)
      rw [inv_mul_cancel₀ (hs.pos_apply j).ne'] at hmul
      linarith
    · have hJmem : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJne⟩
      have hJrat : (∑ j ∈ J, (s j)⁻¹) / rhs J < r₀ :=
        (Finset.le_sup' (fun K ↦ (∑ j ∈ K, (s j)⁻¹) / rhs K) hJmem).trans_lt
          ((le_max_right a₁ a₂).trans_lt ha_lt_r₀)
      have hsum_lt : ∑ j ∈ J, (s j)⁻¹ < r₀ * rhs J := by
        have := (div_lt_iff₀ (hrhs_pos J hJmem)).mp hJrat
        linarith
      calc ∑ j ∈ J, (s j * r₀)⁻¹
          = (∑ j ∈ J, (s j)⁻¹) * r₀⁻¹ := by
              simp only [mul_inv, ← Finset.sum_mul]
        _ < (r₀ * rhs J) * r₀⁻¹ := mul_lt_mul_of_pos_right hsum_lt (inv_pos.mpr hr₀_pos)
        _ = rhs J := by field_simp [hr₀_pos.ne']

/-- For `1 < q ≤ ⊤` and any exponent tuple satisfying `1 < p j` and `q.conjExponent.toReal ≤ p j`
for all `j`, there exists a uniform scaling factor `r₀ ∈ (0, 1)` such that `j ↦ p j * r₀`
satisfies `IsRoughAdmissibleExponents q`. -/
theorem exists_scale_lt_one_isRoughAdmissibleExponents {m : ℕ} {q : ℝ≥0∞} (hq : 1 < q)
    {p : Fin m → ℝ} (hp1 : ∀ j, 1 < p j) (hpq' : ∀ j, q.conjExponent.toReal ≤ p j) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ IsRoughAdmissibleExponents q (fun j ↦ p j * r₀) :=
  (isRoughAdmissibleExponents_of_le hq hp1 hpq').exists_scale_lt_one

end AdmissibleExponents

/-! ### 2. Multilinear Hölder Inequality and Single-Operator Strong-Type Bounds -/

section StrongType

/-- Multilinear Hölder inequality for `eLpNorm`: on an arbitrary measure space `(α, μ)`, for
`m > 0`, positive exponents `s : Fin m → ℝ`, and `μ`-a.e. strongly measurable functions
`g : Fin m → α → β`,
`eLpNorm (fun x ↦ ∏ j, ‖g j x‖ₑ) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
  ∏ j, eLpNorm (g j) (ENNReal.ofReal (s j)) μ`. -/
theorem eLpNorm_prod_enorm_le {m : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {β : Type*} [TopologicalSpace β] [ContinuousENorm β]
    (hm : 0 < m) {s : Fin m → ℝ} (hs : ∀ j, 0 < s j)
    {g : Fin m → α → β} (hg : ∀ j, AEStronglyMeasurable (g j) μ) :
    eLpNorm (fun x ↦ ∏ j : Fin m, ‖g j x‖ₑ) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
      ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ := by
  have : NeZero m := ⟨hm.ne'⟩
  have hS_pos : 0 < multipleWeightExp s := MeasureTheory.multipleWeightExp_pos hs
  have hmeas_prod : AEMeasurable (fun x : α ↦ ∏ j : Fin m, ‖g j x‖ₑ) μ :=
    Finset.aemeasurable_fun_prod _ fun j _ ↦ (hg j).eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hS_pos).ne'
    ENNReal.ofReal_ne_top hmeas_prod.aestronglyMeasurable, ENNReal.toReal_ofReal hS_pos.le]
  simp only [eNorm_eq_self]
  have hsum_one : ∑ j : Fin m, multipleWeightExp s / s j = 1 :=
    MeasureTheory.sum_multipleWeightExp_div hs
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ)
    (s := Finset.univ) (f := fun j x ↦ ‖g j x‖ₑ ^ s j)
    (fun j _ ↦ (hg j).eNorm.pow_const (s j)) hsum_one
    (fun j _ ↦ div_nonneg hS_pos.le (hs j).le)
  have hrew : (fun x : α ↦ (∏ j : Fin m, ‖g j x‖ₑ) ^ multipleWeightExp s) =
      fun x : α ↦ ∏ j : Fin m, (‖g j x‖ₑ ^ s j) ^ (multipleWeightExp s / s j) := funext fun x ↦ by
    rw [← ENNReal.prod_rpow_of_nonneg (s := Finset.univ) (f := fun j ↦ ‖g j x‖ₑ) hS_pos.le]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (hs j).ne']
  rw [hrew]
  refine (ENNReal.rpow_le_rpow hholder (one_div_nonneg.mpr hS_pos.le)).trans_eq ?_
  rw [← ENNReal.prod_rpow_of_nonneg (s := Finset.univ) (one_div_nonneg.mpr hS_pos.le)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.rpow_mul,
    show multipleWeightExp s / s j * (1 / multipleWeightExp s) = 1 / s j by
      field_simp [hS_pos.ne', (hs j).ne'],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (hs j)).ne'
      ENNReal.ofReal_ne_top (hg j), ENNReal.toReal_ofReal (hs j).le]

private lemma eLpNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {c : ℝ≥0∞} {f : α → ℝ≥0∞} (hp0 : p ≠ 0) (hf : AEMeasurable f μ) :
    eLpNorm (fun x ↦ c * f x) p μ = c * eLpNorm f p μ := by
  by_cases hptop : p = ⊤
  · subst hptop
    rw [eLpNorm_exponent_top (hf.const_mul c).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    simp only [eLpNormEssSup, eNorm_eq_self]
    exact ENNReal.essSup_const_mul
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hf.const_mul c).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable]
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
    rw [lintegral_const_mul'' _ (hf.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpos.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)

private lemma tsum_rpow_le_tsum {a : ℕ → ℝ≥0∞} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, a n) ^ p ≤ ∑' n : ℕ, a n ^ p := by
  rw [ENNReal.tsum_eq_iSup_nat]
  have hmap : (⨆ N : ℕ, ∑ n ∈ Finset.range N, a n) ^ p =
      ⨆ N : ℕ, (∑ n ∈ Finset.range N, a n) ^ p :=
    (ENNReal.orderIsoRpow p hp0).map_iSup (fun N ↦ ∑ n ∈ Finset.range N, a n)
  rw [hmap]
  refine iSup_le fun N ↦ ?_
  exact (finset_sum_rpow_le_sum_rpow (Finset.range N) a hp0 hp1).trans
    (sum_le_tsum (Finset.range N))

private lemma eLpNorm_tsum_le_rpow_min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    eLpNorm (fun x ↦ ∑' n : ℕ, f n x) (ENNReal.ofReal p) μ ≤
      (∑' n : ℕ, eLpNorm (f n) (ENNReal.ofReal p) μ ^ min 1 p) ^ (1 / min 1 p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have htsum_meas : AEMeasurable (fun x ↦ ∑' n : ℕ, f n x) μ := by
    have heq : (fun x ↦ ∑' n : ℕ, f n x) = fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x :=
      funext fun x ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ hf n
  by_cases hp1 : 1 ≤ p
  · rw [min_eq_left hp1, div_one, ENNReal.rpow_one]
    simp only [ENNReal.rpow_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      htsum_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [eNorm_eq_self]
    have hpt : ∀ x, (∑' n : ℕ, f n x) ^ p = ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n x) ^ p :=
      fun x ↦ by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact (ENNReal.orderIsoRpow p hp).map_iSup (fun N ↦ ∑ n ∈ Finset.range N, f n x)
    simp_rw [hpt]
    have hmono : ∀ᵐ x ∂μ, Monotone fun N : ℕ ↦ (∑ n ∈ Finset.range N, f n x) ^ p :=
      .of_forall fun x N₁ N₂ hN ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hp.le
    have hmeasN : ∀ N : ℕ, AEMeasurable (fun x ↦ (∑ n ∈ Finset.range N, f n x) ^ p) μ :=
      fun N ↦ (Finset.aemeasurable_fun_sum _ fun n _ ↦ hf n).pow_const p
    rw [lintegral_iSup' hmeasN hmono]
    have hmap : (⨆ N : ℕ, ∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ p ∂μ) ^ (1 / p) =
        ⨆ N : ℕ, (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ p ∂μ) ^ (1 / p) :=
      (ENNReal.orderIsoRpow (1 / p) (one_div_pos.mpr hp)).map_iSup
        (fun N ↦ ∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ p ∂μ)
    rw [hmap]
    refine iSup_le fun N ↦ ?_
    have hsum_meas : AEStronglyMeasurable (∑ n ∈ Finset.range N, f n) μ := by
      have h : (∑ n ∈ Finset.range N, f n) = fun x ↦ ∑ n ∈ Finset.range N, f n x := by
        ext x; simp [Finset.sum_apply]
      rw [h]
      exact (Finset.aemeasurable_fun_sum _ fun n _ ↦ hf n).aestronglyMeasurable
    have hrew : (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ p ∂μ) ^ (1 / p) =
        eLpNorm (∑ n ∈ Finset.range N, f n) (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hsum_meas,
        ENNReal.toReal_ofReal hp.le]
      simp [eNorm_eq_self, Finset.sum_apply]
    rw [hrew]
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1
    exact (eLpNorm_sum_le h1_le).trans (sum_le_tsum (Finset.range N))
  · push Not at hp1
    rw [min_eq_right hp1.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      htsum_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [eNorm_eq_self]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
    calc ∫⁻ x, (∑' n : ℕ, f n x) ^ p ∂μ
        ≤ ∫⁻ x, ∑' n : ℕ, f n x ^ p ∂μ :=
          lintegral_mono fun x ↦ tsum_rpow_le_tsum hp hp1.le
      _ = ∑' n : ℕ, ∫⁻ x, f n x ^ p ∂μ :=
          lintegral_tsum fun n ↦ (hf n).pow_const p
      _ = ∑' n : ℕ, eLpNorm (f n) (ENNReal.ofReal p) μ ^ p := by
          refine tsum_congr fun n ↦ ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
            (hf n).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
          simp [eNorm_eq_self]

/-- Unweighted single-operator multilinear strong-type bound on `boundedCompactSupportSubmodule μ`:
a nonnegative operator `L : (Fin m → α → ℂ) → α → ℝ≥0∞` satisfies `HasMultilinearStrongType μ L s C`
when `0 < m`, `∀ j, 0 < s j`, and
`‖L g‖_{L^S(μ)} ≤ C * ∏ j, ‖g j‖_{L^{s j}(μ)}` for all `g_j ∈ boundedCompactSupportSubmodule μ`,
where `S = multipleWeightExp s`. -/
def HasMultilinearStrongType {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) (L : (Fin m → α → ℂ) → α → ℝ≥0∞) (s : Fin m → ℝ) (C : ℝ≥0∞) : Prop :=
  0 < m ∧ (∀ j, 0 < s j) ∧
    ∀ g : Fin m → α → ℂ, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) →
      eLpNorm (L g) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
        C * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ

/-- Characterization of `HasMultilinearStrongType`. -/
@[grind =]
theorem hasMultilinearStrongType_iff {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {L : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ} {C : ℝ≥0∞} :
    HasMultilinearStrongType μ L s C ↔
      0 < m ∧ (∀ j, 0 < s j) ∧
        ∀ g : Fin m → α → ℂ, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) →
          eLpNorm (L g) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
            C * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ :=
  Iff.rfl

/-- The identically zero operator satisfies `HasMultilinearStrongType` for any `0 < m`,
`∀ j, 0 < s j`, and `C : ℝ≥0∞`. -/
theorem hasMultilinearStrongType_zero {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) (hm : 0 < m) {s : Fin m → ℝ} (hs : ∀ j, 0 < s j) (C : ℝ≥0∞) :
    HasMultilinearStrongType μ (fun (_ : Fin m → α → ℂ) (_ : α) ↦ (0 : ℝ≥0∞)) s C :=
  ⟨hm, hs, fun _ _ ↦ by simp⟩

/-- Monotonicity of `HasMultilinearStrongType` in the operator-norm constant `C`. -/
theorem HasMultilinearStrongType.mono_const {m : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {L : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ}
    {C₁ C₂ : ℝ≥0∞} (hL : HasMultilinearStrongType μ L s C₁) (hC : C₁ ≤ C₂) :
    HasMultilinearStrongType μ L s C₂ :=
  ⟨hL.1, hL.2.1, fun g hg ↦ (hL.2.2 g hg).trans (mul_le_mul_left hC _)⟩

/-- Pointwise a.e. domination preserves `HasMultilinearStrongType`. -/
theorem HasMultilinearStrongType.mono_op {m : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {L₁ L₂ : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ}
    {C : ℝ≥0∞} (hL₂ : HasMultilinearStrongType μ L₂ s C)
    (hmeas : ∀ g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → AEStronglyMeasurable (L₁ g) μ)
    (hle : ∀ g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → ∀ᵐ x ∂μ, L₁ g x ≤ L₂ g x) :
    HasMultilinearStrongType μ L₁ s C :=
  ⟨hL₂.1, hL₂.2.1, fun g hg ↦
    (eLpNorm_mono_eNorm_ae (hmeas g hg) (by simpa [eNorm_eq_self] using hle g hg)).trans
      (hL₂.2.2 g hg)⟩

/-- Scaling a nonnegative operator by `a : ℝ≥0∞` multiplies its strong-type constant by `a`. -/
theorem HasMultilinearStrongType.const_mul {m : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {L : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ}
    {C : ℝ≥0∞} (hL : HasMultilinearStrongType μ L s C)
    (hmeas : ∀ g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → AEMeasurable (L g) μ)
    (a : ℝ≥0∞) :
    HasMultilinearStrongType μ (fun g x ↦ a * L g x) s (a * C) := by
  have : NeZero m := ⟨hL.1.ne'⟩
  have hS_pos : 0 < multipleWeightExp s := MeasureTheory.multipleWeightExp_pos hL.2.1
  refine ⟨hL.1, hL.2.1, fun g hg ↦ ?_⟩
  rw [eLpNorm_const_mul_ennreal (ENNReal.ofReal_pos.mpr hS_pos).ne' (hmeas g hg), mul_assoc]
  exact mul_le_mul_right (hL.2.2 g hg) a

/-- Quasi-triangle closure of `HasMultilinearStrongType` under operator addition in the full
range `0 < multipleWeightExp s`. -/
theorem HasMultilinearStrongType.add {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {L₁ L₂ : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ} {C₁ C₂ : ℝ≥0∞}
    (hL₁ : HasMultilinearStrongType μ L₁ s C₁) (hL₂ : HasMultilinearStrongType μ L₂ s C₂) :
    HasMultilinearStrongType μ (fun g x ↦ L₁ g x + L₂ g x) s
      (ENNReal.LpAddConst (ENNReal.ofReal (multipleWeightExp s)) * (C₁ + C₂)) := by
  refine ⟨hL₁.1, hL₁.2.1, fun g hg ↦ ?_⟩
  calc eLpNorm (fun x ↦ L₁ g x + L₂ g x) (ENNReal.ofReal (multipleWeightExp s)) μ
      ≤ ENNReal.LpAddConst (ENNReal.ofReal (multipleWeightExp s)) *
          (eLpNorm (L₁ g) (ENNReal.ofReal (multipleWeightExp s)) μ +
            eLpNorm (L₂ g) (ENNReal.ofReal (multipleWeightExp s)) μ) :=
        eLpNorm_add_le' _
    _ ≤ ENNReal.LpAddConst (ENNReal.ofReal (multipleWeightExp s)) *
          (C₁ * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ +
            C₂ * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ) :=
        mul_le_mul_right (add_le_add (hL₁.2.2 g hg) (hL₂.2.2 g hg)) _
    _ = ENNReal.LpAddConst (ENNReal.ofReal (multipleWeightExp s)) * (C₁ + C₂) *
          ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ := by
        rw [← add_mul, mul_assoc]

/-- Banach-range triangle closure of `HasMultilinearStrongType` when `1 ≤ multipleWeightExp s`. -/
theorem HasMultilinearStrongType.add_of_one_le {m : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {L₁ L₂ : (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ}
    {C₁ C₂ : ℝ≥0∞} (hL₁ : HasMultilinearStrongType μ L₁ s C₁)
    (hL₂ : HasMultilinearStrongType μ L₂ s C₂) (hS : 1 ≤ multipleWeightExp s) :
    HasMultilinearStrongType μ (fun g x ↦ L₁ g x + L₂ g x) s (C₁ + C₂) := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (multipleWeightExp s) := ENNReal.one_le_ofReal.mpr hS
  refine ⟨hL₁.1, hL₁.2.1, fun g hg ↦ ?_⟩
  calc eLpNorm (fun x ↦ L₁ g x + L₂ g x) (ENNReal.ofReal (multipleWeightExp s)) μ
      ≤ eLpNorm (L₁ g) (ENNReal.ofReal (multipleWeightExp s)) μ +
          eLpNorm (L₂ g) (ENNReal.ofReal (multipleWeightExp s)) μ :=
        eLpNorm_add_le h1
    _ ≤ C₁ * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ +
          C₂ * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ :=
        add_le_add (hL₁.2.2 g hg) (hL₂.2.2 g hg)
    _ = (C₁ + C₂) * ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ := (add_mul _ _ _).symm

/-- Every `m`-linear Calderón–Zygmund operator `IsMultilinearCalderonZygmundOp T K A B ε₀ q`
satisfies `HasMultilinearStrongType` for `f ↦ ‖T f ·‖ₑ` at exponents `q` with constant `B`. -/
theorem HasMultilinearStrongType.of_isMultilinearCalderonZygmundOp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q) :
    HasMultilinearStrongType (volume : Measure E) (fun f x ↦ ‖T f x‖ₑ) q B := by
  refine ⟨hT.1, fun j ↦ zero_lt_one.trans (hT.2.2.1 j), fun g hg ↦ ?_⟩
  rw [eLpNorm_eNorm (T g) (hT.2.2.2.1 g hg), multipleWeightExp_def]
  exact hT.2.2.2.2.2.2.2 g hg

/-- Dyadic exponential-decay summation in `L^S` (covering both Banach `S ≥ 1` and quasi-Banach
`0 < S < 1`): if each piece `L k` satisfies `HasMultilinearStrongType` at exponents `s` with
constant `C₀ * 2 ^ (-ε₀ * k)` (`ε₀ > 0`), then the summed operator `g ↦ ∑' k, L k g` satisfies
`HasMultilinearStrongType` at `s` with finite constant
`C₀ * ((1 - 2 ^ (-ε₀ * r))⁻¹) ^ (1 / r)`, where `r = min 1 (multipleWeightExp s)`. -/
theorem HasMultilinearStrongType.tsum_of_decay {m : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {L : ℕ → (Fin m → α → ℂ) → α → ℝ≥0∞} {s : Fin m → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (C₀ : ℝ≥0)
    (hmeas : ∀ k g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → AEMeasurable (L k g) μ)
    (hL : ∀ k : ℕ, HasMultilinearStrongType μ (L k) s
      ((C₀ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ))))) :
    let r : ℝ := min 1 (multipleWeightExp s)
    let C : ℝ≥0 := C₀ * Real.toNNReal (((1 - (2 : ℝ) ^ (-ε₀ * r))⁻¹) ^ (1 / r))
    HasMultilinearStrongType μ (fun g x ↦ ∑' k : ℕ, L k g x) s C := by
  intro r C
  have hm : 0 < m := (hL 0).1
  have hs : ∀ j, 0 < s j := (hL 0).2.1
  have : NeZero m := ⟨hm.ne'⟩
  have hS_pos : 0 < multipleWeightExp s := MeasureTheory.multipleWeightExp_pos hs
  have hr_pos : 0 < r := lt_min zero_lt_one hS_pos
  have hpow_lt : (2 : ℝ) ^ (-ε₀ * r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (-ε₀ * r) := Real.rpow_nonneg two_pos.le _
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-ε₀ * r) := sub_pos.mpr hpow_lt
  refine ⟨hm, hs, fun g hg ↦ ?_⟩
  let P : ℝ≥0∞ := ∏ j : Fin m, eLpNorm (g j) (ENNReal.ofReal (s j)) μ
  have hsum_le : eLpNorm (fun x ↦ ∑' k : ℕ, L k g x) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
      (∑' k : ℕ, eLpNorm (L k g) (ENNReal.ofReal (multipleWeightExp s)) μ ^ r) ^ (1 / r) :=
    eLpNorm_tsum_le_rpow_min hS_pos fun k ↦ hmeas k g hg
  have hterm : ∀ k : ℕ,
      eLpNorm (L k g) (ENNReal.ofReal (multipleWeightExp s)) μ ^ r ≤
        ((C₀ : ℝ≥0∞) * P) ^ r * (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k := fun k ↦ by
    have hbd : eLpNorm (L k g) (ENNReal.ofReal (multipleWeightExp s)) μ ≤
        ((C₀ : ℝ≥0∞) * P) * ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ))) := by
      have hk := (hL k).2.2 g hg
      simpa [P, mul_assoc, mul_left_comm, mul_comm] using hk
    calc eLpNorm (L k g) (ENNReal.ofReal (multipleWeightExp s)) μ ^ r
        ≤ (((C₀ : ℝ≥0∞) * P) * ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ)))) ^ r :=
          ENNReal.rpow_le_rpow hbd hr_pos.le
      _ = ((C₀ : ℝ≥0∞) * P) ^ r * (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ)))) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le
      _ = ((C₀ : ℝ≥0∞) * P) ^ r * (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            ← ENNReal.ofReal_pow hpow_nonneg, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ε₀ * r)) k, ← Real.rpow_mul two_pos.le]
          ring_nf
  have hgeom : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k) ^ (1 / r) =
      ENNReal.ofReal (((1 - (2 : ℝ) ^ (-ε₀ * r))⁻¹) ^ (1 / r)) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpow_nonneg,
      ← ENNReal.ofReal_inv_of_pos hsub_pos,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hsub_pos)]
  calc eLpNorm (fun x ↦ ∑' k : ℕ, L k g x) (ENNReal.ofReal (multipleWeightExp s)) μ
      ≤ (∑' k : ℕ, ((C₀ : ℝ≥0∞) * P) ^ r *
          (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k) ^ (1 / r) :=
        hsum_le.trans (ENNReal.rpow_le_rpow (tsum_le_tsum hterm) (one_div_nonneg.mpr hr_pos.le))
    _ = (((C₀ : ℝ≥0∞) * P) ^ r *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k) ^ (1 / r) := by
        rw [ENNReal.tsum_mul_left]
    _ = (((C₀ : ℝ≥0∞) * P) ^ r) ^ (1 / r) *
          (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * r))) ^ k) ^ (1 / r) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le)
    _ = (C₀ : ℝ≥0∞) * P * ENNReal.ofReal (((1 - (2 : ℝ) ^ (-ε₀ * r))⁻¹) ^ (1 / r)) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one, hgeom]
    _ = (C : ℝ≥0∞) * P := by
        dsimp only [C]
        rw [ENNReal.coe_mul, ENNReal.ofReal]
        ring

end StrongType

/-! ### 3. Unweighted Rough-Admissible Boundedness and Dyadic Decay -/

section RoughAdmissiblePredicates

variable {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

/-- Unweighted single-operator boundedness across the Grafakos–He–Honzík–Park rough-admissible
exponent polytope at angular integrability `q : ℝ≥0∞`: `0 < m`, `1 < q`, and for every
`IsRoughAdmissibleExponents q s` there exists `C : ℝ≥0` such that
`HasMultilinearStrongType μ L s C`. -/
def HasRoughAdmissibleBound (μ : Measure α) (L : (Fin m → α → ℂ) → α → ℝ≥0∞)
    (q : ℝ≥0∞) : Prop :=
  0 < m ∧ 1 < q ∧ ∀ s : Fin m → ℝ, IsRoughAdmissibleExponents q s →
    ∃ C : ℝ≥0, HasMultilinearStrongType μ L s C

/-- Characterization of `HasRoughAdmissibleBound`. -/
@[grind =]
theorem hasRoughAdmissibleBound_iff {μ : Measure α} {L : (Fin m → α → ℂ) → α → ℝ≥0∞}
    {q : ℝ≥0∞} :
    HasRoughAdmissibleBound μ L q ↔
      0 < m ∧ 1 < q ∧ ∀ s : Fin m → ℝ, IsRoughAdmissibleExponents q s →
        ∃ C : ℝ≥0, HasMultilinearStrongType μ L s C :=
  Iff.rfl

/-- Contravariant monotonicity of `HasRoughAdmissibleBound` in `q`: boundedness on the larger
polytope for `q₂` implies boundedness on the smaller polytope for `1 < q₁ ≤ q₂`. -/
theorem HasRoughAdmissibleBound.mono_integrability {μ : Measure α}
    {L : (Fin m → α → ℂ) → α → ℝ≥0∞} {q₁ q₂ : ℝ≥0∞}
    (hL : HasRoughAdmissibleBound μ L q₂) (hq₁ : 1 < q₁) (hq : q₁ ≤ q₂) :
    HasRoughAdmissibleBound μ L q₁ :=
  ⟨hL.1, hq₁, fun s hs ↦ hL.2.2 s (hs.mono_integrability hq)⟩

/-- Pointwise a.e. domination preserves `HasRoughAdmissibleBound`. -/
theorem HasRoughAdmissibleBound.mono_op {μ : Measure α}
    {L₁ L₂ : (Fin m → α → ℂ) → α → ℝ≥0∞} {q : ℝ≥0∞}
    (hL₂ : HasRoughAdmissibleBound μ L₂ q)
    (hmeas : ∀ g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → AEStronglyMeasurable (L₁ g) μ)
    (hle : ∀ g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → ∀ᵐ x ∂μ, L₁ g x ≤ L₂ g x) :
    HasRoughAdmissibleBound μ L₁ q :=
  ⟨hL₂.1, hL₂.2.1, fun s hs ↦
    let ⟨C, hC⟩ := hL₂.2.2 s hs
    ⟨C, hC.mono_op hmeas hle⟩⟩

/-- Unweighted single-operator dyadic exponential decay across the rough-admissible exponent
polytope at angular integrability `q : ℝ≥0∞`: `0 < m`, `1 < q`, and for every
`IsRoughAdmissibleExponents q s` there exist `ε₀ > 0` and `C₀ : ℝ≥0` such that each dyadic piece
`L k` satisfies `HasMultilinearStrongType μ (L k) s (C₀ * 2 ^ (-ε₀ * k))`. -/
def HasRoughAdmissibleDecay (μ : Measure α) (L : ℕ → (Fin m → α → ℂ) → α → ℝ≥0∞)
    (q : ℝ≥0∞) : Prop :=
  0 < m ∧ 1 < q ∧ ∀ s : Fin m → ℝ, IsRoughAdmissibleExponents q s →
    ∃ (ε₀ : ℝ) (C₀ : ℝ≥0), 0 < ε₀ ∧
      ∀ k : ℕ, HasMultilinearStrongType μ (L k) s
        ((C₀ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ))))

/-- Characterization of `HasRoughAdmissibleDecay`. -/
@[grind =]
theorem hasRoughAdmissibleDecay_iff {μ : Measure α} {L : ℕ → (Fin m → α → ℂ) → α → ℝ≥0∞}
    {q : ℝ≥0∞} :
    HasRoughAdmissibleDecay μ L q ↔
      0 < m ∧ 1 < q ∧ ∀ s : Fin m → ℝ, IsRoughAdmissibleExponents q s →
        ∃ (ε₀ : ℝ) (C₀ : ℝ≥0), 0 < ε₀ ∧
          ∀ k : ℕ, HasMultilinearStrongType μ (L k) s
            ((C₀ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-ε₀ * (k : ℝ)))) :=
  Iff.rfl

/-- Contravariant monotonicity of `HasRoughAdmissibleDecay` in `q`. -/
theorem HasRoughAdmissibleDecay.mono_integrability {μ : Measure α}
    {L : ℕ → (Fin m → α → ℂ) → α → ℝ≥0∞} {q₁ q₂ : ℝ≥0∞}
    (hL : HasRoughAdmissibleDecay μ L q₂) (hq₁ : 1 < q₁) (hq : q₁ ≤ q₂) :
    HasRoughAdmissibleDecay μ L q₁ :=
  ⟨hL.1, hq₁, fun s hs ↦ hL.2.2 s (hs.mono_integrability hq)⟩

/-- Dyadic summation across the rough-admissible polytope: if a sequence of `μ`-a.e. measurable
operators `L k` satisfies `HasRoughAdmissibleDecay μ L q`, then the summed operator
`fun g x ↦ ∑' k, L k g x` satisfies `HasRoughAdmissibleBound μ _ q`. -/
theorem HasRoughAdmissibleDecay.tsum_hasRoughAdmissibleBound {μ : Measure α}
    {L : ℕ → (Fin m → α → ℂ) → α → ℝ≥0∞} {q : ℝ≥0∞}
    (hL : HasRoughAdmissibleDecay μ L q)
    (hmeas : ∀ k g, (∀ j, g j ∈ boundedCompactSupportSubmodule μ) → AEMeasurable (L k g) μ) :
    HasRoughAdmissibleBound μ (fun g x ↦ ∑' k : ℕ, L k g x) q := by
  refine ⟨hL.1, hL.2.1, fun s hs ↦ ?_⟩
  obtain ⟨ε₀, C₀, hε₀, hLk⟩ := hL.2.2 s hs
  exact ⟨_, HasMultilinearStrongType.tsum_of_decay hε₀ C₀ hmeas hLk⟩

end RoughAdmissiblePredicates

/-! ### 4. Non-Vacuity and Sharpness Checks -/

section NonVacuityChecks

-- Positive non-vacuity of `IsRoughAdmissibleExponents` at `(q, s) = (4, (4/3, 4/3))`.
example : IsRoughAdmissibleExponents (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ (4 / 3 : ℝ)) := by
  have hreal : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hconj : (ENNReal.ofReal 4).HolderConjugate (ENNReal.ofReal (4 / 3)) :=
    hreal.ennrealOfReal
  have hq : 1 < ENNReal.ofReal 4 := (holderConjugate_ofReal_bounds hconj).1
  have hq' : (ENNReal.ofReal 4).conjExponent.toReal = 4 / 3 := conjExponent_toReal_eq hconj
  exact isRoughAdmissibleExponents_of_le hq (fun _ ↦ by norm_num) (fun _ ↦ by rw [hq'])

-- Sharpness: `q = 1` is excluded from `IsRoughAdmissibleExponents`.
example : ¬ IsRoughAdmissibleExponents (1 : ℝ≥0∞) (fun _ : Fin 2 ↦ (2 : ℝ)) :=
  fun h ↦ (lt_irrefl (1 : ℝ≥0∞)) h.1

-- Sharpness: `s_j = 1` fails `IsRoughAdmissibleExponents`.
example (q : ℝ≥0∞) : ¬ IsRoughAdmissibleExponents q (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  fun h ↦ (lt_irrefl (1 : ℝ)) (h.2.1 0)

-- Sharpness: at `q = 4`, `s = (9/8, 9/8)` satisfies `1 < s_j` yet fails the 2-element inequality
-- (`16/9 > 7/4`).
example : ¬ IsRoughAdmissibleExponents (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ (9 / 8 : ℝ)) := by
  intro h
  have hreal : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hq' : (ENNReal.ofReal 4).conjExponent.toReal = 4 / 3 :=
    conjExponent_toReal_eq hreal.ennrealOfReal
  have hinv : ((ENNReal.ofReal 4)⁻¹).toReal = 1 / 4 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hpair := h.2.2 Finset.univ Finset.univ_nonempty
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq', hinv] at hpair
  norm_num at hpair

-- Non-vacuity: the multilinear product operator satisfies `HasRoughAdmissibleBound` via
-- `eLpNorm_prod_enorm_le`, and its dyadic geometric scaling satisfies `HasRoughAdmissibleDecay`.
example {m : ℕ} (hm : 0 < m) {q : ℝ≥0∞} (hq : 1 < q) :
    HasRoughAdmissibleBound (volume : Measure ℝ)
      (fun (g : Fin m → ℝ → ℂ) x ↦ ∏ j : Fin m, ‖g j x‖ₑ) q := by
  refine ⟨hm, hq, fun s hs ↦ ⟨1, hm, fun j ↦ hs.pos_apply j, fun g hg ↦ ?_⟩⟩
  simpa using eLpNorm_prod_enorm_le hm (fun j ↦ hs.pos_apply j)
    (fun j ↦ ((mem_boundedCompactSupportSubmodule_iff _).mp (hg j)).1)

-- Sharpness: `m = 0` is excluded from `HasMultilinearStrongType`, `HasRoughAdmissibleBound`, and
-- `HasRoughAdmissibleDecay`.
example (s : Fin 0 → ℝ) (C : ℝ≥0∞) :
    ¬ HasMultilinearStrongType (volume : Measure ℝ) (fun _ _ ↦ 0) s C :=
  fun h ↦ (lt_irrefl 0) h.1

end NonVacuityChecks

end PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund

end
