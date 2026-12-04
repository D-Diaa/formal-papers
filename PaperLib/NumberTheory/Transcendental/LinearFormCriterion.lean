module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Linear-Form Irrationality and Irrationality-Exponent Criteria

This module establishes the quantitative irrationality-exponent predicate
`Real.HasIrrationalityExponentBound`, bridges it directly to the canonical Layer 2 irrationality
exponent `TauCeti.irrationalityExponent`, and proves the Apéry–Beukers–Rhin–Viola–Nesterenko
effective and asymptotic linear-form criteria for irrationality and irrationality-exponent upper
bounds.

## Main declarations

- `Real.HasIrrationalityExponentBound`, `Real.hasIrrationalityExponentBound_def`,
  `Real.hasIrrationalityExponentBound_iff`,
  `Real.hasIrrationalityExponentBound_iff_eventually_int`,
  `Real.hasIrrationalityExponentBound_iff_eventually_nat`,
  `Real.HasIrrationalityExponentBound.mono`, `Real.HasIrrationalityExponentBound.one_le`,
  `Real.HasIrrationalityExponentBound.two_le_of_irrational`,
  `Real.HasIrrationalityExponentBound.not_liouville`: the uniform rational-approximation exponent
  bound and its order-theoretic and filter characterizations.
- `TauCeti.irrationalityExponent_le_of_hasIrrationalityExponentBound`,
  `Real.hasIrrationalityExponentBound_of_irrationalityExponent_le`,
  `Real.hasIrrationalityExponentBound_iff_irrationalityExponent_le`: exact equivalence between
  `Real.HasIrrationalityExponentBound α μ` and `TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ`.
- `Real.hasIrrationalityExponentBound_ratCast`, `Real.hasIrrationalityExponentBound_of_isAlgebraic`,
  `Real.hasIrrationalityExponentBound_sqrt_two`,
  `Real.not_hasIrrationalityExponentBound_of_lt_one`,
  `Real.not_hasIrrationalityExponentBound_sqrt_two_one`,
  `Real.not_hasIrrationalityExponentBound_liouvilleNumber`: non-vacuity and non-tautology witnesses
  via rational numbers, Roth's theorem (`√2` and algebraic reals), and Liouville numbers.
- `Real.linearFormEffectiveThreshold`, `Real.linearFormEffectiveThreshold_def`,
  `Real.one_le_linearFormEffectiveThreshold`, `Real.linearFormEffectiveThreshold_pos`,
  `Real.exp_mul_le_two_mul_of_linearFormEffectiveThreshold_le`, `Real.linearFormDelta`,
  `Real.linearFormDelta_def`, `Real.linearFormDelta_pos`, `Real.two_mul_linearFormDelta_lt`,
  `Real.div_lt_add_of_linearFormDelta`: effective denominator thresholds and slack parameters.
- `Real.exp_le_abs_sub_div_of_linearForm_step`, `Real.nonneg_of_eventually_one_le_of_exp_bound`,
  `Real.denom_growth_nonneg_of_linearForm_bounds`,
  `Real.eventually_one_le_abs_coeff_of_linearForm_bounds`, `Real.nonneg_of_linearForm_bounds`,
  `Real.exp_mul_rpow_le_abs_sub_div_of_linearForm_bounds`,
  `Real.rpow_neg_lt_abs_sub_div_of_linearFormEffectiveThreshold`,
  `Real.forall_pos_exists_rpow_lt_of_linearForm_bounds`,
  `Real.hasIrrationalityExponentBound_of_linearForm_bounds`, `Real.irrational_of_linearForm_bounds`,
  `TauCeti.irrationalityExponent_le_of_linearForm_bounds`: effective and asymptotic
  rational-denominator linear-form criteria giving $\mu(\alpha) \le (c_0 + c_1) / (c_0 - c_2)$.
- `Real.hasIrrationalityExponentBound_of_int_linearForm_bounds`,
  `Real.irrational_of_int_linearForm_bounds`,
  `TauCeti.irrationalityExponent_le_of_int_linearForm_bounds`: integer linear-form specializations
  giving $\mu(\alpha) \le 1 + b / a$.
-/

@[expose] public section

open Filter
open scoped ENNReal

section IrrationalityExponentBound

namespace Real

/-- A real number $\alpha \in \mathbb{R}$ has irrationality exponent bound $\mu \in \mathbb{R}$ if
for every $\varepsilon > 0$ there exists $Q_0 > 0$ such that for all integers $p, q \in \mathbb{Z}$
with $Q_0 \le q$ and $p / q \ne \alpha$, one has $q^{-\mu - \varepsilon} < |\alpha - p / q|$. -/
def HasIrrationalityExponentBound (α μ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Q₀ : ℝ, 0 < Q₀ ∧
    ∀ (p q : ℤ), Q₀ ≤ (q : ℝ) → (p : ℝ) / q ≠ α → (q : ℝ) ^ (-μ - ε) < |α - (p : ℝ) / q|

/-- Definitional equality for `Real.HasIrrationalityExponentBound`. -/
lemma hasIrrationalityExponentBound_def (α μ : ℝ) :
    HasIrrationalityExponentBound α μ =
      (∀ ε > 0, ∃ Q₀ : ℝ, 0 < Q₀ ∧
        ∀ (p q : ℤ), Q₀ ≤ (q : ℝ) → (p : ℝ) / q ≠ α → (q : ℝ) ^ (-μ - ε) < |α - (p : ℝ) / q|) :=
  rfl

/-- Unfolding equivalence for `Real.HasIrrationalityExponentBound`. -/
@[simp, grind =]
lemma hasIrrationalityExponentBound_iff (α μ : ℝ) :
    HasIrrationalityExponentBound α μ ↔
      ∀ ε > 0, ∃ Q₀ : ℝ, 0 < Q₀ ∧
        ∀ (p q : ℤ), Q₀ ≤ (q : ℝ) → (p : ℝ) / q ≠ α → (q : ℝ) ^ (-μ - ε) < |α - (p : ℝ) / q| :=
  Iff.rfl

/-- Filter characterization of `Real.HasIrrationalityExponentBound` along `Filter.atTop` on
$\mathbb{Z}$. -/
lemma hasIrrationalityExponentBound_iff_eventually_int (α μ : ℝ) :
    HasIrrationalityExponentBound α μ ↔
      ∀ ε > 0, ∀ᶠ q : ℤ in atTop, ∀ p : ℤ, (p : ℝ) / q ≠ α →
        (q : ℝ) ^ (-μ - ε) < |α - (p : ℝ) / q| := by
  rw [hasIrrationalityExponentBound_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_atTop]
  refine ⟨fun ⟨Q₀, _, hQ₀⟩ ↦ ⟨⌈Q₀⌉, fun q hq p hne ↦
      hQ₀ p q ((Int.le_ceil Q₀).trans (by exact_mod_cast hq)) hne⟩,
    fun ⟨Q₀, hQ₀⟩ ↦ ⟨max (Q₀ : ℝ) 1, by positivity, fun p q hq hne ↦
      hQ₀ q (by exact_mod_cast le_of_max_le_left hq) p hne⟩⟩

/-- Filter characterization of `Real.HasIrrationalityExponentBound` along `Filter.atTop` on
$\mathbb{N}$. -/
lemma hasIrrationalityExponentBound_iff_eventually_nat (α μ : ℝ) :
    HasIrrationalityExponentBound α μ ↔
      ∀ ε > 0, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (p : ℝ) / q ≠ α →
        (q : ℝ) ^ (-μ - ε) < |α - (p : ℝ) / q| := by
  rw [hasIrrationalityExponentBound_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_atTop]
  refine ⟨fun ⟨Q₀, _, hQ₀⟩ ↦ ⟨⌈Q₀⌉₊, fun q hq p hne ↦ by
      simpa only [Int.cast_natCast] using
        hQ₀ p (q : ℤ) ((Nat.le_ceil Q₀).trans (by exact_mod_cast hq)) (by simpa using hne)⟩,
    fun ⟨N, hN⟩ ↦ ⟨max (N : ℝ) 1, by positivity, fun p q hq hne ↦ ?_⟩⟩
  have hq0 : (0 : ℤ) ≤ q := by
    exact_mod_cast (zero_le_one.trans (le_of_max_le_right hq) : (0 : ℝ) ≤ (q : ℝ))
  lift q to ℕ using hq0
  simpa only [Int.cast_natCast] using
    hN q (by exact_mod_cast le_of_max_le_left hq) p (by simpa using hne)

/-- Monotonicity of `Real.HasIrrationalityExponentBound` in the exponent parameter $\mu$. -/
theorem HasIrrationalityExponentBound.mono {α μ₁ μ₂ : ℝ}
    (h : HasIrrationalityExponentBound α μ₁) (hμ : μ₁ ≤ μ₂) :
    HasIrrationalityExponentBound α μ₂ := by
  rw [hasIrrationalityExponentBound_iff] at h ⊢
  intro ε hε
  obtain ⟨Q₀, _, hQ₀⟩ := h ε hε
  refine ⟨max Q₀ 1, by positivity, fun p q hq hne ↦ ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (le_of_max_le_right hq) (by linarith)).trans_lt
    (hQ₀ p q (le_of_max_le_left hq) hne)

end Real

namespace TauCeti

/-- Any real exponent satisfying `Real.HasIrrationalityExponentBound` upper-bounds the canonical
irrationality exponent `TauCeti.irrationalityExponent` in `ℝ≥0∞`. -/
theorem irrationalityExponent_le_of_hasIrrationalityExponentBound {α μ : ℝ}
    (h : Real.HasIrrationalityExponentBound α μ) :
    irrationalityExponent α ≤ ENNReal.ofReal μ := by
  rw [irrationalityExponent_le_iff]
  intro p hp
  by_contra! hgt
  have hμp : μ < p := by
    by_contra! hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hgt
  obtain ⟨Q₀, _, hQ₀⟩ :=
    (Real.hasIrrationalityExponentBound_iff α μ).mp h ((p - μ) / 2) (by linarith)
  have hfreq := hp.frequently_lt_rpow_neg (q := μ + (p - μ) / 2) (by linarith)
  have hev : ∀ᶠ n : ℕ in atTop, Q₀ ≤ (n : ℝ) :=
    (eventually_ge_atTop ⌈Q₀⌉₊).mono fun n hn ↦ (Nat.le_ceil Q₀).trans (by exact_mod_cast hn)
  obtain ⟨n, hnQ₀, m, hne, hlt⟩ := (hev.and_frequently hfreq).exists
  have hbd := hQ₀ m (n : ℤ) (by exact_mod_cast hnQ₀)
    (by simpa only [Int.cast_natCast] using hne.symm)
  rw [Int.cast_natCast] at hbd
  rw [show -(μ + (p - μ) / 2) = -μ - (p - μ) / 2 by ring] at hlt
  linarith

end TauCeti

namespace Real

private lemma le_of_ofReal_le_of_pos {a μ : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal μ) : a ≤ μ := by
  by_contra! hlt
  exact not_lt_of_ge h ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hlt)

/-- Universal lower bound $1 \le \mu$ for any real exponent $\mu$ satisfying
`Real.HasIrrationalityExponentBound`. -/
theorem HasIrrationalityExponentBound.one_le {α μ : ℝ}
    (h : HasIrrationalityExponentBound α μ) : 1 ≤ μ :=
  le_of_ofReal_le_of_pos one_pos <| by
    simpa only [ENNReal.ofReal_one] using (TauCeti.one_le_irrationalityExponent α).trans
      (TauCeti.irrationalityExponent_le_of_hasIrrationalityExponentBound h)

/-- Dirichlet's lower bound $2 \le \mu$ for any irrational $\alpha \in \mathbb{R}$ satisfying
`Real.HasIrrationalityExponentBound`. -/
theorem HasIrrationalityExponentBound.two_le_of_irrational {α μ : ℝ}
    (h : HasIrrationalityExponentBound α μ) (hα : Irrational α) : 2 ≤ μ :=
  le_of_ofReal_le_of_pos two_pos <| by
    simpa only [ENNReal.ofReal_ofNat] using
      ((TauCeti.two_le_irrationalityExponent_iff α).mpr hα).trans
        (TauCeti.irrationalityExponent_le_of_hasIrrationalityExponentBound h)

/-- Any real number satisfying `Real.HasIrrationalityExponentBound` at some finite exponent is not
a Liouville number. -/
theorem HasIrrationalityExponentBound.not_liouville {α μ : ℝ}
    (h : HasIrrationalityExponentBound α μ) : ¬ Liouville α := fun hL ↦ by
  have hle := TauCeti.irrationalityExponent_le_of_hasIrrationalityExponentBound h
  rw [(TauCeti.irrationalityExponent_eq_top_iff α).mpr hL] at hle
  exact not_lt_of_ge hle ENNReal.ofReal_lt_top

/-- Converse bridge from the canonical `TauCeti.irrationalityExponent` bound to
`Real.HasIrrationalityExponentBound`. Because `1 ≤ TauCeti.irrationalityExponent α` holds for every
real number $\alpha$, this holds unconditionally for all $\mu \in \mathbb{R}$. -/
theorem hasIrrationalityExponentBound_of_irrationalityExponent_le {α μ : ℝ}
    (h : TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ) :
    HasIrrationalityExponentBound α μ := by
  have hμ1 : 1 ≤ μ := le_of_ofReal_le_of_pos one_pos <| by
    simpa only [ENNReal.ofReal_one] using (TauCeti.one_le_irrationalityExponent α).trans h
  rw [hasIrrationalityExponentBound_iff_eventually_nat]
  intro ε hε
  have hnotL : ¬ LiouvilleWith (μ + ε / 2) α := fun hL ↦
    not_lt_of_ge ((TauCeti.irrationalityExponent_le_iff.mp h) (μ + ε / 2) hL)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hnotFreq : ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      α ≠ (m : ℝ) / n ∧ |α - (m : ℝ) / n| < 1 / (n : ℝ) ^ (μ + ε / 2) :=
    fun hfreq ↦ hnotL ⟨1, hfreq⟩
  rw [Filter.not_frequently] at hnotFreq
  filter_upwards [eventually_ge_atTop 2, hnotFreq] with n hn2 hnot p hne
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hle_abs : 1 / (n : ℝ) ^ (μ + ε / 2) ≤ |α - (p : ℝ) / n| := by
    push Not at hnot
    exact hnot p hne.symm
  have hrpow_lt : (n : ℝ) ^ (-μ - ε) < (n : ℝ) ^ (-(μ + ε / 2)) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  rw [Real.rpow_neg (by linarith), ← one_div] at hrpow_lt
  exact hrpow_lt.trans_le hle_abs

/-- Exact equivalence between `Real.HasIrrationalityExponentBound α μ` and the canonical Layer 2
bound `TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ`. -/
theorem hasIrrationalityExponentBound_iff_irrationalityExponent_le (α μ : ℝ) :
    HasIrrationalityExponentBound α μ ↔
      TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ :=
  ⟨TauCeti.irrationalityExponent_le_of_hasIrrationalityExponentBound,
    hasIrrationalityExponentBound_of_irrationalityExponent_le⟩

/-- Non-vacuity witness on rationals: every rational number satisfies
`Real.HasIrrationalityExponentBound` at exponent $1$. -/
theorem hasIrrationalityExponentBound_ratCast (q : ℚ) :
    HasIrrationalityExponentBound (q : ℝ) 1 := by
  rw [hasIrrationalityExponentBound_iff_irrationalityExponent_le,
    TauCeti.irrationalityExponent_ratCast, ENNReal.ofReal_one]

/-- By Roth's theorem (`TauCeti`), every real algebraic number satisfies
`Real.HasIrrationalityExponentBound` at exponent $2$. -/
theorem hasIrrationalityExponentBound_of_isAlgebraic {α : ℝ} (hα : IsAlgebraic ℚ α) :
    HasIrrationalityExponentBound α 2 := by
  rw [hasIrrationalityExponentBound_iff_irrationalityExponent_le, ENNReal.ofReal_ofNat]
  exact hα.irrationalityExponent_le_two

private lemma isAlgebraic_sqrt_two : IsAlgebraic ℚ (√2 : ℝ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, fun h ↦ ?_, by simp [Real.sq_sqrt]⟩
  have h0 := congr_arg (Polynomial.eval 0) h
  norm_num at h0

/-- Concrete irrational non-vacuity witness: $\sqrt{2}$ satisfies
`Real.HasIrrationalityExponentBound` at exponent $2$. -/
theorem hasIrrationalityExponentBound_sqrt_two : HasIrrationalityExponentBound √2 2 :=
  hasIrrationalityExponentBound_of_isAlgebraic isAlgebraic_sqrt_two

/-- Non-tautology witness: no real number satisfies `Real.HasIrrationalityExponentBound` at any
exponent $\mu < 1$. -/
theorem not_hasIrrationalityExponentBound_of_lt_one {α μ : ℝ} (hμ : μ < 1) :
    ¬ HasIrrationalityExponentBound α μ :=
  fun h ↦ not_lt_of_ge h.one_le hμ

/-- Concrete sharpness witness: the irrational number $\sqrt{2}$ does not satisfy
`Real.HasIrrationalityExponentBound` at exponent $1$. -/
theorem not_hasIrrationalityExponentBound_sqrt_two_one :
    ¬ HasIrrationalityExponentBound √2 1 :=
  fun h ↦ by linarith [h.two_le_of_irrational irrational_sqrt_two]

/-- Concrete transcendental non-tautology witness: the base-$2$ Liouville constant fails
`Real.HasIrrationalityExponentBound` for every real exponent $\mu$. -/
theorem not_hasIrrationalityExponentBound_liouvilleNumber (μ : ℝ) :
    ¬ HasIrrationalityExponentBound (liouvilleNumber 2) μ :=
  fun h ↦ h.not_liouville (by simpa using liouville_liouvilleNumber (m := 2) le_rfl)

end Real

end IrrationalityExponentBound

section EffectiveParameters

namespace Real

/-- Explicit denominator threshold $Q_0(c_0, c_1, c_2, \delta, \varepsilon, N_0) \in \mathbb{Z}$
above which the quantitative rational-denominator linear-form bound implies
$q^{-((c_0 + c_1) / (c_0 - c_2) + \varepsilon)} < |\alpha - p / q|$. -/
noncomputable def linearFormEffectiveThreshold (c₀ c₁ c₂ δ ε : ℝ) (N₀ : ℕ) : ℤ :=
  max 1 (max ⌈Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) / 2⌉
    (⌈(Real.exp (c₀ + c₁ + 2 * δ) *
      (2 : ℝ) ^ ((c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ))) ^
        (1 / ((c₀ + c₁) / (c₀ - c₂) + ε -
          (c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)))⌉ + 1))

/-- Definitional equality for `Real.linearFormEffectiveThreshold`. -/
lemma linearFormEffectiveThreshold_def (c₀ c₁ c₂ δ ε : ℝ) (N₀ : ℕ) :
    linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ =
      max 1 (max ⌈Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) / 2⌉
        (⌈(Real.exp (c₀ + c₁ + 2 * δ) *
          (2 : ℝ) ^ ((c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ))) ^
            (1 / ((c₀ + c₁) / (c₀ - c₂) + ε -
              (c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)))⌉ + 1)) :=
  rfl

/-- The effective denominator threshold `Real.linearFormEffectiveThreshold` is always at least
$1$. -/
lemma one_le_linearFormEffectiveThreshold (c₀ c₁ c₂ δ ε : ℝ) (N₀ : ℕ) :
    1 ≤ linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ :=
  le_max_left _ _

/-- The effective denominator threshold `Real.linearFormEffectiveThreshold` is strictly positive. -/
lemma linearFormEffectiveThreshold_pos (c₀ c₁ c₂ δ ε : ℝ) (N₀ : ℕ) :
    0 < linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀)

/-- Any denominator $q \in \mathbb{Z}$ at least `Real.linearFormEffectiveThreshold` satisfies
$e^{(c_0 - c_2 - 2\delta) N_0} \le 2 q$. -/
lemma exp_mul_le_two_mul_of_linearFormEffectiveThreshold_le {c₀ c₁ c₂ δ ε : ℝ} {N₀ : ℕ} {q : ℤ}
    (hq : linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ ≤ q) :
    Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) ≤ 2 * (q : ℝ) := by
  have hceil : ⌈Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) / 2⌉ ≤ q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  linarith [(Int.le_ceil _).trans (by exact_mod_cast hceil :
    (⌈Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) / 2⌉ : ℝ) ≤ q)]

/-- Canonical asymptotic slack parameter $\delta(c_0, c_1, c_2, \varepsilon) > 0$ used to reduce a
margin $\varepsilon > 0$ in the rational-denominator linear-form criterion to the perturbed ratio
$(c_0 + c_1 + 2\delta) / (c_0 - c_2 - 2\delta) < (c_0 + c_1) / (c_0 - c_2) + \varepsilon$. -/
noncomputable def linearFormDelta (c₀ c₁ c₂ ε : ℝ) : ℝ :=
  min ((c₀ - c₂) / 4) ((c₀ - c₂) ^ 2 * ε / (4 * (2 * (c₀ - c₂) + 2 * (c₀ + c₁) + 1)))

/-- Definitional equality for `Real.linearFormDelta`. -/
lemma linearFormDelta_def (c₀ c₁ c₂ ε : ℝ) :
    linearFormDelta c₀ c₁ c₂ ε =
      min ((c₀ - c₂) / 4) ((c₀ - c₂) ^ 2 * ε / (4 * (2 * (c₀ - c₂) + 2 * (c₀ + c₁) + 1))) :=
  rfl

/-- When $c_2 < c_0$, $0 \le c_0 + c_1$, and $0 < \varepsilon$, the slack parameter
`Real.linearFormDelta` is strictly positive. -/
lemma linearFormDelta_pos {c₀ c₁ c₂ ε : ℝ} (hc : c₂ < c₀) (hb : 0 ≤ c₀ + c₁) (hε : 0 < ε) :
    0 < linearFormDelta c₀ c₁ c₂ ε :=
  lt_min (by linarith) (by positivity)

/-- When $c_2 < c_0$, twice `Real.linearFormDelta` is strictly less than $c_0 - c_2$. -/
lemma two_mul_linearFormDelta_lt {c₀ c₁ c₂ ε : ℝ} (hc : c₂ < c₀) :
    2 * linearFormDelta c₀ c₁ c₂ ε < c₀ - c₂ := by
  have hle : linearFormDelta c₀ c₁ c₂ ε ≤ (c₀ - c₂) / 4 := min_le_left _ _
  linarith

/-- Perturbed-ratio bound for `Real.linearFormDelta`: when $c_2 < c_0$, $0 \le c_0 + c_1$, and
$0 < \varepsilon$, the slack $\delta =$ `Real.linearFormDelta c₀ c₁ c₂ ε` satisfies
$(c_0 + c_1 + 2\delta) / (c_0 - c_2 - 2\delta) < (c_0 + c_1) / (c_0 - c_2) + \varepsilon$. -/
lemma div_lt_add_of_linearFormDelta {c₀ c₁ c₂ ε : ℝ} (hc : c₂ < c₀) (hb : 0 ≤ c₀ + c₁)
    (hε : 0 < ε) :
    (c₀ + c₁ + 2 * linearFormDelta c₀ c₁ c₂ ε) /
      (c₀ - c₂ - 2 * linearFormDelta c₀ c₁ c₂ ε) < (c₀ + c₁) / (c₀ - c₂) + ε := by
  let a : ℝ := c₀ - c₂
  let b : ℝ := c₀ + c₁
  let δ : ℝ := linearFormDelta c₀ c₁ c₂ ε
  have ha : 0 < a := sub_pos.mpr hc
  have hδ_le_quarter : δ ≤ a / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ a ^ 2 * ε / (4 * (2 * a + 2 * b + 1)) := min_le_right _ _
  have ha2δ_pos : 0 < a - 2 * δ := by linarith
  have hγ_le : (b + 2 * δ) / (a - 2 * δ) ≤ b / a + ε / 2 := by
    rw [div_le_iff₀ ha2δ_pos]
    have h1 : δ * (4 * (2 * a + 2 * b + 1)) ≤ a ^ 2 * ε :=
      (le_div_iff₀ (by positivity)).mp hδ_le_eps
    have h5 : a ^ 2 * ε / 4 ≤ (a - 2 * δ) * (a * (ε / 2)) := by
      calc a ^ 2 * ε / 4 = (a / 2) * (a * (ε / 2)) := by ring
        _ ≤ (a - 2 * δ) * (a * (ε / 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : (b + 2 * δ) * a ≤ ((b / a + ε / 2) * (a - 2 * δ)) * a := by
      calc (b + 2 * δ) * a = b * a + δ * (2 * a) := by ring
        _ ≤ b * a + (a ^ 2 * ε / 4 - 2 * δ * b) := by nlinarith
        _ ≤ b * a - 2 * δ * b + (a - 2 * δ) * (a * (ε / 2)) := by linarith
        _ = ((b / a + ε / 2) * (a - 2 * δ)) * a := by field_simp [ha.ne']
    exact le_of_mul_le_mul_right h6 ha
  linarith

end Real

end EffectiveParameters

section LinearFormCriterion

namespace Real

/-- Single-step lower bound for a rational-denominator linear form: if
$I_n = u_n / D_n + v_n \alpha$ satisfies $e^{-(c_0 + \delta) n} \le |I_n|$,
$q D_n |I_n| \le 1 / 2$, and $|v_n| \le e^{(c_1 + \delta) n}$ with $q > 0$ and $D_n > 0$, then
$e^{-(c_0 + c_1 + 2\delta) n} \le |\alpha - p / q|$. -/
theorem exp_le_abs_sub_div_of_linearForm_step {α c₀ c₁ δ : ℝ} {u v : ℕ → ℤ} {D : ℕ → ℕ}
    {n : ℕ} {p q : ℤ} (hq : 0 < (q : ℝ)) (hD : 0 < (D n : ℝ))
    (hI_low : Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : (q : ℝ) * (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ 1 / 2)
    (hv_le : |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n)) :
    Real.exp (-(c₀ + c₁ + 2 * δ) * n) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  let I : ℝ := (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α
  let M : ℤ := q * u n + p * (D n : ℤ) * v n
  have hqD_pos : 0 < (q : ℝ) * (D n : ℝ) := mul_pos hq hD
  have hM_eq : (q : ℝ) * (D n : ℝ) * I =
      (M : ℝ) + (q : ℝ) * (D n : ℝ) * ((v n : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by
    dsimp [I, M]; push_cast; field_simp [hq.ne', hD.ne']; ring
  have hv_mul : Real.exp (-(c₀ + δ) * n) ≤ |(v n : ℝ)| * |α - (p : ℝ) / (q : ℝ)| := by
    rcases eq_or_ne M 0 with hM0 | hM_ne
    · have hqDI : |(q : ℝ) * (D n : ℝ) * I| =
          |(q : ℝ) * (D n : ℝ) * ((v n : ℝ) * (α - (p : ℝ) / (q : ℝ)))| := by
        rw [hM_eq, hM0, Int.cast_zero, zero_add]
      rw [abs_mul, abs_of_pos hqD_pos, abs_mul, abs_of_pos hqD_pos, abs_mul] at hqDI
      exact hI_low.trans_eq (mul_left_cancel₀ hqD_pos.ne' hqDI)
    · have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM_ne
      have htri : |(M : ℝ)| ≤ (q : ℝ) * (D n : ℝ) * |I| +
          (q : ℝ) * (D n : ℝ) * (|(v n : ℝ)| * |α - (p : ℝ) / (q : ℝ)|) := by
        have hsub : (M : ℝ) = (q : ℝ) * (D n : ℝ) * I -
            (q : ℝ) * (D n : ℝ) * ((v n : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by linarith
        calc |(M : ℝ)|
            = |(q : ℝ) * (D n : ℝ) * I -
                (q : ℝ) * (D n : ℝ) * ((v n : ℝ) * (α - (p : ℝ) / (q : ℝ)))| := by rw [hsub]
          _ ≤ |(q : ℝ) * (D n : ℝ) * I| +
              |(q : ℝ) * (D n : ℝ) * ((v n : ℝ) * (α - (p : ℝ) / (q : ℝ)))| := abs_sub _ _
          _ = (q : ℝ) * (D n : ℝ) * |I| +
              (q : ℝ) * (D n : ℝ) * (|(v n : ℝ)| * |α - (p : ℝ) / (q : ℝ)|) := by
            rw [abs_mul, abs_of_pos hqD_pos, abs_mul, abs_of_pos hqD_pos, abs_mul]
      have hqD_exp : (q : ℝ) * (D n : ℝ) * Real.exp (-(c₀ + δ) * n) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hI_low hqD_pos.le).trans hI_up
      exact le_of_mul_le_mul_left (by linarith) hqD_pos
  have h_exp_le : Real.exp (-(c₀ + δ) * n) ≤
      Real.exp ((c₁ + δ) * n) * |α - (p : ℝ) / (q : ℝ)| :=
    hv_mul.trans (mul_le_mul_of_nonneg_right hv_le (abs_nonneg _))
  rw [show Real.exp (-(c₀ + c₁ + 2 * δ) * n) =
      Real.exp (-(c₁ + δ) * n) * Real.exp (-(c₀ + δ) * n) by rw [← Real.exp_add]; congr 1; ring]
  calc Real.exp (-(c₁ + δ) * n) * Real.exp (-(c₀ + δ) * n)
      ≤ Real.exp (-(c₁ + δ) * n) * (Real.exp ((c₁ + δ) * n) * |α - (p : ℝ) / (q : ℝ)|) :=
      mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le
    _ = (Real.exp (-(c₁ + δ) * n) * Real.exp ((c₁ + δ) * n)) * |α - (p : ℝ) / (q : ℝ)| := by ring
    _ = |α - (p : ℝ) / (q : ℝ)| := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- If a real sequence $f : \mathbb{N} \to \mathbb{R}$ satisfies $1 \le f(n)$ eventually and
$f(n) \le e^{(c + \delta) n}$ eventually for every $\delta > 0$, then $0 \le c$. -/
theorem nonneg_of_eventually_one_le_of_exp_bound {f : ℕ → ℝ} {c : ℝ}
    (hf1 : ∀ᶠ n : ℕ in atTop, 1 ≤ f n)
    (hf_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, f n ≤ Real.exp ((c + δ) * n)) :
    0 ≤ c := by
  by_contra! hc
  obtain ⟨n, hn1, h1, hle⟩ :=
    ((eventually_ge_atTop 1).and (hf1.and (hf_bound (-c / 2) (by linarith)))).exists
  have hexp_lt : Real.exp ((c + -c / 2) * n) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hn_pos : (0 : ℝ) < n := by positivity
    nlinarith
  linarith

/-- If $D : \mathbb{N} \to \mathbb{N}$ satisfies $1 \le D_n$ for all $n \in \mathbb{N}$ and
$D_n \le e^{(c_2 + \delta) n}$ eventually for every $\delta > 0$, then $0 \le c_2$. -/
theorem denom_growth_nonneg_of_linearForm_bounds {c₂ : ℝ} {D : ℕ → ℕ}
    (hD_pos : ∀ n, 1 ≤ D n)
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    0 ≤ c₂ :=
  nonneg_of_eventually_one_le_of_exp_bound
    (Eventually.of_forall fun n ↦ by exact_mod_cast hD_pos n) hD_bound

/-- If $c_2 < c_0$, $1 \le D_n$ for all $n$, and $I_n = u_n / D_n + v_n \alpha$ satisfies
$I_n \ne 0$ eventually, $|I_n| \le e^{-(c_0 - \delta) n}$ eventually, and
$D_n \le e^{(c_2 + \delta) n}$ eventually for every $\delta > 0$, then $1 \le |v_n|$ eventually. -/
theorem eventually_one_le_abs_coeff_of_linearForm_bounds {α c₀ c₂ : ℝ} {u v : ℕ → ℤ} {D : ℕ → ℕ}
    (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_ne : ∀ᶠ n : ℕ in atTop, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α ≠ 0)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ |(v n : ℝ)| := by
  let δ : ℝ := (c₀ - c₂) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [eventually_ge_atTop 1, hI_ne, hI_up δ hδ, hD_bound δ hδ] with
    n hn1 hne hI_bd hD_bd
  have hD_real_pos : (0 : ℝ) < (D n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hD_pos n)
  have hv_ne : v n ≠ 0 := fun hv0 ↦ by
    have hu_ne : u n ≠ 0 := fun hu0 ↦ hne (by simp [hu0, hv0])
    have hu1 : (1 : ℝ) ≤ |(u n : ℝ)| := by exact_mod_cast Int.one_le_abs hu_ne
    have hDI_eq : (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| = |(u n : ℝ)| := by
      rw [hv0, Int.cast_zero, zero_mul, add_zero, abs_div, abs_of_pos hD_real_pos,
        mul_div_cancel₀ _ hD_real_pos.ne']
    have hDI_le : (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤
        Real.exp ((c₂ - c₀ + 2 * δ) * n) :=
      (mul_le_mul hD_bd hI_bd (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hexp_lt : Real.exp ((c₂ - c₀ + 2 * δ) * n) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hneg : c₂ - c₀ + 2 * δ < 0 := by dsimp [δ]; linarith
      nlinarith
    linarith
  exact_mod_cast Int.one_le_abs hv_ne

/-- If $c_2 < c_0$, $1 \le D_n$ for all $n$, and $I_n = u_n / D_n + v_n \alpha$ satisfies
$I_n \ne 0$ eventually, $|I_n| \le e^{-(c_0 - \delta) n}$ eventually,
$|v_n| \le e^{(c_1 + \delta) n}$ eventually, and $D_n \le e^{(c_2 + \delta) n}$ eventually for
every $\delta > 0$, then $0 \le c_1$. -/
theorem nonneg_of_linearForm_bounds {α c₀ c₁ c₂ : ℝ} {u v : ℕ → ℤ} {D : ℕ → ℕ}
    (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_ne : ∀ᶠ n : ℕ in atTop, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α ≠ 0)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    0 ≤ c₁ :=
  nonneg_of_eventually_one_le_of_exp_bound
    (eventually_one_le_abs_coeff_of_linearForm_bounds hc₀ hD_pos hI_ne hI_up hD_bound) hv_bound

/-- Quantitative rational-denominator linear-form approximation lower bound: if
$2\delta < c_0 - c_2$, $0 \le c_0 + c_1 + 2\delta$, and for all $n \ge N_0$ the linear forms
$I_n = u_n / D_n + v_n \alpha$ satisfy $1 \le D_n$,
$e^{-(c_0 + \delta) n} \le |I_n| \le e^{-(c_0 - \delta) n}$, $|v_n| \le e^{(c_1 + \delta) n}$, and
$D_n \le e^{(c_2 + \delta) n}$, then for every $p, q \in \mathbb{Z}$ with $1 \le q$ and
$e^{(c_0 - c_2 - 2\delta) N_0} \le 2 q$, one has
$e^{-(c_0 + c_1 + 2\delta)} (2q)^{-(c_0 + c_1 + 2\delta)/(c_0 - c_2 - 2\delta)} \le
|\alpha - p/q|$. -/
theorem exp_mul_rpow_le_abs_sub_div_of_linearForm_bounds {α c₀ c₁ c₂ δ : ℝ} {u v : ℕ → ℤ}
    {D : ℕ → ℕ} {N₀ : ℕ} (hc : 2 * δ < c₀ - c₂) (hb : 0 ≤ c₀ + c₁ + 2 * δ)
    (hD_pos : ∀ n ≥ N₀, 1 ≤ D n)
    (hI_low : ∀ n ≥ N₀,
      Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : ∀ n ≥ N₀,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_le : ∀ n ≥ N₀, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_le : ∀ n ≥ N₀, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n))
    {p q : ℤ} (hq1 : 1 ≤ q)
    (hqN₀ : Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) ≤ 2 * (q : ℝ)) :
    Real.exp (-(c₀ + c₁ + 2 * δ)) *
      (2 * (q : ℝ)) ^ (-(c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)) ≤
      |α - (p : ℝ) / (q : ℝ)| := by
  have ha2δ_pos : 0 < c₀ - c₂ - 2 * δ := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hq1)
  let x : ℝ := Real.log (2 * (q : ℝ)) / (c₀ - c₂ - 2 * δ)
  have hx_ge : (N₀ : ℝ) ≤ x := by
    rw [le_div_iff₀ ha2δ_pos, mul_comm (N₀ : ℝ)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hqN₀
  have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg N₀).trans hx_ge
  let n : ℕ := Nat.floor x + 1
  have hn_ge : N₀ ≤ n := Nat.le_trans (Nat.le_floor hx_ge) (Nat.le_succ _)
  have hD_real_pos : (0 : ℝ) < (D n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (by exact_mod_cast hD_pos n hn_ge)
  have hx_lt_n : x < n := by dsimp [n]; exact_mod_cast Nat.lt_floor_add_one x
  have hn_le_x : (n : ℝ) ≤ x + 1 := by dsimp [n]; push_cast; linarith [Nat.floor_le hx_nonneg]
  have hqDI_up : (q : ℝ) * (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ 1 / 2 := by
    have hlog : Real.log (2 * (q : ℝ)) < (c₀ - c₂ - 2 * δ) * n := by
      linarith [(div_lt_iff₀ ha2δ_pos).mp hx_lt_n]
    have hexp : 2 * (q : ℝ) < Real.exp ((c₀ - c₂ - 2 * δ) * n) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
    have hq_exp : (q : ℝ) * Real.exp (-(c₀ - c₂ - 2 * δ) * n) ≤ 1 / 2 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hDI_le : (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤
        Real.exp (-(c₀ - c₂ - 2 * δ) * n) :=
      (mul_le_mul (hD_le n hn_ge) (hI_up n hn_ge) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    calc (q : ℝ) * (D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|
        = (q : ℝ) * ((D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|) := by ring
      _ ≤ (q : ℝ) * Real.exp (-(c₀ - c₂ - 2 * δ) * n) := mul_le_mul_of_nonneg_left hDI_le hq_pos.le
      _ ≤ 1 / 2 := hq_exp
  have hstep := exp_le_abs_sub_div_of_linearForm_step (p := p) hq_pos hD_real_pos
    (hI_low n hn_ge) hqDI_up (hv_le n hn_ge)
  have h_eq : Real.exp (-(c₀ + c₁ + 2 * δ) * (x + 1)) =
      Real.exp (-(c₀ + c₁ + 2 * δ)) *
        (2 * (q : ℝ)) ^ (-(c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)) := by
    have hexp1 : -(c₀ + c₁ + 2 * δ) * (x + 1) =
        -(c₀ + c₁ + 2 * δ) +
          Real.log (2 * (q : ℝ)) * (-(c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)) := by
      dsimp [x]; field_simp [ha2δ_pos.ne']; ring
    rw [hexp1, Real.exp_add, ← Real.rpow_def_of_pos (by positivity)]
  have h_le : -(c₀ + c₁ + 2 * δ) * (x + 1) ≤ -(c₀ + c₁ + 2 * δ) * n := by nlinarith
  exact (h_eq ▸ Real.exp_le_exp.mpr h_le).trans hstep

/-- Quantitative rational-denominator linear-form threshold theorem: under the hypotheses of
`Real.exp_mul_rpow_le_abs_sub_div_of_linearForm_bounds` and the perturbed-ratio inequality
$(c_0 + c_1 + 2\delta)/(c_0 - c_2 - 2\delta) < (c_0 + c_1)/(c_0 - c_2) + \varepsilon$, every
$p, q \in \mathbb{Z}$ with `Real.linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ ≤ q` satisfies
$q^{-((c_0 + c_1)/(c_0 - c_2) + \varepsilon)} < |\alpha - p / q|$. -/
theorem rpow_neg_lt_abs_sub_div_of_linearFormEffectiveThreshold {α c₀ c₁ c₂ δ ε : ℝ}
    {u v : ℕ → ℤ} {D : ℕ → ℕ} {N₀ : ℕ} (hc : 2 * δ < c₀ - c₂)
    (hb : 0 ≤ c₀ + c₁ + 2 * δ)
    (hγ : (c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ) < (c₀ + c₁) / (c₀ - c₂) + ε)
    (hD_pos : ∀ n ≥ N₀, 1 ≤ D n)
    (hI_low : ∀ n ≥ N₀,
      Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : ∀ n ≥ N₀,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_le : ∀ n ≥ N₀, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_le : ∀ n ≥ N₀, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n))
    {p q : ℤ} (hq : linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀ ≤ q) :
    (q : ℝ) ^ (-((c₀ + c₁) / (c₀ - c₂) + ε)) < |α - (p : ℝ) / (q : ℝ)| := by
  have hq1 : 1 ≤ q := (one_le_linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hq1)
  have hq_max : max ⌈Real.exp ((c₀ - c₂ - 2 * δ) * (N₀ : ℝ)) / 2⌉
      (⌈(Real.exp (c₀ + c₁ + 2 * δ) *
        (2 : ℝ) ^ ((c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ))) ^
          (1 / ((c₀ + c₁) / (c₀ - c₂) + ε -
            (c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)))⌉ + 1) ≤ q :=
    (le_max_right _ _).trans hq
  have hbase := exp_mul_rpow_le_abs_sub_div_of_linearForm_bounds hc hb hD_pos hI_low hI_up
    hv_le hD_le hq1 (exp_mul_le_two_mul_of_linearFormEffectiveThreshold_le hq) (p := p)
  let γ : ℝ := (c₀ + c₁ + 2 * δ) / (c₀ - c₂ - 2 * δ)
  let η : ℝ := (c₀ + c₁) / (c₀ - c₂) + ε - γ
  have hη_pos : 0 < η := sub_pos.mpr hγ
  let K : ℝ := Real.exp (c₀ + c₁ + 2 * δ) * (2 : ℝ) ^ γ
  have hK_pos : 0 < K := by positivity
  have hK_lt_q : K ^ (1 / η) < (q : ℝ) := by
    have hceil : ⌈K ^ (1 / η)⌉ + 1 ≤ q := (le_max_right _ _).trans hq_max
    exact (Int.le_ceil (K ^ (1 / η))).trans_lt (by exact_mod_cast Int.lt_iff_add_one_le.mpr hceil)
  have hK_lt_qη : K < (q : ℝ) ^ η := by
    have h1 := Real.rpow_lt_rpow (by positivity) hK_lt_q hη_pos
    rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h1
  have hrpow_lt : (q : ℝ) ^ (-((c₀ + c₁) / (c₀ - c₂) + ε)) <
      Real.exp (-(c₀ + c₁ + 2 * δ)) * (2 * (q : ℝ)) ^ (-γ) := by
    rw [show -((c₀ + c₁) / (c₀ - c₂) + ε) = -η + -γ by dsimp [η]; ring,
      Real.rpow_add hq_pos, Real.mul_rpow zero_lt_two.le hq_pos.le, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hq_pos _)
    rw [Real.rpow_neg hq_pos.le, Real.exp_neg, Real.rpow_neg zero_lt_two.le, ← mul_inv]
    exact inv_strictAnti₀ hK_pos hK_lt_qη
  rw [neg_div] at hbase
  exact hrpow_lt.trans_le hbase

/-- Uniform rational-denominator linear-form approximation lower bound: if $c_2 < c_0$, $1 \le D_n$
for all $n$, and $I_n = u_n / D_n + v_n \alpha$ satisfies $e^{-(c_0 + \delta) n} \le |I_n|$,
$|I_n| \le e^{-(c_0 - \delta) n}$, $|v_n| \le e^{(c_1 + \delta) n}$, and
$D_n \le e^{(c_2 + \delta) n}$ eventually for every $\delta > 0$, then for every $\varepsilon > 0$
there exists $Q_0 \in \mathbb{Z}$ with $Q_0 > 0$ such that
$q^{-(c_0 + c_1) / (c_0 - c_2) - \varepsilon} < |\alpha - p / q|$ for all $p, q \in \mathbb{Z}$
with $Q_0 \le q$. -/
theorem forall_pos_exists_rpow_lt_of_linearForm_bounds {α c₀ c₁ c₂ : ℝ} {u v : ℕ → ℤ}
    {D : ℕ → ℕ} (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_low : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    ∀ ε > 0, ∃ Q₀ : ℤ, 0 < Q₀ ∧ ∀ p q : ℤ, Q₀ ≤ q →
      (q : ℝ) ^ (-((c₀ + c₁) / (c₀ - c₂)) - ε) < |α - (p : ℝ) / (q : ℝ)| := by
  have hI_ne : ∀ᶠ n : ℕ in atTop, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α ≠ 0 :=
    (hI_low 1 zero_lt_one).mono fun n hn h0 ↦ by
      rw [h0, abs_zero] at hn
      exact not_lt_of_ge hn (Real.exp_pos _)
  have hc₂ : 0 ≤ c₂ := denom_growth_nonneg_of_linearForm_bounds hD_pos hD_bound
  have hc₁ : 0 ≤ c₁ := nonneg_of_linearForm_bounds hc₀ hD_pos hI_ne hI_up hv_bound hD_bound
  have hb : 0 ≤ c₀ + c₁ := by linarith
  intro ε hε
  let δ : ℝ := linearFormDelta c₀ c₁ c₂ ε
  have hδ : 0 < δ := linearFormDelta_pos hc₀ hb hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hI_low δ hδ).and ((hI_up δ hδ).and ((hv_bound δ hδ).and (hD_bound δ hδ))))
  refine ⟨linearFormEffectiveThreshold c₀ c₁ c₂ δ ε N₀,
    linearFormEffectiveThreshold_pos c₀ c₁ c₂ δ ε N₀, fun p q hq ↦ ?_⟩
  have hlt := rpow_neg_lt_abs_sub_div_of_linearFormEffectiveThreshold
    (two_mul_linearFormDelta_lt hc₀) (by linarith) (div_lt_add_of_linearFormDelta hc₀ hb hε)
    (fun n _ ↦ hD_pos n) (fun n hn ↦ (hN₀ n hn).1) (fun n hn ↦ (hN₀ n hn).2.1)
    (fun n hn ↦ (hN₀ n hn).2.2.1) (fun n hn ↦ (hN₀ n hn).2.2.2) (p := p) hq
  rwa [show -((c₀ + c₁) / (c₀ - c₂)) - ε = -((c₀ + c₁) / (c₀ - c₂) + ε) by ring]

/-- Rational-denominator linear-form irrationality-exponent criterion: under the exponential
growth and decay bounds on $I_n = u_n / D_n + v_n \alpha$, `Real.HasIrrationalityExponentBound`
holds for $\alpha$ at exponent $(c_0 + c_1) / (c_0 - c_2)$. -/
theorem hasIrrationalityExponentBound_of_linearForm_bounds {α c₀ c₁ c₂ : ℝ} {u v : ℕ → ℤ}
    {D : ℕ → ℕ} (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_low : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    HasIrrationalityExponentBound α ((c₀ + c₁) / (c₀ - c₂)) := fun ε hε ↦ by
  obtain ⟨Q₀, hQ₀, h⟩ := forall_pos_exists_rpow_lt_of_linearForm_bounds hc₀ hD_pos hI_low
    hI_up hv_bound hD_bound ε hε
  exact ⟨(Q₀ : ℝ), by exact_mod_cast hQ₀, fun p q hq _ ↦ h p q (by exact_mod_cast hq)⟩

/-- Rational-denominator linear-form irrationality criterion: if $c_2 < c_0$, $1 \le D_n$ for all
$n$, and $I_n = u_n / D_n + v_n \alpha$ satisfies $I_n \ne 0$ eventually,
$|I_n| \le e^{-(c_0 - \delta) n}$ eventually, and $D_n \le e^{(c_2 + \delta) n}$ eventually for
every $\delta > 0$, then $\alpha$ is irrational. -/
theorem irrational_of_linearForm_bounds {α c₀ c₂ : ℝ} {u v : ℕ → ℤ}
    {D : ℕ → ℕ} (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_ne : ∀ᶠ n : ℕ in atTop, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α ≠ 0)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    Irrational α := by
  rintro ⟨r, rfl⟩
  let δ : ℝ := (c₀ - c₂) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  let N₁ : ℕ := Nat.floor (max 0 (Real.log (r.den : ℝ) / δ)) + 1
  obtain ⟨n, hnN₁, hne, hI_bd, hD_bd⟩ :=
    ((eventually_ge_atTop N₁).and (hI_ne.and ((hI_up δ hδ).and (hD_bound δ hδ)))).exists
  have hD_real_pos : (0 : ℝ) < (D n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (by exact_mod_cast hD_pos n)
  let M : ℤ := (r.den : ℤ) * u n + (D n : ℤ) * v n * r.num
  have hM_eq : (r.den : ℝ) * (D n : ℝ) * ((u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (r : ℝ)) =
      (M : ℝ) := by
    dsimp [M]; rw [Rat.cast_def]; push_cast; field_simp [hq_pos.ne', hD_real_pos.ne']
  have hM_ne : M ≠ 0 := fun hM0 ↦ by
    have hmul_ne := mul_ne_zero (mul_ne_zero hq_pos.ne' hD_real_pos.ne') hne
    rw [hM_eq, hM0, Int.cast_zero] at hmul_ne
    exact hmul_ne rfl
  have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM_ne
  have hM_le : |(M : ℝ)| ≤ (r.den : ℝ) * Real.exp (-δ * n) := by
    calc |(M : ℝ)|
        = (r.den : ℝ) * ((D n : ℝ) * |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (r : ℝ)|) := by
          rw [← hM_eq, abs_mul, abs_of_pos (mul_pos hq_pos hD_real_pos)]; ring
      _ ≤ (r.den : ℝ) * (Real.exp ((c₂ + δ) * n) * Real.exp (-(c₀ - δ) * n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hD_bd hI_bd (abs_nonneg _) (Real.exp_pos _).le) hq_pos.le
      _ = (r.den : ℝ) * Real.exp (-δ * n) := by
        congr 1; rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
  have h_gt : Real.log (r.den : ℝ) / δ < n :=
    (le_max_right 0 _).trans_lt <|
      (show max 0 (Real.log (r.den : ℝ) / δ) < (N₁ : ℝ) by
        dsimp [N₁]; exact_mod_cast Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hnN₁)
  have hexp : (r.den : ℝ) < Real.exp (δ * n) :=
    (Real.log_lt_iff_lt_exp hq_pos).mp (by linarith [(div_lt_iff₀ hδ).mp h_gt])
  have hlt1 : (r.den : ℝ) * Real.exp (-δ * n) < 1 := by
    rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith

end Real

namespace TauCeti

/-- Rational-denominator linear-form bound on the canonical irrationality exponent
`TauCeti.irrationalityExponent` in `ℝ≥0∞`: under the hypotheses of the rational-denominator
linear-form criterion, $\mu(\alpha) \le (c_0 + c_1) / (c_0 - c_2)$. -/
theorem irrationalityExponent_le_of_linearForm_bounds {α c₀ c₁ c₂ : ℝ} {u v : ℕ → ℤ}
    {D : ℕ → ℕ} (hc₀ : c₂ < c₀) (hD_pos : ∀ n, 1 ≤ D n)
    (hI_low : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c₀ + δ) * n) ≤ |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α|)
    (hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * α| ≤ Real.exp (-(c₀ - δ) * n))
    (hv_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(v n : ℝ)| ≤ Real.exp ((c₁ + δ) * n))
    (hD_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((c₂ + δ) * n)) :
    irrationalityExponent α ≤ ENNReal.ofReal ((c₀ + c₁) / (c₀ - c₂)) :=
  irrationalityExponent_le_of_hasIrrationalityExponentBound
    (Real.hasIrrationalityExponentBound_of_linearForm_bounds hc₀ hD_pos hI_low hI_up
      hv_bound hD_bound)

end TauCeti

namespace Real

/-- Integer linear-form irrationality-exponent criterion: if $0 < a$ and the integer linear forms
$L_n = A_n + B_n \alpha$ satisfy $e^{-(a + \delta) n} \le |L_n|$, $|L_n| \le e^{-(a - \delta) n}$,
and $|B_n| \le e^{(b + \delta) n}$ eventually for every $\delta > 0$, then
`Real.HasIrrationalityExponentBound` holds for $\alpha$ at exponent $1 + b / a$. -/
theorem hasIrrationalityExponentBound_of_int_linearForm_bounds {α a b : ℝ} {A B : ℕ → ℤ}
    (ha : 0 < a)
    (hL_low : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(a + δ) * n) ≤ |(A n : ℝ) + (B n : ℝ) * α|)
    (hL_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(A n : ℝ) + (B n : ℝ) * α| ≤ Real.exp (-(a - δ) * n))
    (hB_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(B n : ℝ)| ≤ Real.exp ((b + δ) * n)) :
    HasIrrationalityExponentBound α (1 + b / a) := by
  have h := hasIrrationalityExponentBound_of_linearForm_bounds (c₀ := a) (c₁ := b) (c₂ := 0)
    (u := A) (v := B) (D := fun _ ↦ 1) ha (fun _ ↦ le_rfl)
    (by simpa using hL_low) (by simpa using hL_up) hB_bound
    (fun δ hδ ↦ Eventually.of_forall fun n ↦ by
      simp only [Nat.cast_one, zero_add, Real.one_le_exp_iff]
      positivity)
  rwa [show (a + b) / (a - 0) = 1 + b / a by field_simp [ha.ne']; ring] at h

/-- Integer linear-form irrationality criterion: if $0 < a$ and the integer linear forms
$L_n = A_n + B_n \alpha$ satisfy $L_n \ne 0$ eventually and $|L_n| \le e^{-(a - \delta) n}$
eventually for every $\delta > 0$, then $\alpha$ is irrational. -/
theorem irrational_of_int_linearForm_bounds {α a : ℝ} {A B : ℕ → ℤ} (ha : 0 < a)
    (hL_ne : ∀ᶠ n : ℕ in atTop, (A n : ℝ) + (B n : ℝ) * α ≠ 0)
    (hL_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(A n : ℝ) + (B n : ℝ) * α| ≤ Real.exp (-(a - δ) * n)) :
    Irrational α :=
  irrational_of_linearForm_bounds (c₀ := a) (c₂ := 0) (u := A) (v := B)
    (D := fun _ ↦ 1) ha (fun _ ↦ le_rfl) (by simpa using hL_ne) (by simpa using hL_up)
    (fun δ hδ ↦ Eventually.of_forall fun n ↦ by
      simp only [Nat.cast_one, zero_add, Real.one_le_exp_iff]
      positivity)

end Real

namespace TauCeti

/-- Integer linear-form bound on the canonical irrationality exponent
`TauCeti.irrationalityExponent` in `ℝ≥0∞`: under the hypotheses of the integer linear-form
criterion, $\mu(\alpha) \le 1 + b / a$. -/
theorem irrationalityExponent_le_of_int_linearForm_bounds {α a b : ℝ} {A B : ℕ → ℤ} (ha : 0 < a)
    (hL_low : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(a + δ) * n) ≤ |(A n : ℝ) + (B n : ℝ) * α|)
    (hL_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(A n : ℝ) + (B n : ℝ) * α| ≤ Real.exp (-(a - δ) * n))
    (hB_bound : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |(B n : ℝ)| ≤ Real.exp ((b + δ) * n)) :
    irrationalityExponent α ≤ ENNReal.ofReal (1 + b / a) :=
  irrationalityExponent_le_of_hasIrrationalityExponentBound
    (Real.hasIrrationalityExponentBound_of_int_linearForm_bounds ha hL_low hL_up hB_bound)

end TauCeti

end LinearFormCriterion
