module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.DoeblinMinorization

/-!
# Doeblin Minorization and Independent-Proposal Metropolis–Hastings

This module develops uniform Doeblin minorization of Markov transition kernels, geometric
total-variation contraction, independent-proposal Metropolis–Hastings minorization, and explicit
continuum witnesses on `ℝ`:

1. **Uniform Doeblin minorization and total-variation contraction**:
   `ProbabilityTheory.SatisfiesDoeblinMinorization`,
   `ProbabilityTheory.HasPosDoeblinMinorization`, upper bound $\varepsilon \le 1$, and $1$-step
   and $n$-step `MeasureTheory.tvDist` contraction.
2. **Independent-proposal Metropolis–Hastings minorization**: domination $p \le M g$ yields Doeblin
   minorization of `ProbabilityTheory.mhKernel` against
   `ProbabilityTheory.normalizedDensityMeasure` with constant $(Z_p / M)_{\mathbb{R}}$, plus
   good-region minorization for probability proposals and uniform-measure continuum witnesses.

## Main declarations

* `ProbabilityTheory.SatisfiesDoeblinMinorization`, `ProbabilityTheory.HasPosDoeblinMinorization`,
  `ProbabilityTheory.le_one_of_satisfiesDoeblinMinorization`,
  `ProbabilityTheory.tvDist_bind_le_of_satisfiesDoeblinMinorization`,
  `ProbabilityTheory.tvDist_bind_pow_le_of_satisfiesDoeblinMinorization`.
* `ProbabilityTheory.lintegral_le_and_satisfiesDoeblinMinorization_mhKernel_independent`,
  `ProbabilityTheory.satisfiesDoeblinMinorization_mhKernel_independent`,
  `ProbabilityTheory.hasPosDoeblinMinorization_mhKernel_independent`,
  `ProbabilityTheory.satisfiesDoeblinMinorization_mhKernel_const_one_of_good_set`.
* `ProbabilityTheory.satisfiesDoeblinMinorization_uniform_exp_neg_max`,
  `ProbabilityTheory.hasPosDoeblinMinorization_uniform_exp_neg_max`,
  `ProbabilityTheory.exists_hasPosDoeblinMinorization_real`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

section MeasureSpace

variable {E : Type*} [MeasurableSpace E]

/-- Given a transition kernel $\kappa$ on a measurable space $E$, a measure $\nu$ on $E$, and
$\varepsilon \in \mathbb{R}$, $\kappa$ *satisfies Doeblin minorization with $(\nu, \varepsilon)$*
if $\kappa$ is a Markov kernel, $\nu$ is a probability measure, $\varepsilon \ge 0$, and
$\varepsilon\,\nu_{\mathbb{R}}(A) \le \kappa(x, A)_{\mathbb{R}}$ for all $x \in E$ and measurable
$A \subseteq E$. -/
def SatisfiesDoeblinMinorization (κ : Kernel E E) (ν : Measure E) (ε : ℝ) : Prop :=
  IsMarkovKernel κ ∧ IsProbabilityMeasure ν ∧ 0 ≤ ε ∧
    ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → ε * ν.real A ≤ (κ x).real A

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesDoeblinMinorization`. -/
theorem satisfiesDoeblinMinorization_def (κ : Kernel E E) (ν : Measure E) (ε : ℝ) :
    SatisfiesDoeblinMinorization κ ν ε = (IsMarkovKernel κ ∧ IsProbabilityMeasure ν ∧ 0 ≤ ε ∧
      ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → ε * ν.real A ≤ (κ x).real A) := rfl

/-- Characterization of `ProbabilityTheory.SatisfiesDoeblinMinorization`. -/
@[simp, grind =]
theorem satisfiesDoeblinMinorization_iff {κ : Kernel E E} {ν : Measure E} {ε : ℝ} :
    SatisfiesDoeblinMinorization κ ν ε ↔ IsMarkovKernel κ ∧ IsProbabilityMeasure ν ∧ 0 ≤ ε ∧
      ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → ε * ν.real A ≤ (κ x).real A := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.SatisfiesDoeblinMinorization` when $0 \le \varepsilon' \le
\varepsilon$. -/
theorem SatisfiesDoeblinMinorization.mono {κ : Kernel E E} {ν : Measure E} {ε ε' : ℝ}
    (h : SatisfiesDoeblinMinorization κ ν ε) (h₀ : 0 ≤ ε') (hle : ε' ≤ ε) :
    SatisfiesDoeblinMinorization κ ν ε' := ⟨h.1, h.2.1, h₀, fun x _ hA ↦
    (mul_le_mul_of_nonneg_right hle measureReal_nonneg).trans (h.2.2.2 x hA)⟩

/-- Every Markov kernel satisfies Doeblin minorization with constant $0$ against any probability
measure. -/
theorem satisfiesDoeblinMinorization_zero (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] : SatisfiesDoeblinMinorization κ ν 0 :=
  ⟨inferInstance, inferInstance, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Criterion for `ProbabilityTheory.SatisfiesDoeblinMinorization` via `ℝ≥0∞`-valued setwise
bounds $\mathrm{ofReal}(\varepsilon)\,\nu(A) \le \kappa(x, A)$. -/
theorem satisfiesDoeblinMinorization_of_ennreal {κ : Kernel E E} [IsMarkovKernel κ]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → ENNReal.ofReal ε * ν A ≤ κ x A) :
    SatisfiesDoeblinMinorization κ ν ε := ⟨inferInstance, inferInstance, hε, fun x A hA ↦ by
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] using
      ENNReal.toReal_mono (measure_ne_top (κ x) A) (hle x hA)⟩

/-- A transition kernel $\kappa$ on $E$ *admits a positive Doeblin minorization* if there exist a
probability measure $\nu$ on $E$ and $\varepsilon > 0$ such that $\kappa$ satisfies Doeblin
minorization with $(\nu, \varepsilon)$. -/
def HasPosDoeblinMinorization (κ : Kernel E E) : Prop :=
  ∃ (ν : Measure E) (ε : ℝ), 0 < ε ∧ SatisfiesDoeblinMinorization κ ν ε

/-- Definitional unfolding of `ProbabilityTheory.HasPosDoeblinMinorization`. -/
theorem hasPosDoeblinMinorization_def (κ : Kernel E E) : HasPosDoeblinMinorization κ =
    ∃ (ν : Measure E) (ε : ℝ), 0 < ε ∧ SatisfiesDoeblinMinorization κ ν ε := rfl

/-- Characterization of `ProbabilityTheory.HasPosDoeblinMinorization`. -/
@[simp, grind =]
theorem hasPosDoeblinMinorization_iff {κ : Kernel E E} :
    HasPosDoeblinMinorization κ ↔
      ∃ (ν : Measure E) (ε : ℝ), 0 < ε ∧ SatisfiesDoeblinMinorization κ ν ε := Iff.rfl

/-- Any Doeblin minorization with $\varepsilon > 0$ witnesses
`ProbabilityTheory.HasPosDoeblinMinorization`. -/
theorem SatisfiesDoeblinMinorization.hasPosDoeblinMinorization {κ : Kernel E E} {ν : Measure E}
    {ε : ℝ} (h : SatisfiesDoeblinMinorization κ ν ε) (hε : 0 < ε) :
    HasPosDoeblinMinorization κ := ⟨ν, ε, hε, h⟩

private lemma SatisfiesDoeblinMinorization.isDoeblinMinorized {κ : Kernel E E} {ν : Measure E}
    {ε : ℝ} (h : SatisfiesDoeblinMinorization κ ν ε) : IsDoeblinMinorized κ ε ν := by
  have := h.1; have := h.2.1
  refine isDoeblinMinorized_iff.mpr ⟨h.2.2.1, h.2.1, fun x A hA ↦ ?_⟩
  rw [← ofReal_measureReal (μ := κ x), ← ofReal_measureReal (μ := ν),
    ← ENNReal.ofReal_mul h.2.2.1]
  exact ENNReal.ofReal_le_ofReal (h.2.2.2 x hA)

/-- Whenever $E$ is nonempty and $\kappa$ satisfies Doeblin minorization with $(\nu,
\varepsilon)$, the minorization constant satisfies $\varepsilon \le 1$. -/
theorem le_one_of_satisfiesDoeblinMinorization [Nonempty E] {κ : Kernel E E} {ν : Measure E}
    {ε : ℝ} (h : SatisfiesDoeblinMinorization κ ν ε) : ε ≤ 1 := by
  have := h.1
  exact h.isDoeblinMinorized.eps_le_one

/-- One-step Doeblin total-variation contraction: if $\kappa$ satisfies Doeblin minorization with
$(\nu, \varepsilon)$, then for any probability measures $\mu_1, \mu_2$ on $E$, $\|\mu_1 \kappa -
\mu_2 \kappa\|_{\mathrm{TV}} \le (1 - \varepsilon)\,\|\mu_1 - \mu_2\|_{\mathrm{TV}}$. -/
theorem tvDist_bind_le_of_satisfiesDoeblinMinorization {κ : Kernel E E} {ν : Measure E} {ε : ℝ}
    (hκ : SatisfiesDoeblinMinorization κ ν ε) (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] : tvDist (μ₁.bind κ) (μ₂.bind κ) ≤ (1 - ε) * tvDist μ₁ μ₂ := by
  have := hκ.1
  simpa only [pow_one] using hκ.isDoeblinMinorized.tvDist_pow_comp_le_mul (μ := μ₁) (μ' := μ₂) 1

/-- Geometric $n$-step Doeblin total-variation contraction: if $\kappa$ satisfies Doeblin
minorization with $(\nu, \varepsilon)$, then for any probability measures $\mu_1, \mu_2$ on $E$
and $n \in \mathbb{N}$, $\|\mu_1 \kappa^n - \mu_2 \kappa^n\|_{\mathrm{TV}} \le (1 -
\varepsilon)^n\,\|\mu_1 - \mu_2\|_{\mathrm{TV}}$. -/
theorem tvDist_bind_pow_le_of_satisfiesDoeblinMinorization {κ : Kernel E E} {ν : Measure E}
    {ε : ℝ} (hκ : SatisfiesDoeblinMinorization κ ν ε) (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist (μ₁.bind (κ ^ n : Kernel E E)) (μ₂.bind (κ ^ n : Kernel E E)) ≤
      (1 - ε) ^ n * tvDist μ₁ μ₂ := by
  have := hκ.1
  exact hκ.isDoeblinMinorized.tvDist_pow_comp_le_mul (μ := μ₁) (μ' := μ₂) n

/-- Independent-proposal Metropolis–Hastings minorization: if $\mu$ is s-finite, $p, g : E \to
[0, \infty]$ are measurable with $\int_E g\,\mathrm{d}\mu = 1$, $p(x) < \infty$, $p(x) \le M
g(x)$ for $0 < M < \infty$, and $Z_p = \int_E p\,\mathrm{d}\mu > 0$, then $Z_p \le M$ and
`mhKernel μ p (fun _ y ↦ g y)` satisfies Doeblin minorization against `normalizedDensityMeasure μ
p` with constant $(Z_p / M)_{\mathbb{R}}$. -/
theorem lintegral_le_and_satisfiesDoeblinMinorization_mhKernel_independent {μ : Measure E}
    [SFinite μ] {p g : E → ℝ≥0∞} {M : ℝ≥0∞} (hp : Measurable p) (hg : Measurable g)
    (hg_int : ∫⁻ x, g x ∂μ = 1) (hp_top : ∀ x, p x ≠ ⊤) (hM₀ : 0 < M) (hM_top : M ≠ ⊤)
    (hle : ∀ x, p x ≤ M * g x) (hZ₀ : 0 < ∫⁻ x, p x ∂μ) : (∫⁻ x, p x ∂μ) ≤ M ∧
      SatisfiesDoeblinMinorization (mhKernel μ p (fun _ y ↦ g y))
        (normalizedDensityMeasure μ p) (((∫⁻ x, p x ∂μ) / M).toReal) := by
  set Z := ∫⁻ x, p x ∂μ
  have hZ_le : Z ≤ M :=
    (lintegral_mono hle).trans_eq (by rw [lintegral_const_mul M hg, hg_int, mul_one])
  refine ⟨hZ_le, ?_⟩
  have hZ_top : Z ≠ ⊤ := ne_top_of_le_ne_top hM_top hZ_le
  let q : E → E → ℝ≥0∞ := fun _ y ↦ g y
  have hq : Measurable (Function.uncurry q) := hg.comp measurable_snd
  have : IsMarkovKernel (proposalDensityKernel μ q) :=
    isMarkovKernel_proposalDensityKernel μ hq fun _ ↦ hg_int
  have : IsMarkovKernel (mhKernel μ p q) := isMarkovKernel_mhKernel μ hp hq fun _ ↦ hg_int
  have : IsProbabilityMeasure (normalizedDensityMeasure μ p) :=
    isProbabilityMeasure_normalizedDensityMeasure hZ₀ hZ_top
  refine satisfiesDoeblinMinorization_of_ennreal ENNReal.toReal_nonneg fun x A hA ↦ ?_
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hZ_top hM₀.ne'),
    normalizedDensityMeasure_apply μ p hA]
  have hcancel : (Z / M) * (Z⁻¹ * ∫⁻ y in A, p y ∂μ) = M⁻¹ * ∫⁻ y in A, p y ∂μ := by
    calc (Z / M) * (Z⁻¹ * ∫⁻ y in A, p y ∂μ)
      _ = M⁻¹ * (Z * Z⁻¹) * ∫⁻ y in A, p y ∂μ := by rw [div_eq_mul_inv]; ring
      _ = M⁻¹ * ∫⁻ y in A, p y ∂μ := by rw [ENNReal.mul_inv_cancel hZ₀.ne' hZ_top, mul_one]
  rw [hcancel, ← lintegral_const_mul M⁻¹ hp]
  have hg_ae : ∀ᵐ y ∂μ, g y ≠ ⊤ :=
    (ae_lt_top hg (by rw [hg_int]; exact ENNReal.one_ne_top)).mono fun _ hy ↦ hy.ne
  have hpt : ∀ᵐ y ∂(μ.restrict A), M⁻¹ * p y ≤ q x y * mhAcceptProb p q x y := by
    refine (ae_restrict_of_ae hg_ae).mono fun y hy_top ↦ ?_
    have hinv_le : ∀ z, M⁻¹ * p z ≤ g z := fun z ↦
      (mul_le_mul_right (hle z) M⁻¹).trans_eq
        (by rw [← mul_assoc, ENNReal.inv_mul_cancel hM₀.ne' hM_top, one_mul])
    by_cases h0 : p x * q x y = 0
    · rw [mhAcceptProb_of_mul_eq_zero h0, mul_one]; exact hinv_le y
    · have hp₀ : p x ≠ 0 := left_ne_zero_of_mul h0
      have hy₀ : g y ≠ 0 := right_ne_zero_of_mul h0
      rw [mhAcceptProb_of_mul_ne_zero h0]
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ g y * t) := fun _ _ huv ↦ mul_le_mul_right huv _
      rw [hmono.map_min, mul_one]
      refine le_min (hinv_le y) ?_
      have hdiv : g y * ((p y * g x) / (p x * g y)) = (p y * g x) / p x := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hp₀) (Or.inl (hp_top x))]
        calc g y * (p y * g x * ((p x)⁻¹ * (g y)⁻¹))
          _ = p y * g x * (p x)⁻¹ * (g y * (g y)⁻¹) := by ring
          _ = (p y * g x) / p x := by
            rw [ENNReal.mul_inv_cancel hy₀ hy_top, mul_one, div_eq_mul_inv]
      rw [hdiv, ENNReal.le_div_iff_mul_le (Or.inl hp₀) (Or.inl (hp_top x))]
      exact (by ring : M⁻¹ * p y * p x = p y * (M⁻¹ * p x)).trans_le
        (mul_le_mul_right (hinv_le x) (p y))
  have hα := measurable_uncurry_mhAcceptProb hp hq
  calc ∫⁻ y in A, M⁻¹ * p y ∂μ
    _ ≤ ∫⁻ y in A, q x y * mhAcceptProb p q x y ∂μ := lintegral_mono_ae hpt
    _ = ∫⁻ y in A, mhAcceptProb p q x y ∂(proposalDensityKernel μ q x) := by
      rw [proposalDensityKernel_apply μ hq x,
        setLIntegral_withDensity_eq_setLIntegral_mul μ hg hα.of_uncurry_left hA]
      rfl
    _ ≤ mhKernel μ p q x A := by
      rw [mhKernel_def μ p q, acceptRejectKernel_apply' (proposalDensityKernel μ q) hα x hA]
      exact self_le_add_right _ _

/-- Under independent-proposal domination $p \le M g$ with $0 < M < \infty$ and $\int_E
p\,\mathrm{d}\mu > 0$, `mhKernel μ p (fun _ y ↦ g y)` satisfies Doeblin minorization with
`normalizedDensityMeasure μ p` and constant $(\int_E p\,\mathrm{d}\mu / M)_{\mathbb{R}}$. -/
theorem satisfiesDoeblinMinorization_mhKernel_independent {μ : Measure E} [SFinite μ]
    {p g : E → ℝ≥0∞} {M : ℝ≥0∞} (hp : Measurable p) (hg : Measurable g)
    (hg_int : ∫⁻ x, g x ∂μ = 1) (hp_top : ∀ x, p x ≠ ⊤) (hM₀ : 0 < M) (hM_top : M ≠ ⊤)
    (hle : ∀ x, p x ≤ M * g x) (hZ₀ : 0 < ∫⁻ x, p x ∂μ) :
    SatisfiesDoeblinMinorization (mhKernel μ p (fun _ y ↦ g y))
      (normalizedDensityMeasure μ p) (((∫⁻ x, p x ∂μ) / M).toReal) :=
  (lintegral_le_and_satisfiesDoeblinMinorization_mhKernel_independent hp hg hg_int hp_top hM₀
    hM_top hle hZ₀).2

/-- Any independent-proposal Metropolis–Hastings kernel with $p \le M g$ ($0 < M < \infty$) and
$\int_E p\,\mathrm{d}\mu > 0$ admits a positive Doeblin minorization. -/
theorem hasPosDoeblinMinorization_mhKernel_independent {μ : Measure E} [SFinite μ]
    {p g : E → ℝ≥0∞} {M : ℝ≥0∞} (hp : Measurable p) (hg : Measurable g)
    (hg_int : ∫⁻ x, g x ∂μ = 1) (hp_top : ∀ x, p x ≠ ⊤) (hM₀ : 0 < M) (hM_top : M ≠ ⊤)
    (hle : ∀ x, p x ≤ M * g x) (hZ₀ : 0 < ∫⁻ x, p x ∂μ) :
    HasPosDoeblinMinorization (mhKernel μ p (fun _ y ↦ g y)) := by
  obtain ⟨hZ_le, hdm⟩ :=
    lintegral_le_and_satisfiesDoeblinMinorization_mhKernel_independent hp hg hg_int hp_top hM₀
      hM_top hle hZ₀
  exact hdm.hasPosDoeblinMinorization
    (ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨hZ₀.ne', hM_top⟩)
      (ENNReal.div_ne_top (ne_top_of_le_ne_top hM_top hZ_le) hM₀.ne'))

/-- Good-region Doeblin minorization for independent proposals drawn from a probability measure
$\mu$: when $p \le 1$ everywhere and $p \ge m$ on $S \subseteq E$, every $0 < c \le
m_{\mathbb{R}}\,\mu_{\mathbb{R}}(S)$ is a valid Doeblin minorization constant for `mhKernel μ p
(fun _ _ ↦ 1)` against `normalizedDensityMeasure μ p`. -/
theorem satisfiesDoeblinMinorization_mhKernel_const_one_of_good_set {μ : Measure E}
    [IsProbabilityMeasure μ] {p : E → ℝ≥0∞} (hp : Measurable p) (hp_le : ∀ x, p x ≤ 1)
    {S : Set E} {m : ℝ≥0∞} (hm : ∀ x ∈ S, m ≤ p x) {c : ℝ}
    (hc₀ : 0 < c) (hc_le : c ≤ m.toReal * μ.real S) :
    SatisfiesDoeblinMinorization (mhKernel μ p (fun _ _ ↦ 1))
      (normalizedDensityMeasure μ p) c := by
  have hprod_pos : 0 < m.toReal * μ.real S := hc₀.trans_le hc_le
  have hm₀ : m ≠ 0 := fun h ↦ left_ne_zero_of_mul hprod_pos.ne' (by simp [h])
  have hμS₀ : μ S ≠ 0 := fun h ↦ right_ne_zero_of_mul hprod_pos.ne' (by simp [Measure.real, h])
  have hmS_le_Z : m * μ S ≤ ∫⁻ x, p x ∂μ :=
    (by rw [setLIntegral_const] : m * μ S = ∫⁻ _ in S, m ∂μ).trans_le
      ((setLIntegral_mono hp hm).trans (setLIntegral_le_lintegral S p))
  have hZ₀ : 0 < ∫⁻ x, p x ∂μ := (ENNReal.mul_pos hm₀ hμS₀).trans_le hmS_le_Z
  have hZ_top : (∫⁻ x, p x ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hp_le).trans_eq (by simp))
  have hdm := satisfiesDoeblinMinorization_mhKernel_independent (μ := μ) (g := fun _ ↦ 1) (M := 1)
    hp measurable_const (by simp) (fun x ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hp_le x))
    zero_lt_one ENNReal.one_ne_top (fun x ↦ by simpa using hp_le x) hZ₀
  rw [div_one] at hdm
  refine hdm.mono hc₀.le (hc_le.trans ?_)
  simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono hZ_top hmS_le_Z

end MeasureSpace

/-- Continuum Doeblin minorization witness on $\mathbb{R}$: for $\mu = \mathrm{Unif}(0, 1)$
(`TauCeti.Probability.uniformMeasure 0 1`) and $p_0(x) = \exp(-\max(x, 0))$, the
independent-proposal kernel `mhKernel μ p₀ 1` satisfies Doeblin minorization against
`normalizedDensityMeasure μ p₀` with constant $e^{-1} > 0$. -/
theorem satisfiesDoeblinMinorization_uniform_exp_neg_max :
    SatisfiesDoeblinMinorization
      (mhKernel (TauCeti.Probability.uniformMeasure 0 1)
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-max x 0))) (fun _ _ ↦ 1))
      (normalizedDensityMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-max x 0))))
      (Real.exp (-1)) := by
  have hp_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-max x 0))) := by fun_prop
  have hp_le : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-max x 0)) ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith [le_max_right x 0]))
  have hm : ∀ x ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (-1)) ≤ ENNReal.ofReal (Real.exp (-max x 0)) := fun x hx ↦
    ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by linarith [max_le hx.2 (by norm_num : (0 : ℝ) ≤ 1)]))
  have hμS : (TauCeti.Probability.uniformMeasure 0 1).real (Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
      inv_one, one_mul, inter_eq_right.mpr Ioc_subset_Icc_self, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  refine satisfiesDoeblinMinorization_mhKernel_const_one_of_good_set hp_meas hp_le hm
    (Real.exp_pos (-1)) ?_
  rw [hμS, mul_one, ENNReal.toReal_ofReal (Real.exp_pos (-1)).le]

/-- Positive Doeblin minorization witness on $\mathbb{R}$ via `TauCeti.Probability.uniformMeasure
0 1`. -/
theorem hasPosDoeblinMinorization_uniform_exp_neg_max :
    HasPosDoeblinMinorization
      (mhKernel (TauCeti.Probability.uniformMeasure 0 1)
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-max x 0))) (fun _ _ ↦ 1)) :=
  satisfiesDoeblinMinorization_uniform_exp_neg_max.hasPosDoeblinMinorization (Real.exp_pos (-1))

/-- Nontrivial continuum witness of a Markov kernel on $\mathbb{R}$ admitting a positive Doeblin
minorization. -/
theorem exists_hasPosDoeblinMinorization_real :
    ∃ κ : Kernel ℝ ℝ, HasPosDoeblinMinorization κ :=
  ⟨_, hasPosDoeblinMinorization_uniform_exp_neg_max⟩

end ProbabilityTheory
