module

public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible.ZolotarevLevyKhintchine

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Rationally and Quasi-Infinitely Divisible Probability Distributions

Develops the classes $\boldsymbol{Q}$ of rationally infinitely divisible and quasi-infinitely
divisible Borel probability measures on $\mathbb{R}$, proves their equivalence via the Jordan
decomposition of spectral functions, establishes nonvanishing characteristic functions, unique
Zolotarev–Lévy–Khintchine representations, convolution stability, and the monotone-spectral
criterion for infinite divisibility, and constructs explicit witnesses separating $\boldsymbol{I}$,
$\boldsymbol{Q} \setminus \boldsymbol{I}$, and $\mathcal{P}(\mathbb{R}) \setminus \boldsymbol{Q}$:

1. **Definitions and equivalence**
   (`PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible`,
   `PaperLib.ProbabilityTheory.IsQuasiInfinitelyDivisible`,
   `PaperLib.ProbabilityTheory.isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible`):
   a Borel probability measure $\mu$ on $\mathbb{R}$ satisfies $\mu_1 = \mu \ast \mu_2$ for
   infinitely divisible $\mu_1, \mu_2$ if and only if
   $\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ for some $\gamma \in \mathbb{R}$ and $G \in V$.
2. **Structural properties**: nonvanishing characteristic function (`charFun_ne_zero`), unique
   Zolotarev pair (`existsUnique_zolotarev`), identification $\mathrm{Ln}\,\widehat{\mu} =
   \Psi_{\gamma, G}$ (`distinguishedLog_charFun_eq`), inclusion $\boldsymbol{I} \subset
   \boldsymbol{Q}$, closure under convolution, and the monotone characterization of
   $\boldsymbol{I}$ inside $\boldsymbol{Q}$ (`isInfinitelyDivisible_of_monotone`).
3. **Separation witnesses**: Gaussian and compound Poisson laws in $\boldsymbol{I} \subset
   \boldsymbol{Q}$, the asymmetric Bernoulli law $\frac{2}{3}\delta_0 + \frac{1}{3}\delta_1 \in
   \boldsymbol{Q} \setminus \boldsymbol{I}$, and the symmetric Bernoulli law
   $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1 \notin \boldsymbol{Q}$.

## Main declarations

* `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.IsQuasiInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible`.
* `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible.charFun_ne_zero`,
  `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible.existsUnique_zolotarev`,
  `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible.distinguishedLog_charFun_eq`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.isRationallyInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible.conv`,
  `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible.isInfinitelyDivisible_of_monotone`.
* `PaperLib.ProbabilityTheory.isRationallyInfinitelyDivisible_gaussianReal`,
  `PaperLib.ProbabilityTheory.isRationallyInfinitelyDivisible_compoundPoisson`,
  `PaperLib.ProbabilityTheory.not_isRationallyInfinitelyDivisible_symmBernoulli`,
  `PaperLib.ProbabilityTheory.isRationallyInfinitelyDivisible_bernoulli_third`,
  `PaperLib.ProbabilityTheory.not_isInfinitelyDivisible_bernoulli_third`,
  `PaperLib.ProbabilityTheory.exists_isRationallyInfinitelyDivisible_not_isInfinitelyDivisible`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperLib.ProbabilityTheory

/-! ### Rationally and quasi-infinitely divisible probability measures -/

section DefinitionsAndEquivalence

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *rationally infinitely divisible* (class
$\boldsymbol{Q}$) if $\mu$ is a probability measure and there exist infinitely divisible probability
measures $\mu_1, \mu_2$ on $\mathbb{R}$ such that $\mu_1 = \mu \ast \mu_2$. -/
@[expose]
def IsRationallyInfinitelyDivisible (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ μ₁ μ₂ : Measure ℝ, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂

/-- Defining equivalence for `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible`. -/
theorem isRationallyInfinitelyDivisible_def (μ : Measure ℝ) :
    IsRationallyInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ μ₁ μ₂ : Measure ℝ,
          IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂ := Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible`. -/
@[grind =]
theorem isRationallyInfinitelyDivisible_iff {μ : Measure ℝ} :
    IsRationallyInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ μ₁ μ₂ : Measure ℝ,
          IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂ := Iff.rfl

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *quasi-infinitely divisible* if $\mu$ is a probability
measure and its characteristic function admits a Zolotarev–Lévy–Khintchine representation
$\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ with $\gamma \in \mathbb{R}$ and $G \in V$. -/
@[expose]
def IsQuasiInfinitelyDivisible (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ (γ : ℝ) (G : ℝ → ℝ) (hG : IsSpectralFunction G),
      ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t)

/-- Defining equivalence for `PaperLib.ProbabilityTheory.IsQuasiInfinitelyDivisible`. -/
theorem isQuasiInfinitelyDivisible_def (μ : Measure ℝ) :
    IsQuasiInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (γ : ℝ) (G : ℝ → ℝ) (hG : IsSpectralFunction G),
          ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t) := Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiInfinitelyDivisible`. -/
@[grind =]
theorem isQuasiInfinitelyDivisible_iff {μ : Measure ℝ} :
    IsQuasiInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (γ : ℝ) (G : ℝ → ℝ) (hG : IsSpectralFunction G),
          ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t) := Iff.rfl

/-- Every rationally infinitely divisible measure is a probability measure. -/
theorem IsRationallyInfinitelyDivisible.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) : IsProbabilityMeasure μ := hμ.1

/-- Every quasi-infinitely divisible measure is a probability measure. -/
theorem IsQuasiInfinitelyDivisible.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsQuasiInfinitelyDivisible μ) : IsProbabilityMeasure μ := hμ.1

/-- **Equivalence of rational and quasi-infinite divisibility**: a Borel measure $\mu$ on
$\mathbb{R}$ is rationally infinitely divisible if and only if it is quasi-infinitely divisible. -/
theorem isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible (μ : Measure ℝ) :
    IsRationallyInfinitelyDivisible μ ↔ IsQuasiInfinitelyDivisible μ := by
  refine ⟨fun ⟨hprob, μ₁, μ₂, h₁, h₂, hconv⟩ ↦ ⟨hprob, ?_⟩,
    fun ⟨hprob, γ, G, hG, hchar⟩ ↦ ⟨hprob, ?_⟩⟩
  · have : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure
    have : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure
    obtain ⟨⟨γ₁, ⟨G₁, hG₁, _⟩⟩, hchar₁, _⟩ := existsUnique_zolotarev_of_isInfinitelyDivisible h₁
    obtain ⟨⟨γ₂, ⟨G₂, hG₂, _⟩⟩, hchar₂, _⟩ := existsUnique_zolotarev_of_isInfinitelyDivisible h₂
    refine ⟨γ₁ - γ₂, G₁ - G₂, hG₁.sub hG₂, fun t ↦ ?_⟩
    have hc : charFun μ₁ t = charFun μ t * charFun μ₂ t := by rw [hconv, charFun_conv]
    rw [hchar₁ t, hchar₂ t] at hc
    change Complex.exp (zolotarevExponent γ₁ hG₁ t) =
      charFun μ t * Complex.exp (zolotarevExponent γ₂ hG₂ t) at hc
    rw [zolotarevExponent_sub γ₁ γ₂ hG₁ hG₂, Complex.exp_sub]
    exact eq_div_of_mul_eq (Complex.exp_ne_zero _) hc.symm
  · obtain ⟨μ₁, h₁, hchar₁⟩ := exists_isInfinitelyDivisible_of_monotone_spectral γ
      hG.isSpectralFunction_posVar hG.monotone_posVar
    obtain ⟨μ₂, h₂, hchar₂⟩ := exists_isInfinitelyDivisible_of_monotone_spectral 0
      hG.isSpectralFunction_negVar hG.monotone_negVar
    have : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure
    have : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure
    refine ⟨μ₁, μ₂, h₁, h₂, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    have hG_eq : G = hG.posVar - hG.negVar := funext fun x ↦ (hG.posVar_sub_negVar x).symm
    have hG_sub : ∀ (G' : ℝ → ℝ) (hG' : IsSpectralFunction G'), G = G' →
        zolotarevExponent γ hG t = zolotarevExponent γ hG' t := by
      rintro _ hG' rfl
      rfl
    have hexp_sub : zolotarevExponent γ hG t =
        zolotarevExponent γ hG.isSpectralFunction_posVar t -
          zolotarevExponent 0 hG.isSpectralFunction_negVar t := by
      have hsub := zolotarevExponent_sub γ 0 hG.isSpectralFunction_posVar
        hG.isSpectralFunction_negVar t
      rw [sub_zero] at hsub
      exact (hG_sub _ (hG.isSpectralFunction_posVar.sub hG.isSpectralFunction_negVar)
        hG_eq).trans hsub
    rw [charFun_conv, hchar₁ t, hchar₂ t, hchar t, ← Complex.exp_add, hexp_sub, sub_add_cancel]

end DefinitionsAndEquivalence

/-! ### Structural API, uniqueness, and closure properties -/

section StructuralProperties

/-- The characteristic function of a rationally infinitely divisible distribution never vanishes. -/
theorem IsRationallyInfinitelyDivisible.charFun_ne_zero {μ : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) (t : ℝ) : charFun μ t ≠ 0 := by
  obtain ⟨_, γ, G, hG, hchar⟩ :=
    (isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible μ).mp hμ
  rw [hchar t]
  exact Complex.exp_ne_zero _

/-- The characteristic function of a quasi-infinitely divisible distribution never vanishes. -/
theorem IsQuasiInfinitelyDivisible.charFun_ne_zero {μ : Measure ℝ}
    (hμ : IsQuasiInfinitelyDivisible μ) (t : ℝ) : charFun μ t ≠ 0 :=
  ((isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible μ).mpr hμ).charFun_ne_zero t

/-- **Unique Zolotarev representation for $\boldsymbol{Q}$**: every rationally infinitely divisible
law $\mu$ admits a unique pair $(\gamma, G)$ with $\gamma \in \mathbb{R}$ and $G \in V$ such that
$\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ for all $t \in \mathbb{R}$. -/
theorem IsRationallyInfinitelyDivisible.existsUnique_zolotarev {μ : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) :
    ∃! p : ℝ × {G : ℝ → ℝ // IsSpectralFunction G},
      ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent p.1 p.2.2 t) := by
  obtain ⟨_, γ, G, hG, hchar⟩ :=
    (isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible μ).mp hμ
  refine ⟨⟨γ, ⟨G, hG⟩⟩, hchar, ?_⟩
  rintro ⟨γ', ⟨G', hG'⟩⟩ hchar'
  obtain ⟨rfl, hGG'⟩ := zolotarev_pair_unique hG' hG fun t ↦ (hchar' t).symm.trans (hchar t)
  exact Prod.ext rfl (Subtype.ext hGG')

/-- Whenever $\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ for all $t \in \mathbb{R}$, the
distinguished logarithm $\mathrm{Ln}\,\widehat{\mu}$ coincides with $\Psi_{\gamma, G}$. -/
theorem distinguishedLog_charFun_eq_zolotarevExponent {μ : Measure ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hG : IsSpectralFunction G)
    (hchar : ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t)) :
    distinguishedLog (charFun μ) = zolotarevExponent γ hG :=
  distinguishedLog_eq (continuous_zolotarevExponent γ hG) (zolotarevExponent_zero γ hG)
    fun t ↦ (hchar t).symm

/-- Every infinitely divisible distribution on $\mathbb{R}$ is rationally infinitely divisible. -/
theorem IsInfinitelyDivisible.isRationallyInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) : IsRationallyInfinitelyDivisible μ :=
  let := hμ.isProbabilityMeasure
  ⟨inferInstance, μ, Measure.dirac 0, hμ, isInfinitelyDivisible_dirac_zero, by simp⟩

/-- Every infinitely divisible distribution on $\mathbb{R}$ is quasi-infinitely divisible. -/
theorem IsInfinitelyDivisible.isQuasiInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) : IsQuasiInfinitelyDivisible μ :=
  (isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible μ).mp
    (IsInfinitelyDivisible.isRationallyInfinitelyDivisible hμ)

/-- The Dirac mass at any point $c \in \mathbb{R}$ is rationally infinitely divisible. -/
theorem isRationallyInfinitelyDivisible_dirac (c : ℝ) :
    IsRationallyInfinitelyDivisible (Measure.dirac c) := by
  rw [isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible]
  refine ⟨inferInstance, c, 0, isSpectralFunction_zero, fun t ↦ ?_⟩
  rw [charFun_dirac, zolotarevExponent_def, spectralIntegral_zero_spectral, add_zero]
  congr 1
  simp [mul_comm, mul_left_comm]

/-- The class $\boldsymbol{Q}$ of rationally infinitely divisible laws is closed under
convolution. -/
theorem IsRationallyInfinitelyDivisible.conv {μ ν : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) (hν : IsRationallyInfinitelyDivisible ν) :
    IsRationallyInfinitelyDivisible (μ ∗ ν) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨_, γ₁, G₁, hG₁, hc₁⟩ :=
    (isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible μ).mp hμ
  obtain ⟨_, γ₂, G₂, hG₂, hc₂⟩ :=
    (isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible ν).mp hν
  rw [isRationallyInfinitelyDivisible_iff_isQuasiInfinitelyDivisible]
  refine ⟨inferInstance, γ₁ + γ₂, G₁ + G₂, hG₁.add hG₂, fun t ↦ ?_⟩
  rw [charFun_conv, hc₁ t, hc₂ t, ← Complex.exp_add, zolotarevExponent_add]

/-- **Monotone characterization of $\boldsymbol{I}$ inside $\boldsymbol{Q}$** (Khartov Remark 2): a
probability measure with Zolotarev spectral function $G \in V$ is infinitely divisible if and only
if $G$ is monotone non-decreasing. -/
theorem isInfinitelyDivisible_iff_monotone_of_zolotarev {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : ℝ} {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hchar : ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t)) :
    IsInfinitelyDivisible μ ↔ Monotone G := by
  refine ⟨fun hμ ↦ ?_, fun hmono ↦ isInfinitelyDivisible_of_zolotarev_monotone hG hmono hchar⟩
  obtain ⟨⟨γ', ⟨G', hG', hmono'⟩⟩, hchar', _⟩ := existsUnique_zolotarev_of_isInfinitelyDivisible hμ
  obtain ⟨_, hGG'⟩ := zolotarev_pair_unique hG hG' fun t ↦ (hchar t).symm.trans (hchar' t)
  exact hGG' ▸ hmono'

end StructuralProperties

/-! ### Non-vacuity and separation witnesses
($\boldsymbol{I} \subsetneq \boldsymbol{Q} \subsetneq \mathcal{P}(\mathbb{R})$) -/

section Witnesses

/-- Every real Gaussian law $\mathcal{N}(m, v)$ is infinitely divisible on $\mathbb{R}$. -/
theorem isInfinitelyDivisible_gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsInfinitelyDivisible (gaussianReal m v) := by
  let ν : Measure ℝ := (v : ℝ≥0∞) • Measure.dirac 0
  have : IsFiniteMeasure ν :=
    ⟨by simp [ν, ENNReal.coe_lt_top]⟩
  refine isInfinitelyDivisible_of_zolotarev_monotone (γ := m)
    (isSpectralFunction_measureReal_Iic ν)
    (fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)) fun t ↦ ?_
  rw [charFun_gaussianReal, zolotarevExponent_def, spectralIntegral_measureReal_Iic]
  congr 1
  simp only [ν, integral_smul_measure, integral_dirac, zolotarevKernel_zero_right,
    ENNReal.coe_toReal, Complex.real_smul]
  ring

/-- Positive witness: every real Gaussian law $\mathcal{N}(m, v)$ belongs to $\boldsymbol{Q}$. -/
theorem isRationallyInfinitelyDivisible_gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsRationallyInfinitelyDivisible (gaussianReal m v) :=
  IsInfinitelyDivisible.isRationallyInfinitelyDivisible (isInfinitelyDivisible_gaussianReal m v)

/-- Positive witness: every one-dimensional compound Poisson marginal $P_t^\nu$ with finite jump
intensity $\nu$ belongs to $\boldsymbol{Q}$. -/
theorem isRationallyInfinitelyDivisible_compoundPoisson (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t : ℝ≥0) :
    IsRationallyInfinitelyDivisible (compoundPoissonSemigroup ν t) :=
  IsInfinitelyDivisible.isRationallyInfinitelyDivisible
    ((isConvSemigroup_compoundPoissonSemigroup ν).isInfinitelyDivisible t)

/-- Negative witness ($\mathcal{P}(\mathbb{R}) \setminus \boldsymbol{Q}$): the symmetric Bernoulli
law $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ has characteristic function vanishing at $\pi$, so
it is not rationally infinitely divisible. -/
theorem not_isRationallyInfinitelyDivisible_symmBernoulli :
    ¬ IsRationallyInfinitelyDivisible
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
  intro h
  apply h.charFun_ne_zero Real.pi
  have hf0 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  have hf1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
  have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
      Integrable (fun x : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I)) m :=
    fun m _ ↦ Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (Real.pi : ℂ) * (x : ℂ) * Complex.I = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply_real, integral_add_measure (hint _) (hint _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [Complex.real_smul, Complex.exp_pi_mul_I]

private lemma summable_geom_div_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ r ^ (n + 1) / (n + 1 : ℝ)) :=
  (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le
    (fun _ ↦ by positivity)
    fun n ↦ by
      rw [pow_succ]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        r ^ n * r / (n + 1 : ℝ) ≤ r ^ n * 1 / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr1.le (by positivity))
            zero_lt_one hn
        _ = r ^ n := by ring

private lemma integral_exp_sub_one_log_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (k : ℕ) (t : ℝ) :
    let ν : Measure ℝ := Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (r ^ (n + 1) / (n + 1 : ℝ)) • Measure.dirac (((k * (n + 1) : ℕ) : ℝ))
    have : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply,
        Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geom_div_succ hr0 hr1)]
      exact ENNReal.ofReal_lt_top
    Complex.exp (∫ x, (Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I) - 1) ∂ν) =
      ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) := by
  intro ν hfin
  set z : ℂ := (r : ℂ) * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    have hexp : ‖Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
      rw [show (k : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hexp, mul_one]
    exact hr1
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I) - 1) ν :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  rw [integral_sum_measure hint]
  have hterm : ∀ n : ℕ,
      (∫ x, (Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I) - 1)
        ∂(ENNReal.ofReal (r ^ (n + 1) / (n + 1 : ℝ)) •
          Measure.dirac (((k * (n + 1) : ℕ) : ℝ)))) =
      z ^ (n + 1) / (n + 1 : ℂ) - (r : ℂ) ^ (n + 1) / (n + 1 : ℂ) := fun n ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    have hexp_pow : Complex.exp ((⟪(((k * (n + 1) : ℕ) : ℝ)), t⟫ : ℂ) * Complex.I) =
        (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) ^ (n + 1) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [hexp_pow]
    simp only [z, mul_pow]
    push_cast
    ring
  simp_rw [hterm]
  have hs1 := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have hs2 := Complex.hasSum_taylorSeries_neg_log' hr_norm
  rw [(hs1.sub hs2).tsum_eq, sub_neg_eq_add, Complex.exp_add, Complex.exp_neg]
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz_norm
    exact lt_irrefl _ hz_norm
  have h1r : 1 - (r : ℂ) ≠ 0 := by
    have : (1 - r : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [Complex.exp_log h1z, Complex.exp_log h1r, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Separation witness ($\boldsymbol{Q} \setminus \boldsymbol{I}$, positive half)**: the
asymmetric Bernoulli probability measure $\frac{2}{3}\delta_0 + \frac{1}{3}\delta_1$ on $\mathbb{R}$
is rationally infinitely divisible. -/
theorem isRationallyInfinitelyDivisible_bernoulli_third :
    IsRationallyInfinitelyDivisible
      (ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℝ)) := by
  set μ : Measure ℝ :=
    ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  let ν₁ : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) • Measure.dirac (((1 * (n + 1) : ℕ) : ℝ))
  let ν₂ : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) • Measure.dirac (((2 * (n + 1) : ℕ) : ℝ))
  have hfin₁ : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    simp only [ν₁, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geom_div_succ (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have hfin₂ : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    simp only [ν₂, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geom_div_succ (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  let P₁ : Measure ℝ := compoundPoissonSemigroup ν₁ 1
  let P₂ : Measure ℝ := compoundPoissonSemigroup ν₂ 1
  have hP₁ : IsInfinitelyDivisible P₁ :=
    (isConvSemigroup_compoundPoissonSemigroup ν₁).isInfinitelyDivisible 1
  have hP₂ : IsInfinitelyDivisible P₂ :=
    (isConvSemigroup_compoundPoissonSemigroup ν₂).isInfinitelyDivisible 1
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  refine ⟨hprob, P₁, P₂, hP₁, hP₂, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_conv]
  have hc₁ : charFun P₁ t =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) / (1 - (1 / 2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul]
    simpa [ν₁] using integral_exp_sub_one_log_series (r := 1 / 2)
      (by norm_num) (by norm_num) 1 t
  have hc₂ : charFun P₂ t =
      ((1 - (1 / 4 : ℝ) : ℝ) : ℂ) /
        (1 - (1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)) := by
    rw [charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul]
    simpa [ν₂] using integral_exp_sub_one_log_series (r := 1 / 4)
      (by norm_num) (by norm_num) 2 t
  have hcμ : charFun μ t = (2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    have hf0 : IsFiniteMeasure (ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
    have hf1 : IsFiniteMeasure (ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
    have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
        Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) m :=
      fun m _ ↦ Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFun_apply_real, integral_add_measure (hint _) (hint _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_one, mul_one]
    push_cast
    ring
  rw [hc₁, hc₂, hcμ]
  set w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hw2 : Complex.exp (2 * (t : ℂ) * Complex.I) = w ^ 2 := by
    rw [show 2 * (t : ℂ) * Complex.I = (2 : ℕ) * ((t : ℂ) * Complex.I) by norm_num; ring,
      Complex.exp_nat_mul]
  rw [hw2]
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hd1 : 1 - (1 / 2 : ℂ) * w ≠ 0 := fun h0 ↦ by
    have hw_eq : (1 / 2 : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
    have : ‖(1 / 2 : ℂ) * w‖ = 1 := by rw [hw_eq, norm_one]
    rw [norm_mul, hw_norm] at this
    norm_num at this
  have hd2 : 1 - (1 / 4 : ℂ) * w ^ 2 ≠ 0 := fun h0 ↦ by
    have hw_eq : (1 / 4 : ℂ) * w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have : ‖(1 / 4 : ℂ) * w ^ 2‖ = 1 := by rw [hw_eq, norm_one]
    rw [norm_mul, norm_pow, hw_norm] at this
    norm_num at this
  push_cast
  rw [div_eq_iff hd1]
  have hmul : ((2 / 3 + 1 / 3 * w) * ((1 - 1 / 4) / (1 - 1 / 4 * w ^ 2))) * (1 - 1 / 2 * w) =
      ((1 - 1 / 4) * (2 / 3 + 1 / 3 * w) * (1 - 1 / 2 * w)) / (1 - 1 / 4 * w ^ 2) := by ring
  rw [hmul, eq_div_iff hd2]
  ring

/-- **Separation witness ($\boldsymbol{Q} \setminus \boldsymbol{I}$, negative half)**: the
asymmetric Bernoulli probability measure $\frac{2}{3}\delta_0 + \frac{1}{3}\delta_1$ on $\mathbb{R}$
is not infinitely divisible (it admits no probability square root under convolution). -/
theorem not_isInfinitelyDivisible_bernoulli_third :
    ¬ IsInfinitelyDivisible
      (ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℝ)) := by
  set μ : Measure ℝ :=
    ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℝ)
  intro hμ
  obtain ⟨ν, hν_prob, hpow⟩ := hμ.exists_root zero_lt_two
  have hconv : ν ∗ ν = μ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Measure.convolutionPower_succ,
      Measure.convolutionPower_one] at hpow
    exact hpow
  have hconv_apply : ∀ {s : Set ℝ}, MeasurableSet s →
      (ν.prod ν) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = μ s := fun {s} hs ↦ by
    have hli := Measure.lintegral_conv (μ := ν) (ν := ν)
      (f := s.indicator 1) (measurable_const.indicator hs)
    have hprod := lintegral_prod (μ := ν) (ν := ν)
      (f := ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator 1)
      ((measurable_const.indicator (hs.preimage measurable_add)).aemeasurable)
    rw [lintegral_indicator_one hs] at hli
    rw [lintegral_indicator_one (hs.preimage measurable_add)] at hprod
    exact hprod.trans (hli.symm.trans (by rw [hconv]))
  have hν_neg : ν (Set.Iio 0) = 0 := by
    have hsub : Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) ⊆
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iio 0 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩; exact add_neg hx hy
    have hμ_neg : μ (Set.Iio 0) = 0 := by
      simp [μ, Measure.dirac_apply' _ measurableSet_Iio]
    have hle : ν (Set.Iio 0) * ν (Set.Iio 0) ≤ 0 := by
      rw [← Measure.prod_prod, ← hμ_neg, ← hconv_apply measurableSet_Iio]
      exact measure_mono hsub
    exact mul_self_eq_zero.mp (le_antisymm hle bot_le)
  have hν_gt : ν (Set.Ioi (1 / 2)) = 0 := by
    have hsub : Set.Ioi (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ) ⊆
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Ioi 1 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_Ioi, Set.mem_preimage] at hx hy ⊢
      linarith
    have hμ_gt : μ (Set.Ioi 1) = 0 := by
      simp [μ, Measure.dirac_apply' _ measurableSet_Ioi]
    have hle : ν (Set.Ioi (1 / 2)) * ν (Set.Ioi (1 / 2)) ≤ 0 := by
      rw [← Measure.prod_prod, ← hμ_gt, ← hconv_apply measurableSet_Ioi]
      exact measure_mono hsub
    exact mul_self_eq_zero.mp (le_antisymm hle bot_le)
  have h0_ge : ENNReal.ofReal (2 / 3) ≤ ν {(0 : ℝ)} * ν {(0 : ℝ)} := by
    have hμ0 : μ {(0 : ℝ)} = ENNReal.ofReal (2 / 3) := by simp [μ]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(0 : ℝ)} ⊆
        (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) ∪ ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxy
      by_cases hx : x < 0
      · exact Or.inl (Or.inl ⟨hx, trivial⟩)
      · by_cases hy : y < 0
        · exact Or.inl (Or.inr ⟨trivial, hy⟩)
        · push Not at hx hy
          exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
    calc
      ENNReal.ofReal (2 / 3) = (ν.prod ν) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(0 : ℝ)}) := by
        rw [hconv_apply (measurableSet_singleton 0), hμ0]
      _ ≤ (ν.prod ν) ((Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) ∪
            ({(0 : ℝ)} ×ˢ {(0 : ℝ)})) := measure_mono hsub
      _ ≤ ((ν.prod ν) (Set.Iio 0 ×ˢ Set.univ) + (ν.prod ν) (Set.univ ×ˢ Set.Iio 0)) +
            (ν.prod ν) ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = ν {(0 : ℝ)} * ν {(0 : ℝ)} := by
        rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hν_neg]
        simp
  have hhalf_ge : ENNReal.ofReal (1 / 3) ≤ ν {(1 / 2 : ℝ)} * ν {(1 / 2 : ℝ)} := by
    have hμ1 : μ {(1 : ℝ)} = ENNReal.ofReal (1 / 3) := by simp [μ]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(1 : ℝ)} ⊆
        (Set.Ioi (1 / 2) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi (1 / 2)) ∪
          ({(1 / 2 : ℝ)} ×ˢ {(1 / 2 : ℝ)}) := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxy
      by_cases hx : 1 / 2 < x
      · exact Or.inl (Or.inl ⟨hx, trivial⟩)
      · by_cases hy : 1 / 2 < y
        · exact Or.inl (Or.inr ⟨trivial, hy⟩)
        · push Not at hx hy
          exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
    calc
      ENNReal.ofReal (1 / 3) = (ν.prod ν) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(1 : ℝ)}) := by
        rw [hconv_apply (measurableSet_singleton 1), hμ1]
      _ ≤ (ν.prod ν) ((Set.Ioi (1 / 2) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi (1 / 2)) ∪
            ({(1 / 2 : ℝ)} ×ˢ {(1 / 2 : ℝ)})) := measure_mono hsub
      _ ≤ ((ν.prod ν) (Set.Ioi (1 / 2) ×ˢ Set.univ) + (ν.prod ν) (Set.univ ×ˢ Set.Ioi (1 / 2))) +
            (ν.prod ν) ({(1 / 2 : ℝ)} ×ˢ {(1 / 2 : ℝ)}) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = ν {(1 / 2 : ℝ)} * ν {(1 / 2 : ℝ)} := by
        rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hν_gt]
        simp
  have h0_real : (2 / 3 : ℝ) ≤ (ν.real {(0 : ℝ)}) ^ 2 := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      h0_ge
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 / 3), ENNReal.toReal_mul, sq,
      measureReal_def] using htr
  have hhalf_real : (1 / 3 : ℝ) ≤ (ν.real {(1 / 2 : ℝ)}) ^ 2 := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      hhalf_ge
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 3), ENNReal.toReal_mul, sq,
      measureReal_def] using htr
  have hsum_le : ν.real {(0 : ℝ)} + ν.real {(1 / 2 : ℝ)} ≤ 1 := by
    have hdisj : Disjoint ({(0 : ℝ)} : Set ℝ) {(1 / 2 : ℝ)} := by simp
    rw [← measureReal_union hdisj (measurableSet_singleton _)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have hp0 : 0 ≤ ν.real {(0 : ℝ)} := measureReal_nonneg
  have hp1 : 0 ≤ ν.real {(1 / 2 : ℝ)} := measureReal_nonneg
  have hg0 : (7 / 10 : ℝ) < ν.real {(0 : ℝ)} := by nlinarith
  have hg1 : (5 / 10 : ℝ) < ν.real {(1 / 2 : ℝ)} := by nlinarith
  linarith

/-- Strict inclusion $\boldsymbol{I} \subsetneq \boldsymbol{Q}$: there exists a rationally
infinitely divisible probability measure on $\mathbb{R}$ that is not infinitely divisible. -/
theorem exists_isRationallyInfinitelyDivisible_not_isInfinitelyDivisible :
    ∃ μ : Measure ℝ, IsRationallyInfinitelyDivisible μ ∧ ¬ IsInfinitelyDivisible μ :=
  ⟨_, isRationallyInfinitelyDivisible_bernoulli_third,
    not_isInfinitelyDivisible_bernoulli_third⟩

end Witnesses

end PaperLib.ProbabilityTheory
