module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Jeffreys–Rényi Divergence, Finite-Alphabet Oscillation, and Contraction

This module defines the symmetrized **Jeffreys–Rényi divergence**
$D_\rho^{\mathrm{J}}(\mu, \nu) = D_\rho(\mu \Vert \nu) + D_\rho(\nu \Vert \mu)$ for extended
order $\rho \in [0, \infty]$ on general measurable spaces, establishes its foundational properties
(symmetry, positive definiteness, order monotonicity, data processing under measurable maps and
Markov kernels, product tensorization, and equality with product max-divergence at order $\infty$),
derives finite-alphabet and PMF closed-form oscillation formulas for $D_\infty^{\mathrm{J}}$, and
develops pointwise and global Jeffreys–Rényi channel contraction coefficients with their
data-processing upper bounds.

## Main declarations

* `InformationTheory.jeffreysRenyiDiv`: symmetrized Jeffreys–Rényi divergence
  $D_\rho^{\mathrm{J}}(\mu, \nu) = D_\rho(\mu \Vert \nu) + D_\rho(\nu \Vert \mu)$, with
  `_def`, `jeffreysRenyiDiv_comm`, `jeffreysRenyiDiv_self`, `jeffreysRenyiDiv_one`,
  `jeffreysRenyiDiv_top`, and `jeffreysRenyiDiv_half`.
* `InformationTheory.jeffreysRenyiDiv_eq_zero_iff`,
  `InformationTheory.jeffreysRenyiDiv_zero_eq_zero_iff`,
  `InformationTheory.jeffreysRenyiDiv_eq_top_iff_mutuallySingular`,
  `InformationTheory.jeffreysRenyiDiv_mono`: positive definiteness ($\rho \ne 0$), order-zero
  equivalence characterization, subcritical mutual singularity, and monotonicity in order $\rho$.
* `InformationTheory.jeffreysRenyiDiv_map_le`,
  `InformationTheory.jeffreysRenyiDiv_map_measurableEquiv`,
  `InformationTheory.jeffreysRenyiDiv_compProd_left`,
  `InformationTheory.jeffreysRenyiDiv_comp_right_le`, `InformationTheory.maxDiv_prod_prod`,
  `InformationTheory.jeffreysRenyiDiv_prod`,
  `InformationTheory.jeffreysRenyiDiv_top_eq_maxDiv_prod`: data processing, isometric dilation,
  product tensorization, and product max-divergence identity at $\rho = \infty$.
* `InformationTheory.maxDiv_fintype_le_ofReal_iff`, `InformationTheory.maxDiv_pmf_ne_top`,
  `InformationTheory.toReal_maxDiv_pmf`, `InformationTheory.jeffreysRenyiDiv_top_pmf_ne_top`,
  `InformationTheory.toReal_jeffreysRenyiDiv_top_pmf`: finite-alphabet threshold domination,
  finiteness under support dominance, and Hilbert-oscillation log-ratio formulas on PMFs.
* `InformationTheory.jeffreysRenyiContractionCoeffAt`,
  `InformationTheory.jeffreysRenyiContractionCoeff`,
  `InformationTheory.div_le_jeffreysRenyiContractionCoeffAt`,
  `InformationTheory.jeffreysRenyiContractionCoeffAt_le_jeffreysRenyiContractionCoeff`,
  `InformationTheory.div_le_jeffreysRenyiContractionCoeff`,
  `InformationTheory.jeffreysRenyiContractionCoeffAt_le_one`,
  `InformationTheory.jeffreysRenyiContractionCoeffAt_le_one_of_mem`,
  `InformationTheory.jeffreysRenyiContractionCoeff_le_one`,
  `InformationTheory.jeffreysRenyiDiv_comp_le_contractionCoeff_mul`,
  `InformationTheory.jeffreysRenyiContractionCoeff_mono`: pointwise and global Jeffreys–Rényi
  contraction coefficients, data-processing upper bounds, multiplicative contraction inequality,
  and credal monotonicity.
* `InformationTheory.exists_bool_jeffreysRenyiDiv_pos_lt_top`,
  `InformationTheory.symChannel_bool_quarter_jeffreysRenyiContractionCoeff_top_le`: non-vacuity
  and strict contraction witnesses on `Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Definition and basic API for Jeffreys–Rényi divergence -/

section JeffreysRenyiDef

variable {X : Type*} [MeasurableSpace X]

/-- The **Jeffreys–Rényi divergence** of extended order $\rho \in [0, \infty]$ between measures
$\mu$ and $\nu$, defined by symmetrizing Rényi divergence:
$D_\rho^{\mathrm{J}}(\mu, \nu) = D_\rho(\mu \Vert \nu) + D_\rho(\nu \Vert \mu) \in [0, \infty]$.
-/
noncomputable def jeffreysRenyiDiv (ρ : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  renyiDiv ρ μ ν + renyiDiv ρ ν μ

/-- Definitional unfolding of `jeffreysRenyiDiv`. -/
theorem jeffreysRenyiDiv_def (ρ : ℝ≥0∞) (μ ν : Measure X) :
    jeffreysRenyiDiv ρ μ ν = renyiDiv ρ μ ν + renyiDiv ρ ν μ := by
  rfl

/-- Symmetry of Jeffreys–Rényi divergence:
$D_\rho^{\mathrm{J}}(\mu, \nu) = D_\rho^{\mathrm{J}}(\nu, \mu)$. -/
theorem jeffreysRenyiDiv_comm (ρ : ℝ≥0∞) (μ ν : Measure X) :
    jeffreysRenyiDiv ρ μ ν = jeffreysRenyiDiv ρ ν μ := by
  rw [jeffreysRenyiDiv_def, jeffreysRenyiDiv_def, add_comm]

/-- Self-divergence vanishes: for any probability measure $\mu$ and order $\rho \in [0, \infty]$,
$D_\rho^{\mathrm{J}}(\mu, \mu) = 0$. -/
@[simp, grind =]
theorem jeffreysRenyiDiv_self (ρ : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ] :
    jeffreysRenyiDiv ρ μ μ = 0 := by
  simp [jeffreysRenyiDiv_def]

/-- At order $\rho = 1$, Jeffreys–Rényi divergence reduces to Jeffreys divergence
`jeffreysDiv μ ν`. -/
@[simp, grind =]
theorem jeffreysRenyiDiv_one (μ ν : Measure X) :
    jeffreysRenyiDiv 1 μ ν = jeffreysDiv μ ν := by
  rw [jeffreysRenyiDiv_def, jeffreysDiv_def, renyiDiv_one, renyiDiv_one]

/-- At order $\rho = \infty$, Jeffreys–Rényi divergence equals `maxDiv μ ν + maxDiv ν μ`. -/
@[simp, grind =]
theorem jeffreysRenyiDiv_top (μ ν : Measure X) :
    jeffreysRenyiDiv ∞ μ ν = maxDiv μ ν + maxDiv ν μ := by
  rw [jeffreysRenyiDiv_def, renyiDiv_top, renyiDiv_top]

/-- At order $\rho = \frac{1}{2}$, Jeffreys–Rényi divergence between $\sigma$-finite measures
equals twice the Rényi divergence of order $\frac{1}{2}$. -/
theorem jeffreysRenyiDiv_half {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    jeffreysRenyiDiv (1 / 2) μ ν = 2 * renyiDiv (1 / 2) μ ν := by
  rw [jeffreysRenyiDiv_def, renyiDiv_half_comm (μ := ν) (ν := μ), two_mul]

end JeffreysRenyiDef

/-! ### Positive definiteness, singularity, and order monotonicity -/

section RigidityAndMonotonicity

variable {X : Type*} [MeasurableSpace X]

/-- **Positive definiteness of Jeffreys–Rényi divergence for $\rho \ne 0$**: for probability
measures $\mu, \nu$ and $\rho \in (0, \infty]$, $D_\rho^{\mathrm{J}}(\mu, \nu) = 0$ if and only
if $\mu = \nu$. -/
theorem jeffreysRenyiDiv_eq_zero_iff {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jeffreysRenyiDiv ρ μ ν = 0 ↔ μ = ν := by
  rw [jeffreysRenyiDiv_def, add_eq_zero, renyiDiv_eq_zero_iff hρ, renyiDiv_eq_zero_iff hρ]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- **Order-zero vanishing characterization**: for probability measures $\mu, \nu$,
$D_0^{\mathrm{J}}(\mu, \nu) = 0$ if and only if $\mu$ and $\nu$ are mutually absolutely
continuous ($\mu \ll \nu$ and $\nu \ll \mu$). -/
theorem jeffreysRenyiDiv_zero_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jeffreysRenyiDiv 0 μ ν = 0 ↔ μ ≪ ν ∧ ν ≪ μ := by
  rw [jeffreysRenyiDiv_def, add_eq_zero, renyiDiv_zero_eq_zero_iff, renyiDiv_zero_eq_zero_iff]
  exact and_comm

/-- **Singularity characterization for $\rho < 1$**: for probability measures $\mu, \nu$ and
$\rho \in [0, 1)$, $D_\rho^{\mathrm{J}}(\mu, \nu) = \infty$ if and only if $\mu \perp \nu$. -/
theorem jeffreysRenyiDiv_eq_top_iff_mutuallySingular {ρ : ℝ≥0∞} (hρ : ρ < 1) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jeffreysRenyiDiv ρ μ ν = ∞ ↔ μ ⟂ₘ ν := by
  rw [jeffreysRenyiDiv_def, ENNReal.add_eq_top, renyiDiv_eq_top_iff_mutuallySingular hρ,
    renyiDiv_eq_top_iff_mutuallySingular hρ]
  exact ⟨fun h ↦ h.elim id Measure.MutuallySingular.symm, fun h ↦ Or.inl h⟩

/-- **Order monotonicity of Jeffreys–Rényi divergence**: for probability measures $\mu, \nu$ and
orders $\rho_1 \le \rho_2$ in $[0, \infty]$,
$D_{\rho_1}^{\mathrm{J}}(\mu, \nu) \le D_{\rho_2}^{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysRenyiDiv_mono {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ₁ ρ₂ : ℝ≥0∞} (hρ : ρ₁ ≤ ρ₂) :
    jeffreysRenyiDiv ρ₁ μ ν ≤ jeffreysRenyiDiv ρ₂ μ ν :=
  add_le_add (renyiDiv_le_renyiDiv hρ) (renyiDiv_le_renyiDiv hρ)

end RigidityAndMonotonicity

/-! ### Data processing and product tensorization -/

section DataProcessingAndTensorization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Data processing inequality for measurable maps**: for probability measures $\mu, \nu$,
extended order $\rho \in [0, \infty]$, and measurable $g : X \to Y$,
$D_\rho^{\mathrm{J}}(g_* \mu, g_* \nu) \le D_\rho^{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysRenyiDiv_map_le {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ℝ≥0∞) {g : X → Y} (hg : Measurable g) :
    jeffreysRenyiDiv ρ (μ.map g) (ν.map g) ≤ jeffreysRenyiDiv ρ μ ν :=
  add_le_add (renyiDiv_map_le ρ hg) (renyiDiv_map_le ρ hg)

/-- **Invariance under measurable equivalences**: for probability measures $\mu, \nu$, extended
order $\rho \in [0, \infty]$, and $e : X \simeq_m Y$,
$D_\rho^{\mathrm{J}}(e_* \mu, e_* \nu) = D_\rho^{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysRenyiDiv_map_measurableEquiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ℝ≥0∞) (e : X ≃ᵐ Y) :
    jeffreysRenyiDiv ρ (μ.map e) (ν.map e) = jeffreysRenyiDiv ρ μ ν := by
  rw [jeffreysRenyiDiv_def, renyiDiv_map_measurableEquiv, renyiDiv_map_measurableEquiv,
    jeffreysRenyiDiv_def]

/-- **Isometric Markov-kernel dilation**: for probability measures $\mu, \nu$, Markov kernel
$\kappa$, and extended order $\rho \in [0, \infty]$,
$D_\rho^{\mathrm{J}}(\mu \otimes \kappa, \nu \otimes \kappa) =
D_\rho^{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysRenyiDiv_compProd_left {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    jeffreysRenyiDiv ρ (μ ⊗ₘ κ) (ν ⊗ₘ κ) = jeffreysRenyiDiv ρ μ ν := by
  rw [jeffreysRenyiDiv_def, renyiDiv_compProd_left, renyiDiv_compProd_left, jeffreysRenyiDiv_def]

/-- **Data processing inequality for Markov kernels**: for probability measures $\mu, \nu$,
Markov kernel $\kappa$, and extended order $\rho \in [0, \infty]$,
$D_\rho^{\mathrm{J}}(\kappa \circ_m \mu, \kappa \circ_m \nu) \le
D_\rho^{\mathrm{J}}(\mu, \nu)$. -/
theorem jeffreysRenyiDiv_comp_right_le {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    jeffreysRenyiDiv ρ (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jeffreysRenyiDiv ρ μ ν :=
  add_le_add (renyiDiv_comp_right_le ρ κ) (renyiDiv_comp_right_le ρ κ)

/-- **Product additivity of max-divergence**: for probability measures $\mu_1, \nu_1$ on $X$
and $\mu_2, \nu_2$ on $Y$,
$D_\infty(\mu_1 \otimes \mu_2 \Vert \nu_1 \otimes \nu_2) =
D_\infty(\mu_1 \Vert \nu_1) + D_\infty(\mu_2 \Vert \nu_2)$. -/
theorem maxDiv_prod_prod {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    maxDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = maxDiv μ₁ ν₁ + maxDiv μ₂ ν₂ := by
  simpa [renyiDiv_top] using renyiDiv_prod (μ₁ := μ₁) (ν₁ := ν₁) (μ₂ := μ₂) (ν₂ := ν₂) ∞

/-- **Product tensorization of Jeffreys–Rényi divergence**: for probability measures
$\mu_1, \nu_1$ on $X$, $\mu_2, \nu_2$ on $Y$, and extended order $\rho \in [0, \infty]$,
$D_\rho^{\mathrm{J}}(\mu_1 \otimes \mu_2, \nu_1 \otimes \nu_2) =
D_\rho^{\mathrm{J}}(\mu_1, \nu_1) + D_\rho^{\mathrm{J}}(\mu_2, \nu_2)$. -/
theorem jeffreysRenyiDiv_prod {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] (ρ : ℝ≥0∞) :
    jeffreysRenyiDiv ρ (μ₁.prod μ₂) (ν₁.prod ν₂) =
      jeffreysRenyiDiv ρ μ₁ ν₁ + jeffreysRenyiDiv ρ μ₂ ν₂ := by
  rw [jeffreysRenyiDiv_def, renyiDiv_prod, renyiDiv_prod,
    jeffreysRenyiDiv_def, jeffreysRenyiDiv_def]
  ac_rfl

/-- **Product representation of infinite-order Jeffreys–Rényi divergence**: for probability
measures $\mu, \nu$, $D_\infty^{\mathrm{J}}(\mu, \nu) = D_\infty(\mu \otimes \nu \Vert
\nu \otimes \mu)$. -/
theorem jeffreysRenyiDiv_top_eq_maxDiv_prod {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jeffreysRenyiDiv ∞ μ ν = maxDiv (μ.prod ν) (ν.prod μ) := by
  rw [jeffreysRenyiDiv_top, maxDiv_prod_prod]

end DataProcessingAndTensorization

/-! ### Finite-alphabet max-divergence and PMF oscillation formulas -/

section FiniteAlphabetPMF

section FiniteMeasures

variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Pointwise threshold characterization of max-divergence on a finite alphabet**: for
$\sigma$-finite measures $\mu, \nu$ on a finite measurable space $X$ with measurable singletons
and any $c \ge 0$, $D_\infty(\mu \Vert \nu) \le \mathrm{ofReal}(c)$ if and only if
$\mu(\{x\}) \le \mathrm{ofReal}(e^c)\,\nu(\{x\})$ for every $x \in X$. -/
theorem maxDiv_fintype_le_ofReal_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ} (hc : 0 ≤ c) :
    maxDiv μ ν ≤ ENNReal.ofReal c ↔
      ∀ x : X, μ {x} ≤ ENNReal.ofReal (Real.exp c) * ν {x} := by
  rw [maxDiv_le_ofReal_iff hc, Measure.le_iff]
  refine ⟨fun h x ↦ ?_, fun h s _ ↦ ?_⟩
  · simpa [_root_.smul_apply, smul_eq_mul] using h {x} (MeasurableSet.singleton x)
  · rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
      _root_.smul_apply, smul_eq_mul, ← sum_measure_singleton, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ h x

/-- **Finiteness of PMF max-divergence under support domination**: on a finite measurable space
$X$ with measurable singletons, if $Q(x) = 0 \implies P(x) = 0$ for all $x \in X$, then
$D_\infty(P \Vert Q) \ne \infty$. -/
theorem maxDiv_pmf_ne_top (P Q : PMF X) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    maxDiv P.toMeasure Q.toMeasure ≠ ∞ := by
  let _ : Fintype X := Fintype.ofFinite X
  let M : ℝ := 1 + ∑ x : X, (P x).toReal / (Q x).toReal
  have hM_ge : 1 ≤ M := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ ?_)
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc : 0 ≤ Real.log M := Real.log_nonneg hM_ge
  have hle : maxDiv P.toMeasure Q.toMeasure ≤ ENNReal.ofReal (Real.log M) := by
    rw [maxDiv_fintype_le_ofReal_iff hc, Real.exp_log (zero_lt_one.trans_le hM_ge)]
    intro x
    rw [PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    rcases eq_or_ne (Q x) 0 with hqx | hqx
    · simp [hPQ x hqx]
    · have hqr_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
      have hterm : (P x).toReal / (Q x).toReal ≤ M :=
        (Finset.single_le_sum (fun y _ ↦
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
      have hreal : (P x).toReal ≤ M * (Q x).toReal := (div_le_iff₀ hqr_pos).1 hterm
      rw [← ENNReal.ofReal_toReal (P.apply_ne_top x),
        ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        ← ENNReal.ofReal_mul (zero_le_one.trans hM_ge)]
      exact ENNReal.ofReal_le_ofReal hreal
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- **Finiteness of infinite-order Jeffreys–Rényi divergence on equal-support finite PMFs**:
on a finite measurable space $X$ with measurable singletons, if $P$ and $Q$ share the same
support ($P(x) = 0 \iff Q(x) = 0$), then $D_\infty^{\mathrm{J}}(P, Q) \ne \infty$. -/
theorem jeffreysRenyiDiv_top_pmf_ne_top (P Q : PMF X) (hsupp : ∀ x : X, P x = 0 ↔ Q x = 0) :
    jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure ≠ ∞ := by
  rw [jeffreysRenyiDiv_top, ENNReal.add_ne_top]
  exact ⟨maxDiv_pmf_ne_top P Q fun x hqx ↦ (hsupp x).2 hqx,
    maxDiv_pmf_ne_top Q P fun x hpx ↦ (hsupp x).1 hpx⟩

end FiniteMeasures

section FintypeFormulas

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Closed-form max-divergence on positive-support finite PMFs**: on a nonempty finite
measurable space $X$ with measurable singletons, for strictly positive PMFs $P, Q$,
$D_\infty(P \Vert Q) = \max_{x \in X} \log \frac{P(x)}{Q(x)}$. -/
theorem toReal_maxDiv_pmf [Nonempty X] (P Q : PMF X)
    (hP : ∀ x : X, 0 < P x) (hQ : ∀ x : X, 0 < Q x) :
    (maxDiv P.toMeasure Q.toMeasure).toReal =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal)) := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal))
  have hne_top : maxDiv P.toMeasure Q.toMeasure ≠ ∞ :=
    maxDiv_pmf_ne_top P Q fun x hqx ↦ False.elim ((hQ x).ne' hqx)
  have hS_nonneg : 0 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hpt : ∀ x : X, (P x).toReal < (Q x).toReal := fun x ↦ by
      have hlog : Real.log ((P x).toReal / (Q x).toReal) < 0 :=
        (Finset.le_sup' (fun y : X ↦ Real.log ((P y).toReal / (Q y).toReal))
          (Finset.mem_univ x)).trans_lt hlt
      have hpr_pos : 0 < (P x).toReal := ENNReal.toReal_pos (hP x).ne' (P.apply_ne_top x)
      have hqr_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hQ x).ne' (Q.apply_ne_top x)
      have hdiv : (P x).toReal / (Q x).toReal < 1 := by
        simpa [Real.exp_zero] using
          (Real.log_lt_iff_lt_exp (div_pos hpr_pos hqr_pos)).1 hlog
      exact (div_lt_one hqr_pos).1 hdiv
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hpt x
    rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one] at hsum
    exact lt_irrefl 1 hsum
  apply le_antisymm
  · rw [← ENNReal.ofReal_le_ofReal_iff hS_nonneg, ENNReal.ofReal_toReal hne_top,
      maxDiv_fintype_le_ofReal_iff hS_nonneg]
    intro x
    rw [PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    have hqr_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hQ x).ne' (Q.apply_ne_top x)
    have hlog_le : Real.log ((P x).toReal / (Q x).toReal) ≤ S :=
      Finset.le_sup' (fun y : X ↦ Real.log ((P y).toReal / (Q y).toReal)) (Finset.mem_univ x)
    have hdiv_le : (P x).toReal / (Q x).toReal ≤ Real.exp S := by
      have hpr_pos : 0 < (P x).toReal := ENNReal.toReal_pos (hP x).ne' (P.apply_ne_top x)
      exact (Real.log_le_iff_le_exp (div_pos hpr_pos hqr_pos)).1 hlog_le
    rw [← ENNReal.ofReal_toReal (P.apply_ne_top x),
      ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
      ← ENNReal.ofReal_mul (Real.exp_pos S).le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hqr_pos).1 hdiv_le)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hdom : ∀ y : X, P.toMeasure {y} ≤
        ENNReal.ofReal (Real.exp (maxDiv P.toMeasure Q.toMeasure).toReal) * Q.toMeasure {y} :=
      (maxDiv_fintype_le_ofReal_iff ENNReal.toReal_nonneg).1
        (le_of_eq (ENNReal.ofReal_toReal hne_top).symm)
    have hdx := hdom x
    rw [PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)] at hdx
    have hpr_pos : 0 < (P x).toReal := ENNReal.toReal_pos (hP x).ne' (P.apply_ne_top x)
    have hqr_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hQ x).ne' (Q.apply_ne_top x)
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top x)) hdx
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    exact (Real.log_le_iff_le_exp (div_pos hpr_pos hqr_pos)).2 ((div_le_iff₀ hqr_pos).2 htr)

/-- **Hilbert oscillation formula for infinite-order Jeffreys–Rényi divergence on positive-support
finite PMFs**: on a nonempty finite measurable space $X$ with measurable singletons, for
strictly positive PMFs $P, Q$,
$D_\infty^{\mathrm{J}}(P, Q) = \max_{x \in X} \log \frac{Q(x)}{P(x)} -
\min_{x \in X} \log \frac{Q(x)}{P(x)}$. -/
theorem toReal_jeffreysRenyiDiv_top_pmf [Nonempty X] (P Q : PMF X)
    (hP : ∀ x : X, 0 < P x) (hQ : ∀ x : X, 0 < Q x) :
    (jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ Real.log ((Q x).toReal / (P x).toReal)) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun x : X ↦ Real.log ((Q x).toReal / (P x).toReal)) := by
  have hPQ : maxDiv P.toMeasure Q.toMeasure ≠ ∞ :=
    maxDiv_pmf_ne_top P Q fun x hqx ↦ False.elim ((hQ x).ne' hqx)
  have hQP : maxDiv Q.toMeasure P.toMeasure ≠ ∞ :=
    maxDiv_pmf_ne_top Q P fun x hpx ↦ False.elim ((hP x).ne' hpx)
  rw [jeffreysRenyiDiv_top, ENNReal.toReal_add hPQ hQP, toReal_maxDiv_pmf P Q hP hQ,
    toReal_maxDiv_pmf Q P hQ hP]
  have hneg :
      Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal)) =
        -Finset.univ.inf' Finset.univ_nonempty
          (fun x : X ↦ Real.log ((Q x).toReal / (P x).toReal)) := by
    have hpt : ∀ x : X,
        Real.log ((P x).toReal / (Q x).toReal) = -Real.log ((Q x).toReal / (P x).toReal) := by
      intro x
      rw [← Real.log_inv, inv_div]
    simp_rw [hpt]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x hx ↦ ?_
      exact neg_le_neg (Finset.inf'_le _ hx)
    · rw [neg_le]
      refine Finset.le_inf' Finset.univ_nonempty _ fun x hx ↦ ?_
      rw [neg_le]
      exact Finset.le_sup' (fun y : X ↦ -Real.log ((Q y).toReal / (P y).toReal)) hx
  rw [hneg]
  ring

end FintypeFormulas

end FiniteAlphabetPMF

/-! ### Jeffreys–Rényi contraction coefficients and data-processing bounds -/

section ContractionCoefficients

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **pointwise Jeffreys–Rényi contraction coefficient** of kernel `κ` at input measure `P`
relative to an input family `Pset`, defined as the supremum of
`jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ρ P Q` over `Q ∈ Pset` with
`jeffreysRenyiDiv ρ P Q ≠ 0`. -/
noncomputable def jeffreysRenyiContractionCoeffAt (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) (P : Measure X) : ℝ≥0∞ :=
  ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ jeffreysRenyiDiv ρ P Q ≠ 0},
    jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q.1) / jeffreysRenyiDiv ρ P Q.1

/-- Definitional unfolding of `jeffreysRenyiContractionCoeffAt`. -/
theorem jeffreysRenyiContractionCoeffAt_def (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) (P : Measure X) :
    jeffreysRenyiContractionCoeffAt ρ κ Pset P =
      ⨆ Q : {Q : Measure X // Q ∈ Pset ∧ jeffreysRenyiDiv ρ P Q ≠ 0},
        jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q.1) / jeffreysRenyiDiv ρ P Q.1 := by
  rfl

/-- The **Jeffreys–Rényi contraction coefficient** of kernel `κ` relative to an input family
`Pset`, defined as the supremum of `jeffreysRenyiContractionCoeffAt ρ κ Pset P` over
`P ∈ Pset`. -/
noncomputable def jeffreysRenyiContractionCoeff (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) : ℝ≥0∞ :=
  ⨆ P : {P : Measure X // P ∈ Pset}, jeffreysRenyiContractionCoeffAt ρ κ Pset P.1

/-- Definitional unfolding of `jeffreysRenyiContractionCoeff`. -/
theorem jeffreysRenyiContractionCoeff_def (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) (Pset : Set (Measure X)) :
    jeffreysRenyiContractionCoeff ρ κ Pset =
      ⨆ P : {P : Measure X // P ∈ Pset}, jeffreysRenyiContractionCoeffAt ρ κ Pset P.1 := by
  rfl

/-- Every ratio `jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ρ P Q` for
`Q ∈ Pset` with `jeffreysRenyiDiv ρ P Q ≠ 0` is bounded above by
`jeffreysRenyiContractionCoeffAt ρ κ Pset P`. -/
theorem div_le_jeffreysRenyiContractionCoeffAt (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) {Pset : Set (Measure X)} {P Q : Measure X}
    (hQ : Q ∈ Pset) (hne : jeffreysRenyiDiv ρ P Q ≠ 0) :
    jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ρ P Q ≤
      jeffreysRenyiContractionCoeffAt ρ κ Pset P := by
  rw [jeffreysRenyiContractionCoeffAt_def]
  exact le_iSup (fun Q' : {Q' : Measure X // Q' ∈ Pset ∧ jeffreysRenyiDiv ρ P Q' ≠ 0} ↦
    jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q'.1) / jeffreysRenyiDiv ρ P Q'.1) ⟨Q, hQ, hne⟩

/-- For any `P ∈ Pset`,
`jeffreysRenyiContractionCoeffAt ρ κ Pset P ≤ jeffreysRenyiContractionCoeff ρ κ Pset`. -/
theorem jeffreysRenyiContractionCoeffAt_le_jeffreysRenyiContractionCoeff (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) {Pset : Set (Measure X)} {P : Measure X}
    (hP : P ∈ Pset) :
    jeffreysRenyiContractionCoeffAt ρ κ Pset P ≤ jeffreysRenyiContractionCoeff ρ κ Pset := by
  rw [jeffreysRenyiContractionCoeff_def]
  exact le_iSup (fun P' : {P' : Measure X // P' ∈ Pset} ↦
    jeffreysRenyiContractionCoeffAt ρ κ Pset P'.1) ⟨P, hP⟩

/-- Every ratio `jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ρ P Q` for
`P, Q ∈ Pset` with `jeffreysRenyiDiv ρ P Q ≠ 0` is bounded above by
`jeffreysRenyiContractionCoeff ρ κ Pset`. -/
theorem div_le_jeffreysRenyiContractionCoeff (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) {Pset : Set (Measure X)} {P Q : Measure X}
    (hP : P ∈ Pset) (hQ : Q ∈ Pset) (hne : jeffreysRenyiDiv ρ P Q ≠ 0) :
    jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ρ P Q ≤
      jeffreysRenyiContractionCoeff ρ κ Pset :=
  (div_le_jeffreysRenyiContractionCoeffAt ρ κ hQ hne).trans
    (jeffreysRenyiContractionCoeffAt_le_jeffreysRenyiContractionCoeff ρ κ hP)

/-- **Data-processing upper bound for pointwise Jeffreys–Rényi contraction**: for a Markov kernel
`κ` and a family `Pset` of probability measures, `jeffreysRenyiContractionCoeffAt ρ κ Pset P ≤ 1`
for every probability measure `P`. -/
theorem jeffreysRenyiContractionCoeffAt_le_one (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {Pset : Set (Measure X)} (hPset : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (P : Measure X) [IsProbabilityMeasure P] :
    jeffreysRenyiContractionCoeffAt ρ κ Pset P ≤ 1 := by
  rw [jeffreysRenyiContractionCoeffAt_def]
  refine iSup_le fun Q ↦ ?_
  have hQ : IsProbabilityMeasure Q.1 := hPset Q.1 Q.2.1
  exact ENNReal.div_le_of_le_mul'
    ((jeffreysRenyiDiv_comp_right_le ρ κ).trans_eq (mul_one _).symm)

/-- **Data-processing upper bound for pointwise Jeffreys–Rényi contraction at `P ∈ Pset`**. -/
theorem jeffreysRenyiContractionCoeffAt_le_one_of_mem (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {Pset : Set (Measure X)} (hPset : ∀ R ∈ Pset, IsProbabilityMeasure R)
    {P : Measure X} (hP : P ∈ Pset) :
    jeffreysRenyiContractionCoeffAt ρ κ Pset P ≤ 1 :=
  have : IsProbabilityMeasure P := hPset P hP
  jeffreysRenyiContractionCoeffAt_le_one ρ κ hPset P

/-- **Data-processing upper bound for global Jeffreys–Rényi contraction**: for a Markov kernel `κ`
and a family `Pset` of probability measures, `jeffreysRenyiContractionCoeff ρ κ Pset ≤ 1`. -/
theorem jeffreysRenyiContractionCoeff_le_one (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {Pset : Set (Measure X)} (hPset : ∀ R ∈ Pset, IsProbabilityMeasure R) :
    jeffreysRenyiContractionCoeff ρ κ Pset ≤ 1 := by
  rw [jeffreysRenyiContractionCoeff_def]
  exact iSup_le fun P ↦ jeffreysRenyiContractionCoeffAt_le_one_of_mem ρ κ hPset P.2

/-- **Multiplicative Jeffreys–Rényi contraction inequality**: for a Markov kernel `κ`, a family
`Pset` of probability measures, and `P, Q ∈ Pset` with `jeffreysRenyiDiv ρ P Q ≠ ∞`,
`jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ jeffreysRenyiContractionCoeff ρ κ Pset *
jeffreysRenyiDiv ρ P Q`. -/
theorem jeffreysRenyiDiv_comp_le_contractionCoeff_mul (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {Pset : Set (Measure X)} (hPset : ∀ R ∈ Pset, IsProbabilityMeasure R)
    {P Q : Measure X} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hfin : jeffreysRenyiDiv ρ P Q ≠ ∞) :
    jeffreysRenyiDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) ≤
      jeffreysRenyiContractionCoeff ρ κ Pset * jeffreysRenyiDiv ρ P Q := by
  have hPp : IsProbabilityMeasure P := hPset P hP
  have hQp : IsProbabilityMeasure Q := hPset Q hQ
  rcases eq_or_ne (jeffreysRenyiDiv ρ P Q) 0 with h0 | hne
  · exact (jeffreysRenyiDiv_comp_right_le ρ κ).trans (by simp [h0])
  · exact (ENNReal.div_le_iff hne hfin).1
      (div_le_jeffreysRenyiContractionCoeff ρ κ hP hQ hne)

/-- **Credal monotonicity of Jeffreys–Rényi contraction**: if `Pset₁ ⊆ Pset₂`, then
`jeffreysRenyiContractionCoeff ρ κ Pset₁ ≤ jeffreysRenyiContractionCoeff ρ κ Pset₂`. -/
theorem jeffreysRenyiContractionCoeff_mono (ρ : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X Y) {Pset₁ Pset₂ : Set (Measure X)}
    (hsub : Pset₁ ⊆ Pset₂) :
    jeffreysRenyiContractionCoeff ρ κ Pset₁ ≤ jeffreysRenyiContractionCoeff ρ κ Pset₂ := by
  rw [jeffreysRenyiContractionCoeff_def]
  refine iSup_le fun P ↦ ?_
  rw [jeffreysRenyiContractionCoeffAt_def]
  exact iSup_le fun Q ↦
    div_le_jeffreysRenyiContractionCoeff ρ κ (hsub P.2) (hsub Q.2.1) Q.2.2

end ContractionCoefficients

/-! ### Non-vacuity witnesses on `Bool` -/

section Witnesses

private noncomputable def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hs := hasSum_fintype
      (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    simpa [Fintype.sum_bool, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)] using hs⟩

private lemma boolPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPMF p hp0 hp1 true = ENNReal.ofReal p := rfl

private lemma boolPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := rfl

private noncomputable def measureBoolToPMF (P : Measure Bool) [IsProbabilityMeasure P] :
    PMF Bool :=
  ⟨fun b ↦ P {b}, by
    have hsum : P {true} + P {false} = 1 := by
      have hcompl : ({true} : Set Bool)ᶜ = {false} := by
        ext b
        cases b <;> simp
      rw [← hcompl, measure_add_measure_compl (measurableSet_singleton true), measure_univ]
    simpa [Fintype.sum_bool, hsum] using hasSum_fintype (fun b : Bool ↦ P {b})⟩

private lemma measureBoolToPMF_apply (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) :
    measureBoolToPMF P b = P {b} := rfl

private lemma measureBoolToPMF_toMeasure (P : Measure Bool) [IsProbabilityMeasure P] :
    (measureBoolToPMF P).toMeasure = P := by
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), measureBoolToPMF_apply]

private lemma bool_prob_pos_of_jeffreysRenyiDiv_top_ne_top
    {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hne : P ≠ Q) (hfin : jeffreysRenyiDiv ∞ P Q ≠ ∞) :
    ∀ b : Bool, 0 < P {b} ∧ 0 < Q {b} := by
  have hPQ_top : maxDiv P Q ≠ ∞ := (ENNReal.add_ne_top.1 (by rwa [← jeffreysRenyiDiv_top])).1
  have hQP_top : maxDiv Q P ≠ ∞ := (ENNReal.add_ne_top.1 (by rwa [← jeffreysRenyiDiv_top])).2
  have hdomPQ := (maxDiv_fintype_le_ofReal_iff ENNReal.toReal_nonneg).1
    (le_of_eq (ENNReal.ofReal_toReal hPQ_top).symm)
  have hdomQP := (maxDiv_fintype_le_ofReal_iff ENNReal.toReal_nonneg).1
    (le_of_eq (ENNReal.ofReal_toReal hQP_top).symm)
  have hzero_iff : ∀ b : Bool, P {b} = 0 ↔ Q {b} = 0 := fun b ↦
    ⟨fun hp0 ↦ le_antisymm (by simpa [hp0] using hdomQP b) zero_le,
     fun hq0 ↦ le_antisymm (by simpa [hq0] using hdomPQ b) zero_le⟩
  intro b
  by_contra hnot
  have hboth : P {b} = 0 ∧ Q {b} = 0 := by
    rw [not_and_or] at hnot
    rcases hnot with hp | hq
    · have hp0 : P {b} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hp)
      exact ⟨hp0, (hzero_iff b).1 hp0⟩
    · have hq0 : Q {b} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hq)
      exact ⟨(hzero_iff b).2 hq0, hq0⟩
  have hcompl_one : ∀ (R : Measure Bool), [IsProbabilityMeasure R] → R {b} = 0 → R {!b} = 1 :=
    fun R _ hr0 ↦ by
      have hcompl : ({b} : Set Bool)ᶜ = {!b} := by
        ext x
        cases b <;> cases x <;> simp
      have hadd := measure_add_measure_compl (μ := R) (measurableSet_singleton b)
      rwa [hr0, zero_add, hcompl, measure_univ] at hadd
  have hP_nb : P {!b} = 1 := hcompl_one P hboth.1
  have hQ_nb : Q {!b} = 1 := hcompl_one Q hboth.2
  apply hne
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases hxb : decide (x = b)
  · have hxnb : x = !b := by
      cases b <;> cases x <;> simp_all
    rw [hxnb, hP_nb, hQ_nb]
  · have hxeq : x = b := of_decide_eq_true hxb
    rw [hxeq, hboth.1, hboth.2]

private lemma toReal_jeffreysRenyiDiv_top_bool_of_le
    {P Q : PMF Bool} (hP : ∀ b : Bool, 0 < P b) (hQ : ∀ b : Bool, 0 < Q b)
    (hle : (Q true).toReal ≤ (P true).toReal) :
    (jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure).toReal =
      Real.log (((P true).toReal / (P false).toReal) /
        ((Q true).toReal / (Q false).toReal)) := by
  have hP_sum : (P true).toReal + (P false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one P
  have hQ_sum : (Q true).toReal + (Q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one Q
  have hPt_pos : 0 < (P true).toReal := ENNReal.toReal_pos (hP true).ne' (P.apply_ne_top true)
  have hPf_pos : 0 < (P false).toReal := ENNReal.toReal_pos (hP false).ne' (P.apply_ne_top false)
  have hQt_pos : 0 < (Q true).toReal := ENNReal.toReal_pos (hQ true).ne' (Q.apply_ne_top true)
  have hQf_pos : 0 < (Q false).toReal := ENNReal.toReal_pos (hQ false).ne' (Q.apply_ne_top false)
  have hlt_false : (P false).toReal ≤ (Q false).toReal := by linarith
  have hratio_t : (Q true).toReal / (P true).toReal ≤ 1 := (div_le_one hPt_pos).2 hle
  have hratio_f : 1 ≤ (Q false).toReal / (P false).toReal := (one_le_div hPf_pos).2 hlt_false
  have hratio_le :
      Real.log ((Q true).toReal / (P true).toReal) ≤
        Real.log ((Q false).toReal / (P false).toReal) :=
    Real.log_le_log (div_pos hQt_pos hPt_pos) (hratio_t.trans hratio_f)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal)) =
        Real.log ((Q false).toReal / (P false).toReal) := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
      (Finset.le_sup' (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal))
        (Finset.mem_univ false))
    cases b
    · exact le_rfl
    · exact hratio_le
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty
          (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal)) =
        Real.log ((Q true).toReal / (P true).toReal) := by
    refine le_antisymm
      (Finset.inf'_le (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal))
        (Finset.mem_univ true))
      (Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_)
    cases b
    · exact hratio_le
    · exact le_rfl
  rw [toReal_jeffreysRenyiDiv_top_pmf P Q hP hQ, hsup, hinf,
    ← Real.log_div (div_pos hQf_pos hPf_pos).ne' (div_pos hQt_pos hPt_pos).ne']
  congr 1
  field_simp [hPt_pos.ne', hPf_pos.ne', hQt_pos.ne', hQf_pos.ne']

private lemma symChannel_bool_quarter_apply (x y : Bool) :
    symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num) x y =
      if y = x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := by
  rw [symChannel_apply]
  split_ifs
  · norm_num
  · have hcard : Fintype.card Bool - 1 = 1 := by decide
    rw [hcard, Nat.cast_one, div_one]

/-- Non-vacuity witness on `Bool`: distinct full-support probability mass functions with strictly
positive finite Jeffreys–Rényi divergence at order $\infty$ and order $1$, satisfying
$0 < D_1^{\mathrm{J}}(P, Q) \le D_\infty^{\mathrm{J}}(P, Q) = \log 9 < \infty$. -/
theorem exists_bool_jeffreysRenyiDiv_pos_lt_top :
    ∃ P Q : PMF Bool,
      0 < jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure ∧
      jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure < ∞ ∧
      0 < jeffreysRenyiDiv 1 P.toMeasure Q.toMeasure ∧
      jeffreysRenyiDiv 1 P.toMeasure Q.toMeasure ≤ jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure ∧
      (jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure).toReal = Real.log 9 := by
  let P : PMF Bool := boolPMF (3 / 4) (by norm_num) (by norm_num)
  let Q : PMF Bool := boolPMF (1 / 4) (by norm_num) (by norm_num)
  have hPt_enn : P true = ENNReal.ofReal (3 / 4) := boolPMF_true _ _
  have hPf_enn : P false = ENNReal.ofReal (1 / 4) := by
    rw [show P false = boolPMF (3 / 4) (by norm_num) (by norm_num) false from rfl, boolPMF_false]
    norm_num
  have hQt_enn : Q true = ENNReal.ofReal (1 / 4) := boolPMF_true _ _
  have hQf_enn : Q false = ENNReal.ofReal (3 / 4) := by
    rw [show Q false = boolPMF (1 / 4) (by norm_num) (by norm_num) false from rfl, boolPMF_false]
    norm_num
  have hP_pos : ∀ b : Bool, 0 < P b := by
    intro b
    cases b
    · rw [hPf_enn]; exact ENNReal.ofReal_pos.2 (by norm_num)
    · rw [hPt_enn]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hQ_pos : ∀ b : Bool, 0 < Q b := by
    intro b
    cases b
    · rw [hQf_enn]; exact ENNReal.ofReal_pos.2 (by norm_num)
    · rw [hQt_enn]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hne : P.toMeasure ≠ Q.toMeasure := fun h ↦ by
    have hval := congrArg (fun μ : Measure Bool ↦ μ {true}) h
    rw [PMF.toMeasure_apply_singleton P true (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton Q true (measurableSet_singleton true),
      hPt_enn, hQt_enn] at hval
    have h34 : (3 / 4 : ℝ) = 1 / 4 :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 hval
    norm_num at h34
  have hfin : jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure < ∞ :=
    lt_top_iff_ne_top.2 <| jeffreysRenyiDiv_top_pmf_ne_top P Q fun b ↦
      ⟨fun hp ↦ absurd hp (hP_pos b).ne', fun hq ↦ absurd hq (hQ_pos b).ne'⟩
  have hpos_top : 0 < jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure :=
    pos_iff_ne_zero.2 (mt (jeffreysRenyiDiv_eq_zero_iff ENNReal.top_ne_zero).1 hne)
  have hpos_one : 0 < jeffreysRenyiDiv 1 P.toMeasure Q.toMeasure :=
    pos_iff_ne_zero.2 (mt (jeffreysRenyiDiv_eq_zero_iff one_ne_zero).1 hne)
  have hmono : jeffreysRenyiDiv 1 P.toMeasure Q.toMeasure ≤
      jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure :=
    jeffreysRenyiDiv_mono le_top
  have hval : (jeffreysRenyiDiv ∞ P.toMeasure Q.toMeasure).toReal = Real.log 9 := by
    rw [toReal_jeffreysRenyiDiv_top_pmf P Q hP_pos hQ_pos]
    have hPt : (P true).toReal = 3 / 4 := by
      rw [hPt_enn, ENNReal.toReal_ofReal (by norm_num)]
    have hPf : (P false).toReal = 1 / 4 := by
      rw [hPf_enn, ENNReal.toReal_ofReal (by norm_num)]
    have hQt : (Q true).toReal = 1 / 4 := by
      rw [hQt_enn, ENNReal.toReal_ofReal (by norm_num)]
    have hQf : (Q false).toReal = 3 / 4 := by
      rw [hQf_enn, ENNReal.toReal_ofReal (by norm_num)]
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
            (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal)) =
          Real.log 3 := by
      have hle : ∀ b ∈ (Finset.univ : Finset Bool),
          Real.log ((Q b).toReal / (P b).toReal) ≤ Real.log 3 := by
        intro b _
        cases b
        · rw [hQf, hPf, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num]
        · rw [hQt, hPt, show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num]
          exact Real.log_le_log (by norm_num) (by norm_num)
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ hle) ?_
      have hge := Finset.le_sup' (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal))
        (Finset.mem_univ false)
      rwa [hQf, hPf, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num] at hge
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty
            (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal)) =
          -Real.log 3 := by
      have hge : ∀ b ∈ (Finset.univ : Finset Bool),
          -Real.log 3 ≤ Real.log ((Q b).toReal / (P b).toReal) := by
        intro b _
        rw [← Real.log_inv]
        cases b
        · rw [hQf, hPf, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num]
          exact Real.log_le_log (by norm_num) (by norm_num)
        · rw [hQt, hPt, show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num]
          norm_num
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ hge)
      have hle := Finset.inf'_le (fun b : Bool ↦ Real.log ((Q b).toReal / (P b).toReal))
        (Finset.mem_univ true)
      rw [hQt, hPt, show (1 / 4 : ℝ) / (3 / 4) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hle
      exact hle
    rw [hsup, hinf, sub_neg_eq_add, show Real.log 3 + Real.log 3 = Real.log (3 * 3) by
      rw [Real.log_mul (by norm_num) (by norm_num)], show (3 : ℝ) * 3 = 9 by norm_num]
  exact ⟨P, Q, hpos_top, hfin, hpos_one, hmono, hval⟩

/-- **Strict Jeffreys–Rényi contraction witness on `Bool`**: for the binary symmetric channel
with crossover probability `1 / 4`, the infinite-order Jeffreys–Rényi contraction coefficient over
all input probability measures is at most `1 / 2`. -/
theorem symChannel_bool_quarter_jeffreysRenyiContractionCoeff_top_le :
    jeffreysRenyiContractionCoeff ∞
        (discreteChannelToKernel
          (symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num)))
        {P : Measure Bool | IsProbabilityMeasure P} ≤ 1 / 2 := by
  set κ := discreteChannelToKernel
    (symChannel Bool (by decide) (1 / 4) (by norm_num) (by norm_num))
  rw [jeffreysRenyiContractionCoeff_def]
  refine iSup_le fun P_sub ↦ ?_
  rw [jeffreysRenyiContractionCoeffAt_def]
  refine iSup_le fun Q_sub ↦ ?_
  have hP_prob : IsProbabilityMeasure P_sub.1 := P_sub.2
  have hQ_prob : IsProbabilityMeasure Q_sub.1 := Q_sub.2.1
  have hstep : ∀ (P Q : Measure Bool), [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
      (Q {true}).toReal ≤ (P {true}).toReal → jeffreysRenyiDiv ∞ P Q ≠ 0 →
      jeffreysRenyiDiv ∞ (κ ∘ₘ P) (κ ∘ₘ Q) / jeffreysRenyiDiv ∞ P Q ≤ 1 / 2 := by
    intro P Q _ _ hqp hne
    rcases eq_or_ne (jeffreysRenyiDiv ∞ P Q) ∞ with htop | hfin
    · rw [htop, ENNReal.div_top]; exact zero_le
    have hPQ_ne : P ≠ Q := fun h ↦ hne (h ▸ jeffreysRenyiDiv_self ∞ P)
    have hpos_both := bool_prob_pos_of_jeffreysRenyiDiv_top_ne_top hPQ_ne hfin
    let p : PMF Bool := measureBoolToPMF P
    let q : PMF Bool := measureBoolToPMF Q
    have hp_pos : ∀ b : Bool, 0 < p b := fun b ↦ (hpos_both b).1
    have hq_pos : ∀ b : Bool, 0 < q b := fun b ↦ (hpos_both b).2
    have hcomp_apply : ∀ (R : Measure Bool) [IsProbabilityMeasure R] (b : Bool),
        (κ ∘ₘ R) {b} =
          ENNReal.ofReal (3 / 4) * R {b} + ENNReal.ofReal (1 / 4) * R {!b} := by
      intro R _ b
      rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable, lintegral_fintype,
        Fintype.sum_bool]
      simp only [κ, discreteChannelToKernel_apply_singleton, symChannel_bool_quarter_apply]
      cases b <;> simp [add_comm]
    let p' : PMF Bool := measureBoolToPMF (κ ∘ₘ P)
    let q' : PMF Bool := measureBoolToPMF (κ ∘ₘ Q)
    have hp'_t : p' true =
        ENNReal.ofReal (3 / 4) * P {true} + ENNReal.ofReal (1 / 4) * P {false} := by
      simpa [p', measureBoolToPMF_apply] using hcomp_apply P true
    have hp'_f : p' false =
        ENNReal.ofReal (3 / 4) * P {false} + ENNReal.ofReal (1 / 4) * P {true} := by
      simpa [p', measureBoolToPMF_apply] using hcomp_apply P false
    have hq'_t : q' true =
        ENNReal.ofReal (3 / 4) * Q {true} + ENNReal.ofReal (1 / 4) * Q {false} := by
      simpa [q', measureBoolToPMF_apply] using hcomp_apply Q true
    have hq'_f : q' false =
        ENNReal.ofReal (3 / 4) * Q {false} + ENNReal.ofReal (1 / 4) * Q {true} := by
      simpa [q', measureBoolToPMF_apply] using hcomp_apply Q false
    have hp'_pos : ∀ b : Bool, 0 < p' b := by
      intro b
      cases b
      · rw [hp'_f]
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (hp_pos false).ne') le_self_add
      · rw [hp'_t]
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (hp_pos true).ne') le_self_add
    have hq'_pos : ∀ b : Bool, 0 < q' b := by
      intro b
      cases b
      · rw [hq'_f]
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (hq_pos false).ne') le_self_add
      · rw [hq'_t]
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (hq_pos true).ne') le_self_add
    have hP_sum : (P {true}).toReal + (P {false}).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one p
      rw [Fintype.sum_bool] at hs
      simpa only [p, measureBoolToPMF_apply] using hs
    have hQ_sum : (Q {true}).toReal + (Q {false}).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one q
      rw [Fintype.sum_bool] at hs
      simpa only [q, measureBoolToPMF_apply] using hs
    set x := (P {true}).toReal
    set y := (Q {true}).toReal
    have hx0 : 0 < x := ENNReal.toReal_pos (hp_pos true).ne' (measure_ne_top P _)
    have h1x : 0 < 1 - x := by
      rw [show 1 - x = (P {false}).toReal by linarith]
      exact ENNReal.toReal_pos (hp_pos false).ne' (measure_ne_top P _)
    have hy0 : 0 < y := ENNReal.toReal_pos (hq_pos true).ne' (measure_ne_top Q _)
    have h1y : 0 < 1 - y := by
      rw [show 1 - y = (Q {false}).toReal by linarith]
      exact ENNReal.toReal_pos (hq_pos false).ne' (measure_ne_top Q _)
    have hp'_t_real : (p' true).toReal = (3 * x + (1 - x)) / 4 := by
      rw [hp'_t, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      rw [show (P {false}).toReal = 1 - x by linarith]
      ring
    have hp'_f_real : (p' false).toReal = (3 * (1 - x) + x) / 4 := by
      rw [hp'_f, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      rw [show (P {false}).toReal = 1 - x by linarith]
      ring
    have hq'_t_real : (q' true).toReal = (3 * y + (1 - y)) / 4 := by
      rw [hq'_t, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      rw [show (Q {false}).toReal = 1 - y by linarith]
      ring
    have hq'_f_real : (q' false).toReal = (3 * (1 - y) + y) / 4 := by
      rw [hq'_f, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      rw [show (Q {false}).toReal = 1 - y by linarith]
      ring
    have hqp' : (q' true).toReal ≤ (p' true).toReal := by
      rw [hq'_t_real, hp'_t_real]
      linarith
    have hdiv_lhs : (jeffreysRenyiDiv ∞ (κ ∘ₘ P) (κ ∘ₘ Q)).toReal =
        Real.log (((3 * (x / (1 - x)) + 1) / (x / (1 - x) + 3)) /
          ((3 * (y / (1 - y)) + 1) / (y / (1 - y) + 3))) := by
      rw [← measureBoolToPMF_toMeasure (κ ∘ₘ P), ← measureBoolToPMF_toMeasure (κ ∘ₘ Q),
        toReal_jeffreysRenyiDiv_top_bool_of_le hp'_pos hq'_pos hqp',
        hp'_t_real, hp'_f_real, hq'_t_real, hq'_f_real]
      congr 1
      field_simp [h1x.ne', h1y.ne']
      ring
    have hdiv_rhs : (jeffreysRenyiDiv ∞ P Q).toReal =
        Real.log ((x / (1 - x)) / (y / (1 - y))) := by
      rw [← measureBoolToPMF_toMeasure P, ← measureBoolToPMF_toMeasure Q,
        toReal_jeffreysRenyiDiv_top_bool_of_le hp_pos hq_pos hqp]
      simp only [p, q, measureBoolToPMF_apply]
      rw [show (P {false}).toReal = 1 - x by linarith,
        show (Q {false}).toReal = 1 - y by linarith]
    set a : ℝ := x / (1 - x)
    set b : ℝ := y / (1 - y)
    have ha_pos : 0 < a := div_pos hx0 h1x
    have hb_pos : 0 < b := div_pos hy0 h1y
    have hba : b ≤ a := by
      rw [div_le_div_iff₀ h1y h1x]
      nlinarith
    have hnum_pos : 0 < ((3 * a + 1) / (a + 3)) / ((3 * b + 1) / (b + 3)) := by positivity
    have hden_pos : 0 < a / b := div_pos ha_pos hb_pos
    have hpoly : b * (3 * a + 1) ^ 2 * (b + 3) ^ 2 ≤ a * (a + 3) ^ 2 * (3 * b + 1) ^ 2 := by
      have hid :
          a * (a + 3) ^ 2 * (3 * b + 1) ^ 2 - b * (3 * a + 1) ^ 2 * (b + 3) ^ 2 =
            (a - b) * (9 * (a * b - 1) ^ 2 + (a - b) ^ 2 +
              6 * b * (a - 1) ^ 2 + 6 * a * (b - 1) ^ 2) := by ring
      have hdiff : 0 ≤ (a - b) * (9 * (a * b - 1) ^ 2 + (a - b) ^ 2 +
          6 * b * (a - 1) ^ 2 + 6 * a * (b - 1) ^ 2) := by
        have h1 : 0 ≤ a - b := sub_nonneg.2 hba
        positivity
      linarith
    have hsq_le : (((3 * a + 1) / (a + 3)) / ((3 * b + 1) / (b + 3))) ^ 2 ≤ a / b := by
      rw [div_pow, div_pow, div_pow, div_div_div_eq, ← mul_pow, ← mul_pow,
        div_le_div_iff₀ (by positivity) hb_pos]
      linarith
    have hlog_le :
        2 * Real.log (((3 * a + 1) / (a + 3)) / ((3 * b + 1) / (b + 3))) ≤
          Real.log (a / b) := by
      rw [show (2 : ℝ) * Real.log (((3 * a + 1) / (a + 3)) / ((3 * b + 1) / (b + 3))) =
        Real.log ((((3 * a + 1) / (a + 3)) / ((3 * b + 1) / (b + 3))) ^ (2 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (pow_pos hnum_pos 2) hsq_le
    have hhalf_real :
        (jeffreysRenyiDiv ∞ (κ ∘ₘ P) (κ ∘ₘ Q)).toReal ≤
          (jeffreysRenyiDiv ∞ P Q).toReal * (1 / 2 : ℝ) := by
      rw [hdiv_lhs, hdiv_rhs]
      linarith
    have hfin_comp : jeffreysRenyiDiv ∞ (κ ∘ₘ P) (κ ∘ₘ Q) ≠ ∞ :=
      ((jeffreysRenyiDiv_comp_right_le ∞ κ).trans_lt (lt_top_iff_ne_top.2 hfin)).ne
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    refine ENNReal.div_le_of_le_mul' ?_
    rw [← ENNReal.ofReal_toReal hfin_comp, ← ENNReal.ofReal_toReal hfin, h12,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hhalf_real
  rcases le_total (Q_sub.1 {true}).toReal (P_sub.1 {true}).toReal with hqp | hpq
  · exact hstep P_sub.1 Q_sub.1 hqp Q_sub.2.2
  · rw [jeffreysRenyiDiv_comm ∞ (κ ∘ₘ P_sub.1) (κ ∘ₘ Q_sub.1),
      jeffreysRenyiDiv_comm ∞ P_sub.1 Q_sub.1]
    exact hstep Q_sub.1 P_sub.1 hpq (by have h := Q_sub.2.2; rwa [jeffreysRenyiDiv_comm])

end Witnesses

end InformationTheory
