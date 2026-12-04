module

public import PaperLib.Probability.SuperBrownianMotion.LogLaplaceTail
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Critical Binary-Branching Super-Brownian Motion: Laplace Functionals, Void Laws, and Moments

This module formalizes the characterization `ProbabilityTheory.IsCriticalSBM` of a
$d$-dimensional critical binary-branching ($\psi(u) = u^2$) super-Brownian motion
$\{X_t\}_{t \ge 0}$ on `EuclideanSpace ℝ (Fin d)` started from a deterministic initial Borel
measure $\mu$, together with `ProbabilityTheory.IsCriticalSBMPoisson` for critical SBM started from
a Poisson random measure $X_0 \sim \mathrm{PRM}(\Lambda)$.

From the log-Laplace transition formula
$$\mathbb{E}_\mu\bigl[\exp(-\langle X_t, \phi \rangle)\bigr]
  = \exp\!\Bigl(-\int_{\mathbb{R}^d} u_\phi(t, x)\, \mu(dx)\Bigr)$$
and `TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`, we derive:
* exact void probabilities $\mathbb{P}_\mu(X_t(A) = 0) = \exp(-\int u_A(t, x)\, \mu(dx))$ and
  $\mathbb{P}_{\mathrm{PRM}(\Lambda)}(X_t(A) = 0) = \exp(-\int (1 - e^{-u_A(t, x)})\, \Lambda(dx))$
  via the minimal blow-up solution `ProbabilityTheory.logLaplaceBlowup`;
* total mass Laplace transforms and extinction probabilities (Etheridge 2000, p. 22), including
  the infinite-mass convention $\mathbb{E}_\mu[e^{-\theta X_t(\mathbb{R}^d)}] = 0$;
* independent branching decomposition for $\mu = \mu_1 + \mu_2$ and two-dimensional Brownian
  scaling $\mathbb{P}_\lambda(X_t(B(\sqrt{t} r)) = 0) = \mathbb{P}_\lambda(X_1(B(r)) = 0)$;
* the first moment formula (Le Gall 1999, p. 38) and the Paley–Zygmund lower bound, obtained by
  differentiating the Laplace functional at $\theta = 0^+$;
* base-case existence witnesses (`exists_isCriticalSBM_zero`, `exists_isCriticalSBMPoisson_zero`)
  under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCriticalSBM`, `ProbabilityTheory.isCriticalSBM_iff`.
* `ProbabilityTheory.IsCriticalSBM.void_prob_eq_toReal_expNeg`,
  `ProbabilityTheory.IsCriticalSBM.void_prob_eq_exp_neg_integral`,
  `ProbabilityTheory.IsCriticalSBM.void_prob_dirac`.
* `ProbabilityTheory.IsCriticalSBM.laplace_totalMass`,
  `ProbabilityTheory.IsCriticalSBM.laplace_totalMass_infinite`,
  `ProbabilityTheory.IsCriticalSBM.extinction_prob_totalMass`,
  `ProbabilityTheory.IsCriticalSBM.extinction_prob_totalMass_infinite`.
* `ProbabilityTheory.IsCriticalSBM.laplace_functional_add_measure`,
  `ProbabilityTheory.IsCriticalSBM.void_prob_add_measure`,
  `ProbabilityTheory.IsCriticalSBM.void_prob_add_measure_le`,
  `ProbabilityTheory.IsCriticalSBM.void_prob_ball_two_dim_scaling`.
* `ProbabilityTheory.IsCriticalSBM.lintegral_firstMoment`,
  `ProbabilityTheory.IsCriticalSBM.lintegral_measure_set_eq`,
  `ProbabilityTheory.paley_zygmund_ennreal`.
* `ProbabilityTheory.IsCriticalSBMPoisson`, `ProbabilityTheory.isCriticalSBMPoisson_iff`,
  `ProbabilityTheory.IsCriticalSBMPoisson.laplace_functional_poisson`,
  `ProbabilityTheory.IsCriticalSBMPoisson.void_prob_poisson_eq_toReal_expNeg`,
  `ProbabilityTheory.IsCriticalSBMPoisson.void_prob_poisson_eq_exp_neg_integral`.
* `ProbabilityTheory.exists_isCriticalSBM_zero`,
  `ProbabilityTheory.exists_isCriticalSBMPoisson_zero`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Extended Negative Exponential Helpers -/

section ENNRealHelpers

private lemma expNeg_ofReal_eq_ofReal_exp {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := by
  let y : ℝ≥0 := ⟨r, hr⟩
  have hcoe : ENNReal.ofReal r = (y : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr
  rw [hcoe, ENNReal.expNeg_coe]
  rfl

private lemma expNeg_ofReal_toReal {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞)).toReal = Real.exp (-r) := by
  rw [expNeg_ofReal_eq_ofReal_exp hr, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma one_sub_expNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    1 - (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-r)) := by
  rw [expNeg_ofReal_eq_ofReal_exp hr, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]

private lemma lintegral_ofReal_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nn)).symm

private lemma expNeg_lintegral_ofReal_toReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    ((ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂μ) : ℝ≥0∞)).toReal =
      Real.exp (-∫ x, f x ∂μ) := by
  rw [lintegral_ofReal_eq_ofReal_integral hf_nn hf_int]
  exact expNeg_ofReal_toReal (integral_nonneg hf_nn)

end ENNRealHelpers

/-! ### 2. Critical Binary-Branching Super-Brownian Motion -/

section CriticalSBM

/-- Characterization of a $d$-dimensional critical binary-branching ($\psi(u) = u^2$)
super-Brownian motion $\{X_t\}_{t \ge 0}$ on `EuclideanSpace ℝ (Fin d)` started from a Borel
initial measure $\mu$ under probability measure $P$, via its Laplace functional
$$\mathbb{E}_\mu\bigl[\exp(-\langle X_t, \phi \rangle)\bigr]
  = \exp\!\Bigl(-\int_{\mathbb{R}^d} u_\phi(t, x)\, \mu(dx)\Bigr),$$
where `logLaplaceSol ϕ t x` is the unique global mild solution of
$\partial_t u = \frac{1}{2}\Delta u - u^2$ with $u(0, \cdot) = \phi$. -/
structure IsCriticalSBM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- The underlying law $P$ is a probability measure. -/
  isProbabilityMeasure_P : IsProbabilityMeasure P
  /-- For every $t \ge 0$, $X_t$ is a measurable random measure. -/
  measurable_X : ∀ t : ℝ, 0 ≤ t → Measurable (X t)
  /-- Almost surely under $P$, $X_0 = \mu$. -/
  ae_init : ∀ᵐ ω ∂P, X 0 ω = μ
  /-- Log-Laplace transition functional for bounded nonnegative Borel test functions $\phi$. -/
  laplace_functional :
    ∀ (M : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable ϕ →
      (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) → ∀ t : ℝ, 0 ≤ t →
        P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x)) =
          (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (logLaplaceSol ϕ t x) ∂μ) : ℝ≥0∞)

lemma isCriticalSBM_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))) :
    IsCriticalSBM μ P X ↔
      IsProbabilityMeasure P ∧
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
      (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ (M : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable ϕ →
        (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) → ∀ t : ℝ, 0 ≤ t →
          P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x)) =
            (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (logLaplaceSol ϕ t x) ∂μ) : ℝ≥0∞)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsCriticalSBM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
  {X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))}

private lemma indicator_nat_ennreal_eq {A : Set (EuclideanSpace ℝ (Fin d))} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (A.indicator (fun _ ↦ (n : ℝ) + 1) x) =
      A.indicator (fun _ ↦ ((n : ℝ≥0∞) + 1)) x := by
  by_cases hx : x ∈ A
  · simp [hx, ENNReal.ofReal_add, ENNReal.ofReal_natCast]
  · simp [hx]

private lemma iSup_indicator_nat_eq_indicator_top {A : Set (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) :
    (⨆ n : ℕ, A.indicator (fun _ ↦ ((n : ℝ≥0∞) + 1)) x) = A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) x := by
  by_cases hx : x ∈ A
  · simp only [hx, Set.indicator_of_mem]
    refine le_antisymm le_top ?_
    rw [le_iff_lt_or_eq]
    by_cases htop : (⨆ n : ℕ, ((n : ℝ≥0∞) + 1)) = ⊤
    · exact Or.inr htop.symm
    · exfalso
      obtain ⟨k, hk⟩ := exists_nat_gt ((⨆ n : ℕ, ((n : ℝ≥0∞) + 1)).toReal)
      have hk1 : (k : ℝ≥0∞) + 1 ≤ ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) :=
        le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞) + 1) k
      have hk2 : (k : ℝ) + 1 ≤ (⨆ n : ℕ, ((n : ℝ≥0∞) + 1)).toReal := by
        have h := ENNReal.toReal_mono htop hk1
        rwa [ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one] at h
      linarith
  · simp [hx]

/-- **Void probability formula via minimal blow-up solution**: for any measurable set
$A \subseteq \mathbb{R}^d$ and $t > 0$,
$$P\{X_t(A) = 0\} = \Bigl(\exp^-\!\Bigl(\int^- u_A(t, x)\, \mu(dx)\Bigr)\Bigr).\mathrm{toReal}.$$ -/
theorem void_prob_eq_toReal_expNeg (hX : IsCriticalSBM μ P X)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω A = 0} =
      ((ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (logLaplaceBlowup A t x) ∂μ) : ℝ≥0∞)).toReal := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun n x ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (n : ℝ) + 1) x)
  have hf_m : ∀ n, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.comp (measurable_const.indicator hA)
  have hf_mono : Monotone f := fun m n hmn x ↦ by
    simp only [f, indicator_nat_ennreal_eq]
    by_cases hx : x ∈ A
    · simp only [hx, Set.indicator_of_mem]
      exact add_le_add_left (Nat.cast_le.mpr hmn) 1
    · simp [hx]
  have hlim_L : Tendsto (fun n ↦ P.laplaceFunctional (X t) (f n)) atTop
      (𝓝 (P {ω | X t ω A = 0})) := by
    have hsup := Measure.tendsto_laplaceFunctional_iSup (P := P)
      (hX.measurable_X t ht.le) hf_m hf_mono
    have heq : (fun x ↦ ⨆ n, f n x) = A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
      ext x
      simp only [f, indicator_nat_ennreal_eq]
      exact iSup_indicator_nat_eq_indicator_top x
    rw [heq, Measure.laplaceFunctional_indicator_top (hX.measurable_X t ht.le) hA] at hsup
    exact hsup
  have hformula : ∀ n, P.laplaceFunctional (X t) (f n) =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal
        (logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x) ∂μ) : ℝ≥0∞) := by
    intro n
    let ϕn : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (fun _ ↦ (n : ℝ) + 1)
    have hϕn_b : ∀ x, 0 ≤ ϕn x ∧ ϕn x ≤ (n : ℝ) + 1 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [ϕn, hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
    exact hX.laplace_functional ((n : ℝ) + 1) ϕn (measurable_const.indicator hA) hϕn_b t ht.le
  have hlim_R : Tendsto (fun n ↦ P.laplaceFunctional (X t) (f n)) atTop
      (𝓝 (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (logLaplaceBlowup A t x) ∂μ) : ℝ≥0∞)) := by
    simp_rw [hformula]
    refine (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ?_
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro n
      let ϕn : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (fun _ ↦ (n : ℝ) + 1)
      have hϕn_b : ∀ x, 0 ≤ ϕn x ∧ ϕn x ≤ (n : ℝ) + 1 := fun x ↦ by
        by_cases hx : x ∈ A <;> simp [ϕn, hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      have hsol := isMildLogLaplaceSol_logLaplaceSol
        (M := (n : ℝ) + 1) (ϕ := ϕn) (measurable_const.indicator hA)
        (fun y ↦ (hϕn_b y).1) (fun y ↦ (hϕn_b y).2)
      exact hsol.1.comp (measurable_prodMk_left (x := t))
    · refine ae_of_all μ fun x m n hmn ↦ ?_
      exact ENNReal.ofReal_le_ofReal (monotone_logLaplaceSol_indicator_nat hA t x hmn)
    · refine ae_of_all μ fun x ↦ ?_
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_logLaplaceSol_indicator_nat hA ht x)
  have hprob_eq := tendsto_nhds_unique hlim_L hlim_R
  rw [Measure.real, hprob_eq]

/-- **Void probability formula in exponential integral form**: whenever $u_A(t, \cdot)$ is
$\mu$-integrable and $t > 0$,
$$P\{X_t(A) = 0\} = \exp\!\Bigl(-\int_{\mathbb{R}^d} u_A(t, x)\, \mu(dx)\Bigr).$$ -/
theorem void_prob_eq_exp_neg_integral (hX : IsCriticalSBM μ P X)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (logLaplaceBlowup A t) μ) :
    P.real {ω | X t ω A = 0} = Real.exp (-∫ x, logLaplaceBlowup A t x ∂μ) := by
  rw [hX.void_prob_eq_toReal_expNeg hA ht]
  exact expNeg_lintegral_ofReal_toReal (fun x ↦ logLaplaceBlowup_nonneg hA ht x) hint

/-- **Dirac initial condition void probability**: when $\mu = \delta_x$ and $t > 0$,
$$P\{X_t(A) = 0\} = \exp(-u_A(t, x)).$$ -/
theorem void_prob_dirac {x : EuclideanSpace ℝ (Fin d)}
    (hX : IsCriticalSBM (Measure.dirac x) P X)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω A = 0} = Real.exp (-logLaplaceBlowup A t x) := by
  rw [hX.void_prob_eq_toReal_expNeg hA ht,
    lintegral_dirac' (f := fun y ↦ ENNReal.ofReal (logLaplaceBlowup A t y)) x
      (ENNReal.measurable_ofReal.comp (measurable_logLaplaceBlowup hA t))]
  exact expNeg_ofReal_toReal (logLaplaceBlowup_nonneg hA ht x)

/-- **Total mass Laplace transform (finite initial mass, Etheridge 2000, p. 22)**: for $\theta > 0$,
$t \ge 0$, and finite initial measure $\mu$,
$$\mathbb{E}_\mu\bigl[e^{-\theta X_t(\mathbb{R}^d)}\bigr]
  = \exp\!\Bigl(-\frac{\theta \mu(\mathbb{R}^d)}{1 + \theta t}\Bigr).$$ -/
theorem laplace_totalMass (hX : IsCriticalSBM μ P X) [IsFiniteMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    (P.laplaceFunctional (X t) (fun _ ↦ ENNReal.ofReal θ)).toReal =
      Real.exp (-(θ * μ.real Set.univ / (1 + θ * t))) := by
  rw [hX.laplace_functional θ (fun _ ↦ θ) measurable_const
    (fun _ ↦ ⟨hθ.le, le_rfl⟩) t ht]
  simp_rw [logLaplaceSol_const hθ.le ht]
  rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
    ← ENNReal.ofReal_mul (by positivity), expNeg_ofReal_toReal (by positivity)]
  congr 1
  rw [Measure.real]
  ring

/-- **Total mass Laplace transform (infinite initial mass)**: when $\mu(\mathbb{R}^d) = \infty$,
$\theta > 0$, and $t \ge 0$, the Laplace functional vanishes identically. -/
theorem laplace_totalMass_infinite (hX : IsCriticalSBM μ P X) (hμ : μ Set.univ = ⊤)
    {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    P.laplaceFunctional (X t) (fun _ ↦ ENNReal.ofReal θ) = 0 := by
  rw [hX.laplace_functional θ (fun _ ↦ θ) measurable_const
    (fun _ ↦ ⟨hθ.le, le_rfl⟩) t ht]
  simp_rw [logLaplaceSol_const hθ.le ht]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (θ / (1 + θ * t)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  rw [lintegral_const, hμ, ENNReal.mul_top hpos.ne', ENNReal.expNeg_top, ENNReal.coe_zero]

/-- **Global extinction probability (finite initial mass, Etheridge 2000, p. 22)**: for $t > 0$
and finite initial measure $\mu$,
$$P\{X_t(\mathbb{R}^d) = 0\} = \exp\!\Bigl(-\frac{\mu(\mathbb{R}^d)}{t}\Bigr).$$ -/
theorem extinction_prob_totalMass (hX : IsCriticalSBM μ P X) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω Set.univ = 0} = Real.exp (-μ.real Set.univ / t) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  have hlim_L : Tendsto (fun n : ℕ ↦
      (P.laplaceFunctional (X t) (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1))).toReal)
      atTop (𝓝 (P.real {ω | X t ω Set.univ = 0})) := by
    have hsup := Measure.tendsto_laplaceFunctional_iSup (P := P) (hX.measurable_X t ht.le)
      (f := fun n : ℕ ↦ fun _ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal ((n : ℝ) + 1))
      (fun _ ↦ measurable_const)
      (fun m n hmn _ ↦ ENNReal.ofReal_le_ofReal (add_le_add_left (Nat.cast_le.mpr hmn) 1))
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⨆ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1)) =
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
      ext x
      simpa [ENNReal.ofReal_add, ENNReal.ofReal_natCast] using
        iSup_indicator_nat_eq_indicator_top (A := Set.univ) x
    rw [heq, Measure.laplaceFunctional_indicator_top (hX.measurable_X t ht.le) MeasurableSet.univ]
      at hsup
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hsup
  have hlim_R : Tendsto (fun n : ℕ ↦
      (P.laplaceFunctional (X t) (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1))).toReal)
      atTop (𝓝 (Real.exp (-μ.real Set.univ / t))) := by
    simp_rw [fun n : ℕ ↦ hX.laplace_totalMass (show (0 : ℝ) < (n : ℝ) + 1 by positivity) ht.le]
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    have hfrac : ∀ n : ℕ,
        -(((n : ℝ) + 1) * μ.real Set.univ / (1 + ((n : ℝ) + 1) * t)) =
          -(μ.real Set.univ / (1 / ((n : ℝ) + 1) + t)) := by
      intro n
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    simp_rw [hfrac]
    have hden : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + t) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add_const t
    have hquot : Tendsto (fun n : ℕ ↦ μ.real Set.univ / (1 / ((n : ℝ) + 1) + t))
        atTop (𝓝 (μ.real Set.univ / t)) :=
      tendsto_const_nhds.div hden ht.ne'
    simpa [neg_div] using hquot.neg
  exact tendsto_nhds_unique hlim_L hlim_R

/-- **Infinite-mass non-extinction**: when $\mu(\mathbb{R}^d) = \infty$ and $t > 0$,
$P\{X_t(\mathbb{R}^d) = 0\} = 0$. -/
theorem extinction_prob_totalMass_infinite (hX : IsCriticalSBM μ P X) (hμ : μ Set.univ = ⊤)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω Set.univ = 0} = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  have hsup := Measure.tendsto_laplaceFunctional_iSup (P := P) (hX.measurable_X t ht.le)
    (f := fun n : ℕ ↦ fun _ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal ((n : ℝ) + 1))
    (fun _ ↦ measurable_const)
    (fun m n hmn _ ↦ ENNReal.ofReal_le_ofReal (add_le_add_left (Nat.cast_le.mpr hmn) 1))
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⨆ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1)) =
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
    ext x
    simpa [ENNReal.ofReal_add, ENNReal.ofReal_natCast] using
      iSup_indicator_nat_eq_indicator_top (A := Set.univ) x
  rw [heq, Measure.laplaceFunctional_indicator_top (hX.measurable_X t ht.le) MeasurableSet.univ]
    at hsup
  have hzero : (fun n : ℕ ↦
      P.laplaceFunctional (X t) (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1))) = fun _ ↦ 0 := by
    ext n
    exact hX.laplace_totalMass_infinite hμ (by positivity) ht.le
  rw [hzero] at hsup
  have hP0 : P {ω | X t ω Set.univ = 0} = 0 := tendsto_nhds_unique hsup tendsto_const_nhds
  rw [Measure.real, hP0, ENNReal.toReal_zero]

/-- **Independent branching factorization of Laplace functionals**: for $\mu = \mu_1 + \mu_2$,
the Laplace functional factors into the product of the Laplace functionals started from
$\mu_1$ and $\mu_2$. -/
theorem laplace_functional_add_measure
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsCriticalSBM (μ₁ + μ₂) P X) (hX₁ : IsCriticalSBM μ₁ P₁ X₁)
    (hX₂ : IsCriticalSBM μ₂ P₂ X₂)
    {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ_m : Measurable ϕ)
    (hϕ_b : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x))).toReal =
      (P₁.laplaceFunctional (X₁ t) (fun x ↦ ENNReal.ofReal (ϕ x))).toReal *
        (P₂.laplaceFunctional (X₂ t) (fun x ↦ ENNReal.ofReal (ϕ x))).toReal := by
  rw [hX.laplace_functional M ϕ hϕ_m hϕ_b t ht,
    hX₁.laplace_functional M ϕ hϕ_m hϕ_b t ht,
    hX₂.laplace_functional M ϕ hϕ_m hϕ_b t ht,
    lintegral_add_measure, ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.toReal_mul]

/-- **Independent branching void-probability factorization**: for $\mu = \mu_1 + \mu_2$ and
$t > 0$,
$$P_{\mu_1 + \mu_2}\{X_t(A) = 0\} = P_{\mu_1}\{X_t(A) = 0\} \cdot P_{\mu_2}\{X_t(A) = 0\}.$$ -/
theorem void_prob_add_measure
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsCriticalSBM (μ₁ + μ₂) P X) (hX₁ : IsCriticalSBM μ₁ P₁ X₁)
    (hX₂ : IsCriticalSBM μ₂ P₂ X₂)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω A = 0} =
      P₁.real {ω | X₁ t ω A = 0} * P₂.real {ω | X₂ t ω A = 0} := by
  rw [hX.void_prob_eq_toReal_expNeg hA ht,
    hX₁.void_prob_eq_toReal_expNeg hA ht,
    hX₂.void_prob_eq_toReal_expNeg hA ht,
    lintegral_add_measure, ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.toReal_mul]

private lemma probReal_compl {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] {S : Set Ω'} (hS : MeasurableSet S) :
    Q.real Sᶜ = 1 - Q.real S := by
  have hsum := measureReal_union (μ := Q) disjoint_compl_right hS.compl
  rw [Set.union_compl_self, probReal_univ] at hsum
  linarith

/-- **Subadditivity of hitting probabilities under initial measure decomposition**: for
$\mu = \mu_1 + \mu_2$ and $t > 0$,
$$P_{\mu_1 + \mu_2}\{X_t(A) \ne 0\} \le P_{\mu_1}\{X_t(A) \ne 0\} + P_{\mu_2}\{X_t(A) \ne 0\}.$$ -/
theorem void_prob_add_measure_le
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsCriticalSBM (μ₁ + μ₂) P X) (hX₁ : IsCriticalSBM μ₁ P₁ X₁)
    (hX₂ : IsCriticalSBM μ₂ P₂ X₂)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω A ≠ 0} ≤
      P₁.real {ω | X₁ t ω A ≠ 0} + P₂.real {ω | X₂ t ω A ≠ 0} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  have : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure_P
  have : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure_P
  have hm : MeasurableSet {ω | X t ω A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp (hX.measurable_X t ht.le))
      measurable_const
  have hm₁ : MeasurableSet {ω | X₁ t ω A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp (hX₁.measurable_X t ht.le))
      measurable_const
  have hm₂ : MeasurableSet {ω | X₂ t ω A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp (hX₂.measurable_X t ht.le))
      measurable_const
  have hc : P.real {ω | X t ω A ≠ 0} = 1 - P.real {ω | X t ω A = 0} := probReal_compl P hm
  have hc₁ : P₁.real {ω | X₁ t ω A ≠ 0} = 1 - P₁.real {ω | X₁ t ω A = 0} :=
    probReal_compl P₁ hm₁
  have hc₂ : P₂.real {ω | X₂ t ω A ≠ 0} = 1 - P₂.real {ω | X₂ t ω A = 0} :=
    probReal_compl P₂ hm₂
  rw [hc, hc₁, hc₂, hX.void_prob_add_measure hX₁ hX₂ hA ht]
  have hp₁ : P₁.real {ω | X₁ t ω A = 0} ≤ 1 := by simp
  have hp₂ : P₂.real {ω | X₂ t ω A = 0} ≤ 1 := by simp
  nlinarith [sub_nonneg.mpr hp₁, sub_nonneg.mpr hp₂]

/-- **Two-dimensional Brownian scaling of ball void probabilities (Etheridge 2000, p. 51)**:
for $d = 2$, Lebesgue initial measure $\lambda$, $t > 0$, and $r \ge 0$,
$$\mathbb{P}_\lambda\bigl(X_t(B(\sqrt{t} r)) = 0\bigr)
  = \mathbb{P}_\lambda\bigl(X_1(B(r)) = 0\bigr).$$ -/
theorem void_prob_ball_two_dim_scaling {P' : Measure Ω}
    {X' : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hX : IsCriticalSBM (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      P' X')
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) :
    P'.real {ω | X' t ω (Metric.ball 0 (Real.sqrt t * r)) = 0} =
      P'.real {ω | X' 1 ω (Metric.ball 0 r) = 0} := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [hX.void_prob_eq_exp_neg_integral Metric.isOpen_ball.measurableSet ht
      (integrable_logLaplaceBlowup_ball (mul_nonneg hsq.le hr) ht),
    hX.void_prob_eq_exp_neg_integral Metric.isOpen_ball.measurableSet zero_lt_one
      (integrable_logLaplaceBlowup_ball hr zero_lt_one)]
  congr 2
  have hpre : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt t)⁻¹ • y) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt t * r) := by
    ext y
    simp [Metric.mem_ball, norm_smul, abs_of_pos hsq, inv_mul_lt_iff₀ hsq]
  have hresc : logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt t * r)) t =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt t) ^ (-(2 : ℝ)) *
        logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
          ((Real.sqrt t) ^ (-(2 : ℝ)) * t) ((Real.sqrt t)⁻¹ • x) := by
    ext x
    rw [← hpre]
    exact logLaplaceBlowup_rescale Metric.isOpen_ball.measurableSet hsq ht x
  have hpow : (Real.sqrt t) ^ (-(2 : ℝ)) = t⁻¹ := by
    rw [Real.rpow_neg hsq.le, Real.rpow_two, Real.sq_sqrt ht.le]
  rw [hresc, hpow, inv_mul_cancel₀ ht.ne', integral_const_mul,
    Measure.integral_comp_smul volume
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ logLaplaceBlowup (Metric.ball 0 r) 1 y)
      (Real.sqrt t)⁻¹]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, Real.sq_sqrt ht.le,
    abs_of_pos ht, smul_eq_mul]
  field_simp [ht.ne']

end IsCriticalSBM

end CriticalSBM

/-! ### 3. First Moment Formula and Paley–Zygmund Inequality -/

section Moments

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
  {X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))}

private lemma tendsto_firstMoment_integrand (z : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ≥0∞) + 1) * (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * z)))
      atTop (𝓝 z) := by
  by_cases hz : z = ⊤
  · subst hz
    have hconst : (fun n : ℕ ↦
        ((n : ℝ≥0∞) + 1) * (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ⊤))) =
        fun n : ℕ ↦ (n : ℝ≥0∞) + 1 := by
      ext n
      have hpos : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [ENNReal.mul_top hpos, ENNReal.expNeg_top, ENNReal.coe_zero, tsub_zero, mul_one]
    rw [hconst, ← top_add (1 : ℝ≥0∞)]
    exact ENNReal.tendsto_nat_nhds_top.add tendsto_const_nhds
  · lift z to ℝ≥0 using hz
    have heq : ∀ n : ℕ,
        ((n : ℝ≥0∞) + 1) *
          (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (z : ℝ≥0∞))) =
        ENNReal.ofReal (((n : ℝ) + 1) * (1 - Real.exp (-(1 / ((n : ℝ) + 1) * (z : ℝ))))) := by
      intro n
      have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      have hprod : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (z : ℝ≥0∞) =
          ENNReal.ofReal (1 / ((n : ℝ) + 1) * (z : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      rw [hprod, one_sub_expNeg_ofReal (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ← ENNReal.ofReal_mul hn]
    simp_rw [heq]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * (z : ℝ)))) (-(z : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z : ℝ)).neg.exp
    have hslope := hderiv.tendsto_slope_zero
    have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (by positivity)))
    convert hcomp.neg using 2 with n
    · have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Function.comp_apply, zero_add, zero_mul, neg_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hn]
      ring
    · exact (neg_neg (z : ℝ)).symm

private lemma monotone_firstMoment_integrand (z : ℝ≥0∞) :
    Monotone (fun n : ℕ ↦
      ((n : ℝ≥0∞) + 1) * (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * z))) := by
  by_cases hz : z = ⊤
  · subst hz
    intro m n hmn
    have hm : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hn : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    dsimp only
    rw [ENNReal.mul_top hm, ENNReal.mul_top hn, ENNReal.expNeg_top, ENNReal.coe_zero,
      tsub_zero, mul_one, mul_one]
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  · lift z to ℝ≥0 using hz
    intro m n hmn
    have heq : ∀ k : ℕ,
        ((k : ℝ≥0∞) + 1) *
          (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (z : ℝ≥0∞))) =
        ENNReal.ofReal (((k : ℝ) + 1) * (1 - Real.exp (-(1 / ((k : ℝ) + 1) * (z : ℝ))))) := by
      intro k
      have hprod : ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (z : ℝ≥0∞) =
          ENNReal.ofReal (1 / ((k : ℝ) + 1) * (z : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      rw [hprod, one_sub_expNeg_ofReal (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
    dsimp only
    rw [heq m, heq n]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le (NNReal.coe_nonneg z) with hz0 | hzpos
    · simp [← hz0]
    · set u : ℝ := 1 / ((n : ℝ) + 1) * (z : ℝ)
      set v : ℝ := 1 / ((m : ℝ) + 1) * (z : ℝ)
      have hu : 0 < u := by positivity
      rcases eq_or_lt_of_le (show u ≤ v by
        dsimp [u, v]
        refine mul_le_mul_of_nonneg_right ?_ hzpos.le
        exact one_div_le_one_div_of_le (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hmn) 1)) with huv | huv
      · have huv' : 1 / ((n : ℝ) + 1) * (z : ℝ) = 1 / ((m : ℝ) + 1) * (z : ℝ) := huv
        rcases mul_eq_mul_right_iff.mp huv' with hnm | hz0
        · have hnm' : (n : ℝ) = (m : ℝ) := by
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn, hm] at hnm
            linarith
          have hnm'' : n = m := Nat.cast_injective hnm'
          subst hnm''
          exact le_rfl
        · simp [u, v, hz0]
      · have hderiv : ∀ x : ℝ, HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-x)) x :=
          fun x ↦ by
            simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg.exp.neg.const_add (1 : ℝ))
        obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_deriv_eq_slope (fun s ↦ 1 - Real.exp (-s)) hu
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_deriv_eq_slope (fun s ↦ 1 - Real.exp (-s)) huv
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        rw [(hderiv ξ₁).deriv] at hslope₁
        rw [(hderiv ξ₂).deriv] at hslope₂
        simp only [neg_zero, Real.exp_zero, sub_self, sub_zero] at hslope₁
        have hexp_le : Real.exp (-ξ₂) ≤ Real.exp (-ξ₁) :=
          Real.exp_le_exp.mpr (by linarith [hξ₁.2, hξ₂.1])
        rw [hslope₁, hslope₂, div_le_div_iff₀ (sub_pos.mpr huv) hu] at hexp_le
        have hdiv_le : (1 - Real.exp (-v)) / v ≤ (1 - Real.exp (-u)) / u := by
          rw [div_le_div_iff₀ (hu.trans huv) hu]
          nlinarith
        have h1 : ((m : ℝ) + 1) * (1 - Real.exp (-v)) =
            (z : ℝ) * ((1 - Real.exp (-v)) / v) := by
          have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
          dsimp [v]; field_simp [hm, hzpos.ne']
        have h2 : ((n : ℝ) + 1) * (1 - Real.exp (-u)) =
            (z : ℝ) * ((1 - Real.exp (-u)) / u) := by
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          dsimp [u]; field_simp [hn, hzpos.ne']
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hdiv_le hzpos.le

/-- **First moment formula for critical SBM (Le Gall 1999, p. 38)**: for any finite initial
measure $\mu$, bounded measurable $\phi : \mathbb{R}^d \to [0, M]$, and $t \ge 0$,
$$\mathbb{E}_\mu\bigl[\langle X_t, \phi \rangle\bigr]
  = \int_{\mathbb{R}^d} (P_t \phi)(x)\, \mu(dx).$$ -/
theorem IsCriticalSBM.lintegral_firstMoment (hX : IsCriticalSBM μ P X) [IsFiniteMeasure μ]
    {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ_m : Measurable ϕ)
    (hϕ_b : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (ϕ x) ∂(X t ω)) ∂P =
      ENNReal.ofReal (∫ x, sbmHeatSemigroup t ϕ x ∂μ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  have hM : 0 ≤ M := (hϕ_b 0).1.trans (hϕ_b 0).2
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (ϕ x) ∂(X t ω)
  have hZ_m : Measurable Z :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hϕ_m)).comp (hX.measurable_X t ht)
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ((n : ℝ≥0∞) + 1) * (1 - ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω))
  have hg_m : ∀ n, Measurable (g n) := fun n ↦
    measurable_const.mul (measurable_const.sub
      (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hZ_m))))
  have hlim_L : Tendsto (fun n ↦ ∫⁻ ω, g n ω ∂P) atTop (𝓝 (∫⁻ ω, Z ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hg_m n).aemeasurable)
      (ae_of_all P fun ω m n hmn ↦ monotone_firstMoment_integrand (Z ω) hmn)
      (ae_of_all P fun ω ↦ tendsto_firstMoment_integrand (Z ω))
  have hterm : ∀ n : ℕ, ∫⁻ ω, g n ω ∂P =
      ENNReal.ofReal (((n : ℝ) + 1) *
        (1 - Real.exp (-∫ x, logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ))) := by
    intro n
    have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmul_m : Measurable (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) := measurable_const.mul hϕ_m
    have hmul_b : ∀ y, 0 ≤ (1 / ((n : ℝ) + 1)) * ϕ y ∧
        (1 / ((n : ℝ) + 1)) * ϕ y ≤ (1 / ((n : ℝ) + 1)) * M :=
      fun y ↦ ⟨mul_nonneg hθ.le (hϕ_b y).1, mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le⟩
    have hsub : ∫⁻ ω, g n ω ∂P =
        ((n : ℝ≥0∞) + 1) *
          (1 - P.laplaceFunctional (X t)
            (fun x ↦ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ϕ x))) := by
      have hsub1 : ∫⁻ ω, (1 - (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω) : ℝ≥0∞))
          ∂P = 1 - ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω) : ℝ≥0∞)
          ∂P := by
        rw [lintegral_sub (f := fun _ ↦ (1 : ℝ≥0∞))
          (g := fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω) : ℝ≥0∞))
          (ENNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_expNeg.comp (measurable_const.mul hZ_m)))
          (ne_top_of_le_ne_top (by simp) (lintegral_mono fun _ ↦
            ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)))
          (ae_of_all P fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
          lintegral_one, measure_univ]
      have hlap_eq : ∫⁻ ω,
          (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω) : ℝ≥0∞) ∂P =
          P.laplaceFunctional (X t)
            (fun x ↦ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ϕ x)) := by
        rw [Measure.laplaceFunctional_def]
        congr 1
        ext ω
        have hmul : ∫⁻ x, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ϕ x) ∂(X t ω) =
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω := by
          simp_rw [ENNReal.ofReal_mul hθ.le]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hϕ_m)
        rw [hmul]
      have hmul_out : ∫⁻ ω, g n ω ∂P =
          ((n : ℝ≥0∞) + 1) * ∫⁻ ω,
            (1 - (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * Z ω) : ℝ≥0∞)) ∂P :=
        lintegral_const_mul _ (measurable_const.sub
          (ENNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_expNeg.comp (measurable_const.mul hZ_m))))
      rw [hmul_out, hsub1, hlap_eq]
    rw [hsub, hX.laplace_functional ((1 / ((n : ℝ) + 1)) * M)
      (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) hmul_m hmul_b t ht]
    have hsol_m : Measurable (logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t) :=
      (isMildLogLaplaceSol_logLaplaceSol hmul_m (fun y ↦ (hmul_b y).1)
        (fun y ↦ (hmul_b y).2)).1.comp (measurable_prodMk_left (x := t))
    have hsol_int : Integrable (logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t) μ := by
      refine Integrable.of_bound hsol_m.aestronglyMeasurable ((1 / ((n : ℝ) + 1)) * M)
        (ae_of_all μ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (logLaplaceSol_nonneg hmul_m (fun y ↦ (hmul_b y).1)
        (fun y ↦ (hmul_b y).2) ht x)]
      exact logLaplaceSol_le hmul_m (fun y ↦ (hmul_b y).1) (fun y ↦ (hmul_b y).2) ht x
    rw [lintegral_ofReal_eq_ofReal_integral
      (fun x ↦ logLaplaceSol_nonneg hmul_m (fun y ↦ (hmul_b y).1)
        (fun y ↦ (hmul_b y).2) ht x) hsol_int,
      one_sub_expNeg_ofReal (integral_nonneg fun x ↦ logLaplaceSol_nonneg
        hmul_m (fun y ↦ (hmul_b y).1) (fun y ↦ (hmul_b y).2) ht x),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ← ENNReal.ofReal_mul (by positivity)]
  have hlim_R : Tendsto (fun n ↦ ∫⁻ ω, g n ω ∂P) atTop
      (𝓝 (ENNReal.ofReal (∫ x, sbmHeatSemigroup t ϕ x ∂μ))) := by
    simp_rw [hterm]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h_int_lim : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) * ∫ x, logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ)
        atTop (𝓝 (∫ x, sbmHeatSemigroup t ϕ x ∂μ)) := by
      have hmul_int : ∀ n : ℕ,
          ((n : ℝ) + 1) * ∫ x, logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ =
            ∫ x, ((n : ℝ) + 1) * logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ :=
        fun n ↦ (integral_const_mul _ _).symm
      simp_rw [hmul_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ (integrable_const M) ?_ ?_
      · intro n
        have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hmul_m : Measurable (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) := measurable_const.mul hϕ_m
        exact ((isMildLogLaplaceSol_logLaplaceSol hmul_m
          (fun y ↦ mul_nonneg hθ.le (hϕ_b y).1)
          (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le)).1.comp
          (measurable_prodMk_left (x := t))).const_mul _ |>.aestronglyMeasurable
      · intro n
        refine ae_of_all μ fun x ↦ ?_
        have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hmul_m : Measurable (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) := measurable_const.mul hϕ_m
        have hnn : 0 ≤ logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x :=
          logLaplaceSol_nonneg hmul_m
            (fun y ↦ mul_nonneg hθ.le (hϕ_b y).1)
            (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le) ht x
        have hle : logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ≤
            (1 / ((n : ℝ) + 1)) * M :=
          logLaplaceSol_le hmul_m
            (fun y ↦ mul_nonneg hθ.le (hϕ_b y).1)
            (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le) ht x
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
        calc ((n : ℝ) + 1) * logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x
            ≤ ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * M) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = M := by
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn]
      · refine ae_of_all μ fun x ↦ ?_
        have hmild : ∀ n : ℕ,
            ((n : ℝ) + 1) * logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x =
              sbmHeatSemigroup t ϕ x - ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..t,
                sbmHeatSemigroup (t - s)
                  (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x := by
          intro n
          have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hmul_m : Measurable (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) := measurable_const.mul hϕ_m
          have heq := eq_sub_of_add_eq
            ((isMildLogLaplaceSol_logLaplaceSol hmul_m
              (fun y ↦ mul_nonneg hθ.le (hϕ_b y).1)
              (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le)).2.2.2 t ht x)
          have hlin : sbmHeatSemigroup t (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) x =
              (1 / ((n : ℝ) + 1)) * sbmHeatSemigroup t ϕ x :=
            sbmHeatSemigroup_smul (1 / ((n : ℝ) + 1)) ϕ t x
          rw [heq, hlin]
          have h1 : ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * sbmHeatSemigroup t ϕ x) =
              sbmHeatSemigroup t ϕ x := by field_simp [hn]
          calc ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * sbmHeatSemigroup t ϕ x -
                ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s)
                  (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x)
              = ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * sbmHeatSemigroup t ϕ x) -
                  ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s)
                    (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x := by
                  ring
            _ = sbmHeatSemigroup t ϕ x -
                  ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s)
                    (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x := by
                  rw [h1]
        simp_rw [hmild]
        have hrem_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..t,
            sbmHeatSemigroup (t - s)
              (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x)
            atTop (𝓝 0) := by
          refine squeeze_zero (g := fun n : ℕ ↦ t * M ^ 2 * (1 / ((n : ℝ) + 1)))
            (fun n ↦ ?_) (fun n ↦ ?_) ?_
          · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s _ ↦ ?_)
            exact sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) (t - s) x
          · have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            have hmul_m : Measurable (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) :=
              measurable_const.mul hϕ_m
            have hint_le : ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s)
                (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x ≤
                ∫ _ in (0 : ℝ)..t, ((1 / ((n : ℝ) + 1)) * M) ^ 2 := by
              have hsol := isMildLogLaplaceSol_logLaplaceSol hmul_m
                (fun y ↦ mul_nonneg hθ.le (hϕ_b y).1)
                (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b y).2 hθ.le)
              refine intervalIntegral.integral_mono_on ht ?_ intervalIntegrable_const fun s hs ↦ ?_
              · refine intervalIntegrable_sbmHeatSemigroup (M := ((1 / ((n : ℝ) + 1)) * M) ^ 2)
                  (hsol.1.pow_const 2) (fun s hs y ↦ ?_) ⟨ht, le_rfl⟩ x
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (logLaplaceSol_nonneg hmul_m
                  (fun z ↦ mul_nonneg hθ.le (hϕ_b z).1)
                  (fun z ↦ mul_le_mul_of_nonneg_left (hϕ_b z).2 hθ.le) hs.1 y)
                  (logLaplaceSol_le hmul_m
                    (fun z ↦ mul_nonneg hθ.le (hϕ_b z).1)
                    (fun z ↦ mul_le_mul_of_nonneg_left (hϕ_b z).2 hθ.le) hs.1 y) 2
              · refine (abs_le.mp (abs_sbmHeatSemigroup_le (fun y ↦ ?_) (t - s) x)).2
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (logLaplaceSol_nonneg hmul_m
                  (fun z ↦ mul_nonneg hθ.le (hϕ_b z).1)
                  (fun z ↦ mul_le_mul_of_nonneg_left (hϕ_b z).2 hθ.le) hs.1 y)
                  (logLaplaceSol_le hmul_m
                    (fun z ↦ mul_nonneg hθ.le (hϕ_b z).1)
                    (fun z ↦ mul_le_mul_of_nonneg_left (hϕ_b z).2 hθ.le) hs.1 y) 2
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
            calc ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s)
                  (fun y ↦ logLaplaceSol (fun z ↦ (1 / ((n : ℝ) + 1)) * ϕ z) s y ^ 2) x
                ≤ ((n : ℝ) + 1) * (t * ((1 / ((n : ℝ) + 1)) * M) ^ 2) :=
                  mul_le_mul_of_nonneg_left hint_le (by positivity)
              _ = t * M ^ 2 * (1 / ((n : ℝ) + 1)) := by field_simp [hn]
          · have hlim0 : Tendsto (fun n : ℕ ↦ t * M ^ 2 * (1 / ((n : ℝ) + 1)))
                atTop (𝓝 (t * M ^ 2 * 0)) :=
              tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
            rwa [mul_zero] at hlim0
        simpa using tendsto_const_nhds.sub hrem_zero
    have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    have h_exp_lim : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) *
          (1 - Real.exp (-∫ x, logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ)))
        atTop (𝓝 (∫ x, sbmHeatSemigroup t ϕ x ∂μ)) := by
      set I_n : ℕ → ℝ := fun n ↦
        ∫ x, logLaplaceSol (fun y ↦ (1 / ((n : ℝ) + 1)) * ϕ y) t x ∂μ
      have hI_zero : Tendsto I_n atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * I_n n))
            atTop (𝓝 (0 * ∫ x, sbmHeatSemigroup t ϕ x ∂μ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul h_int_lim
        rw [zero_mul] at h0
        refine h0.congr fun n ↦ ?_
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn]
      have hdecomp : ∀ n : ℕ,
          ((n : ℝ) + 1) * (1 - Real.exp (-I_n n)) =
            (((n : ℝ) + 1) * I_n n) *
              (if I_n n = 0 then 1 else (1 - Real.exp (-I_n n)) / I_n n) := by
        intro n
        by_cases h0 : I_n n = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          field_simp [h0]
      refine Tendsto.congr (fun n ↦ (hdecomp n).symm) ?_
      have hratio : Tendsto (fun n : ℕ ↦
          if I_n n = 0 then (1 : ℝ) else (1 - Real.exp (-I_n n)) / I_n n) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hslope := Metric.tendsto_nhdsWithin_nhds.mp hderiv.tendsto_slope_zero ε hε
        obtain ⟨δ, hδ, hδ_bound⟩ := hslope
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hI_zero δ hδ
        refine ⟨N, fun n hn ↦ ?_⟩
        by_cases h0 : I_n n = 0
        · simp only [h0, ↓reduceIte, dist_self]
          exact hε
        · simp only [h0, ↓reduceIte]
          have hdist_in : dist (I_n n) 0 < δ := hN n hn
          have hbound := hδ_bound (mem_compl_singleton_iff.mpr h0) hdist_in
          simp only [zero_add, neg_zero, Real.exp_zero, smul_eq_mul] at hbound
          rw [Real.dist_eq] at hbound ⊢
          rw [abs_sub_comm]
          convert hbound using 2
          field_simp [h0]
          ring
      have hprod := h_int_lim.mul hratio
      rw [mul_one] at hprod
      exact hprod
    exact h_exp_lim
  exact tendsto_nhds_unique hlim_L hlim_R

/-- **First moment of set mass**: for any finite initial measure $\mu$, measurable set
$A \subseteq \mathbb{R}^d$, and $t \ge 0$,
$$\mathbb{E}_\mu\bigl[X_t(A)\bigr] = \int_{\mathbb{R}^d} (P_t \mathbf{1}_A)(x)\, \mu(dx).$$ -/
theorem IsCriticalSBM.lintegral_measure_set_eq (hX : IsCriticalSBM μ P X) [IsFiniteMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, X t ω A ∂P =
      ENNReal.ofReal (∫ x, sbmHeatSemigroup t (A.indicator 1) x ∂μ) := by
  have h := hX.lintegral_firstMoment (M := 1) (ϕ := A.indicator 1) (measurable_const.indicator hA)
    (fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]) ht
  have heq : (fun ω ↦ ∫⁻ x, ENNReal.ofReal (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
      ∂(X t ω)) = fun ω ↦ X t ω A := by
    ext ω
    have hfun : (fun x ↦ ENNReal.ofReal (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun, lintegral_indicator_const hA, one_mul]
  rwa [heq] at h

/-- **Paley–Zygmund lower bound on hitting probability**: if $Z : \Omega \to \mathbb{R}_{\ge 0}$
is measurable with $\int^- Z\, dP = \mathrm{ofReal}(m_1)$ ($m_1 > 0$) and
$\int^- Z^2\, dP \le \mathrm{ofReal}(m_2)$ ($m_2 > 0$), then
$m_1^2 / m_2 \le P.\mathrm{real}\{\omega \mid 0 < Z(\omega)\}$. -/
theorem paley_zygmund_ennreal {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) [IsProbabilityMeasure P]
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h1 : ∫⁻ ω, Z ω ∂P = ENNReal.ofReal m₁)
    (h2 : ∫⁻ ω, Z ω ^ 2 ∂P ≤ ENNReal.ofReal m₂) :
    m₁ ^ 2 / m₂ ≤ P.real {ω | 0 < Z ω} := by
  have hpos_set : MeasurableSet {ω | 0 < Z ω} := measurableSet_lt measurable_const hZ
  let ind : Ω → ℝ≥0∞ := {ω | 0 < Z ω}.indicator (fun _ ↦ 1)
  have hind_m : Measurable ind := measurable_const.indicator hpos_set
  have hcs : (∫⁻ ω, Z ω ∂P) ^ 2 ≤ P {ω | 0 < Z ω} * ∫⁻ ω, Z ω ^ 2 ∂P := by
    have hrew : ∫⁻ ω, Z ω ∂P = ∫⁻ ω, ind ω * Z ω ∂P := by
      congr 1
      ext ω
      by_cases hω : 0 < Z ω
      · simp [ind, hω]
      · have h0 : Z ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hω)
        simp [ind, h0]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      hind_m.aemeasurable hZ.aemeasurable
    have hpow := ENNReal.rpow_le_rpow hholder (show (0 : ℝ) ≤ 2 by norm_num)
    have htwo : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)] at hpow
    simp only [← ENNReal.rpow_mul, htwo, ENNReal.rpow_one] at hpow
    have h_ind_sq : (∫⁻ a, ind a ^ (2 : ℝ) ∂P) = P {ω | 0 < Z ω} := by
      have hsq : ∀ ω, ind ω ^ (2 : ℝ) = ind ω := fun ω ↦ by
        by_cases hω : 0 < Z ω <;> simp [ind, hω]
      simp_rw [hsq]
      rw [lintegral_indicator_const hpos_set, one_mul]
    rw [hrew]
    simpa only [ENNReal.rpow_two, Pi.mul_apply] using
      hpow.trans (mul_le_mul_of_nonneg_right h_ind_sq.le bot_le)
  rw [h1] at hcs
  have hcs' : ENNReal.ofReal (m₁ ^ 2) ≤ P {ω | 0 < Z ω} * ENNReal.ofReal m₂ := by
    calc ENNReal.ofReal (m₁ ^ 2)
        = (ENNReal.ofReal m₁) ^ 2 := by rw [sq, ENNReal.ofReal_mul hm₁.le, sq]
      _ ≤ P {ω | 0 < Z ω} * ∫⁻ ω, Z ω ^ 2 ∂P := hcs
      _ ≤ P {ω | 0 < Z ω} * ENNReal.ofReal m₂ := mul_le_mul_of_nonneg_left h2 bot_le
  have hfin : P {ω | 0 < Z ω} * ENNReal.ofReal m₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hcs'
  rw [ENNReal.toReal_ofReal (sq_nonneg m₁), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hm₂.le] at hreal
  exact (div_le_iff₀ hm₂).mpr hreal

end Moments

/-! ### 4. Critical SBM Started from a Poisson Random Measure -/

section PoissonInit

/-- Characterization of a $d$-dimensional critical binary-branching super-Brownian motion
$\{X_t\}_{t \ge 0}$ started from a Poisson random measure $X_0 \sim \mathrm{PRM}(\Lambda)$ with
intensity measure $\Lambda$ on `EuclideanSpace ℝ (Fin d)`. -/
structure IsCriticalSBMPoisson {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- The underlying law $P$ is a probability measure. -/
  isProbabilityMeasure_P : IsProbabilityMeasure P
  /-- For every $t \ge 0$, $X_t$ is a measurable random measure. -/
  measurable_X : ∀ t : ℝ, 0 ≤ t → Measurable (X t)
  /-- The initial random measure $X_0$ is a Poisson random measure with intensity $\Lambda$. -/
  isPoissonRandomMeasure_init : TauCeti.Probability.IsPoissonRandomMeasure P (X 0) Λ
  /-- Markovian log-Laplace transition from the random initial measure $X_0$. -/
  laplace_functional :
    ∀ (M : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable ϕ →
      (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) → ∀ t : ℝ, 0 ≤ t →
        P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x)) =
          P.laplaceFunctional (X 0) (fun x ↦ ENNReal.ofReal (logLaplaceSol ϕ t x))

lemma isCriticalSBMPoisson_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))) :
    IsCriticalSBMPoisson Λ P X ↔
      IsProbabilityMeasure P ∧
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P (X 0) Λ ∧
      (∀ (M : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable ϕ →
        (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) → ∀ t : ℝ, 0 ≤ t →
          P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x)) =
            P.laplaceFunctional (X 0) (fun x ↦ ENNReal.ofReal (logLaplaceSol ϕ t x))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsCriticalSBMPoisson

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {Λ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
  {X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Poisson-initial Laplace functional formula**:
$$P.\mathrm{laplaceFunctional}\ (X_t)\ (\mathrm{ofReal} \circ \phi)
  = \exp^-\!\Bigl(\int^- \bigl(1 - \exp^-(u_\phi(t, x))\bigr)\, \Lambda(dx)\Bigr).$$ -/
theorem laplace_functional_poisson (hX : IsCriticalSBMPoisson Λ P X)
    {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ_m : Measurable ϕ)
    (hϕ_b : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    P.laplaceFunctional (X t) (fun x ↦ ENNReal.ofReal (ϕ x)) =
      (ENNReal.expNeg (∫⁻ x,
        (1 - (ENNReal.expNeg (ENNReal.ofReal (logLaplaceSol ϕ t x)) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) := by
  rw [hX.laplace_functional M ϕ hϕ_m hϕ_b t ht]
  have hsol_m : Measurable (fun x ↦ ENNReal.ofReal (logLaplaceSol ϕ t x)) :=
    ENNReal.measurable_ofReal.comp
      ((isMildLogLaplaceSol_logLaplaceSol hϕ_m (fun x ↦ (hϕ_b x).1) (fun x ↦ (hϕ_b x).2)).1.comp
        (measurable_prodMk_left (x := t)))
  exact hX.isPoissonRandomMeasure_init.laplaceFunctional_eq_expNeg hsol_m

/-- **Poisson-initial void probability formula (general intensity)**: for any measurable set
$A \subseteq \mathbb{R}^d$ and $t > 0$,
$$P\{X_t(A) = 0\} = \Bigl(\exp^-\!\Bigl(\int^- \mathrm{ofReal}\bigl(1 - e^{-u_A(t, x)}\bigr)\,
  \Lambda(dx)\Bigr)\Bigr).\mathrm{toReal}.$$ -/
theorem void_prob_poisson_eq_toReal_expNeg (hX : IsCriticalSBMPoisson Λ P X)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X t ω A = 0} =
      ((ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-logLaplaceBlowup A t x)) ∂Λ) :
        ℝ≥0∞)).toReal := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_P
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun n x ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (n : ℝ) + 1) x)
  have hf_m : ∀ n, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.comp (measurable_const.indicator hA)
  have hf_mono : Monotone f := fun m n hmn x ↦ by
    simp only [f, IsCriticalSBM.indicator_nat_ennreal_eq]
    by_cases hx : x ∈ A
    · simp only [hx, Set.indicator_of_mem]
      exact add_le_add_left (Nat.cast_le.mpr hmn) 1
    · simp [hx]
  have hlim_L : Tendsto (fun n ↦ P.laplaceFunctional (X t) (f n)) atTop
      (𝓝 (P {ω | X t ω A = 0})) := by
    have hsup := Measure.tendsto_laplaceFunctional_iSup (P := P)
      (hX.measurable_X t ht.le) hf_m hf_mono
    have heq : (fun x ↦ ⨆ n, f n x) = A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
      ext x
      simp only [f, IsCriticalSBM.indicator_nat_ennreal_eq]
      exact IsCriticalSBM.iSup_indicator_nat_eq_indicator_top x
    rw [heq, Measure.laplaceFunctional_indicator_top (hX.measurable_X t ht.le) hA] at hsup
    exact hsup
  have hformula : ∀ n, P.laplaceFunctional (X t) (f n) =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal
        (1 - Real.exp (-logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x)) ∂Λ) : ℝ≥0∞) := by
    intro n
    let ϕn : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (fun _ ↦ (n : ℝ) + 1)
    have hϕn_b : ∀ x, 0 ≤ ϕn x ∧ ϕn x ≤ (n : ℝ) + 1 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [ϕn, hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
    have hlap := hX.laplace_functional_poisson (M := (n : ℝ) + 1) (ϕ := ϕn)
      (measurable_const.indicator hA) hϕn_b ht.le
    rw [hlap]
    congr 3
    ext x
    exact one_sub_expNeg_ofReal
      (logLaplaceSol_nonneg (measurable_const.indicator hA) (fun y ↦ (hϕn_b y).1)
        (fun y ↦ (hϕn_b y).2) ht.le x)
  have hlim_R : Tendsto (fun n ↦ P.laplaceFunctional (X t) (f n)) atTop
      (𝓝 (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-logLaplaceBlowup A t x)) ∂Λ) :
        ℝ≥0∞)) := by
    simp_rw [hformula]
    refine (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ?_
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro n
      let ϕn : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (fun _ ↦ (n : ℝ) + 1)
      have hϕn_b : ∀ x, 0 ≤ ϕn x ∧ ϕn x ≤ (n : ℝ) + 1 := fun x ↦ by
        by_cases hx : x ∈ A <;> simp [ϕn, hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      refine (ENNReal.measurable_ofReal.comp (measurable_const.sub
        (Real.continuous_exp.measurable.comp (measurable_neg.comp ?_)))).aemeasurable
      exact (isMildLogLaplaceSol_logLaplaceSol (M := (n : ℝ) + 1) (ϕ := ϕn)
        (measurable_const.indicator hA) (fun y ↦ (hϕn_b y).1)
        (fun y ↦ (hϕn_b y).2)).1.comp (measurable_prodMk_left (x := t))
    · refine ae_of_all Λ fun x m n hmn ↦ ?_
      refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ 1)
      exact Real.exp_le_exp.mpr (neg_le_neg (monotone_logLaplaceSol_indicator_nat hA t x hmn))
    · refine ae_of_all Λ fun x ↦ ?_
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp ?_)
      exact (tendsto_logLaplaceSol_indicator_nat hA ht x).neg
  have hprob_eq := tendsto_nhds_unique hlim_L hlim_R
  rw [Measure.real, hprob_eq]

/-- **Poisson-initial void probability in exponential integral form**: whenever
$x \mapsto 1 - e^{-u_A(t, x)}$ is $\Lambda$-integrable and $t > 0$,
$$P\{X_t(A) = 0\} = \exp\!\Bigl(-\int_{\mathbb{R}^d}
  \bigl(1 - e^{-u_A(t, x)}\bigr)\, \Lambda(dx)\Bigr).$$ -/
theorem void_prob_poisson_eq_exp_neg_integral (hX : IsCriticalSBMPoisson Λ P X)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun x ↦ 1 - Real.exp (-logLaplaceBlowup A t x)) Λ) :
    P.real {ω | X t ω A = 0} =
      Real.exp (-∫ x, (1 - Real.exp (-logLaplaceBlowup A t x)) ∂Λ) := by
  rw [hX.void_prob_poisson_eq_toReal_expNeg hA ht]
  refine expNeg_lintegral_ofReal_toReal (fun x ↦ ?_) hint
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logLaplaceBlowup_nonneg hA ht x))]

end IsCriticalSBMPoisson

end PoissonInit

/-! ### 5. Base-Case Existence Witnesses -/

section BaseCaseWitnesses

/-- **Base-case existence for `IsCriticalSBM`**: the zero measure process on `PUnit` started
from the zero measure satisfies `IsCriticalSBM 0 (Measure.dirac ()) (fun _ _ ↦ 0)`. -/
theorem exists_isCriticalSBM_zero (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsCriticalSBM 0 P X := by
  refine ⟨PUnit, inferInstance, Measure.dirac (), fun _ _ ↦ 0, ?_⟩
  refine ⟨inferInstance, fun _ _ ↦ measurable_const, ae_of_all _ fun _ ↦ rfl, ?_⟩
  intro M ϕ _ _ t _
  simp [Measure.laplaceFunctional_def]

/-- **Base-case existence for `IsCriticalSBMPoisson`**: the zero measure process on `PUnit`
started from the zero Poisson random measure satisfies
`IsCriticalSBMPoisson 0 P (fun _ _ ↦ 0)`. -/
theorem exists_isCriticalSBMPoisson_zero (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsCriticalSBMPoisson 0 P X := by
  refine ⟨PUnit, inferInstance, Measure.dirac (), fun _ _ ↦ 0, ?_⟩
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure
      (Measure.dirac ()) (fun _ : PUnit ↦ (0 : Measure (EuclideanSpace ℝ (Fin d)))) 0 := by
    refine TauCeti.Probability.isPoissonRandomMeasure_iff.mpr ⟨measurable_const, ?_, ?_⟩
    · intro n A _ _
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [iIndepFun_iff]
        intro s sets _
        by_cases h : () ∈ ⋂ i ∈ s, sets i
        · have h' : ∀ i ∈ s, () ∈ sets i := Set.mem_iInter₂.mp h
          rw [Measure.dirac_apply, Set.indicator_of_mem h]
          symm
          exact Finset.prod_eq_one fun i hi ↦ by
            rw [Measure.dirac_apply, Set.indicator_of_mem (h' i hi), Pi.one_apply]
        · have h' : ¬ ∀ i ∈ s, () ∈ sets i := fun hall ↦ h (Set.mem_iInter₂.mpr hall)
          push Not at h'
          obtain ⟨i₀, hi₀, hnot⟩ := h'
          rw [Measure.dirac_apply, Set.indicator_of_notMem h,
            Finset.prod_eq_zero hi₀ (by simp [hnot])]
      · refine ⟨measurable_const.aemeasurable, ?_⟩
        have hmap : Measure.map (fun _ : PUnit ↦ (0 : ℝ≥0∞)) (Measure.dirac ()) =
            Measure.dirac (0 : ℝ≥0∞) :=
          Measure.map_dirac ()
        simp [TauCeti.Probability.poissonMeasure_zero, hmap]
    · intro A _ htop
      simp at htop
  refine ⟨inferInstance, fun _ _ ↦ measurable_const, hprm, ?_⟩
  intro M ϕ _ _ t _
  simp [Measure.laplaceFunctional_def]

end BaseCaseWitnesses

end ProbabilityTheory
