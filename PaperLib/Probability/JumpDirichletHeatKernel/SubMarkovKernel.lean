module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Symmetric Sub-Markov Transition Densities, Killed Heat-Kernel Families, and Potential Predicates

Core measure-theoretic infrastructure for symmetric sub-Markov transition densities, domain-monotone
killed heat-kernel families on $\mathbb{R}^d$, and potential-theoretic comparison predicates
(Ikeda–Watanabe Lévy-system lower bounds, Green-potential balayage kernels, and parabolic Harnack
inequalities).

## Main declarations

* `ProbabilityTheory.transitionProb`, `ProbabilityTheory.survivalProb`,
  `ProbabilityTheory.greenFunction`, `ProbabilityTheory.balayageHittingProb`: core transition,
  survival, Green-potential, and balayage hitting-probability functionals.
* `ProbabilityTheory.IsSymmetricSubMarkovDensity`,
  `ProbabilityTheory.IsSymmetricSubMarkovDensity.survivalProb_antitone_time`,
  `ProbabilityTheory.IsSymmetricSubMarkovDensity.sq_survivalProb_le_measureReal_mul_diag`,
  `ProbabilityTheory.IsSymmetricSubMarkovDensity.sq_le_diag_mul_diag`,
  `ProbabilityTheory.IsKilledSubMarkovFamily`: symmetric sub-Markov transition densities on a
  measurable domain $D$, time-monotonicity of survival probabilities, Cauchy–Schwarz diagonal
  dominations, and domain-monotone killed families.
* `ProbabilityTheory.IsConservativeKilledHeatKernelFamily`,
  `ProbabilityTheory.gaussianWholeSpaceKernel`, `ProbabilityTheory.gaussianKilledFamily`,
  `ProbabilityTheory.isConservativeKilledHeatKernelFamily_gaussian`,
  `ProbabilityTheory.exists_isConservativeKilledHeatKernelFamily`,
  `ProbabilityTheory.not_isConservativeKilledHeatKernelFamily_zero`: conservative open-domain killed
  heat-kernel families on $\mathbb{R}^d$ ($d \ge 1$) with unconditional `TauCeti.heatKernel`
  Gaussian witnesses in every dimension $d \ge 1$.
* `ProbabilityTheory.SatisfiesIkedaWatanabeLowerBound`,
  `ProbabilityTheory.SatisfiesIkedaWatanabeLowerBound.lower_of_const_bounds`,
  `ProbabilityTheory.IsGreenBalayageKernel`, `ProbabilityTheory.isGreenBalayageKernel_dirac_univ`,
  `ProbabilityTheory.isGreenBalayageKernel_zero_singleton`,
  `ProbabilityTheory.not_isGreenBalayageKernel_two_smul_dirac`,
  `ProbabilityTheory.not_isGreenBalayageKernel_zero_Icc`,
  `ProbabilityTheory.balayage_transitionProb_lower`,
  `ProbabilityTheory.SatisfiesParabolicHarnack`,
  `ProbabilityTheory.satisfiesParabolicHarnack_const`,
  `ProbabilityTheory.not_satisfiesParabolicHarnack_timeCutoff`: Ikeda–Watanabe single-jump lower
  bound, Green-potential balayage kernel, and parabolic Harnack inequality predicates.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal NNReal

namespace ProbabilityTheory

/-! ### Core Kernel Functionals -/

section GreenFunction

variable {E : Type*}

/-- Green function $G(x, y) = \int_0^\infty p(t, x, y)\,dt$ associated with a time-dependent
transition density $p$. -/
noncomputable def greenFunction (p : ℝ → E → E → ℝ) (x y : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), p t x y

/-- Evaluation formula for `greenFunction`. -/
@[simp, grind =]
lemma greenFunction_apply (p : ℝ → E → E → ℝ) (x y : E) :
    greenFunction p x y = ∫ t in Ioi (0 : ℝ), p t x y := rfl

/-- The Green function of the zero transition density vanishes identically. -/
lemma greenFunction_zero (x y : E) : greenFunction (0 : ℝ → E → E → ℝ) x y = 0 := by
  simp [greenFunction_apply]

end GreenFunction

section CoreKernelFunctionals

variable {E : Type*} [MeasurableSpace E]

/-- Transition probability $\int_A p(t, x, y)\,\mu(dy)$ of a kernel density $p$ from $x$ into a
target set $A$ at time $t$. -/
noncomputable def transitionProb (p : ℝ → E → E → ℝ) (t : ℝ) (x : E) (A : Set E)
    (μ : Measure E := by volume_tac) : ℝ :=
  ∫ y in A, p t x y ∂μ

/-- Domain survival probability $\int_D p(t, x, y)\,\mu(dy)$ of a killed transition density $p$ on
$D$ starting from $x$ at time $t$. -/
noncomputable def survivalProb (p : ℝ → E → E → ℝ) (D : Set E) (t : ℝ) (x : E)
    (μ : Measure E := by volume_tac) : ℝ :=
  ∫ y in D, p t x y ∂μ

/-- Balayage hitting probability $\nu(x)(K) \in [0, \infty)$ of a kernel
$\nu : E \to \mathcal{M}(E)$ evaluated on an obstacle set $K$. -/
noncomputable def balayageHittingProb (ν : E → Measure E) (K : Set E) (x : E) : ℝ :=
  (ν x).real K

/-- Evaluation formula for `transitionProb`. -/
@[simp, grind =]
lemma transitionProb_apply (p : ℝ → E → E → ℝ) (t : ℝ) (x : E) (A : Set E) (μ : Measure E) :
    transitionProb p t x A μ = ∫ y in A, p t x y ∂μ := rfl

/-- Transition probability into the empty set is $0$. -/
lemma transitionProb_empty (p : ℝ → E → E → ℝ) (t : ℝ) (x : E) (μ : Measure E) :
    transitionProb p t x ∅ μ = 0 := by simp [transitionProb_apply]

/-- Transition probability of the zero kernel vanishes identically. -/
lemma transitionProb_zero_kernel (t : ℝ) (x : E) (A : Set E) (μ : Measure E) :
    transitionProb 0 t x A μ = 0 := by simp [transitionProb_apply]

/-- Evaluation formula for `survivalProb`. -/
@[simp, grind =]
lemma survivalProb_apply (p : ℝ → E → E → ℝ) (D : Set E) (t : ℝ) (x : E) (μ : Measure E) :
    survivalProb p D t x μ = ∫ y in D, p t x y ∂μ := rfl

/-- Survival probability on $D$ equals transition probability into $D$. -/
lemma survivalProb_eq_transitionProb (p : ℝ → E → E → ℝ) (D : Set E) (t : ℝ) (x : E)
    (μ : Measure E) : survivalProb p D t x μ = transitionProb p t x D μ := rfl

/-- Survival probability on the empty domain is $0$. -/
lemma survivalProb_empty (p : ℝ → E → E → ℝ) (t : ℝ) (x : E) (μ : Measure E) :
    survivalProb p ∅ t x μ = 0 := by simp [survivalProb_apply]

/-- Survival probability of the zero kernel vanishes identically. -/
lemma survivalProb_zero_kernel (D : Set E) (t : ℝ) (x : E) (μ : Measure E) :
    survivalProb 0 D t x μ = 0 := by simp [survivalProb_apply]

/-- Evaluation formula for `balayageHittingProb`. -/
@[simp, grind =]
lemma balayageHittingProb_apply (ν : E → Measure E) (K : Set E) (x : E) :
    balayageHittingProb ν K x = (ν x).real K := rfl

/-- Balayage hitting probabilities are nonnegative. -/
lemma balayageHittingProb_nonneg (ν : E → Measure E) (K : Set E) (x : E) :
    0 ≤ balayageHittingProb ν K x := measureReal_nonneg

end CoreKernelFunctionals

/-! ### Symmetric Sub-Markov Transition Densities and Killed Families -/

section SymmetricSubMarkovDensity

variable {E : Type*} [MeasurableSpace E]

/-- Specification that $p : \mathbb{R} \to E \to E \to \mathbb{R}$ is a symmetric sub-Markov
transition density on a measurable domain $D \subseteq E$ with respect to $\mu$: for all positive
times $s, t > 0$, $p$ is symmetric, nonnegative, jointly measurable, integrable on $D$, satisfies
the Chapman–Kolmogorov identity on $D$, has survival probability at most $1$, and vanishes whenever
either spatial argument lies outside $D$. -/
def IsSymmetricSubMarkovDensity (D : Set E) (p : ℝ → E → E → ℝ)
    (μ : Measure E := by volume_tac) : Prop :=
  MeasurableSet D ∧
    (∀ t > 0, ∀ x y, p t x y = p t y x) ∧
    (∀ t > 0, ∀ x y, 0 ≤ p t x y) ∧
    Measurable (fun q : ℝ × E × E ↦ p q.1 q.2.1 q.2.2) ∧
    (∀ t > 0, ∀ x, IntegrableOn (fun y ↦ p t x y) D μ) ∧
    (∀ s > 0, ∀ t > 0, ∀ x y, IntegrableOn (fun z ↦ p s x z * p t z y) D μ) ∧
    (∀ s > 0, ∀ t > 0, ∀ x y, p (s + t) x y = ∫ z in D, p s x z * p t z y ∂μ) ∧
    (∀ t > 0, ∀ x, survivalProb p D t x μ ≤ 1) ∧
    (∀ t > 0, ∀ x y, (x ∉ D ∨ y ∉ D) → p t x y = 0)

/-- Definitional characterization of `IsSymmetricSubMarkovDensity`. -/
@[simp, grind =]
lemma isSymmetricSubMarkovDensity_iff (D : Set E) (p : ℝ → E → E → ℝ) (μ : Measure E) :
    IsSymmetricSubMarkovDensity D p μ ↔
      MeasurableSet D ∧
        (∀ t > 0, ∀ x y, p t x y = p t y x) ∧
        (∀ t > 0, ∀ x y, 0 ≤ p t x y) ∧
        Measurable (fun q : ℝ × E × E ↦ p q.1 q.2.1 q.2.2) ∧
        (∀ t > 0, ∀ x, IntegrableOn (fun y ↦ p t x y) D μ) ∧
        (∀ s > 0, ∀ t > 0, ∀ x y, IntegrableOn (fun z ↦ p s x z * p t z y) D μ) ∧
        (∀ s > 0, ∀ t > 0, ∀ x y, p (s + t) x y = ∫ z in D, p s x z * p t z y ∂μ) ∧
        (∀ t > 0, ∀ x, survivalProb p D t x μ ≤ 1) ∧
        (∀ t > 0, ∀ x y, (x ∉ D ∨ y ∉ D) → p t x y = 0) :=
  Iff.rfl

namespace IsSymmetricSubMarkovDensity

variable {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}

/-- Measurability of the domain $D$. -/
lemma measurableSet (hp : IsSymmetricSubMarkovDensity D p μ) : MeasurableSet D := hp.1

/-- Spatial symmetry $p(t, x, y) = p(t, y, x)$ for $t > 0$. -/
lemma symm (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x y : E) :
    p t x y = p t y x := hp.2.1 t ht x y

/-- Nonnegativity $0 \le p(t, x, y)$ for $t > 0$. -/
lemma nonneg (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x y : E) :
    0 ≤ p t x y := hp.2.2.1 t ht x y

/-- Joint measurability of $(t, x, y) \mapsto p(t, x, y)$. -/
lemma measurable (hp : IsSymmetricSubMarkovDensity D p μ) :
    Measurable (fun q : ℝ × E × E ↦ p q.1 q.2.1 q.2.2) := hp.2.2.2.1

/-- Integrability of $y \mapsto p(t, x, y)$ over $D$ for $t > 0$. -/
lemma integrableOn (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun y ↦ p t x y) D μ := hp.2.2.2.2.1 t ht x

/-- Integrability of $z \mapsto p(s, x, z) p(t, z, y)$ over $D$ for $s, t > 0$. -/
lemma integrableOn_mul (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : E) :
    IntegrableOn (fun z ↦ p s x z * p t z y) D μ := hp.2.2.2.2.2.1 s hs t ht x y

/-- Chapman–Kolmogorov semigroup identity on $D$ for $s, t > 0$. -/
lemma chapmanKolmogorov (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : E) :
    p (s + t) x y = ∫ z in D, p s x z * p t z y ∂μ := hp.2.2.2.2.2.2.1 s hs t ht x y

/-- Sub-Markov survival probability bound $\int_D p(t, x, y)\,\mu(\mathrm{d}y) \le 1$. -/
lemma survivalProb_le_one (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    survivalProb p D t x μ ≤ 1 := hp.2.2.2.2.2.2.2.1 t ht x

/-- Exterior vanishing $p(t, x, y) = 0$ whenever $x \notin D$ or $y \notin D$. -/
lemma eq_zero_of_notMem (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) {x y : E}
    (hxy : x ∉ D ∨ y ∉ D) : p t x y = 0 := hp.2.2.2.2.2.2.2.2 t ht x y hxy

/-- Because $p(t, x, y) = 0$ for $y \notin D$, integrability on $D$ upgrades to global integrability
with respect to $\mu$. -/
theorem integrable (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun y ↦ p t x y) μ := by
  have hind : D.indicator (fun y ↦ p t x y) = fun y ↦ p t x y := by
    ext y
    by_cases hy : y ∈ D
    · simp [hy]
    · simp [hy, hp.eq_zero_of_notMem ht (Or.inr hy)]
  rw [← hind]
  exact (integrable_indicator_iff hp.measurableSet).mpr (hp.integrableOn ht x)

/-- Integrability of $y \mapsto p(t, x, y)$ on any subset $A \subseteq E$. -/
theorem integrableOn_set (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E)
    (A : Set E) : IntegrableOn (fun y ↦ p t x y) A μ := (hp.integrable ht x).integrableOn

/-- Nonnegativity of survival probabilities for a symmetric sub-Markov transition density. -/
theorem survivalProb_nonneg (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    (x : E) : 0 ≤ survivalProb p D t x μ := integral_nonneg fun y ↦ hp.nonneg ht x y

/-- Nonnegativity of transition probabilities for a symmetric sub-Markov transition density. -/
theorem transitionProb_nonneg (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    (x : E) (A : Set E) : 0 ≤ transitionProb p t x A μ := integral_nonneg fun y ↦ hp.nonneg ht x y

/-- Set monotonicity of transition probabilities for a symmetric sub-Markov transition density. -/
theorem transitionProb_mono_set (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    (x : E) {A B : Set E} (hAB : A ⊆ B) :
    transitionProb p t x A μ ≤ transitionProb p t x B μ :=
  setIntegral_mono_set (hp.integrableOn_set ht x B) (ae_of_all _ fun y ↦ hp.nonneg ht x y)
    hAB.eventuallySubset

/-- Every transition probability is bounded above by the domain survival probability. -/
theorem transitionProb_le_survivalProb (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ}
    (ht : 0 < t) (x : E) (A : Set E) :
    transitionProb p t x A μ ≤ survivalProb p D t x μ := by
  have hsurv_univ : survivalProb p D t x μ = transitionProb p t x univ μ := by
    rw [survivalProb_apply, transitionProb_apply, setIntegral_univ,
      ← integral_indicator hp.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ D
    · simp [hy]
    · simp [hy, hp.eq_zero_of_notMem ht (Or.inr hy)]
  rw [hsurv_univ]
  exact hp.transitionProb_mono_set ht x (subset_univ A)

/-- Every transition probability of a symmetric sub-Markov transition density is at most $1$. -/
theorem transitionProb_le_one (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    (x : E) (A : Set E) : transitionProb p t x A μ ≤ 1 :=
  (hp.transitionProb_le_survivalProb ht x A).trans (hp.survivalProb_le_one ht x)

/-- Sub-Markov time contraction: adding a positive time increment cannot increase the survival
probability. -/
theorem survivalProb_add_le [SFinite μ] (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : E) :
    survivalProb p D (s + t) x μ ≤ survivalProb p D s x μ := by
  have hmeas_prod : Measurable (fun q : E × E ↦ ENNReal.ofReal (p s x q.1 * p t q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp <|
      (hp.measurable.comp ((measurable_const (a := s)).prodMk
        ((measurable_const (a := x)).prodMk measurable_fst))).mul
      (hp.measurable.comp ((measurable_const (a := t)).prodMk
        (measurable_fst.prodMk measurable_snd)))
  have h1 : ENNReal.ofReal (survivalProb p D (s + t) x μ) =
      ∫⁻ y in D, ∫⁻ z in D, ENNReal.ofReal (p s x z * p t z y) ∂μ ∂μ := by
    rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn (add_pos hs ht) x)
      (ae_of_all _ fun y ↦ hp.nonneg (add_pos hs ht) x y)]
    refine lintegral_congr fun y ↦ ?_
    rw [hp.chapmanKolmogorov hs ht x y,
      ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_mul hs ht x y)
        (ae_of_all _ fun z ↦ mul_nonneg (hp.nonneg hs x z) (hp.nonneg ht z y))]
  have h2 : ENNReal.ofReal (survivalProb p D (s + t) x μ) ≤
      ENNReal.ofReal (survivalProb p D s x μ) := by
    calc ENNReal.ofReal (survivalProb p D (s + t) x μ)
        = ∫⁻ y in D, ∫⁻ z in D, ENNReal.ofReal (p s x z * p t z y) ∂μ ∂μ := h1
      _ = ∫⁻ z in D, ∫⁻ y in D, ENNReal.ofReal (p s x z * p t z y) ∂μ ∂μ :=
          (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
      _ = ∫⁻ z in D, ENNReal.ofReal (p s x z) * (∫⁻ y in D, ENNReal.ofReal (p t z y) ∂μ) ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          simp_rw [ENNReal.ofReal_mul (hp.nonneg hs x z)]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hp.measurable.comp ((measurable_const (a := t)).prodMk
              ((measurable_const (a := z)).prodMk measurable_id))))
      _ = ∫⁻ z in D, ENNReal.ofReal (p s x z) * ENNReal.ofReal (survivalProb p D t z μ) ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht z)
            (ae_of_all _ fun y ↦ hp.nonneg ht z y)]
      _ ≤ ∫⁻ z in D, ENNReal.ofReal (p s x z) * 1 ∂μ := by
          refine lintegral_mono fun z ↦ mul_le_mul_right ?_ _
          exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht z)
      _ = ∫⁻ z in D, ENNReal.ofReal (p s x z) ∂μ := by simp_rw [mul_one]
      _ = ENNReal.ofReal (survivalProb p D s x μ) := by
          rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn hs x)
            (ae_of_all _ fun z ↦ hp.nonneg hs x z)]
  exact (ENNReal.ofReal_le_ofReal_iff (hp.survivalProb_nonneg hs x)).mp h2

/-- Survival probability $t \mapsto \mathrm{survivalProb}\,p\,D\,t\,x\,\mu$ is antitone on
$(0, \infty)$. -/
theorem survivalProb_antitone_time [SFinite μ] (hp : IsSymmetricSubMarkovDensity D p μ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : E) :
    survivalProb p D t x μ ≤ survivalProb p D s x μ := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [← add_sub_cancel s t]; exact hp.survivalProb_add_le hs (sub_pos.mpr hlt) x

private lemma memLp_two (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    MemLp (fun z ↦ p t x z) 2 (μ.restrict D) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ p t x z) (μ.restrict D) :=
    (hp.measurable.comp ((measurable_const (a := t)).prodMk
      ((measurable_const (a := x)).prodMk measurable_id))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hp.integrableOn_mul ht ht x x).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [hp.symm ht z x, sq]

private lemma diag_eq_integral_sq (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    (x : E) : p (2 * t) x x = ∫ z in D, p t x z ^ 2 ∂μ := by
  rw [two_mul, hp.chapmanKolmogorov ht ht x x]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [hp.symm ht z x, sq]

/-- Cauchy–Schwarz off-diagonal domination by geometric mean of on-diagonal transition densities:
$p(s + t, x, y)^2 \le p(2 s, x, x)\,p(2 t, y, y)$ for all $s, t > 0$ and $x, y \in E$. -/
theorem sq_le_diag_mul_diag (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : E) :
    p (s + t) x y ^ 2 ≤ p (2 * s) x x * p (2 * t) y y := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hp.memLp_two hs x) (hp.memLp_two ht y)
  have hck : p (s + t) x y = ∫ z in D, p s x z * p t y z ∂μ := by
    rw [hp.chapmanKolmogorov hs ht x y]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [hp.symm ht z y]
  rw [hck, hp.diag_eq_integral_sq hs x, hp.diag_eq_integral_sq ht y]; exact hcs

/-- Cauchy–Schwarz survival-to-diagonal bound on a finite-measure domain $D$:
$(\mathrm{survivalProb}\,p\,D\,t\,x\,\mu)^2 \le \mu(D)\,p(2 t, x, x)$ for all $t > 0$ and
$x \in E$. -/
theorem sq_survivalProb_le_measureReal_mul_diag (hp : IsSymmetricSubMarkovDensity D p μ)
    {t : ℝ} (ht : 0 < t) (hD : μ D ≠ ⊤) (x : E) :
    (survivalProb p D t x μ) ^ 2 ≤ μ.real D * p (2 * t) x x := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hD
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) (hp.memLp_two ht x)
  rw [hp.diag_eq_integral_sq ht x]
  simpa [survivalProb_apply, setIntegral_const] using hcs

end IsSymmetricSubMarkovDensity

/-- The identically zero kernel is a symmetric sub-Markov transition density on any measurable
domain $D$. -/
theorem isSymmetricSubMarkovDensity_zero {D : Set E} (hD : MeasurableSet D)
    (μ : Measure E := by volume_tac) : IsSymmetricSubMarkovDensity D 0 μ :=
  ⟨hD, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl, measurable_const,
    fun _ _ _ ↦ integrableOn_zero, fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ rfl⟩

/-- Domain-monotone family of symmetric sub-Markov transition densities indexed by a collection
$\mathcal{D}$ of measurable domains. -/
def IsKilledSubMarkovFamily (𝒟 : Set (Set E)) (pD : Set E → ℝ → E → E → ℝ)
    (μ : Measure E := by volume_tac) : Prop :=
  (∀ D ∈ 𝒟, IsSymmetricSubMarkovDensity D (pD D) μ) ∧
    (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ⊆ D₂ → ∀ t > 0, ∀ x y, pD D₁ t x y ≤ pD D₂ t x y)

/-- Definitional characterization of `IsKilledSubMarkovFamily`. -/
@[simp, grind =]
lemma isKilledSubMarkovFamily_iff (𝒟 : Set (Set E)) (pD : Set E → ℝ → E → E → ℝ) (μ : Measure E) :
    IsKilledSubMarkovFamily 𝒟 pD μ ↔
      (∀ D ∈ 𝒟, IsSymmetricSubMarkovDensity D (pD D) μ) ∧
        (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ⊆ D₂ → ∀ t > 0, ∀ x y, pD D₁ t x y ≤ pD D₂ t x y) := Iff.rfl

namespace IsKilledSubMarkovFamily

variable {𝒟 : Set (Set E)} {pD : Set E → ℝ → E → E → ℝ} {μ : Measure E}

/-- Each domain $D \in \mathcal{D}$ carries a symmetric sub-Markov transition density $p_D$. -/
lemma isSymmetricSubMarkovDensity (h : IsKilledSubMarkovFamily 𝒟 pD μ) {D : Set E} (hD : D ∈ 𝒟) :
    IsSymmetricSubMarkovDensity D (pD D) μ := h.1 D hD

/-- Domain monotonicity $p_{D_1}(t, x, y) \le p_{D_2}(t, x, y)$ for $D_1 \subseteq D_2$. -/
lemma le_of_subset (h : IsKilledSubMarkovFamily 𝒟 pD μ) {D₁ D₂ : Set E} (hD₁ : D₁ ∈ 𝒟)
    (hD₂ : D₂ ∈ 𝒟) (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x y : E) :
    pD D₁ t x y ≤ pD D₂ t x y := h.2 D₁ hD₁ D₂ hD₂ hsub t ht x y

/-- Domain monotonicity of transition probabilities for a killed sub-Markov family. -/
theorem transitionProb_mono_domain (h : IsKilledSubMarkovFamily 𝒟 pD μ) {D₁ D₂ : Set E}
    (hD₁ : D₁ ∈ 𝒟) (hD₂ : D₂ ∈ 𝒟) (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x : E) (A : Set E) :
    transitionProb (pD D₁) t x A μ ≤ transitionProb (pD D₂) t x A μ :=
  integral_mono ((h.isSymmetricSubMarkovDensity hD₁).integrableOn_set ht x A)
    ((h.isSymmetricSubMarkovDensity hD₂).integrableOn_set ht x A)
    (fun y ↦ h.le_of_subset hD₁ hD₂ hsub ht x y)

/-- Domain monotonicity of survival probabilities for a killed sub-Markov family. -/
theorem survivalProb_mono_domain (h : IsKilledSubMarkovFamily 𝒟 pD μ) {D₁ D₂ : Set E}
    (hD₁ : D₁ ∈ 𝒟) (hD₂ : D₂ ∈ 𝒟) (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x : E) :
    survivalProb (pD D₁) D₁ t x μ ≤ survivalProb (pD D₂) D₂ t x μ :=
  (h.transitionProb_mono_domain hD₁ hD₂ hsub ht x D₁).trans
    ((h.isSymmetricSubMarkovDensity hD₂).transitionProb_mono_set ht x hsub)

end IsKilledSubMarkovFamily

end SymmetricSubMarkovDensity

/-! ### Conservative Killed Heat-Kernel Family on Euclidean Space -/

section ConservativeKilledHeatKernelFamily

/-- Specification that $p$ and $(p_D)_{D \subseteq \mathbb{R}^d}$ form a conservative open-domain
killed heat-kernel family on $\mathbb{R}^d$ ($d \ge 1$): $(p_D)_{D \text{ open}}$ is a
domain-monotone symmetric sub-Markov transition density family with respect to Lebesgue measure,
$p_{\mathbb{R}^d} = p$ is conservative ($\int_{\mathbb{R}^d} p(t, x, y)\,dy = 1$ for $t > 0$),
$p_D$ vanishes for non-open $D$ and nonpositive times $t \le 0$, and $(t, x, y) \mapsto
p_D(t, x, y)$ is jointly continuous on $(0, \infty) \times D \times D$ for every open $D$. -/
def IsConservativeKilledHeatKernelFamily {d : ℕ}
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ d ∧
    IsKilledSubMarkovFamily {D : Set (EuclideanSpace ℝ (Fin d)) | IsOpen D} pD volume ∧
    pD Set.univ = p ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin d)), ¬ IsOpen D → pD D = 0) ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin d)), ∀ t ≤ 0, ∀ x y, pD D t x y = 0) ∧
    (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), survivalProb p Set.univ t x volume = 1) ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)))

/-- Definitional characterization of `IsConservativeKilledHeatKernelFamily`. -/
@[simp, grind =]
lemma isConservativeKilledHeatKernelFamily_iff {d : ℕ}
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConservativeKilledHeatKernelFamily p pD ↔
      1 ≤ d ∧
        IsKilledSubMarkovFamily {D : Set (EuclideanSpace ℝ (Fin d)) | IsOpen D} pD volume ∧
        pD Set.univ = p ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), ¬ IsOpen D → pD D = 0) ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), ∀ t ≤ 0, ∀ x y, pD D t x y = 0) ∧
        (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), survivalProb p Set.univ t x volume = 1) ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
          ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D))) :=
  Iff.rfl

namespace IsConservativeKilledHeatKernelFamily

variable {d : ℕ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Ambient Euclidean dimension satisfies $1 \le d$. -/
lemma one_le_dim (h : IsConservativeKilledHeatKernelFamily p pD) : 1 ≤ d := h.1

/-- The open-domain family $(p_D)$ is a killed sub-Markov family with respect to `volume`. -/
lemma isKilledSubMarkovFamily (h : IsConservativeKilledHeatKernelFamily p pD) :
    IsKilledSubMarkovFamily {D : Set (EuclideanSpace ℝ (Fin d)) | IsOpen D} pD volume := h.2.1

/-- On the whole space $\mathbb{R}^d$, $p_{\mathbb{R}^d}$ equals $p$. -/
lemma pD_univ (h : IsConservativeKilledHeatKernelFamily p pD) : pD Set.univ = p := h.2.2.1

/-- $p_D$ vanishes identically whenever $D$ is not open. -/
lemma eq_zero_of_not_isOpen (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : ¬ IsOpen D) : pD D = 0 := h.2.2.2.1 D hD

/-- $p_D(t, x, y) = 0$ whenever $t \le 0$. -/
lemma eq_zero_of_nonpos (h : IsConservativeKilledHeatKernelFamily p pD)
    (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) : pD D t x y = 0 := h.2.2.2.2.1 D t ht x y

/-- Conservativeness: $\int_{\mathbb{R}^d} p(t, x, y)\,\mathrm{d}y = 1$ for $t > 0$. -/
lemma conservative (h : IsConservativeKilledHeatKernelFamily p pD) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : survivalProb p Set.univ t x volume = 1 :=
  h.2.2.2.2.2.1 t ht x

/-- Joint continuity of $(t, x, y) \mapsto p_D(t, x, y)$ on $(0, \infty) \times D \times D$. -/
lemma continuousOn (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)) := h.2.2.2.2.2.2 D hD

/-- Every open set $D \subseteq \mathbb{R}^d$ carries a symmetric sub-Markov transition density
$p_D$. -/
theorem isSymmetricSubMarkovDensity (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    IsSymmetricSubMarkovDensity D (pD D) volume :=
  h.isKilledSubMarkovFamily.isSymmetricSubMarkovDensity hD

/-- The ambient transition density $p$ is a symmetric sub-Markov transition density on
$\mathbb{R}^d$. -/
theorem isSymmetricSubMarkovDensity_ambient (h : IsConservativeKilledHeatKernelFamily p pD) :
    IsSymmetricSubMarkovDensity Set.univ p volume := by
  rw [← h.pD_univ]; exact h.isSymmetricSubMarkovDensity isOpen_univ

/-- Domain monotonicity $p_{D_1}(t, x, y) \le p_{D_2}(t, x, y)$ for open sets $D_1 \subseteq D_2$
and $t > 0$. -/
theorem le_of_subset (h : IsConservativeKilledHeatKernelFamily p pD)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    pD D₁ t x y ≤ pD D₂ t x y :=
  h.isKilledSubMarkovFamily.le_of_subset hD₁ hD₂ hsub ht x y

/-- Ambient domination $p_D(t, x, y) \le p(t, x, y)$ for every open $D \subseteq \mathbb{R}^d$ and
$t > 0$. -/
theorem le_ambient (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : pD D t x y ≤ p t x y := by
  rw [← h.pD_univ]; exact h.le_of_subset hD isOpen_univ (subset_univ D) ht x y

/-- Joint spatial continuity of $(x, y) \mapsto p_D(t, x, y)$ on $D \times D$ for open $D$ and
$t > 0$. -/
theorem continuousOn_space (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t q.1 q.2) (D ×ˢ D) :=
  (h.continuousOn hD).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hq ↦ ⟨ht, hq⟩)

/-- Time-slice continuity of $t \mapsto p_D(t, x, y)$ on $(0, \infty)$ for open $D$ and
$x, y \in D$. -/
theorem continuousOn_time (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) :
    ContinuousOn (fun t : ℝ ↦ pD D t x y) (Ioi 0) :=
  (h.continuousOn hD).comp (continuous_id.prodMk (continuous_const (y := (x, y)))).continuousOn
    (fun _ ht ↦ ⟨ht, hx, hy⟩)

/-- Time integrability of $t \mapsto p_D(t, x, y)$ on $(0, \infty)$ inherited from ambient time
integrability of $t \mapsto p(t, x, y)$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_of_ambient (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    IntegrableOn (fun t ↦ pD D t x y) (Ioi 0) volume := by
  have hpD := h.isSymmetricSubMarkovDensity hD
  have hmeas : Measurable (fun t : ℝ ↦ pD D t x y) :=
    hpD.measurable.comp (measurable_id.prodMk (measurable_const (a := (x, y))))
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (hpD.nonneg ht x y)]
  exact h.le_ambient hD ht x y

/-- Domain monotonicity $G_{D_1}(x, y) \le G_{D_2}(x, y)$ of Green functions across open domains
$D_1 \subseteq D_2$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_mono_domain (h : IsConservativeKilledHeatKernelFamily p pD)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D₁) x y ≤ greenFunction (pD D₂) x y :=
  setIntegral_mono_on (h.integrableOn_Ioi_of_ambient hD₁ hint)
    (h.integrableOn_Ioi_of_ambient hD₂ hint) measurableSet_Ioi
    (fun _ ht ↦ h.le_of_subset hD₁ hD₂ hsub ht x y)

/-- Ambient Green-function domination $G_D(x, y) \le G(x, y)$ for every open $D \subseteq
\mathbb{R}^d$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_le_ambient (h : IsConservativeKilledHeatKernelFamily p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D) x y ≤ greenFunction p x y := by
  simpa only [h.pD_univ] using h.greenFunction_mono_domain hD isOpen_univ (subset_univ D) hint

end IsConservativeKilledHeatKernelFamily

/-- Standard Brownian (Gaussian) whole-space transition density on $\mathbb{R}^d$,
$p(t, x, y) = (2\pi t)^{-d/2}\exp(-\|x - y\|^2 / (2 t))$ for $t > 0$ and $0$ for $t \le 0$,
realized directly via `TauCeti.heatKernel (t / 2) (x - y)`. -/
noncomputable def gaussianWholeSpaceKernel {d : ℕ} (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then TauCeti.heatKernel (t / 2) (x - y) else 0

/-- Canonical open-domain killed family on $\mathbb{R}^d$ agreeing with `gaussianWholeSpaceKernel`
on `Set.univ` and vanishing on proper subsets. -/
noncomputable def gaussianKilledFamily {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if D = Set.univ then gaussianWholeSpaceKernel t x y else 0

/-- Positive-time evaluation of `gaussianWholeSpaceKernel` via `TauCeti.heatKernel`. -/
lemma gaussianWholeSpaceKernel_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y = TauCeti.heatKernel (t / 2) (x - y) := by
  simp only [gaussianWholeSpaceKernel, ht, ↓reduceIte]

/-- For $t \le 0$, `gaussianWholeSpaceKernel` vanishes identically. -/
lemma gaussianWholeSpaceKernel_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) : gaussianWholeSpaceKernel t x y = 0 := by
  simp only [gaussianWholeSpaceKernel, not_lt.mpr ht, ↓reduceIte]

/-- At $t = 0$, `gaussianWholeSpaceKernel` vanishes identically. -/
@[simp] lemma gaussianWholeSpaceKernel_zero {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel 0 x y = 0 := gaussianWholeSpaceKernel_of_nonpos le_rfl x y

/-- Spatial symmetry of `gaussianWholeSpaceKernel`. -/
lemma gaussianWholeSpaceKernel_symm {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y = gaussianWholeSpaceKernel t y x := by
  by_cases ht : 0 < t
  · rw [gaussianWholeSpaceKernel_of_pos ht, gaussianWholeSpaceKernel_of_pos ht,
      ← TauCeti.heatKernel_neg, neg_sub]
  · rw [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht),
      gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht)]

/-- Nonnegativity of `gaussianWholeSpaceKernel`. -/
lemma gaussianWholeSpaceKernel_nonneg {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianWholeSpaceKernel t x y := by
  by_cases ht : 0 < t
  · rw [gaussianWholeSpaceKernel_of_pos ht]; exact (TauCeti.heatKernel_pos (half_pos ht) _).le
  · rw [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht)]

/-- Strict positivity of `gaussianWholeSpaceKernel` for $t > 0$. -/
lemma gaussianWholeSpaceKernel_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < gaussianWholeSpaceKernel t x y := by
  rw [gaussianWholeSpaceKernel_of_pos ht]; exact TauCeti.heatKernel_pos (half_pos ht) (x - y)

/-- Pointwise on-diagonal domination $p(t, x, y) \le p(t, x, x)$ for `gaussianWholeSpaceKernel`. -/
theorem gaussianWholeSpaceKernel_le_onDiag {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y ≤ gaussianWholeSpaceKernel t x x := by
  by_cases ht : 0 < t
  · rw [gaussianWholeSpaceKernel_of_pos ht, gaussianWholeSpaceKernel_of_pos ht, sub_self]
    have hdiag : TauCeti.heatKernel (t / 2) (0 : EuclideanSpace ℝ (Fin d)) =
        (4 * Real.pi * (t / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
      simp [TauCeti.heatKernel_apply]
    rw [hdiag]; exact TauCeti.heatKernel_le (half_pos ht) (x - y)
  · rw [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht),
      gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht)]

/-- Translation invariance of `gaussianWholeSpaceKernel`. -/
theorem gaussianWholeSpaceKernel_translate {d : ℕ} (t : ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t (x + z) (y + z) = gaussianWholeSpaceKernel t x y := by
  simp only [gaussianWholeSpaceKernel, add_sub_add_right_eq_sub]

/-- Orthogonal invariance of `gaussianWholeSpaceKernel` under linear isometry equivalences. -/
theorem gaussianWholeSpaceKernel_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t (U x) (U y) = gaussianWholeSpaceKernel t x y := by
  by_cases ht : 0 < t
  · simp only [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, ← map_sub, U.norm_map]
  · simp only [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht)]

/-- Total mass one (conservativeness) of `gaussianWholeSpaceKernel` at every positive time $t > 0$
and every dimension $d \in \mathbb{N}$. -/
theorem integral_gaussianWholeSpaceKernel_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ y, gaussianWholeSpaceKernel t x y = 1 := by
  have hfn : (fun y ↦ gaussianWholeSpaceKernel t x y) =
      fun y ↦ TauCeti.heatKernel (t / 2) (y - x) := by
    ext y; rw [gaussianWholeSpaceKernel_of_pos ht, ← TauCeti.heatKernel_neg, neg_sub]
  rw [hfn, integral_sub_right_eq_self (TauCeti.heatKernel (t / 2)) x]
  exact TauCeti.integral_heatKernel (half_pos ht)

/-- Chapman–Kolmogorov semigroup identity for `gaussianWholeSpaceKernel` in every dimension
$d \in \mathbb{N}$. -/
theorem chapmanKolmogorov_gaussianWholeSpaceKernel {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel (s + t) x y =
      ∫ z, gaussianWholeSpaceKernel s x z * gaussianWholeSpaceKernel t z y := by
  have hconv := congr_fun
    (TauCeti.heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin d))
      (half_pos hs) (half_pos ht)) (x - y)
  rw [convolution_def] at hconv
  have hsub := integral_sub_left_eq_self
    (fun u ↦ TauCeti.heatKernel (s / 2) u * TauCeti.heatKernel (t / 2) ((x - y) - u)) volume x
  have hstep : (∫ z, gaussianWholeSpaceKernel s x z * gaussianWholeSpaceKernel t z y) =
      ∫ u, TauCeti.heatKernel (s / 2) u * TauCeti.heatKernel (t / 2) ((x - y) - u) := by
    rw [← hsub]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [gaussianWholeSpaceKernel_of_pos hs, gaussianWholeSpaceKernel_of_pos ht,
      show (x - y) - (x - z) = z - y by abel]
  rw [hstep, gaussianWholeSpaceKernel_of_pos (add_pos hs ht), add_div, ← hconv]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- On `Set.univ`, `gaussianKilledFamily` equals `gaussianWholeSpaceKernel`. -/
@[simp] lemma gaussianKilledFamily_univ {d : ℕ} :
    gaussianKilledFamily (d := d) Set.univ = gaussianWholeSpaceKernel := by
  ext t x y; simp [gaussianKilledFamily]

/-- On any proper subset of $\mathbb{R}^d$, `gaussianKilledFamily` vanishes identically. -/
lemma gaussianKilledFamily_of_ne_univ {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D ≠ Set.univ) : gaussianKilledFamily D = 0 := by
  ext t x y; simp [gaussianKilledFamily, hD]

/-- On the empty set, `gaussianKilledFamily` vanishes identically. -/
@[simp] lemma gaussianKilledFamily_empty {d : ℕ} : gaussianKilledFamily (d := d) ∅ = 0 :=
  gaussianKilledFamily_of_ne_univ fun h ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
      h.symm ▸ mem_univ 0
    exact notMem_empty 0 h0

/-- At $t = 0$, `gaussianKilledFamily` vanishes identically. -/
@[simp] lemma gaussianKilledFamily_zero {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : gaussianKilledFamily D 0 x y = 0 := by
  by_cases hD : D = Set.univ
  · rw [hD, gaussianKilledFamily_univ, gaussianWholeSpaceKernel_zero]
  · rw [gaussianKilledFamily_of_ne_univ hD]; rfl

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by simpa using congr_arg Norm.norm h⟩⟩

/-- `gaussianWholeSpaceKernel` and `gaussianKilledFamily` form an unconditional `Nontrivial`
realization of `IsConservativeKilledHeatKernelFamily` on $\mathbb{R}^d$ for every $d \ge 1$. -/
theorem isConservativeKilledHeatKernelFamily_gaussian {d : ℕ} (hd : 1 ≤ d) :
    IsConservativeKilledHeatKernelFamily
      (gaussianWholeSpaceKernel (d := d)) (gaussianKilledFamily (d := d)) := by
  have hmeas_amb : Measurable (fun q :
      ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) := by
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    simp_rw [TauCeti.heatKernel_apply]; fun_prop
  have hsym_univ :
      IsSymmetricSubMarkovDensity Set.univ (gaussianWholeSpaceKernel (d := d)) volume := by
    refine ⟨MeasurableSet.univ, fun t _ x y ↦ gaussianWholeSpaceKernel_symm t x y,
      fun t _ x y ↦ gaussianWholeSpaceKernel_nonneg t x y, hmeas_amb, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x; rw [integrableOn_univ]
      exact Integrable.of_integral_ne_zero
        (by rw [integral_gaussianWholeSpaceKernel_eq_one ht x]; exact one_ne_zero)
    · intro s hs t ht x y; rw [integrableOn_univ]
      exact Integrable.of_integral_ne_zero <| by
        rw [← chapmanKolmogorov_gaussianWholeSpaceKernel hs ht x y]
        exact (gaussianWholeSpaceKernel_pos (add_pos hs ht) x y).ne'
    · intro s hs t ht x y; rw [setIntegral_univ]
      exact chapmanKolmogorov_gaussianWholeSpaceKernel hs ht x y
    · intro t ht x
      rw [survivalProb_apply, setIntegral_univ, integral_gaussianWholeSpaceKernel_eq_one ht x]
    · intro _ _ _ _ h; rcases h with h | h <;> exact (h (mem_univ _)).elim
  refine ⟨hd, ⟨?_, ?_⟩, gaussianKilledFamily_univ,
    fun D hD ↦ gaussianKilledFamily_of_ne_univ (fun heq ↦ hD (heq ▸ isOpen_univ)),
    ?_, ?_, ?_⟩
  · intro D hD
    by_cases hDu : D = Set.univ
    · rwa [hDu, gaussianKilledFamily_univ]
    · rw [gaussianKilledFamily_of_ne_univ hDu]
      exact isSymmetricSubMarkovDensity_zero hD.out.measurableSet volume
  · intro D₁ _ D₂ _ hsub t _ x y
    by_cases hD₁ : D₁ = Set.univ
    · have hD₂ : D₂ = Set.univ := univ_subset_iff.mp (hD₁ ▸ hsub); simp [hD₁, hD₂]
    · rw [gaussianKilledFamily_of_ne_univ hD₁]
      by_cases hD₂ : D₂ = Set.univ
      · rw [hD₂, gaussianKilledFamily_univ]; exact gaussianWholeSpaceKernel_nonneg t x y
      · rw [gaussianKilledFamily_of_ne_univ hD₂]
  · intro D t ht x y
    by_cases hD : D = Set.univ
    · rw [hD, gaussianKilledFamily_univ, gaussianWholeSpaceKernel_of_nonpos ht]
    · rw [gaussianKilledFamily_of_ne_univ hD]; rfl
  · intro t ht x; rw [survivalProb_apply, setIntegral_univ]
    exact integral_gaussianWholeSpaceKernel_eq_one ht x
  · intro D _
    by_cases hDu : D = Set.univ
    · subst hDu
      have hcont : ContinuousOn (fun q :
          ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.heatKernel (q.1 / 2) (q.2.1 - q.2.2)) (Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) := by
        simp_rw [TauCeti.heatKernel_apply]
        refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_
          have ht0 : 0 < q.1 := hq.1; positivity
        · refine Real.continuous_exp.comp_continuousOn ?_
          refine ContinuousOn.div ?_ (by fun_prop) fun q hq ↦ ?_
          · exact (((continuous_fst.comp continuous_snd).sub
              (continuous_snd.comp continuous_snd)).norm.pow 2).neg.continuousOn
          · have ht0 : 0 < q.1 := hq.1; positivity
      refine hcont.congr fun q hq ↦ ?_
      rw [gaussianKilledFamily_univ, gaussianWholeSpaceKernel_of_pos hq.1]
    · have hzero : (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gaussianKilledFamily D q.1 q.2.1 q.2.2) = fun _ ↦ 0 := by
        ext q; rw [gaussianKilledFamily_of_ne_univ hDu]; rfl
      rw [hzero]; exact continuousOn_const

/-- Explicit `Nontrivial` positive realization of `IsConservativeKilledHeatKernelFamily` with
strictly positive ambient transition density on $\mathbb{R}^d$ for every $d \ge 1$. -/
theorem exists_isConservativeKilledHeatKernelFamily {d : ℕ} (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t > 0, ∀ x y, 0 < p t x y) ∧ IsConservativeKilledHeatKernelFamily p pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, gaussianWholeSpaceKernel, gaussianKilledFamily,
    fun _ ht x y ↦ gaussianWholeSpaceKernel_pos ht x y,
    isConservativeKilledHeatKernelFamily_gaussian hd⟩

/-- Non-tautology witness: the identically zero family violates conservativeness in
`IsConservativeKilledHeatKernelFamily`. -/
theorem not_isConservativeKilledHeatKernelFamily_zero (d : ℕ) :
    ¬ IsConservativeKilledHeatKernelFamily
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro h; have hcons := h.conservative one_pos 0; simp at hcons

/-- Explicit `Nontrivial` negative witness for `IsConservativeKilledHeatKernelFamily`. -/
theorem exists_not_isConservativeKilledHeatKernelFamily {d : ℕ} (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ IsConservativeKilledHeatKernelFamily p pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, 0, 0, not_isConservativeKilledHeatKernelFamily_zero d⟩

end ConservativeKilledHeatKernelFamily

/-! ### Ikeda–Watanabe, Green–Balayage, and Parabolic Harnack Predicates -/

section PotentialPredicates

variable {E : Type*} [MeasurableSpace E]

/-- Ikeda–Watanabe single-jump Lévy-system lower bound from an inner domain $U$ across a jump
kernel $J$ into a landing set $V' \subseteq V$ inside a larger domain with density $p_D$. -/
def SatisfiesIkedaWatanabeLowerBound (pU pD : ℝ → E → E → ℝ) (J : E → E → ℝ)
    (U V' V : Set E) (μ : Measure E := by volume_tac) : Prop :=
  ∀ t > 0, ∀ x ∈ U,
    ∫ s in Ioo 0 t,
      ∫ z in U, pU s x z * (∫ w in V', J z w * transitionProb pD (t - s) w V μ ∂μ) ∂μ ≤
      transitionProb pD t x V μ

/-- Definitional characterization of `SatisfiesIkedaWatanabeLowerBound`. -/
@[simp, grind =]
lemma satisfiesIkedaWatanabeLowerBound_iff (pU pD : ℝ → E → E → ℝ) (J : E → E → ℝ)
    (U V' V : Set E) (μ : Measure E) :
    SatisfiesIkedaWatanabeLowerBound pU pD J U V' V μ ↔
      ∀ t > 0, ∀ x ∈ U,
        ∫ s in Ioo 0 t,
          ∫ z in U, pU s x z * (∫ w in V', J z w * transitionProb pD (t - s) w V μ ∂μ) ∂μ ≤
          transitionProb pD t x V μ :=
  Iff.rfl

/-- Constant-bound extraction from `SatisfiesIkedaWatanabeLowerBound`: uniform lower bounds
$c_s$ on survival in $U$, $c_J$ on the jump kernel $J$ across $U \times V'$ (with finite upper bound
$M_J$), and $c_v$ on post-jump transition into $V$ yield
$t \, c_s \, c_J \, c_v \, \mu(V') \le \mathrm{transitionProb}\,p_D\,t\,x\,V\,\mu$. -/
theorem SatisfiesIkedaWatanabeLowerBound.lower_of_const_bounds {μ : Measure E} [SFinite μ]
    {pU pD : ℝ → E → E → ℝ} {J : E → E → ℝ} {U D V' V : Set E}
    (hIW : SatisfiesIkedaWatanabeLowerBound pU pD J U V' V μ)
    (hpU : IsSymmetricSubMarkovDensity U pU μ)
    (hpD : IsSymmetricSubMarkovDensity D pD μ)
    (hV' : MeasurableSet V') (hV'fin : μ V' ≠ ⊤)
    (hJ_meas : Measurable (Function.uncurry J))
    {t c_s c_J c_v M_J : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ U)
    (hcs : 0 ≤ c_s) (hcJ : 0 ≤ c_J) (hcv : 0 ≤ c_v)
    (hJ : ∀ z ∈ U, ∀ w ∈ V', c_J ≤ J z w ∧ J z w ≤ M_J)
    (hsurv : ∀ s ∈ Ioo 0 t, c_s ≤ survivalProb pU U s x μ)
    (htrans : ∀ s ∈ Ioo 0 t, ∀ w ∈ V', c_v ≤ transitionProb pD (t - s) w V μ) :
    t * c_s * c_J * c_v * μ.real V' ≤ transitionProb pD t x V μ := by
  have : IsFiniteMeasure (μ.restrict V') := isFiniteMeasure_restrict.mpr hV'fin
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  set M : ℝ := max M_J 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let g : ℝ → E → ℝ := fun s z ↦ ∫ w in V', J z w * transitionProb pD (t - s) w V μ ∂μ
  let h : ℝ → ℝ := fun s ↦ ∫ z in U, pU s x z * g s z ∂μ
  have htrans_sm : StronglyMeasurable (fun sw : ℝ × E ↦ transitionProb pD (t - sw.1) sw.2 V μ) := by
    have hcore : StronglyMeasurable (fun q : (ℝ × E) × E ↦ pD (t - q.1.1) q.1.2 q.2) :=
      (hpD.measurable.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    simpa only [transitionProb_apply] using hcore.integral_prod_right' (ν := μ.restrict V)
  have hg_sm : StronglyMeasurable (fun sz : ℝ × E ↦ g sz.1 sz.2) := by
    have hcore : StronglyMeasurable (fun q : (ℝ × E) × E ↦
        J q.1.2 q.2 * transitionProb pD (t - q.1.1) q.2 V μ) :=
      (hJ_meas.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable.mul
        (htrans_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hcore.integral_prod_right' (ν := μ.restrict V')
  have hh_sm : StronglyMeasurable h :=
    ((hpU.measurable.comp (measurable_fst.prodMk
      ((measurable_const (a := x)).prodMk measurable_snd))).stronglyMeasurable.mul
      hg_sm).integral_prod_right' (ν := μ.restrict U)
  have hg_bounds : ∀ s ∈ Ioo 0 t, ∀ z ∈ U,
      c_J * c_v * μ.real V' ≤ g s z ∧ g s z ≤ M * μ.real V' := by
    intro s hs z hz
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hw_sm : AEStronglyMeasurable (fun w ↦ J z w * transitionProb pD (t - s) w V μ)
        (μ.restrict V') :=
      ((hJ_meas.comp ((measurable_const (a := z)).prodMk measurable_id)).stronglyMeasurable.mul
        (htrans_sm.comp_measurable
          ((measurable_const (a := s)).prodMk measurable_id))).aestronglyMeasurable
    have hw_int : IntegrableOn (fun w ↦ J z w * transitionProb pD (t - s) w V μ) V' μ := by
      refine (integrableOn_const hV'fin (C := M)).mono' hw_sm ?_
      filter_upwards [ae_restrict_mem hV'] with w hw
      have hJnn : 0 ≤ J z w := hcJ.trans (hJ z hz w hw).1
      rw [Real.norm_of_nonneg (mul_nonneg hJnn (hpD.transitionProb_nonneg hts w V))]
      exact (mul_le_of_le_one_right hJnn (hpD.transitionProb_le_one hts w V)).trans
        ((hJ z hz w hw).2.trans (le_max_left _ _))
    refine ⟨?_, ?_⟩
    · have hlo := setIntegral_mono_on (integrableOn_const hV'fin) hw_int hV' fun w hw ↦
        mul_le_mul (hJ z hz w hw).1 (htrans s hs w hw) hcv (hcJ.trans (hJ z hz w hw).1)
      simpa only [setIntegral_const, smul_eq_mul, mul_comm (μ.real V')] using hlo
    · have hhi := setIntegral_mono_on hw_int (integrableOn_const hV'fin (C := M)) hV' fun w hw ↦
        (mul_le_of_le_one_right (hcJ.trans (hJ z hz w hw).1)
          (hpD.transitionProb_le_one hts w V)).trans ((hJ z hz w hw).2.trans (le_max_left _ _))
      simpa only [setIntegral_const, smul_eq_mul, mul_comm (μ.real V')] using hhi
  have hh_bounds : ∀ s ∈ Ioo 0 t,
      c_s * (c_J * c_v * μ.real V') ≤ h s ∧ h s ≤ M * μ.real V' := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hz_sm : AEStronglyMeasurable (fun z ↦ pU s x z * g s z) (μ.restrict U) :=
      ((hpU.measurable.comp ((measurable_const (a := s)).prodMk
        ((measurable_const (a := x)).prodMk measurable_id))).stronglyMeasurable.mul
        (hg_sm.comp_measurable
          ((measurable_const (a := s)).prodMk measurable_id))).aestronglyMeasurable
    have hz_int : IntegrableOn (fun z ↦ pU s x z * g s z) U μ := by
      refine ((hpU.integrableOn hs0 x).mul_const (M * μ.real V')).mono' hz_sm ?_
      filter_upwards [ae_restrict_mem hpU.measurableSet] with z hz
      have hgb := hg_bounds s hs z hz
      have hg0 : 0 ≤ g s z := (mul_nonneg (mul_nonneg hcJ hcv) measureReal_nonneg).trans hgb.1
      rw [Real.norm_of_nonneg (mul_nonneg (hpU.nonneg hs0 x z) hg0)]
      exact mul_le_mul_of_nonneg_left hgb.2 (hpU.nonneg hs0 x z)
    refine ⟨?_, ?_⟩
    · have h1 : c_s * (c_J * c_v * μ.real V') ≤
          survivalProb pU U s x μ * (c_J * c_v * μ.real V') :=
        mul_le_mul_of_nonneg_right (hsurv s hs)
          (mul_nonneg (mul_nonneg hcJ hcv) measureReal_nonneg)
      have h2 := setIntegral_mono_on ((hpU.integrableOn hs0 x).mul_const _) hz_int hpU.measurableSet
        fun z hz ↦ mul_le_mul_of_nonneg_left (hg_bounds s hs z hz).1 (hpU.nonneg hs0 x z)
      rw [integral_mul_const] at h2
      exact h1.trans h2
    · have h2 := setIntegral_mono_on hz_int ((hpU.integrableOn hs0 x).mul_const _) hpU.measurableSet
        fun z hz ↦ mul_le_mul_of_nonneg_left (hg_bounds s hs z hz).2 (hpU.nonneg hs0 x z)
      rw [integral_mul_const] at h2
      exact h2.trans (mul_le_of_le_one_left (mul_nonneg hM0 measureReal_nonneg)
        (hpU.survivalProb_le_one hs0 x))
  have hh_int : IntegrableOn h (Ioo 0 t) volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := M * μ.real V')).mono'
      hh_sm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hhb := hh_bounds s hs
    have hh0 : 0 ≤ h s :=
      (mul_nonneg hcs (mul_nonneg (mul_nonneg hcJ hcv) measureReal_nonneg)).trans hhb.1
    rw [Real.norm_of_nonneg hh0]
    exact hhb.2
  have houter := setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hh_int
    measurableSet_Ioo fun s hs ↦ (hh_bounds s hs).1
  have hvol : ∫ _ in Ioo (0 : ℝ) t, c_s * (c_J * c_v * μ.real V') =
      t * c_s * c_J * c_v * μ.real V' := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le ht.le, sub_zero, smul_eq_mul]
    ring
  exact (hvol ▸ houter).trans (hIW t ht x hx)

section GreenBalayage

variable [TopologicalSpace E]

/-- Green-potential balayage kernel $\nu : E \to \mathcal{M}(E)$ onto an obstacle set
$K \subseteq E$ for a Green function $G : E \to E \to \mathbb{R}$: each $\nu(x)$ is a
sub-probability measure supported on $K$ whose $G$-potential is dominated by $G$ off the diagonal
($x \ne y$) and reproduces $G$ for every interior point $x \in \mathrm{int} K$ with
$x \ne y$. -/
def IsGreenBalayageKernel (G : E → E → ℝ) (K : Set E) (ν : E → Measure E) : Prop :=
  (∀ x, (ν x) Set.univ ≤ 1) ∧
    (∀ x, (ν x) Kᶜ = 0) ∧
    (∀ x y, x ≠ y → ∫ z in K, G x z ∂(ν y) ≤ G x y) ∧
    (∀ x ∈ interior K, ∀ y, x ≠ y → ∫ z in K, G x z ∂(ν y) = G x y)

/-- Definitional characterization of `IsGreenBalayageKernel`. -/
@[simp, grind =]
lemma isGreenBalayageKernel_iff (G : E → E → ℝ) (K : Set E) (ν : E → Measure E) :
    IsGreenBalayageKernel G K ν ↔
      (∀ x, (ν x) Set.univ ≤ 1) ∧
        (∀ x, (ν x) Kᶜ = 0) ∧
        (∀ x y, x ≠ y → ∫ z in K, G x z ∂(ν y) ≤ G x y) ∧
        (∀ x ∈ interior K, ∀ y, x ≠ y → ∫ z in K, G x z ∂(ν y) = G x y) :=
  Iff.rfl

namespace IsGreenBalayageKernel

variable {G : E → E → ℝ} {K : Set E} {ν : E → Measure E}

/-- Sub-probability total mass bound $\nu(x)(E) \le 1$. -/
lemma measure_univ_le_one (h : IsGreenBalayageKernel G K ν) (x : E) : (ν x) Set.univ ≤ 1 := h.1 x

/-- Support condition $\nu(x)(K^c) = 0$. -/
lemma measure_compl_eq_zero (h : IsGreenBalayageKernel G K ν) (x : E) : (ν x) Kᶜ = 0 := h.2.1 x

/-- Off-diagonal Green-potential domination $\int_K G(x, z)\,\nu(y)(\mathrm{d}z) \le G(x, y)$ for
$x \ne y$. -/
lemma potential_le (h : IsGreenBalayageKernel G K ν) {x y : E} (hxy : x ≠ y) :
    ∫ z in K, G x z ∂(ν y) ≤ G x y := h.2.2.1 x y hxy

/-- Off-diagonal Green-potential reproduction $\int_K G(x, z)\,\nu(y)(\mathrm{d}z) = G(x, y)$ for
$x \in \mathrm{int} K$ and $x \ne y$. -/
lemma potential_eq_of_mem (h : IsGreenBalayageKernel G K ν) {x : E} (hx : x ∈ interior K)
    {y : E} (hxy : x ≠ y) :
    ∫ z in K, G x z ∂(ν y) = G x y := h.2.2.2 x hx y hxy

/-- Every Green-balayage kernel has hitting probability at most $1$. -/
theorem balayageHittingProb_le_one (h : IsGreenBalayageKernel G K ν) (x : E) :
    balayageHittingProb ν K x ≤ 1 := by
  rw [balayageHittingProb_apply, measureReal_def]
  have hle : (ν x) K ≤ 1 := (measure_mono (subset_univ K)).trans (h.measure_univ_le_one x)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

end IsGreenBalayageKernel

end GreenBalayage

/-- Positive witness on `ℝ`: the Dirac kernel $\nu(y) = \delta_y$ is a Green balayage kernel on
`Set.univ` for every Green function $G$. -/
theorem isGreenBalayageKernel_dirac_univ (G : ℝ → ℝ → ℝ) :
    IsGreenBalayageKernel G Set.univ Measure.dirac := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun x y _ ↦ ?_, fun x _ y _ ↦ ?_⟩ <;>
    simp [Measure.restrict_univ, integral_dirac]

/-- Polar-singleton positive witness on `ℝ`: since `{x₀}` has empty interior in `ℝ`, the zero
kernel satisfies `IsGreenBalayageKernel G {x₀} (fun _ ↦ 0)` for every off-diagonally nonnegative
Green function $G$. -/
theorem isGreenBalayageKernel_zero_singleton {G : ℝ → ℝ → ℝ}
    (hG : ∀ x y, x ≠ y → 0 ≤ G x y) (x₀ : ℝ) :
    IsGreenBalayageKernel G {x₀} (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun x y hxy ↦ by simpa using hG x y hxy, ?_⟩
  intro x hx
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
  have h1 : x = x₀ := hball (Metric.mem_ball_self hε)
  have h2 : x + ε / 2 = x₀ := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  linarith

/-- Negative witness on `ℝ`: the doubled Dirac kernel $2 \cdot \delta_y$ violates the total mass
bound of `IsGreenBalayageKernel`. -/
theorem not_isGreenBalayageKernel_two_smul_dirac (G : ℝ → ℝ → ℝ) (K : Set ℝ) :
    ¬ IsGreenBalayageKernel G K (fun y ↦ (2 : ℝ≥0∞) • Measure.dirac y) := by
  intro h; have h1 := h.measure_univ_le_one 0; norm_num at h1

/-- Non-vacuity witness on sets with nonempty interior: the zero kernel fails
`IsGreenBalayageKernel` on `[0, 1]` for the constant positive Green function $G \equiv 1$. -/
theorem not_isGreenBalayageKernel_zero_Icc :
    ¬ IsGreenBalayageKernel (fun _ _ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) (fun _ ↦ 0) := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1) :=
    interior_maximal Ioo_subset_Icc_self isOpen_Ioo ⟨by norm_num, by norm_num⟩
  have heq := h.potential_eq_of_mem hmem (by norm_num : (1 / 2 : ℝ) ≠ 2)
  simp at heq

/-- Killed-versus-ambient transition probability lower bound from a balayage exit-probability bound:
if $p_D \le p$ on $D$ and $1 - \mathrm{survivalProb}\,p_D\,D\,t\,x\,\mu \le
\mathrm{balayageHittingProb}\,\nu\,K\,x$, then for every target $H \subseteq D$,
$\mathrm{transitionProb}\,p\,t\,x\,H\,\mu - \mathrm{balayageHittingProb}\,\nu\,K\,x \le
\mathrm{transitionProb}\,p_D\,t\,x\,H\,\mu$. -/
theorem balayage_transitionProb_lower {D D' H K : Set E} {p pD : ℝ → E → E → ℝ}
    {ν : E → Measure E} {μ : Measure E} {t : ℝ} {x : E}
    (hpD : IsSymmetricSubMarkovDensity D pD μ)
    (hp : IsSymmetricSubMarkovDensity D' p μ)
    (ht : 0 < t) (hHD : H ⊆ D)
    (hle : ∀ y ∈ D, pD t x y ≤ p t x y)
    (hexit : 1 - survivalProb pD D t x μ ≤ balayageHittingProb ν K x) :
    transitionProb p t x H μ - balayageHittingProb ν K x ≤ transitionProb pD t x H μ := by
  have hdiff_H : transitionProb p t x H μ - transitionProb pD t x H μ =
      ∫ y in H, (p t x y - pD t x y) ∂μ :=
    (integral_sub (hp.integrableOn_set ht x H) (hpD.integrableOn_set ht x H)).symm
  have hdiff_D : transitionProb p t x D μ - survivalProb pD D t x μ =
      ∫ y in D, (p t x y - pD t x y) ∂μ :=
    (integral_sub (hp.integrableOn_set ht x D) (hpD.integrableOn ht x)).symm
  have hmono : ∫ y in H, (p t x y - pD t x y) ∂μ ≤ ∫ y in D, (p t x y - pD t x y) ∂μ := by
    refine setIntegral_mono_set
      ((hp.integrableOn_set ht x D).sub (hpD.integrableOn ht x)) ?_ hHD.eventuallySubset
    filter_upwards [ae_restrict_mem hpD.measurableSet] with y hy
    exact sub_nonneg.mpr (hle y hy)
  have hbound : transitionProb p t x H μ - transitionProb pD t x H μ ≤
      balayageHittingProb ν K x := by
    calc transitionProb p t x H μ - transitionProb pD t x H μ
        = ∫ y in H, (p t x y - pD t x y) ∂μ := hdiff_H
      _ ≤ ∫ y in D, (p t x y - pD t x y) ∂μ := hmono
      _ = transitionProb p t x D μ - survivalProb pD D t x μ := hdiff_D.symm
      _ ≤ 1 - survivalProb pD D t x μ := sub_le_sub_right (hp.transitionProb_le_one ht x D) _
      _ ≤ balayageHittingProb ν K x := hexit
  linarith

end PotentialPredicates

section ParabolicHarnack

variable {E : Type*}

/-- Parabolic Harnack inequality between a past space-time cylinder $Q_-$ and a future cylinder
$Q_+$ with Harnack constant $C$: $u(t_-, x_-) \le C\,u(t_+, x_+)$ for all $(t_-, x_-) \in Q_-$ and
$(t_+, x_+) \in Q_+$. -/
def SatisfiesParabolicHarnack (Qminus Qplus : Set (ℝ × E)) (C : ℝ) (u : ℝ → E → ℝ) : Prop :=
  ∀ p ∈ Qminus, ∀ q ∈ Qplus, u p.1 p.2 ≤ C * u q.1 q.2

/-- Definitional characterization of `SatisfiesParabolicHarnack`. -/
@[simp, grind =]
lemma satisfiesParabolicHarnack_iff (Qminus Qplus : Set (ℝ × E)) (C : ℝ) (u : ℝ → E → ℝ) :
    SatisfiesParabolicHarnack Qminus Qplus C u ↔
      ∀ p ∈ Qminus, ∀ q ∈ Qplus, u p.1 p.2 ≤ C * u q.1 q.2 :=
  Iff.rfl

/-- Every nonnegative constant space-time function satisfies the parabolic Harnack inequality for
every constant $C \ge 1$. -/
theorem satisfiesParabolicHarnack_const (Qminus Qplus : Set (ℝ × E)) {C c : ℝ}
    (hC : 1 ≤ C) (hc : 0 ≤ c) :
    SatisfiesParabolicHarnack Qminus Qplus C (fun _ _ ↦ c) :=
  fun _ _ _ _ ↦ le_mul_of_one_le_left hc hC

/-- Non-tautology witness: a time-cutoff indicator $\mathbf{1}_{t < t_0}$ separating a point in
$Q_-$ from a point in $Q_+$ fails the parabolic Harnack inequality for every constant $C \in
\mathbb{R}$. -/
theorem not_satisfiesParabolicHarnack_timeCutoff {Qminus Qplus : Set (ℝ × E)} {t₀ : ℝ}
    {p q : ℝ × E} (hp : p ∈ Qminus) (hq : q ∈ Qplus) (hp_lt : p.1 < t₀) (hq_ge : t₀ ≤ q.1)
    (C : ℝ) :
    ¬ SatisfiesParabolicHarnack Qminus Qplus C (fun t _ ↦ if t < t₀ then (1 : ℝ) else 0) := by
  intro h
  have hineq := h p hp q hq
  simp only [hp_lt, ↓reduceIte, not_lt.mpr hq_ge, mul_zero] at hineq
  norm_num at hineq

end ParabolicHarnack

end ProbabilityTheory
