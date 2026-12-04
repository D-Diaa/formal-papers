module

public import PaperLib.MeasureTheory.Measure.StieltjesCalculus
public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.ConcomitantProjection
import PaperLib.Statistics.Asymptotic.ConcomitantVariance
import PaperLib.Statistics.Asymptotic.UStatistic
import PaperLib.Statistics.Nonparametric.DkwExpectation
import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.Chebyshev

/-!
# Linear Functions of Concomitants of Order Statistics and Sandström's CLT

Given an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ from a bivariate distribution $\mu$ on
$\mathbb{R} \times \mathbb{R}$, let $X_{(0)} \le \dots \le X_{(n-1)}$ denote the order
statistics of the first coordinates via the sorting permutation $\pi = \mathrm{Tuple.sort}(X)$ and
let $Y_{[i]} := Y_{\pi(i)}$ be the concomitant paired with $X_{(i)}$. Yang (1981) and Sandström
(1987) introduced the concomitant $L$-statistic functional
$$T_n(J, h) = \frac{1}{n} \sum_{i = 0}^{n - 1} J\!\left(\frac{i + 1}{n}\right)
h(X_{(i)}, Y_{[i]}),$$
which estimates $T(J, h) = \int J(F_X(x)) h(x, y)\,d\mu(x, y)$, and established its asymptotic
normality $\sqrt{n}(T_n(J, h) - T(J, h)) / \sigma \xrightarrow{d} \mathcal{N}(0, 1)$ under
regularity of the weight function $J$, local bounded variation and tail integrability of the
conditional regression $\alpha_h(x) = \mathbb{E}[h(X, Y) \mid X = x]$, square-integrability of
$h(X, Y)$, continuity of $F_X$, and $\sigma^2 > 0$.

## Main declarations

- `ProbabilityTheory.concomitantLStatistic`: the concomitant $L$-statistic $T_n(J, h)$ defined
  canonically via `Tuple.sort` and `TauCeti.orderStatistic`.
- `ProbabilityTheory.condMeanGivenFst` and `ProbabilityTheory.condVarGivenFst`: conditional
  expectation $\alpha_h(x) = \mathbb{E}[h(X, Y) \mid X = x]$ and conditional variance
  $\tau_h^2(x) = \mathrm{Var}(h(X, Y) \mid X = x)$ via `ProbabilityTheory.condDistrib`.
- `ProbabilityTheory.sandstromConcomitantVar11By`, `ProbabilityTheory.sandstromConcomitantVarBy`,
  `ProbabilityTheory.sandstromConcomitantVar11`, `ProbabilityTheory.sandstromConcomitantVar22`,
  `ProbabilityTheory.sandstromConcomitantVar`: the first-order empirical-process variance
  $\sigma_{11}^2$, conditional-residual variance $\sigma_{22}^2$, and total asymptotic variance
  $\sigma^2 = \sigma_{11}^2 + \sigma_{22}^2$ (parameterized by a regular regression version
  $\alpha$ or evaluated at `condMeanGivenFst μ h`).
- `ProbabilityTheory.sandstrom_concomitant_lstatistic_clt`: Sandström's (1987, *Metrika* **34**,
  129–142, Theorem 1) asymptotic normality theorem for standardized concomitant $L$-statistics,
  proved unconditionally under standard Lean axioms.
- `ProbabilityTheory.sandstrom_concomitant_lstatistic_clt_yDep_witness`: joint non-vacuity witness
  on `unitUniformMeasure.prod unitUniformMeasure` with $J = \mathrm{id}$, genuine $y$-dependent
  $h(x, y) = x + y$, $\alpha(x) = x + 1/2$, and $\sigma^2 = 1/45 + 1/36 = 1/20 > 0$.
- `ProbabilityTheory.sandstrom_concomitant_lstatistic_clt_unit_weight`,
  `ProbabilityTheory.not_exists_sandstrom_clt_without_nonzero_var`,
  `ProbabilityTheory.condMean_condVar_integrable_not_memLp_two`: base case for $J \equiv 1$ via
  the classical i.i.d. central limit theorem and hypothesis-sharpness witnesses for $\sigma^2 > 0$
  and $h \in L^2(\mu)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Concomitant L-Statistics and Sandström's Asymptotic Variance -/

namespace ProbabilityTheory

/-- Linear function of concomitants of order statistics (Yang 1981; Sandström 1987):
for a weight function $J : \mathbb{R} \to \mathbb{R}$, kernel $h : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$, and bivariate sample $z : \mathrm{Fin}\,n \to \mathbb{R} \times \mathbb{R}$,
$$T_n(J, h; z) = \frac{1}{n} \sum_{i = 0}^{n - 1} J\!\left(\frac{i + 1}{n}\right)
h\bigl(X_{(i)}, Y_{[i]}\bigr),$$
where $\pi = \mathrm{Tuple.sort}(X)$ sorts the first coordinates $X_k = (z_k)_1$ increasingly,
$X_{(i)} = \mathrm{orderStatistic}\,i\,X = X_{\pi(i)}$, and $Y_{[i]} = (z_{\pi(i)})_2$ is the
concomitant of the $i$-th order statistic. -/
noncomputable def concomitantLStatistic {n : ℕ} (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (z : Fin n → ℝ × ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    J (((i : ℕ) + 1 : ℝ) / (n : ℝ)) *
      h (TauCeti.orderStatistic i (fun k ↦ (z k).1)) ((z (Tuple.sort (fun k ↦ (z k).1) i)).2)

theorem concomitantLStatistic_def {n : ℕ} (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (z : Fin n → ℝ × ℝ) :
    concomitantLStatistic J h z =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        J (((i : ℕ) + 1 : ℝ) / (n : ℝ)) *
          h (TauCeti.orderStatistic i (fun k ↦ (z k).1))
            ((z (Tuple.sort (fun k ↦ (z k).1) i)).2) := rfl

@[simp, grind =]
theorem concomitantLStatistic_zero (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (z : Fin 0 → ℝ × ℝ) :
    concomitantLStatistic J h z = 0 := by
  simp [concomitantLStatistic_def]

/-- When $J \equiv 1$, `concomitantLStatistic (fun _ ↦ 1) h z` equals the sample average
$n^{-1} \sum_{k=0}^{n-1} h(z_k)$ by permuting the sum along `Tuple.sort`. -/
theorem concomitantLStatistic_one {n : ℕ} (h : ℝ → ℝ → ℝ) (z : Fin n → ℝ × ℝ) :
    concomitantLStatistic (fun _ ↦ 1) h z = ((n : ℝ)⁻¹) * ∑ k : Fin n, h (z k).1 (z k).2 := by
  rw [concomitantLStatistic_def]
  congr 1
  simp_rw [one_mul, TauCeti.orderStatistic_def]
  exact Fintype.sum_equiv (Tuple.sort (fun k ↦ (z k).1))
    (fun i ↦ h (z (Tuple.sort (fun k ↦ (z k).1) i)).1 (z (Tuple.sort (fun k ↦ (z k).1) i)).2)
    (fun k ↦ h (z k).1 (z k).2) (fun _ ↦ rfl)

/-- Conditional expectation $\alpha_h(x) = \mathbb{E}_\mu[h(X, Y) \mid X = x]$ defined via the
regular conditional probability kernel `ProbabilityTheory.condDistrib Prod.snd Prod.fst μ`. -/
noncomputable def condMeanGivenFst (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)

theorem condMeanGivenFst_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ℝ → ℝ → ℝ) (x : ℝ) :
    condMeanGivenFst μ h x = ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x) := rfl

/-- Conditional variance $\tau_h^2(x) = \mathrm{Var}_\mu(h(X, Y) \mid X = x) =
\int (h(x, y) - \alpha_h(x))^2\,d\kappa(x)(y)$ under the regular conditional distribution
$\kappa = \mathrm{condDistrib}\,\mathrm{snd}\,\mathrm{fst}\,\mu$. -/
noncomputable def condVarGivenFst (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (h x y - condMeanGivenFst μ h x) ^ 2 ∂(condDistrib Prod.snd Prod.fst μ x)

theorem condVarGivenFst_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ℝ → ℝ → ℝ) (x : ℝ) :
    condVarGivenFst μ h x =
      ∫ y, (h x y - condMeanGivenFst μ h x) ^ 2 ∂(condDistrib Prod.snd Prod.fst μ x) := rfl

theorem condVarGivenFst_nonneg (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ℝ → ℝ → ℝ) (x : ℝ) : 0 ≤ condVarGivenFst μ h x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- First-order empirical-process variance component $\sigma_{11}^2(\alpha)$ in Sandström (1987)
evaluated against an explicit conditional regression representative $\alpha : \mathbb{R} \to
\mathbb{R}$:
$$\sigma_{11}^2(\alpha) = \int_{-\infty}^\infty \left(\int_{-\infty}^\infty
\bigl(\min\{F_X(x), F_X(z)\} - F_X(x) F_X(z)\bigr) J(F_X(x)) J(F_X(z))\,d\alpha(x)\right)
d\alpha(z).$$ -/
noncomputable def sandstromConcomitantVar11By (μ : Measure (ℝ × ℝ))
    (J α : ℝ → ℝ) : ℝ :=
  let FX : ℝ → ℝ := cdf (μ.map Prod.fst)
  improperStieltjesIntegral
    (fun z ↦ improperStieltjesIntegral
      (fun x ↦ (min (FX x) (FX z) - FX x * FX z) * J (FX x) * J (FX z)) α) α

theorem sandstromConcomitantVar11By_def (μ : Measure (ℝ × ℝ)) (J α : ℝ → ℝ) :
    sandstromConcomitantVar11By μ J α =
      let FX : ℝ → ℝ := cdf (μ.map Prod.fst)
      improperStieltjesIntegral
        (fun z ↦ improperStieltjesIntegral
          (fun x ↦ (min (FX x) (FX z) - FX x * FX z) * J (FX x) * J (FX z)) α) α := rfl

/-- First-order empirical-process variance component $\sigma_{11}^2$ evaluated at
`condMeanGivenFst μ h`. -/
noncomputable def sandstromConcomitantVar11 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  sandstromConcomitantVar11By μ J (condMeanGivenFst μ h)

theorem sandstromConcomitantVar11_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    sandstromConcomitantVar11 μ J h =
      let FX : ℝ → ℝ := cdf (μ.map Prod.fst)
      let α : ℝ → ℝ := condMeanGivenFst μ h
      improperStieltjesIntegral
        (fun z ↦ improperStieltjesIntegral
          (fun x ↦ (min (FX x) (FX z) - FX x * FX z) * J (FX x) * J (FX z)) α) α := rfl

/-- Conditional-residual variance component $\sigma_{22}^2$ in Sandström (1987):
$$\sigma_{22}^2 = \int J(F_X(x))^2 \tau_h^2(x)\,d(\mu.\mathrm{map}\,\mathrm{fst})(x).$$ -/
noncomputable def sandstromConcomitantVar22 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, (J (cdf (μ.map Prod.fst) x)) ^ 2 * condVarGivenFst μ h x ∂(μ.map Prod.fst)

theorem sandstromConcomitantVar22_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    sandstromConcomitantVar22 μ J h =
      ∫ x, (J (cdf (μ.map Prod.fst) x)) ^ 2 * condVarGivenFst μ h x ∂(μ.map Prod.fst) := rfl

/-- Total asymptotic variance $\sigma^2(\alpha) = \sigma_{11}^2(\alpha) + \sigma_{22}^2$ of
$\sqrt{n}(T_n(J, h) - T(J, h))$ using a regular conditional regression representative
$\alpha : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def sandstromConcomitantVarBy (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (α : ℝ → ℝ) : ℝ :=
  sandstromConcomitantVar11By μ J α + sandstromConcomitantVar22 μ J h

theorem sandstromConcomitantVarBy_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (α : ℝ → ℝ) :
    sandstromConcomitantVarBy μ J h α =
      sandstromConcomitantVar11By μ J α + sandstromConcomitantVar22 μ J h := rfl

/-- Total asymptotic variance $\sigma^2 = \sigma_{11}^2 + \sigma_{22}^2$ evaluated at
`condMeanGivenFst μ h`. -/
noncomputable def sandstromConcomitantVar (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  sandstromConcomitantVarBy μ J h (condMeanGivenFst μ h)

theorem sandstromConcomitantVar_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    sandstromConcomitantVar μ J h =
      sandstromConcomitantVar11 μ J h + sandstromConcomitantVar22 μ J h := rfl

/-! ### 2. Sandström's (1987) Asymptotic Normality Theorem (Standard Lean Axioms) -/

section SandstromCLT

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma aemeasurable_concomitantLStatistic
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1))
    (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2)) (n : ℕ) :
    AEMeasurable (concomitantLStatistic (n := n) J h) (Measure.pi fun _ : Fin n ↦ μ) := by
  have : NullSingletonClass (μ.map Prod.fst) := hnoAtoms
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show concomitantLStatistic (n := 0) J h = fun _ ↦ 0 from
      funext (concomitantLStatistic_zero J h)]
    exact aemeasurable_const
  · have : NeZero n := ⟨hn0⟩
    obtain ⟨J', hJ'_diff, _, hJ'_eq, _⟩ := exists_c1_extension_Icc01 hJ_diff hJ_deriv
    let g : (Fin n → ℝ × ℝ) → ℝ := fun z ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n,
      J' (empiricalCdfOfFintype (fun j : Fin n ↦ (z j).1) (z k).1) * h (z k).1 (z k).2
    have hm_ecdf (k : Fin n) : Measurable
        (fun z : Fin n → ℝ × ℝ ↦ empiricalCdfOfFintype (fun j : Fin n ↦ (z j).1) (z k).1) := by
      rw [show (fun z : Fin n → ℝ × ℝ ↦
          empiricalCdfOfFintype (fun j : Fin n ↦ (z j).1) (z k).1) = fun z ↦ ((n : ℝ)⁻¹) *
          ∑ j : Fin n, if (z j).1 ≤ (z k).1 then (1 : ℝ) else 0 from funext fun z ↦ by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
          simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply])]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
        (measurableSet_le (measurable_fst.comp (measurable_pi_apply j))
          (measurable_fst.comp (measurable_pi_apply k))) measurable_const measurable_const)
    have hm_g : Measurable g := measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      (hJ'_diff.continuous.measurable.comp (hm_ecdf k)).mul (hh_meas.comp (measurable_pi_apply k)))
    have hae_eq : concomitantLStatistic (n := n) J h =ᵐ[Measure.pi fun _ : Fin n ↦ μ] g := by
      filter_upwards [MeasureTheory.ae_injective_comp_pi (μ := μ) measurable_fst n] with z hz
      rw [concomitantLStatistic_def]
      have hsub1 : ∑ i : Fin n, J (((i : ℕ) + 1 : ℝ) / (n : ℝ)) *
            h (TauCeti.orderStatistic i (fun k ↦ (z k).1))
              ((z (Tuple.sort (fun k ↦ (z k).1) i)).2) =
          ∑ i : Fin n, J' (((i : ℕ) + 1 : ℝ) / (n : ℝ)) *
            h (TauCeti.orderStatistic i (fun k ↦ (z k).1))
              ((z (Tuple.sort (fun k ↦ (z k).1) i)).2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          rw [hJ'_eq _ ⟨by positivity, div_le_one_of_le₀
            (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hn_pos.le⟩]
      rw [hsub1, sum_orderStatistic_eq_sum_empiricalCdf J' h hz]
    exact hm_g.aemeasurable.congr hae_eq.symm

private lemma measurePreserving_fst_pi (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (z : Fin n → ℝ × ℝ) (k : Fin n) ↦ (z k).1)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ.map Prod.fst) :=
  measurePreserving_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ μ.map Prod.fst)
    fun _ ↦ ⟨measurable_fst, rfl⟩

private lemma abs_sub_le_of_c1_Icc01 {J : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, |deriv J t| ≤ C)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |J v - J u| ≤ C * |v - u| := by
  obtain ⟨J', hJ'_diff, _, hJ'_eq, hJ'_deriv⟩ := exists_c1_extension_Icc01 hJ_diff hJ_deriv
  rw [← hJ'_eq v hv, ← hJ'_eq u hu]
  have hbd : ∀ w ∈ uIcc u v, ‖deriv J' w‖ ≤ C := fun w hw ↦ by
    have hw01 : w ∈ Icc (0 : ℝ) 1 := (Set.uIcc_subset_Icc hu hv) hw
    rw [Real.norm_eq_abs, hJ'_deriv w hw01]; exact hC w hw01
  simpa only [Real.norm_eq_abs] using (convex_uIcc u v).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ hJ'_diff w) hbd Set.left_mem_uIcc Set.right_mem_uIcc

private lemma abs_taylor_sub_le_of_c1_Icc01 {J : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |v - u| < r → |J v - J u - deriv J u * (v - u)| ≤ δ * |v - u| := by
  obtain ⟨J', hJ'_diff, _, hJ'_eq, hJ'_deriv⟩ := exists_c1_extension_Icc01 hJ_diff hJ_deriv
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hJ_deriv) δ hδ
  refine ⟨r, hr_pos, fun u hu v hv hvu ↦ ?_⟩
  rw [← hJ'_eq v hv, ← hJ'_eq u hu, ← hJ'_deriv u hu]
  let g : ℝ → ℝ := fun t ↦ J' t - deriv J' u * t
  have hg_diff : Differentiable ℝ g :=
    (hJ'_diff).sub (differentiable_const _ |>.mul differentiable_id)
  have hg_deriv (w : ℝ) : deriv g w = deriv J' w - deriv J' u :=
    ((hJ'_diff w).hasDerivAt.sub (((hasDerivAt_const w (deriv J' u)).mul
      (hasDerivAt_id w)).congr_deriv (by ring))).deriv
  have hbd : ∀ w ∈ uIcc u v, ‖deriv g w‖ ≤ δ := fun w hw ↦ by
    have hw01 : w ∈ Icc (0 : ℝ) 1 := (Set.uIcc_subset_Icc hu hv) hw
    have hw_dist : dist w u < r := by
      rcases Set.mem_uIcc.mp hw with ⟨huw, hwv⟩ | ⟨hvw, hwu⟩
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huw)]
        have huv : v - u = |v - u| := (abs_of_nonneg (sub_nonneg.mpr (huw.trans hwv))).symm
        exact (sub_le_sub_right hwv u).trans_lt (huv ▸ hvu)
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwu), neg_sub]
        have huv : u - w ≤ u - v := sub_le_sub_left hvw u
        have habs : u - v = |v - u| := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hvw.trans hwu)), neg_sub]
        linarith
    rw [hg_deriv w, hJ'_deriv w hw01, hJ'_deriv u hu, Real.norm_eq_abs]
    exact (Real.dist_eq (deriv J w) (deriv J u) ▸ hr w hw01 u hu hw_dist).le
  simpa only [g, Real.norm_eq_abs, show (J' v - deriv J' u * v) - (J' u - deriv J' u * u) =
    J' v - J' u - deriv J' u * (v - u) by ring] using
    (convex_uIcc u v).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hg_diff w) hbd
      Set.left_mem_uIcc Set.right_mem_uIcc

private lemma dkw_fst_measureReal_ge_le {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 < C) :
    (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | C ≤ √(n : ℝ) *
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin n ↦ (z j).1) : Measure ℝ)
        (μ.map Prod.fst)} ≤ 48 / C := by
  let ν := μ.map Prod.fst
  let proj : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun z j ↦ (z j).1
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | C ≤ √(Fintype.card (Fin n) : ℝ) *
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (measurable_const.mul (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν))
  have hpre : {z : Fin n → ℝ × ℝ | C ≤ √(n : ℝ) * kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin n ↦ (z j).1) : Measure ℝ) ν} =
      proj ⁻¹' S := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, proj, S, Fintype.card_fin]
  rw [hpre, Measure.real, (measurePreserving_fst_pi μ n).measure_preimage hS_meas.nullMeasurableSet]
  exact measureReal_sqrt_card_mul_kolmogorovSmirnovDist_ge_le ν hC

private lemma tendsto_measureReal_sample_abs_ge {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : MemLp f 2 (μ.map Prod.fst)) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × ℝ | (∫ x, |f x| ∂(μ.map Prod.fst)) + 1 ≤
          ((n : ℝ)⁻¹) * ∑ k : Fin n, |f (z k).1|})
      atTop (𝓝 0) := by
  let ν := μ.map Prod.fst
  let M : ℝ := ∫ x, |f x| ∂ν
  let af : ℝ → ℝ := fun x ↦ |f x|
  have haf_meas : Measurable af := continuous_abs.measurable.comp hf_meas
  have haf_mem : MemLp af 2 ν := by simpa only [af, Real.norm_eq_abs] using hf_mem.norm
  have hvar_bd (n : ℕ) (hn1 : 1 ≤ n) :
      (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × ℝ | M + 1 ≤ ((n : ℝ)⁻¹) * ∑ k : Fin n, |f (z k).1|} ≤
        Var[af; ν] / (n : ℝ) := by
    let proj : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun z j ↦ (z j).1
    let Sn : (Fin n → ℝ) → ℝ := fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, af (x k)
    have hSn_meas : Measurable Sn := measurable_const.mul
      (Finset.measurable_sum Finset.univ fun k _ ↦ haf_meas.comp (measurable_pi_apply k))
    have hSn_mem : MemLp Sn 2 (Measure.pi fun _ : Fin n ↦ ν) :=
      (memLp_finsetSum Finset.univ fun k _ ↦
        haf_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) k)).const_mul _
    have hSn_mean : (Measure.pi fun _ : Fin n ↦ ν)[Sn] = M := by
      dsimp only [Sn, M]
      rw [integral_const_mul,
        integral_finsetSum (f := fun k (a : Fin n → ℝ) ↦ af (a k)) Finset.univ fun k _ ↦
          (measurePreserving_eval (fun _ : Fin n ↦ ν) k).integrable_comp_of_integrable
            (haf_mem.integrable one_le_two)]
      have hterm (k : Fin n) : ∫ x : Fin n → ℝ, af (x k) ∂(Measure.pi fun _ : Fin n ↦ ν) = M :=
        integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ ν) k)
          haf_meas.aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; rfl
    have hSn_var : Var[Sn; Measure.pi fun _ : Fin n ↦ ν] = Var[af; ν] / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsum_var :
          Var[fun x : Fin n → ℝ ↦ ∑ k : Fin n, af (x k); Measure.pi fun _ : Fin n ↦ ν] =
            (n : ℝ) * Var[af; ν] := by
        rw [show (fun x : Fin n → ℝ ↦ ∑ k : Fin n, af (x k)) = ∑ k : Fin n, fun x ↦ af (x k) by
          ext x; simp, variance_sum_pi (fun _ : Fin n ↦ haf_mem), Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
      dsimp only [Sn]; rw [variance_const_mul, hsum_var]; field_simp [hn_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq hSn_mem zero_lt_one
    rw [hSn_mean, hSn_var, one_pow, div_one] at hcheb
    have hpre_sub : {z : Fin n → ℝ × ℝ | M + 1 ≤ ((n : ℝ)⁻¹) * ∑ k : Fin n, |f (z k).1|} ⊆
        proj ⁻¹' {x : Fin n → ℝ | 1 ≤ |Sn x - M|} := fun z hz ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sn, af, proj] at hz ⊢
      exact le_trans (by linarith) (le_abs_self _)
    have hS_meas : MeasurableSet {x : Fin n → ℝ | 1 ≤ |Sn x - M|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hSn_meas.sub measurable_const))
    calc (Measure.pi fun _ : Fin n ↦ μ).real
            {z : Fin n → ℝ × ℝ | M + 1 ≤ ((n : ℝ)⁻¹) * ∑ k : Fin n, |f (z k).1|}
        ≤ (Measure.pi fun _ : Fin n ↦ μ).real (proj ⁻¹' {x : Fin n → ℝ | 1 ≤ |Sn x - M|}) :=
          measureReal_mono hpre_sub
      _ = (Measure.pi fun _ : Fin n ↦ ν).real {x : Fin n → ℝ | 1 ≤ |Sn x - M|} := by
          rw [Measure.real,
            (measurePreserving_fst_pi μ n).measure_preimage hS_meas.nullMeasurableSet,
            Measure.real]
      _ ≤ Var[af; ν] / (n : ℝ) :=
          ENNReal.toReal_le_of_le_ofReal
            (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg n)) hcheb
  refine squeeze_zero' (g := fun n : ℕ ↦ Var[af; ν] / (n : ℝ))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hvar_bd n hn) ?_
  exact (tendsto_const_nhds (x := Var[af; ν])).div_atTop tendsto_natCast_atTop_atTop

private def sandstromRem1 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) {n : ℕ} [NeZero n] (z : Fin n → ℝ × ℝ) : ℝ :=
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let Fhat := empiricalCdfOfFintype X
  √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ k : Fin n,
    (J (Fhat (X k)) - J (F (X k)) - deriv J (F (X k)) * (Fhat (X k) - F (X k))) * α (X k))

private def sandstromRemDiag (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
  √(n : ℝ) * (((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, A (X j) (X j))

private def sandstromRemOff (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
  (- √(n : ℝ)) * (((n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ *
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k))

private def sandstromRem2 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) {n : ℕ} [NeZero n] (z : Fin n → ℝ × ℝ) : ℝ :=
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let Fhat := empiricalCdfOfFintype X
  √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ k : Fin n,
    (J (Fhat (X k)) - J (F (X k))) * (h (z k).1 (z k).2 - α (X k)))

private lemma concomitantLStatistic_sub_uStat_eq (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : Fin n → ℝ × ℝ}
    (hinj : Function.Injective (fun k : Fin n ↦ (z k).1)) :
    √(n : ℝ) * (concomitantLStatistic J h z -
        ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) -
      √(n : ℝ) * orderedUStatistic (sandstromUStatKernel μ J h) z =
    sandstromRem1 μ J h z + sandstromRemDiag μ J h z +
      sandstromRemOff μ J h z + sandstromRem2 μ J h z := by
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let Fhat := empiricalCdfOfFintype X
  let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
  let cT : ℝ := ∫ p : ℝ × ℝ, J (F p.1) * h p.1 p.2 ∂μ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : concomitantLStatistic J h z =
      ((n : ℝ)⁻¹) * ∑ k : Fin n, J (Fhat (X k)) * h (z k).1 (z k).2 := by
    rw [concomitantLStatistic_def, sum_orderStatistic_eq_sum_empiricalCdf J h hinj]
  have hcT : cT = ((n : ℝ)⁻¹) * ∑ _ : Fin n, cT := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]
  have hU : orderedUStatistic (sandstromUStatKernel μ J h) z =
      ((n : ℝ)⁻¹) * ∑ k : Fin n, (J (F (X k)) * h (z k).1 (z k).2 - cT) +
        (((n * (n - 1) : ℕ) : ℝ)⁻¹) *
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k) := by
    rw [orderedUStatistic_sandstromUStatKernel_eq hn z,
      orderedUStatistic_sandstromInteractionKernel_eq J _ hn z]
    rfl
  have hecdf_sub (k : Fin n) :
      Fhat (X k) - F (X k) =
        ((n : ℝ)⁻¹) * ∑ j : Fin n, ((if X j ≤ X k then (1 : ℝ) else 0) - F (X k)) := by
    have hF : F (X k) = ((n : ℝ)⁻¹) * ∑ _ : Fin n, F (X k) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]
    conv_lhs => rhs; rw [hF]
    rw [show Fhat (X k) = ((n : ℝ)⁻¹) * ∑ j : Fin n, if X j ≤ X k then (1 : ℝ) else 0 by
      dsimp only [Fhat]
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply])]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hlin_sum :
      ((n : ℝ)⁻¹) * ∑ k : Fin n, deriv J (F (X k)) * (Fhat (X k) - F (X k)) * α (X k) =
        ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, ∑ k : Fin n, A (X j) (X k) := by
    have hpt (k : Fin n) :
        deriv J (F (X k)) * (Fhat (X k) - F (X k)) * α (X k) =
          ((n : ℝ)⁻¹) * ∑ j : Fin n, A (X j) (X k) := by
      rw [hecdf_sub k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [A]; ring
    simp_rw [hpt, ← Finset.mul_sum, ← mul_assoc, ← mul_inv]
    rw [Finset.sum_comm]
  have hdiag_split :
      ∑ j : Fin n, ∑ k : Fin n, A (X j) (X k) =
        (∑ j : Fin n, A (X j) (X j)) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      (Finset.add_sum_erase Finset.univ (fun k ↦ A (X j) (X k)) (Finset.mem_univ j)).symm
  have hcoeff :
      ((n : ℝ) * (n : ℝ))⁻¹ - (((n * (n - 1) : ℕ) : ℝ)⁻¹) =
        - (((n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.cast_mul, hsub]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn_ne, hn1_ne]
    ring
  have hmain :
      (concomitantLStatistic J h z - cT) - orderedUStatistic (sandstromUStatKernel μ J h) z =
        ((n : ℝ)⁻¹) * ∑ k : Fin n,
            (J (Fhat (X k)) - J (F (X k)) - deriv J (F (X k)) * (Fhat (X k) - F (X k))) *
              α (X k) +
          ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, A (X j) (X j) +
          (-((((n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹) *
            ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k))) +
          ((n : ℝ)⁻¹) * ∑ k : Fin n,
            (J (Fhat (X k)) - J (F (X k))) * (h (z k).1 (z k).2 - α (X k)) := by
    have h1 : (concomitantLStatistic J h z - cT) -
        ((n : ℝ)⁻¹) * ∑ k : Fin n, (J (F (X k)) * h (z k).1 (z k).2 - cT) =
        ((n : ℝ)⁻¹) * ∑ k : Fin n, (J (Fhat (X k)) - J (F (X k))) * α (X k) +
          ((n : ℝ)⁻¹) * ∑ k : Fin n,
            (J (Fhat (X k)) - J (F (X k))) * (h (z k).1 (z k).2 - α (X k)) := by
      rw [hL]
      conv_lhs => left; right; rw [hcT]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [X]
      ring
    have h2 : ((n : ℝ)⁻¹) * ∑ k : Fin n, (J (Fhat (X k)) - J (F (X k))) * α (X k) =
        ((n : ℝ)⁻¹) * ∑ k : Fin n,
            (J (Fhat (X k)) - J (F (X k)) - deriv J (F (X k)) * (Fhat (X k) - F (X k))) *
              α (X k) +
          ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, ∑ k : Fin n, A (X j) (X k) := by
      rw [← hlin_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsplit2 :
        ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, ∑ k : Fin n, A (X j) (X k) =
          ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, A (X j) (X j) +
            ((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k) := by
      rw [hdiag_split, mul_add]
    rw [hU]
    linear_combination h1 + h2 + hsplit2 +
      congrArg (· * ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k)) hcoeff
  rw [← mul_sub, hmain]
  simp only [sandstromRem1, sandstromRemDiag, sandstromRemOff, sandstromRem2]
  dsimp only [ν, F, α, X, Fhat, A]
  ring

private lemma tendsto_measureReal_abs_sandstromRem1_ge
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1))
    (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ if hn : 2 ≤ n then
        have : NeZero n := ⟨by omega⟩
        (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem1 μ J h z|}
      else 0) atTop (𝓝 0) := by
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let M_α : ℝ := ∫ x, |α x| ∂ν
  have hM_nn : 0 ≤ M_α := integral_nonneg fun _ ↦ abs_nonneg _
  have hα_meas : Measurable α := measurable_condDistrib_integral (μ := μ) hh_meas
  have hα_mem : MemLp α 2 ν := memLp_two_condDistrib_integral hh_meas hh_mem
  have hsample := tendsto_measureReal_sample_abs_ge hα_meas hα_mem
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := 3 * 48 / ε
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := η / (2 * C * (M_α + 1) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r, hr_pos, hr⟩ := abs_taylor_sub_le_of_c1_Icc01 hJ_diff hJ_deriv hδ_pos
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hsample.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  let N₂ : ℕ := Nat.ceil ((C / r) ^ 2) + 1
  refine eventually_atTop.mpr ⟨max 2 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have : NeZero n := ⟨by omega⟩
  rw [dite_eq_left hn2, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hCr_lt : C / √(n : ℝ) < r := by
    have hlt_n : (C / r) ^ 2 < (n : ℝ) := by
      have hceil := Nat.le_ceil ((C / r) ^ 2)
      have hn_ge : (Nat.ceil ((C / r) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hnN₂
      linarith
    have hCr_lt_sqrt : C / r < √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C / r)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_n
    exact (div_lt_iff₀ hsqrt_pos).mpr ((div_lt_iff₀ hr_pos).mp hCr_lt_sqrt |>.trans_eq
      (mul_comm _ _))
  let Pn := Measure.pi fun _ : Fin n ↦ μ
  let S₁ : Set (Fin n → ℝ × ℝ) := {z : Fin n → ℝ × ℝ | C ≤ √(n : ℝ) *
    kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin n ↦ (z j).1) : Measure ℝ) ν}
  let S₂ : Set (Fin n → ℝ × ℝ) :=
    {z : Fin n → ℝ × ℝ | M_α + 1 ≤ ((n : ℝ)⁻¹) * ∑ k : Fin n, |α (z k).1|}
  have hsub : {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem1 μ J h z|} ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, S₁, S₂] at hnot
    obtain ⟨hks, havg⟩ := hnot
    let X : Fin n → ℝ := fun k ↦ (z k).1
    let Fhat := empiricalCdfOfFintype X
    let D := kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) ν
    have hD_lt_r : D < r := ((lt_div_iff₀' hsqrt_pos).mpr hks).trans hCr_lt
    have hterm (k : Fin n) :
        |(J (Fhat (X k)) - J (F (X k)) - deriv J (F (X k)) * (Fhat (X k) - F (X k))) *
            α (X k)| ≤
          δ * D * |α (X k)| := by
      rw [abs_mul]
      have hdiff_lt : |Fhat (X k) - F (X k)| < r :=
        (abs_cdf_sub_le_kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) ν (X k)).trans_lt hD_lt_r
      have htay := hr (F (X k)) ⟨cdf_nonneg ν (X k), cdf_le_one ν (X k)⟩
        (Fhat (X k)) ⟨empiricalCdfOfFintype_nonneg X (X k), empiricalCdfOfFintype_le_one X (X k)⟩
        hdiff_lt
      have hle_D : δ * |Fhat (X k) - F (X k)| ≤ δ * D :=
        mul_le_mul_of_nonneg_left
          (abs_cdf_sub_le_kolmogorovSmirnovDist _ ν (X k)) hδ_pos.le
      exact mul_le_mul_of_nonneg_right (htay.trans hle_D) (abs_nonneg _)
    have hR1_bd : |sandstromRem1 μ J h z| ≤
        (√(n : ℝ) * D) * δ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (X k)|) := by
      simp only [sandstromRem1, abs_mul, abs_inv, abs_of_nonneg hsqrt_pos.le,
        abs_of_nonneg hn_pos.le]
      have hsum_le : |∑ k : Fin n, (J (Fhat (X k)) - J (F (X k)) -
            deriv J (F (X k)) * (Fhat (X k) - F (X k))) * α (X k)| ≤
          ∑ k : Fin n, δ * D * |α (X k)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      calc √(n : ℝ) * ((n : ℝ)⁻¹ * |∑ k : Fin n, (J (Fhat (X k)) - J (F (X k)) -
              deriv J (F (X k)) * (Fhat (X k) - F (X k))) * α (X k)|)
          ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, δ * D * |α (X k)|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              hsqrt_pos.le
        _ = (√(n : ℝ) * D) * δ * ((n : ℝ)⁻¹ * ∑ k : Fin n, |α (X k)|) := by
            rw [← Finset.mul_sum]; ring
    have hbd_η : |sandstromRem1 μ J h z| < η := by
      have h1 : (√(n : ℝ) * D) * δ * ((n : ℝ)⁻¹ * ∑ k : Fin n, |α (X k)|) ≤
          C * δ * (M_α + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hks.le hδ_pos.le) havg.le
          (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          (mul_nonneg hC_pos.le hδ_pos.le)
      have h2 : C * δ * (M_α + 1) < η := by
        dsimp only [δ]
        have hpos_den : 0 < 2 * C * (M_α + 1) + 1 := by positivity
        rw [show C * (η / (2 * C * (M_α + 1) + 1)) * (M_α + 1) =
            η * (C * (M_α + 1) / (2 * C * (M_α + 1) + 1)) by ring]
        refine mul_lt_of_lt_one_right hη ((div_lt_one hpos_den).mpr ?_)
        nlinarith [mul_nonneg hC_pos.le (by positivity : 0 ≤ M_α + 1)]
      exact (hR1_bd.trans h1).trans_lt h2
    exact not_le_of_gt hbd_η hz
  have hDKW : Pn.real S₁ ≤ 48 / C := dkw_fst_measureReal_ge_le hC_pos
  have hS₂ : Pn.real S₂ < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN₁ n hnN₁
  have hC_eq : 48 / C = ε / 3 := by dsimp only [C]; field_simp [hε.ne']
  calc Pn.real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem1 μ J h z|}
      ≤ Pn.real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ Pn.real S₁ + Pn.real S₂ := measureReal_union_le S₁ S₂
    _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt (hDKW.trans_eq hC_eq) hS₂
    _ < ε := by linarith

private lemma tendsto_measureReal_abs_sandstromRemDiag_add_off_ge
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ if 2 ≤ n then
        (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × ℝ | η ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|}
      else 0) atTop (𝓝 0) := by
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let M_α : ℝ := ∫ x, |α x| ∂ν
  have hα_meas : Measurable α := measurable_condDistrib_integral (μ := μ) hh_meas
  have hα_int : Integrable α ν :=
    (memLp_two_condDistrib_integral hh_meas hh_mem).integrable one_le_two
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  have hA_bd (x y : ℝ) :
      |((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y| ≤ C_dJ * |α y| := by
    rw [abs_mul, abs_mul]
    have h1 : |((if x ≤ y then (1 : ℝ) else 0) - F y)| ≤ 1 := by
      have h0 := cdf_nonneg ν y; have hc1 := cdf_le_one ν y
      by_cases hxy : x ≤ y <;> simp [hxy, abs_le] <;> constructor <;> linarith
    have h2 : |deriv J (F y)| ≤ C_dJ := by
      simpa only [Real.norm_eq_abs] using hC_dJ (F y) ⟨cdf_nonneg ν y, cdf_le_one ν y⟩
    calc |((if x ≤ y then (1 : ℝ) else 0) - F y)| * |deriv J (F y)| * |α y|
        ≤ (1 * C_dJ) * |α y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = C_dJ * |α y| := by rw [one_mul]
  have hbd_n (n : ℕ) (hn2 : 2 ≤ n) :
      (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × ℝ | η ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} ≤
        (2 * C_dJ * M_α / η) * (√(n : ℝ))⁻¹ := by
    let Pn := Measure.pi fun _ : Fin n ↦ μ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let B : (Fin n → ℝ × ℝ) → ℝ := fun z ↦
      2 * (√(n : ℝ))⁻¹ * C_dJ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (z k).1|)
    have hpt (z : Fin n → ℝ × ℝ) :
        |sandstromRemDiag μ J h z + sandstromRemOff μ J h z| ≤ B z := by
      let X : Fin n → ℝ := fun k ↦ (z k).1
      let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
      have hdiag_le : |sandstromRemDiag μ J h z| ≤
          (√(n : ℝ))⁻¹ * C_dJ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (X k)|) := by
        simp only [sandstromRemDiag, abs_mul, abs_inv, abs_of_nonneg hsqrt_pos.le,
          abs_of_nonneg (mul_nonneg hn_pos.le hn_pos.le)]
        have hs : |∑ j : Fin n, A (X j) (X j)| ≤ ∑ j : Fin n, C_dJ * |α (X j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hA_bd _ _)
        calc √(n : ℝ) * (((n : ℝ) * (n : ℝ))⁻¹ * |∑ j : Fin n, A (X j) (X j)|)
            ≤ √(n : ℝ) * (((n : ℝ) * (n : ℝ))⁻¹ * ∑ j : Fin n, C_dJ * |α (X j)|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
                hsqrt_pos.le
          _ = (√(n : ℝ))⁻¹ * C_dJ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (X k)|) := by
              rw [← Finset.mul_sum]
              have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hsqrt_pos.ne', hn_pos.ne']; rw [hsq]
      have hoff_le : |sandstromRemOff μ J h z| ≤
          (√(n : ℝ))⁻¹ * C_dJ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (X k)|) := by
        simp only [sandstromRemOff, neg_mul, abs_neg, abs_mul, abs_inv,
          abs_of_nonneg hsqrt_pos.le,
          abs_of_nonneg (mul_nonneg (mul_nonneg hn_pos.le hn_pos.le) hm_pos.le)]
        have hs1 : |∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k)| ≤
            ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, C_dJ * |α (X k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hA_bd _ _))
        have hs2 : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, C_dJ * |α (X k)| =
            ((n - 1 : ℕ) : ℝ) * C_dJ * ∑ k : Fin n, |α (X k)| := by
          have hc : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, C_dJ * |α (X k)| =
              ∑ j : Fin n, ∑ k : Fin n, if j ≠ k then C_dJ * |α (X k)| else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin n ↦ j ≠ k) =
                Finset.univ.erase j from by ext k; simp [ne_comm]]
          rw [hc, Finset.sum_comm]
          simp_rw [← Finset.sum_filter, show ∀ k : Fin n, Finset.univ.filter
              (fun j : Fin n ↦ j ≠ k) = Finset.univ.erase k from fun k ↦ by ext j; simp,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
        rw [hs2] at hs1
        calc √(n : ℝ) * ((((n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹) *
              |∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (X j) (X k)|)
            ≤ √(n : ℝ) * ((((n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹) *
                (((n - 1 : ℕ) : ℝ) * C_dJ * ∑ k : Fin n, |α (X k)|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 (by positivity))
                hsqrt_pos.le
          _ = (√(n : ℝ))⁻¹ * C_dJ * (((n : ℝ)⁻¹) * ∑ k : Fin n, |α (X k)|) := by
              have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hsqrt_pos.ne', hn_pos.ne', hm_pos.ne']; rw [hsq]
      exact (abs_add_le _ _).trans
        ((add_le_add hdiag_le hoff_le).trans_eq (by dsimp only [B, X]; ring))
    have hα_k_int (k : Fin n) : Integrable (fun z : Fin n → ℝ × ℝ ↦ |α (z k).1|) Pn :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ) k).integrable_comp_of_integrable
        ((⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst μ ν).integrable_comp_of_integrable
          hα_int.norm)
    have hB_mean : ∫ z : Fin n → ℝ × ℝ, B z ∂Pn = 2 * C_dJ * M_α * (√(n : ℝ))⁻¹ := by
      dsimp only [B]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun k _ ↦ hα_k_int k]
      have hterm (k : Fin n) : ∫ z : Fin n → ℝ × ℝ, |α (z k).1| ∂Pn = M_α :=
        integral_comp_mp ((⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst μ ν).comp
          (measurePreserving_eval (fun _ : Fin n ↦ μ) k))
          (continuous_abs.measurable.comp hα_meas).aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all Pn fun z ↦
      (abs_nonneg _).trans (hpt z))
      (((integrable_finsetSum Finset.univ fun k _ ↦ hα_k_int k).const_mul _).const_mul _) η
    rw [hB_mean] at hmarkov
    calc Pn.real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|}
        ≤ Pn.real {z : Fin n → ℝ × ℝ | η ≤ B z} := measureReal_mono fun z hz ↦ hz.trans (hpt z)
      _ ≤ (2 * C_dJ * M_α / η) * (√(n : ℝ))⁻¹ := by
          rw [← le_div_iff₀' hη] at hmarkov; exact hmarkov.trans_eq (by ring)
  refine squeeze_zero' (g := fun n : ℕ ↦ (2 * C_dJ * M_α / η) * (√(n : ℝ))⁻¹)
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity)
    (eventually_ge_atTop 2 |>.mono fun n hn ↦ by rw [ite_eq_left hn]; exact hbd_n n hn) ?_
  simpa only [Function.comp_apply, mul_zero] using
    (tendsto_const_nhds (x := 2 * C_dJ * M_α / η)).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_measureReal_abs_sandstromRem2_ge
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ if hn : 2 ≤ n then have : NeZero n := ⟨by omega⟩
        (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem2 μ J h z|}
      else 0) atTop (𝓝 0) := by
  let ν := μ.map Prod.fst
  let F := cdf ν
  let α := condMeanGivenFst μ h
  let εfn : ℝ × ℝ → ℝ := fun p ↦ h p.1 p.2 - α p.1
  have hε_mem : MemLp εfn 2 μ :=
    hh_mem.sub ((memLp_two_condDistrib_integral hh_meas hh_mem).comp_measurePreserving
      ⟨measurable_fst, rfl⟩)
  have hε_sq_int : Integrable (fun p : ℝ × ℝ ↦ εfn p ^ 2) μ := hε_mem.integrable_sq
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨J', hJ'_diff, _, hJ'_eq, _⟩ := exists_c1_extension_Icc01 hJ_diff hJ_deriv
  rw [Metric.tendsto_nhds]
  intro ε_prob hε_prob
  let C : ℝ := 3 * 48 / ε_prob
  have hC_pos : 0 < C := by positivity
  let B₂ : ℝ := ((C_dJ * C) ^ 2 * ∫ p : ℝ × ℝ, εfn p ^ 2 ∂μ) / η ^ 2
  have hB₂_nn : 0 ≤ B₂ := div_nonneg
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hcheb_n (n : ℕ) (hn2 : 2 ≤ n) : have : NeZero n := ⟨by omega⟩
      (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem2 μ J h z|} ≤
        48 / C + B₂ / (n : ℝ) := by
    have : NeZero n := ⟨by omega⟩
    let Pn := Measure.pi fun _ : Fin n ↦ μ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let D_KS (x : Fin n → ℝ) : ℝ :=
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν
    let w_trunc (x : Fin n → ℝ) (k : Fin n) : ℝ :=
      if √(n : ℝ) * D_KS x ≤ C then J (empiricalCdfOfFintype x (x k)) - J (F (x k)) else 0
    let S_trunc (z : Fin n → ℝ × ℝ) : ℝ :=
      (√(n : ℝ))⁻¹ * ∑ k : Fin n, w_trunc (fun i ↦ (z i).1) k * εfn (z k)
    have hw_meas (k : Fin n) : Measurable (fun x : Fin n → ℝ ↦ w_trunc x k) := by
      have hecdf_meas : Measurable (fun x : Fin n → ℝ ↦ empiricalCdfOfFintype x (x k)) := by
        rw [show (fun x : Fin n → ℝ ↦ empiricalCdfOfFintype x (x k)) = fun x : Fin n → ℝ ↦
            ((n : ℝ)⁻¹) * ∑ j : Fin n, if x j ≤ x k then (1 : ℝ) else 0 from funext fun x ↦ by
          rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
          exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
            simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply])]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k))
            measurable_const measurable_const)
      rw [show (fun x : Fin n → ℝ ↦ w_trunc x k) = fun x : Fin n → ℝ ↦
          if √(n : ℝ) * D_KS x ≤ C then J' (empiricalCdfOfFintype x (x k)) - J' (F (x k)) else 0
          from funext fun x ↦ by
            dsimp only [w_trunc]
            rw [hJ'_eq _ ⟨empiricalCdfOfFintype_nonneg x (x k),
                  empiricalCdfOfFintype_le_one x (x k)⟩,
              hJ'_eq _ ⟨cdf_nonneg ν (x k), cdf_le_one ν (x k)⟩]]
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul
            (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν))
          measurable_const)
        ((hJ'_diff.continuous.measurable.comp hecdf_meas).sub
          (hJ'_diff.continuous.measurable.comp
            ((cdf ν).mono.measurable.comp (measurable_pi_apply k))))
        measurable_const
    have hw_bd (x : Fin n → ℝ) (k : Fin n) : |w_trunc x k| ≤ C_dJ * C / √(n : ℝ) := by
      dsimp only [w_trunc]
      by_cases hks : √(n : ℝ) * D_KS x ≤ C
      · rw [ite_eq_left hks]
        exact (abs_sub_le_of_c1_Icc01 hJ_diff hJ_deriv
          (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC_dJ t ht)
          ⟨cdf_nonneg ν (x k), cdf_le_one ν (x k)⟩
          ⟨empiricalCdfOfFintype_nonneg x (x k), empiricalCdfOfFintype_le_one x (x k)⟩).trans
          ((mul_le_mul_of_nonneg_left ((abs_cdf_sub_le_kolmogorovSmirnovDist _ ν (x k)).trans
            ((le_div_iff₀' hsqrt_pos).mpr hks)) hC_dJ_nn).trans_eq (mul_div_assoc _ _ _).symm)
      · rw [ite_eq_right hks, abs_zero]; positivity
    let T (j k : Fin n) (z : Fin n → ℝ × ℝ) : ℝ :=
      (w_trunc (fun i ↦ (z i).1) j * w_trunc (fun i ↦ (z i).1) k) * εfn (z j) * εfn (z k)
    have hT_int (j k : Fin n) : Integrable (T j k) Pn := by
      have hbm : Integrable (fun z : Fin n → ℝ × ℝ ↦
          (w_trunc (fun i ↦ (z i).1) j * w_trunc (fun i ↦ (z i).1) k) *
            (εfn (z j) * εfn (z k))) Pn :=
        ((hε_mem.comp_measurePreserving (measurePreserving_eval _ j)).integrable_mul
          (hε_mem.comp_measurePreserving (measurePreserving_eval _ k))).bdd_mul
          (((hw_meas j).mul (hw_meas k)).comp (measurable_pi_iff.mpr fun i ↦
            measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable
          (ae_of_all Pn fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hw_bd _ j) (hw_bd _ k) (abs_nonneg _) (by positivity))
      exact hbm.congr (ae_of_all Pn fun z ↦ by dsimp only [T]; ring)
    have hS_sq_eq (z : Fin n → ℝ × ℝ) :
        S_trunc z ^ 2 = ((n : ℝ)⁻¹) * ∑ j : Fin n, ∑ k : Fin n, T j k z := by
      dsimp only [S_trunc, T]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, sq, Finset.sum_mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    have hS_sq_int : Integrable (fun z : Fin n → ℝ × ℝ ↦ ‖S_trunc z‖ ^ 2) Pn := by
      rw [show (fun z : Fin n → ℝ × ℝ ↦ ‖S_trunc z‖ ^ 2) = fun z ↦
          ((n : ℝ)⁻¹) * ∑ j : Fin n, ∑ k : Fin n, T j k z from funext fun z ↦ by
        rw [Real.norm_eq_abs, sq_abs, hS_sq_eq]]
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hT_int j k).const_mul _
    have hS_l2 : ∫ z : Fin n → ℝ × ℝ, S_trunc z ^ 2 ∂Pn ≤
        ((C_dJ * C) ^ 2 * ∫ p : ℝ × ℝ, εfn p ^ 2 ∂μ) / (n : ℝ) := by
      simp_rw [hS_sq_eq]; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hT_int j k]
      have hdiag_le (j : Fin n) : ∑ k : Fin n, ∫ z : Fin n → ℝ × ℝ, T j k z ∂Pn ≤
          (C_dJ * C / √(n : ℝ)) ^ 2 * ∫ p : ℝ × ℝ, εfn p ^ 2 ∂μ := by
        have hzero (k : Fin n) (hkj : k ≠ j) : ∫ z : Fin n → ℝ × ℝ, T j k z ∂Pn = 0 :=
          integral_pi_mul_condDistrib_residual_mul_eq_zero hh_meas hh_mem hkj.symm
            ((hw_meas j).mul (hw_meas k)) ⟨(C_dJ * C / √(n : ℝ)) ^ 2, fun x ↦ by
              rw [Pi.mul_apply, abs_mul, sq]; exact mul_le_mul (hw_bd x j) (hw_bd x k)
                (abs_nonneg _) (by positivity)⟩
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ hzero k hkj) (by simp)]
        have hjj_le : ∫ z : Fin n → ℝ × ℝ, T j j z ∂Pn ≤ (C_dJ * C / √(n : ℝ)) ^ 2 *
            ∫ z : Fin n → ℝ × ℝ, εfn (z j) ^ 2 ∂Pn := by
          rw [← integral_const_mul]
          refine integral_mono (hT_int j j)
            (((measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable
              hε_sq_int).const_mul _) fun z ↦ ?_
          rw [show T j j z = (w_trunc (fun i ↦ (z i).1) j) ^ 2 * εfn (z j) ^ 2 from by
            dsimp only [T]; ring]
          exact mul_le_mul_of_nonneg_right (by
            rw [← sq_abs (w_trunc (fun i ↦ (z i).1) j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd _ j) 2) (sq_nonneg _)
        exact hjj_le.trans_eq (by
          rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μ) j)
            hε_sq_int.aestronglyMeasurable])
      calc ((n : ℝ)⁻¹) * ∑ j : Fin n, ∫ z : Fin n → ℝ × ℝ, ∑ k : Fin n, T j k z ∂Pn
          ≤ ((n : ℝ)⁻¹) * ∑ j : Fin n, ((C_dJ * C / √(n : ℝ)) ^ 2 *
              ∫ p : ℝ × ℝ, εfn p ^ 2 ∂μ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            by rw [integral_finsetSum Finset.univ fun k _ ↦ hT_int j k]; exact hdiag_le j)
            (by positivity)
        _ = ((C_dJ * C) ^ 2 * ∫ p : ℝ × ℝ, εfn p ^ 2 ∂μ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
    have hcheb : Pn.real {z : Fin n → ℝ × ℝ | η ≤ |S_trunc z|} ≤ B₂ / (n : ℝ) := by
      have hc_real : Pn.real {z : Fin n → ℝ × ℝ | η ≤ |S_trunc z|} ≤
          (∫ z : Fin n → ℝ × ℝ, S_trunc z ^ 2 ∂Pn) / η ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (sq_nonneg _)) (by simpa only [Real.norm_eq_abs, sq_abs] using
            TauCeti.meas_ge_le_integral_norm_sq_div_sq hS_sq_int hη)
      exact hc_real.trans ((div_le_div_of_nonneg_right hS_l2 (sq_nonneg _)).trans_eq (by
        dsimp only [B₂]; ring))
    let S₁ : Set (Fin n → ℝ × ℝ) := {z : Fin n → ℝ × ℝ | C ≤ √(n : ℝ) * D_KS (fun i ↦ (z i).1)}
    have hsub : {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem2 μ J h z|} ⊆
        S₁ ∪ {z : Fin n → ℝ × ℝ | η ≤ |S_trunc z|} := fun z hz ↦ by
      by_cases hks : √(n : ℝ) * D_KS (fun i ↦ (z i).1) ≤ C
      · right
        have heq : S_trunc z = sandstromRem2 μ J h z := by
          simp only [S_trunc, w_trunc, sandstromRem2, ite_eq_left hks, F, α, ν, εfn]
          have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
            have hmul : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [hmul]
          rw [← mul_assoc, hsq]
        rwa [Set.mem_ofPred_eq, heq]
      · left; exact (not_le.mp hks).le
    calc Pn.real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem2 μ J h z|}
        ≤ Pn.real (S₁ ∪ {z : Fin n → ℝ × ℝ | η ≤ |S_trunc z|}) := measureReal_mono hsub
      _ ≤ Pn.real S₁ + Pn.real {z : Fin n → ℝ × ℝ | η ≤ |S_trunc z|} := measureReal_union_le _ _
      _ ≤ 48 / C + B₂ / (n : ℝ) := add_le_add (dkw_fst_measureReal_ge_le hC_pos) hcheb
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((tendsto_const_nhds (x := B₂)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : 0 < ε_prob / 3)))
  refine eventually_atTop.mpr ⟨max 2 N₁, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have : NeZero n := ⟨by omega⟩
  rw [dite_eq_left hn2, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hC_eq : 48 / C = ε_prob / 3 := by dsimp only [C]; field_simp [hε_prob.ne']
  calc (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | η ≤ |sandstromRem2 μ J h z|}
      ≤ 48 / C + B₂ / (n : ℝ) := hcheb_n n hn2
    _ < ε_prob / 3 + ε_prob / 3 := add_lt_add_of_le_of_lt hC_eq.le
        (hN₁ n (le_trans (le_max_right _ _) hn))
    _ < ε_prob := by linarith

end SandstromCLT

/-- **Sandström's Asymptotic Normality Theorem for Linear Functions of Concomitants of Order
Statistics** (Sandström 1987, *Metrika* **34**, 129–142, Theorem 1), proved unconditionally under
standard Lean axioms: let $\mu$ be a Borel probability measure on $\mathbb{R} \times \mathbb{R}$
with atomless first marginal (`NullSingletonClass (μ.map Prod.fst)`, so $F_X =
\mathrm{cdf}(\mu.\mathrm{map}\,\mathrm{fst})$ is continuous), let $J : \mathbb{R} \to
\mathbb{R}$ be continuously differentiable on $[0, 1]$, and let $h : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$ be Borel measurable and square-integrable (`MemLp (fun p : ℝ × ℝ ↦
h p.1 p.2) 2 μ`). Suppose $\alpha : \mathbb{R} \to \mathbb{R}$ is a version of the conditional
regression (`α =ᵐ[μ.map Prod.fst] condMeanGivenFst μ h`) that is right-continuous and of locally
bounded variation (`IsLocallyBV α`), satisfies the weighted tail Stieltjes integrability condition
`ImproperStieltjesIntegrable (fun x ↦ √(F_X(x) * (1 - F_X(x)))) α`, and
$\sigma^2 = \mathrm{sandstromConcomitantVarBy}\,\mu\,J\,h\,\alpha > 0$. Then
$$\frac{\sqrt{n}\bigl(T_n(J, h; Z) - \int J(F_X(x)) h(x, y)\,d\mu(x, y)\bigr)}
{\sqrt{\sigma^2}} \xrightarrow{d} \mathcal{N}(0, 1)$$
under $\mu^{\otimes n}$ as $n \to \infty$. -/
theorem sandstrom_concomitant_lstatistic_clt
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (α : ℝ → ℝ)
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1))
    (hJ_deriv_cont : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    (hα_ae : α =ᵐ[μ.map Prod.fst] condMeanGivenFst μ h)
    (hα_rc : ∀ x, ContinuousWithinAt α (Ici x) x)
    (hα_bv : IsLocallyBV α)
    (hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf (μ.map Prod.fst) x * (1 - cdf (μ.map Prod.fst) x))) α)
    (hσ_pos : 0 < sandstromConcomitantVarBy μ J h α) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
        √(n : ℝ) * (concomitantLStatistic J h z -
          ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
          √(sandstromConcomitantVarBy μ J h α))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) := by
  have : NullSingletonClass (μ.map Prod.fst) := hnoAtoms
  let ν := μ.map Prod.fst
  let K := sandstromUStatKernel μ J h
  let cT : ℝ := ∫ p : ℝ × ℝ, J (cdf ν p.1) * h p.1 p.2 ∂μ
  let σ : ℝ := √(sandstromConcomitantVarBy μ J h α)
  have hσ_sqrt_pos : 0 < σ := Real.sqrt_pos.mpr hσ_pos
  have hK_sym : IsSymmetricKernel K := isSymmetricKernel_sandstromUStatKernel μ J h
  have hK_mem : MemLp K 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_two_sandstromUStatKernel hnoAtoms hJ_diff hJ_deriv_cont hh_meas hh_mem
  have hK_mean : uStatMean μ K = 0 :=
    uStatMean_sandstromUStatKernel hnoAtoms hJ_diff hJ_deriv_cont hh_meas hh_mem
  have hα₀_mem : MemLp (condMeanGivenFst μ h) 2 ν := memLp_two_condDistrib_integral hh_meas hh_mem
  have hα_mem : MemLp α 2 ν := hα₀_mem.ae_eq hα_ae.symm
  have hψ_ae : sandstromInfluence ν J α =ᵐ[ν] sandstromInfluence ν J (condMeanGivenFst μ h) := by
    have hI1 : ∫ x, J (cdf ν x) * α x ∂ν = ∫ x, J (cdf ν x) * condMeanGivenFst μ h x ∂ν :=
      integral_congr_ae (hα_ae.mono fun x hx ↦ by dsimp; rw [hx])
    have hI2 (z : ℝ) :
        ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * deriv J (cdf ν x) * α x ∂ν =
          ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * deriv J (cdf ν x) *
            condMeanGivenFst μ h x ∂ν :=
      integral_congr_ae (hα_ae.mono fun x hx ↦ by dsimp; rw [hx])
    filter_upwards [hα_ae] with z hz
    simp only [sandstromInfluence_def, hz, hI1, hI2]
  have hvar11 : sandstromConcomitantVar11By μ J α =
      Var[sandstromInfluence ν J (condMeanGivenFst μ h); ν] := by
    rw [sandstromConcomitantVar11By_def,
      (sandstromConcomitantVar11_eq_variance hJ_diff hJ_deriv_cont hα_bv hα_rc hα_mem hα_wt).2]
    exact variance_congr hψ_ae
  have hvar_eq : ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ K; μ] =
      sandstromConcomitantVarBy μ J h α := by
    rw [four_mul_variance_uStatProj1_sandstromUStatKernel hnoAtoms hJ_diff hJ_deriv_cont hh_meas
      hh_mem, sandstromConcomitantVarBy_def, hvar11, sandstromConcomitantVar22_def]
    rfl
  have hclt_u := tendstoInDistribution_orderedUStatistic (r := 1) μ hK_sym hK_mem
  have hv_nn : NNReal.mk ((((1 : ℕ) : ℝ) + 1) ^ 2 * Var[uStatProj1 μ K; μ])
      (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) = ⟨σ ^ 2, sq_nonneg σ⟩ := by
    ext
    change ((((1 : ℕ) : ℝ) + 1) ^ 2) * Var[uStatProj1 μ K; μ] = σ ^ 2
    rw [Nat.cast_one, hvar_eq, Real.sq_sqrt hσ_pos.le]
  rw [hv_nn] at hclt_u
  simp_rw [hK_mean, sub_zero] at hclt_u
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure (gaussianReal 0 v₀) := inferInstance
  have hclt_u_std : TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦ √(n : ℝ) * orderedUStatistic K z / σ)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) :=
    tendstoInDistribution_div_gaussianReal_std hσ_sqrt_pos hclt_u
      (HasLaw.id (μ := gaussianReal 0 v₀)) HasLaw.id (fun _ ↦ aemeasurable_const)
      fun ε hε ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        have hemp : {z : Fin n → ℝ × ℝ | ε ≤ |σ - σ|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε (by simpa using h)
        change 0 = (Measure.pi fun _ : Fin n ↦ μ).real {z | ε ≤ |σ - σ|}
        rw [hemp, measureReal_empty])
  have hY_aem (n : ℕ) : AEMeasurable
      (fun z : Fin n → ℝ × ℝ ↦ √(n : ℝ) * (concomitantLStatistic J h z - cT) / σ)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    ((((aemeasurable_concomitantLStatistic hnoAtoms hJ_diff hJ_deriv_cont hh_meas n).sub
      aemeasurable_const).const_mul _).div_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_u_std hY_aem fun ε hε ↦ ?_
  let η : ℝ := ε * σ
  have hη_pos : 0 < η := mul_pos hε hσ_sqrt_pos
  have h1 := tendsto_measureReal_abs_sandstromRem1_ge hJ_diff hJ_deriv_cont hh_meas hh_mem
    (by positivity : 0 < η / 3)
  have h2 := tendsto_measureReal_abs_sandstromRemDiag_add_off_ge hJ_deriv_cont hh_meas hh_mem
    (by positivity : 0 < η / 3)
  have h3 := tendsto_measureReal_abs_sandstromRem2_ge hJ_diff hJ_deriv_cont hh_meas hh_mem
    (by positivity : 0 < η / 3)
  let S (n : ℕ) : ℝ := if hn : 2 ≤ n then
    have : NeZero n := ⟨by omega⟩
    let Pn := Measure.pi fun _ : Fin n ↦ μ
    Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem1 μ J h z|} +
      Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤
        |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} +
      Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem2 μ J h z|}
    else 0
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have heq : S = fun n ↦
        (if hn : 2 ≤ n then have : NeZero n := ⟨by omega⟩;
          (Measure.pi fun _ : Fin n ↦ μ).real {z | η / 3 ≤ |sandstromRem1 μ J h z|} else 0) +
        (if 2 ≤ n then
          (Measure.pi fun _ : Fin n ↦ μ).real
            {z | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} else 0) +
        (if hn : 2 ≤ n then have : NeZero n := ⟨by omega⟩;
          (Measure.pi fun _ : Fin n ↦ μ).real {z | η / 3 ≤ |sandstromRem2 μ J h z|} else 0) := by
      ext n
      by_cases hn : 2 ≤ n
      · simp [S, hn]
      · simp [S, hn]
    rw [heq]
    simpa only [add_zero] using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_) hS_lim
  have : NeZero n := ⟨by omega⟩
  let Pn := Measure.pi fun _ : Fin n ↦ μ
  let E_notInj : Set (Fin n → ℝ × ℝ) :=
    {z : Fin n → ℝ × ℝ | ¬ Function.Injective (fun k : Fin n ↦ (z k).1)}
  have hE_null : Pn.real E_notInj = 0 := by
    rw [Measure.real, ae_iff.mp (MeasureTheory.ae_injective_comp_pi (μ := μ) measurable_fst n),
      ENNReal.toReal_zero]
  have hsub : {z : Fin n → ℝ × ℝ |
        ε ≤ dist (√(n : ℝ) * (concomitantLStatistic J h z - cT) / σ)
          (√(n : ℝ) * orderedUStatistic K z / σ)} ⊆
      E_notInj ∪ ({z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem1 μ J h z|} ∪
        {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} ∪
        {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem2 μ J h z|}) := fun z hz ↦ by
    by_cases hinj : Function.Injective (fun k : Fin n ↦ (z k).1)
    · right
      have hdist_eq :
          dist (√(n : ℝ) * (concomitantLStatistic J h z - cT) / σ)
            (√(n : ℝ) * orderedUStatistic K z / σ) =
            |√(n : ℝ) * (concomitantLStatistic J h z - cT) -
              √(n : ℝ) * orderedUStatistic K z| / σ := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hσ_sqrt_pos]
      have hη_le : η ≤ |√(n : ℝ) * (concomitantLStatistic J h z - cT) -
          √(n : ℝ) * orderedUStatistic K z| := by
        change ε ≤ dist (√(n : ℝ) * (concomitantLStatistic J h z - cT) / σ)
          (√(n : ℝ) * orderedUStatistic K z / σ) at hz
        rwa [hdist_eq, le_div_iff₀ hσ_sqrt_pos] at hz
      rw [concomitantLStatistic_sub_uStat_eq μ J h hn hinj] at hη_le
      by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
      obtain ⟨⟨h1', h2'⟩, h3'⟩ := hnot
      have htri : |sandstromRem1 μ J h z + sandstromRemDiag μ J h z +
            sandstromRemOff μ J h z + sandstromRem2 μ J h z| ≤
          |sandstromRem1 μ J h z| + |sandstromRemDiag μ J h z + sandstromRemOff μ J h z| +
            |sandstromRem2 μ J h z| := by
        rw [show sandstromRem1 μ J h z + sandstromRemDiag μ J h z +
            sandstromRemOff μ J h z + sandstromRem2 μ J h z =
            sandstromRem1 μ J h z + (sandstromRemDiag μ J h z + sandstromRemOff μ J h z) +
              sandstromRem2 μ J h z by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [hη_le.trans htri]
    · left; exact hinj
  have hS_eq : S n =
      Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem1 μ J h z|} +
        Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤
          |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} +
        Pn.real {z : Fin n → ℝ × ℝ | η / 3 ≤ |sandstromRem2 μ J h z|} := by
    dsimp only [Pn]; simp [S, hn]
  rw [hS_eq]
  calc Pn.real {z : Fin n → ℝ × ℝ | ε ≤ dist (√(n : ℝ) * (concomitantLStatistic J h z - cT) / σ)
          (√(n : ℝ) * orderedUStatistic K z / σ)}
      ≤ Pn.real (E_notInj ∪ ({z | η / 3 ≤ |sandstromRem1 μ J h z|} ∪
          {z | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} ∪
          {z | η / 3 ≤ |sandstromRem2 μ J h z|})) := measureReal_mono hsub
    _ ≤ Pn.real E_notInj + Pn.real ({z | η / 3 ≤ |sandstromRem1 μ J h z|} ∪
          {z | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|} ∪
          {z | η / 3 ≤ |sandstromRem2 μ J h z|}) := measureReal_union_le _ _
    _ ≤ 0 + (Pn.real ({z | η / 3 ≤ |sandstromRem1 μ J h z|} ∪
            {z | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|}) +
          Pn.real {z | η / 3 ≤ |sandstromRem2 μ J h z|}) :=
        add_le_add hE_null.le (measureReal_union_le _ _)
    _ ≤ (Pn.real {z | η / 3 ≤ |sandstromRem1 μ J h z|} +
            Pn.real {z | η / 3 ≤ |sandstromRemDiag μ J h z + sandstromRemOff μ J h z|}) +
          Pn.real {z | η / 3 ≤ |sandstromRem2 μ J h z|} := by
        rw [zero_add]; exact add_le_add (measureReal_union_le _ _) le_rfl

/-! ### 3. Base Case and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section BaseAndSharpness

/-- **Unit-weight base case ($J \equiv 1$) under standard Lean axioms**: when $J \equiv 1$,
$T_n(1, h; Z)$ reduces to the i.i.d. sample mean $n^{-1} \sum_{k=0}^{n-1} h(X_k, Y_k)$, so for
any $\mu$ and $h \in L^2(\mu)$ with $v = \mathrm{Var}_\mu(h) > 0$,
$\sqrt{n}(T_n(1, h; Z) - \mathbb{E}_\mu[h]) / \sqrt{v} \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem sandstrom_concomitant_lstatistic_clt_unit_weight
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    (hv_pos : 0 < Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ]) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
        √(n : ℝ) * (concomitantLStatistic (fun _ ↦ 1) h z -
          ∫ p : ℝ × ℝ, (1 : ℝ) * h p.1 p.2 ∂μ) /
          √(Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ]))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) := by
  let g : (Fin 1 → ℝ × ℝ) → ℝ := fun u ↦ h (u 0).1 (u 0).2
  let Φ : (Fin 1 → ℝ × ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_funUnique μ (Fin 1)
  have hg_sym : IsSymmetricKernel g := fun e u ↦ by
    congr 1; funext i; rw [Function.comp_apply, Subsingleton.elim (e i) i]
  have hg_mem : MemLp g 2 (Measure.pi fun _ : Fin 1 ↦ μ) := hh_mem.comp_measurePreserving hmp
  have hmean : uStatMean (r := 0) μ g = ∫ p : ℝ × ℝ, (1 : ℝ) * h p.1 p.2 ∂μ := by
    rw [uStatMean_def]; simp_rw [one_mul]
    exact hmp.integral_comp' (g := fun p : ℝ × ℝ ↦ h p.1 p.2)
  have hproj : uStatProj1 (r := 0) μ g =
      fun p : ℝ × ℝ ↦ h p.1 p.2 - ∫ q : ℝ × ℝ, (1 : ℝ) * h q.1 q.2 ∂μ := by
    ext p; rw [uStatProj1_def, hmean]
    simp_rw [show ∀ u : Fin 1 → ℝ × ℝ, g (Function.update u 0 p) = h p.1 p.2 from
      fun _ ↦ by simp [g]]
    rw [integral_const, probReal_univ, one_smul]
  have hvar : (((0 : ℕ) + 1 : ℝ) ^ 2) * Var[uStatProj1 (r := 0) μ g; μ] =
      Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ] := by
    rw [hproj, variance_sub_const hh_mem.aestronglyMeasurable]; ring
  have hU_eq (n : ℕ) (z : Fin n → ℝ × ℝ) :
      orderedUStatistic g z = concomitantLStatistic (fun _ ↦ 1) h z := by
    rw [concomitantLStatistic_one, orderedUStatistic_def, smul_eq_mul]
    let Ψ : (Fin 1 ↪ Fin n) ≃ Fin n :=
      ⟨fun e ↦ e 0, fun k ↦ ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun e ↦ DFunLike.ext _ _ fun a ↦ by rw [Subsingleton.elim a 0]; rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr Ψ, Fintype.card_fin,
      Fintype.sum_equiv Ψ (fun e ↦ g (z ∘ e)) (fun k ↦ h (z k).1 (z k).2) (fun _ ↦ rfl)]
  have hclt := tendstoInDistribution_orderedUStatistic (r := 0) μ hg_sym hg_mem
  have hv_nn : NNReal.mk ((((0 : ℕ) + 1 : ℝ) ^ 2) * Var[uStatProj1 (r := 0) μ g; μ])
      (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
      ⟨(√(Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ])) ^ 2, sq_nonneg _⟩ := by
    ext; change (((0 : ℕ) + 1 : ℝ) ^ 2) * Var[uStatProj1 (r := 0) μ g; μ] =
      (√(Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ])) ^ 2; rw [hvar, Real.sq_sqrt hv_pos.le]
  rw [hv_nn] at hclt; simp_rw [hU_eq, hmean] at hclt
  let c₀ : ℝ := √(Var[fun p : ℝ × ℝ ↦ h p.1 p.2; μ])
  let v₀ : ℝ≥0 := ⟨c₀ ^ 2, sq_nonneg c₀⟩
  have : IsProbabilityMeasure (gaussianReal 0 v₀) := inferInstance
  exact tendstoInDistribution_div_gaussianReal_std (Real.sqrt_pos.mpr hv_pos)
    hclt (HasLaw.id (μ := gaussianReal 0 v₀)) HasLaw.id (fun _ ↦ aemeasurable_const)
    (fun ε hε ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      have hemp : {z : Fin n → ℝ × ℝ | ε ≤ |c₀ - c₀|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε (by simpa using h)
      change 0 = (Measure.pi fun _ : Fin n ↦ μ).real {z | ε ≤ |c₀ - c₀|}
      rw [hemp, measureReal_empty]))

/-- **Hypothesis-sharpness witness 1 (Necessity of `0 < sandstromConcomitantVar μ J h`)**:
when $h \equiv 0$, $J \equiv 1$, and
$\mu = \mathrm{unitUniformMeasure} \otimes \mathrm{unitUniformMeasure}$, all regularity hypotheses
hold, yet $\sigma^2 = 0$ and the standardized ratio is identically $0$, contradicting convergence
in distribution to `gaussianReal 0 1`. -/
theorem not_exists_sandstrom_clt_without_nonzero_var :
    let μ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
    let J : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsProbabilityMeasure μ ∧ NullSingletonClass (μ.map Prod.fst) ∧
      sandstromConcomitantVar μ J h = 0 ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
          √(n : ℝ) * (concomitantLStatistic J h z -
            ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
            √(sandstromConcomitantVar μ J h))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) := by
  intro μ J h
  have hfst : μ.map Prod.fst = unitUniformMeasure := by simp [μ]
  have hα : condMeanGivenFst μ h = fun _ ↦ 0 := funext fun _ ↦ by simp [condMeanGivenFst_def, h]
  have hτ : condVarGivenFst μ h = fun _ ↦ 0 := funext fun x ↦ by
    rw [condVarGivenFst_def, hα]; simp [h]
  have hσ : sandstromConcomitantVar μ J h = 0 := by
    rw [sandstromConcomitantVar_def, sandstromConcomitantVar11_def]
    simp only [hα, (improperStieltjesIntegral_const_right _ 0).2, sandstromConcomitantVar22_def, hτ,
      mul_zero, integral_zero, add_zero]
  refine ⟨inferInstance, hfst.symm ▸ inferInstance, hσ, fun hclt ↦ ?_⟩
  have hsup := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (one_ne_zero : (1 : ℝ≥0) ≠ 0) hclt.forall_aemeasurable
    (HasLaw.id (μ := gaussianReal 0 1))).mp hclt
  have hle_n (n : ℕ) : (1 / 2 : ℝ) ≤ sSup (Set.range fun x : ℝ ↦
      |(Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ |
        √(n : ℝ) * (concomitantLStatistic J h z -
          ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
          √(sandstromConcomitantVar μ J h) ≤ x} - cdf (gaussianReal 0 1) x|) := by
    have hzero : ∀ (k : ℕ) (z : Fin k → ℝ × ℝ),
        √(k : ℝ) * (concomitantLStatistic J h z -
          ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
          √(sandstromConcomitantVar μ J h) = 0 := fun _ _ ↦ by simp [concomitantLStatistic_def, h]
    have h0 := le_csSup (bddAbove_range_abs_measureReal_le_sub (Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 1) (fun z : Fin n → ℝ × ℝ ↦ √(n : ℝ) * (concomitantLStatistic J h z -
        ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
        √(sandstromConcomitantVar μ J h)) id) ⟨(0 : ℝ), rfl⟩
    have hm0 : (Measure.pi fun _ : Fin n ↦ μ).real {z : Fin n → ℝ × ℝ | √(n : ℝ) *
        (concomitantLStatistic J h z - ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ)
        / √(sandstromConcomitantVar μ J h) ≤ 0} = 1 := by
      simp_rw [hzero]; rw [show {z : Fin n → ℝ × ℝ | (0 : ℝ) ≤ 0} = Set.univ from by ext _; simp,
        probReal_univ]
    dsimp only at h0
    have hcdf_g : (gaussianReal 0 1).real {ω' : ℝ | id ω' ≤ 0} = cdf (gaussianReal 0 1) 0 :=
      (cdf_eq_real (gaussianReal 0 1) 0).symm
    rw [hm0, hcdf_g, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    norm_num at h0
    exact h0.trans_eq (by
      congr 1; congr 1; funext x; congr 1
      simp_rw [show ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ = 0 by simp [h],
        sub_zero]
      exact congrArg _ (cdf_eq_real (gaussianReal 0 1) x).symm)
  have hlim := ge_of_tendsto' hsup hle_n
  norm_num at hlim

/-- **Hypothesis-sharpness witness 2 (Pointwise finite conditional moments do not imply $L^2$)**:
on $\mu = \mathrm{unitUniformMeasure} \otimes \mathrm{unitUniformMeasure}$,
$h(x, y) = x^{-1}\mathbf{1}_{(0, 1)}(x)$ has integrable slices and $\tau_h^2(x) = 0$ under
$\kappa(x)$ for every $x$, yet $h \notin L^2(\mu)$. -/
theorem condMean_condVar_integrable_not_memLp_two :
    let μ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
    let h : ℝ → ℝ → ℝ := fun x _ ↦ if x ∈ Ioo (0 : ℝ) 1 then x⁻¹ else 0
    IsProbabilityMeasure μ ∧ NullSingletonClass (μ.map Prod.fst) ∧
      (∀ x : ℝ, Integrable (fun y ↦ h x y) (condDistrib Prod.snd Prod.fst μ x)) ∧
      (∀ x : ℝ, Integrable (fun y ↦ (h x y - condMeanGivenFst μ h x) ^ 2)
        (condDistrib Prod.snd Prod.fst μ x) ∧ condVarGivenFst μ h x = 0) ∧
      ¬ MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ := by
  intro μ h
  have hfst : μ.map Prod.fst = unitUniformMeasure := by simp [μ]
  have hmean_eq (x : ℝ) : condMeanGivenFst μ h x = h x 0 := by
    rw [condMeanGivenFst_def]; change ∫ _, h x 0 ∂(condDistrib Prod.snd Prod.fst μ x) = h x 0
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨inferInstance, hfst.symm ▸ inferInstance, fun x ↦ integrable_const _, fun x ↦ ?_,
    fun hmem ↦ ?_⟩
  · have hz : (fun y : ℝ ↦ (h x y - condMeanGivenFst μ h x) ^ 2) = fun _ ↦ 0 := by
      ext y; rw [hmean_eq x]; simp [h]
    exact ⟨hz ▸ integrable_zero ℝ ℝ _, by rw [condVarGivenFst_def, hz, integral_zero]⟩
  · have h1 : Integrable (fun x : ℝ ↦ (h x 0) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [← unitUniformMeasure_eq_Ioo]
      simpa only [h, integral_const, probReal_univ, one_smul] using
        hmem.integrable_sq.integral_prod_left
    have hnot := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one (s := -(2 : ℝ))).not.mpr
      (by norm_num)
    refine hnot (h1.congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [h, ite_eq_left hx, Real.rpow_neg hx.1.le, Real.rpow_two, inv_pow]

/-- **Joint Non-Vacuity Witness with Genuine $y$-Dependence**: on
$\mu = \mathrm{unitUniformMeasure} \otimes \mathrm{unitUniformMeasure}$, $J = \mathrm{id}$,
$h(x, y) = x + y$, and $\alpha(x) = x + 1/2$, all regularity hypotheses of
`sandstrom_concomitant_lstatistic_clt` hold simultaneously with $\sigma_{11}^2(\alpha) = 1/45$,
$\sigma_{22}^2 = 1/36$, and $\sigma^2(\alpha) = 1/20 > 0$. -/
theorem sandstrom_concomitant_lstatistic_clt_yDep_witness :
    let μ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
    let J : ℝ → ℝ := id
    let h : ℝ → ℝ → ℝ := fun x y ↦ x + y
    let α : ℝ → ℝ := fun x ↦ x + 1 / 2
    sandstromConcomitantVar11By μ J α = 1 / 45 ∧
      sandstromConcomitantVar22 μ J h = 1 / 36 ∧
      sandstromConcomitantVarBy μ J h α = 1 / 20 ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
          √(n : ℝ) * (concomitantLStatistic J h z -
            ∫ p : ℝ × ℝ, J (cdf (μ.map Prod.fst) p.1) * h p.1 p.2 ∂μ) /
            √(sandstromConcomitantVarBy μ J h α))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) := by
  intro μ J h α
  have hfst : μ.map Prod.fst = unitUniformMeasure := by simp [μ]
  have hnoAtoms : NullSingletonClass (μ.map Prod.fst) := hfst.symm ▸ inferInstance
  have hJ_diff : DifferentiableOn ℝ J (Icc (0 : ℝ) 1) := differentiable_id.differentiableOn
  have hJ_deriv : ContinuousOn (deriv J) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (deriv (id : ℝ → ℝ)) (Icc 0 1); rw [deriv_id']; exact continuousOn_const
  have hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2) := measurable_fst.add measurable_snd
  have h_id_mem : MemLp (id : ℝ → ℝ) 2 unitUniformMeasure :=
    memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure
      aestronglyMeasurable_id 2
  have hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ :=
    (h_id_mem.comp_measurePreserving measurePreserving_fst).add
      (h_id_mem.comp_measurePreserving measurePreserving_snd)
  have hκ : condDistrib Prod.snd Prod.fst μ =ᵐ[μ.map Prod.fst]
      Kernel.const ℝ unitUniformMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
      (by simp [μ, hfst, Measure.compProd_const])
  have hα_ae : α =ᵐ[μ.map Prod.fst] condMeanGivenFst μ h := by
    have h_id_int : Integrable (fun y : ℝ ↦ y) unitUniformMeasure :=
      h_id_mem.integrable one_le_two
    filter_upwards [hκ] with x hx
    rw [condMeanGivenFst_def, hx, Kernel.const_apply, show (fun y ↦ h x y) = fun y ↦ x + y from rfl,
      integral_add (integrable_const x) h_id_int, integral_const, probReal_univ, one_smul,
      integral_unitUniformMeasure, integral_id]
    dsimp only [α]; norm_num
  have hα_rc : ∀ x, ContinuousWithinAt α (Ici x) x := fun x ↦
    (continuous_id.add continuous_const).continuousWithinAt
  have hα_bv : IsLocallyBV α := monotone_id.isLocallyBV.add (isLocallyBV_const (1 / 2))
  have hshift_imp {φ : ℝ → ℝ} (hφ : ImproperStieltjesIntegrable φ id) :
      ImproperStieltjesIntegrable φ α ∧
        improperStieltjesIntegral φ α = improperStieltjesIntegral φ id := by
    obtain ⟨L, hL⟩ := hφ
    have hL' : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ α p.1 p.2)
        (atBot ×ˢ atTop) (𝓝 L) := hL.congr' (by
      filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))] with p hp
      exact (localStieltjesIntegral_add_const_right φ monotone_id.isLocallyBV
        (fun t ↦ continuous_id.continuousWithinAt) (1 / 2) (hp.1.trans hp.2)).symm)
    exact ⟨⟨L, hL'⟩, by
      rw [improperStieltjesIntegral_def, improperStieltjesIntegral_def, hL.limUnder_eq,
        hL'.limUnder_eq]⟩
  have hwt0 : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf unitUniformMeasure x * (1 - cdf unitUniformMeasure x))) id := by
    have hdom : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc])).integrable_indicator
        measurableSet_Icc
    have hm : Measurable
        (fun x : ℝ ↦ √(cdf unitUniformMeasure x * (1 - cdf unitUniformMeasure x))) :=
      ((cdf unitUniformMeasure).mono.measurable.mul
        (measurable_const.sub (cdf unitUniformMeasure).mono.measurable)).sqrt
    have hwt_int : Integrable (fun x : ℝ ↦
        √(cdf unitUniformMeasure x * (1 - cdf unitUniformMeasure x))) volume := by
      refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), cdf_unitUniformMeasure]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, min_eq_left hx.2, max_eq_right hx.1]
        exact Real.sqrt_le_one.mpr (by nlinarith [hx.1, hx.2])
      · rw [Set.indicator_of_notMem hx]
        rcases not_and_or.mp (mt (fun h01 : 0 ≤ x ∧ x ≤ 1 ↦ h01) hx) with h0 | h1
        · rw [min_eq_left ((not_le.mp h0).le.trans zero_le_one), max_eq_left (not_le.mp h0).le,
            zero_mul, Real.sqrt_zero]
        · rw [min_eq_right (not_le.mp h1).le, max_eq_right zero_le_one, sub_self, mul_zero,
            Real.sqrt_zero]
    rw [show (id : ℝ → ℝ) = fun x : ℝ ↦ (1 : ℝ) * x from funext fun x ↦ (one_mul x).symm]
    exact (improperStieltjesIntegral_const_mul_id 1 hwt_int).1
  have hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf (μ.map Prod.fst) x * (1 - cdf (μ.map Prod.fst) x))) α := by
    rw [hfst]; exact (hshift_imp hwt0).1
  have hσ11 : sandstromConcomitantVar11By μ J α = 1 / 45 := by
    rw [sandstromConcomitantVar11By_def, hfst]
    have hα_int_eq (z : ℝ) :
        improperStieltjesIntegral
            (fun x ↦ (min (cdf unitUniformMeasure x) (cdf unitUniformMeasure z) -
              cdf unitUniformMeasure x * cdf unitUniformMeasure z) * J (cdf unitUniformMeasure x) *
              J (cdf unitUniformMeasure z)) α =
          improperStieltjesIntegral
            (fun x ↦ (min (cdf unitUniformMeasure x) (cdf unitUniformMeasure z) -
              cdf unitUniformMeasure x * cdf unitUniformMeasure z) *
              (id (cdf unitUniformMeasure x)) * (id (cdf unitUniformMeasure z))) id :=
      (hshift_imp (improperStieltjesIntegral_inner_cov_cdf_eq hJ_diff hJ_deriv
        monotone_id.isLocallyBV (fun t ↦ continuous_id.continuousWithinAt) h_id_mem hwt0 z).1).2
    simp_rw [hα_int_eq]
    exact (hshift_imp sandstromInfluence_witness.1).2.trans sandstromInfluence_witness.2.1
  have hσ22 : sandstromConcomitantVar22 μ J h = 1 / 36 := by
    rw [sandstromConcomitantVar22_def, hfst]
    have hτ_ae : condVarGivenFst μ h =ᵐ[unitUniformMeasure] fun _ : ℝ ↦ (1 / 12 : ℝ) := by
      have hid_ii : IntervalIntegrable (fun y : ℝ ↦ y) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      have hp2_ii : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) volume 0 1 :=
        (continuous_pow 2).intervalIntegrable 0 1
      filter_upwards [hfst ▸ hκ, hfst ▸ hα_ae] with x hx_κ hx_α
      rw [condVarGivenFst_def, hx_κ, Kernel.const_apply, ← hx_α,
        show (fun y : ℝ ↦ (h x y - α x) ^ 2) = fun y ↦ y ^ 2 - y + 1 / 4 from funext fun y ↦ by
          simp only [h, α]; ring,
        integral_unitUniformMeasure,
        intervalIntegral.integral_add (hp2_ii.sub hid_ii) intervalIntegrable_const,
        intervalIntegral.integral_sub hp2_ii hid_ii, integral_pow, integral_id,
        intervalIntegral.integral_const]
      norm_num
    have hint_eq : (fun x : ℝ ↦ (J (cdf unitUniformMeasure x)) ^ 2 * condVarGivenFst μ h x) =ᵐ[
        unitUniformMeasure] fun x : ℝ ↦ x ^ 2 * (1 / 12 : ℝ) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure, hτ_ae] with x hx hτx
      rw [hτx, show J (cdf unitUniformMeasure x) = x by
        simp [J, cdf_unitUniformMeasure, min_eq_left hx.2, max_eq_right hx.1]]
    rw [integral_congr_ae hint_eq, integral_unitUniformMeasure,
      show ∫ x : ℝ in (0 : ℝ)..1, x ^ 2 * (1 / 12 : ℝ) =
        (∫ x : ℝ in (0 : ℝ)..1, x ^ 2) * (1 / 12 : ℝ) from intervalIntegral.integral_mul_const _ _,
      integral_pow]
    norm_num
  have hσ : sandstromConcomitantVarBy μ J h α = 1 / 20 := by
    rw [sandstromConcomitantVarBy_def, hσ11, hσ22]; norm_num
  exact ⟨hσ11, hσ22, hσ, sandstrom_concomitant_lstatistic_clt hnoAtoms α hJ_diff hJ_deriv
    hh_meas hh_mem hα_ae hα_rc hα_bv hα_wt (by rw [hσ]; norm_num)⟩

end BaseAndSharpness

end ProbabilityTheory

end
