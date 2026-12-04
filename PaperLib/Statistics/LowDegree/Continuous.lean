module

public import PaperLib.Probability.Moments.PolynomialChaos.Completeness
public import PaperLib.Probability.Gaussian.ProductGaussianHermite
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

/-!
# Continuous Low-Degree Likelihood Ratio Projections and Divergence

This module develops the Hilbert-space theory of the degree-$D$ projected likelihood ratio and
low-degree $\chi^2$-divergence on finite-dimensional Euclidean spaces `ι → ℝ`:

1. **Degree-$D$ likelihood ratio projection (`MeasureTheory.IsLowDegreeLikelihoodRatio`,
   `MeasureTheory.HasLowDegreeLikelihoodRatio`, `MeasureTheory.lowDegreeLikelihoodRatio`)**:
   characterizes the $L^2(\nu)$-projection $L^{\le D}$ of $d\mu/d\nu$ onto polynomials of total
   degree at most $D$ via Riesz pairing against `mvPolynomialEvalLp hexp p`, remaining well-defined
   under degree-$D$ $\mu$-integrability even when $\chi^2(\mu \Vert \nu) = \infty$.
2. **Low-degree $\chi^2$-divergence (`MeasureTheory.lowDegreeChiSqDiv`)**:
   defines $\chi^2_{\le D}(\mu \Vert \nu) = \|L^{\le D}\|_{L^2(\nu)}^2 - 1 \in [0, \infty]$
   (taking `⊤` when the projection does not exist), proves monotonicity in $D$, unconditional
   domination $\chi^2_{\le D}(\mu \Vert \nu) \le \chi^2(\mu \Vert \nu)$, and the unit-sphere
   variational characterization `isGreatest_sq_integral_unitSphere_lowDegreeChiSqDiv`.
3. **Product Gaussian Hermite Parseval formula**:
   expresses `lowDegreeLikelihoodRatio` and `lowDegreeChiSqDiv` against heterogeneous product
   Gaussian null laws `piGaussianReal μ₀ v₀` in `scaledGaussianHermitePiBasis`, accompanied by
   a singular Dirac non-vacuity witness on `Fin 1 → ℝ`.

## Main definitions

- `MeasureTheory.IsLowDegreeLikelihoodRatio`, `MeasureTheory.HasLowDegreeLikelihoodRatio`,
  `MeasureTheory.lowDegreeLikelihoodRatio`, `MeasureTheory.lowDegreeChiSqDiv`.

## Main results

- `MeasureTheory.IsLowDegreeLikelihoodRatio.eq`,
  `MeasureTheory.IsLowDegreeLikelihoodRatio.one_le_norm`,
  `MeasureTheory.IsLowDegreeLikelihoodRatio.isGreatest_integral_unitSphere`.
- `MeasureTheory.hasLowDegreeLikelihoodRatio_of_chiSqDiv_ne_top`,
  `MeasureTheory.lowDegreeLikelihoodRatio_eq_starProjection_rnDeriv`.
- `MeasureTheory.lowDegreeChiSqDiv_mono`, `MeasureTheory.lowDegreeChiSqDiv_le_chiSqDiv`,
  `MeasureTheory.isGreatest_sq_integral_unitSphere_lowDegreeChiSqDiv`.
- `MeasureTheory.isLowDegreeLikelihoodRatio_piGaussianReal_sum`,
  `MeasureTheory.lowDegreeChiSqDiv_piGaussianReal_eq_ofReal_sum`,
  `MeasureTheory.fin_one_dirac_lowDegreeChiSqDiv_witness`.
-/

public section

open scoped BigOperators Finset NNReal Nat RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open PaperLib.MeasureTheory (coeFn_mvPolynomialEvalLp
  integrable_mvPolynomial_of_exists_integrable_exp isFiniteMeasure_of_exists_integrable_exp
  memLp_mvPolynomial_of_exists_integrable_exp mvPolynomialEvalLp totalDegSubspaceLp
  totalDegSubspaceLp_def)
open PaperLib.MvPolynomial (mem_totalDegSubmodule_iff totalDegSubmodule)
open PaperLib.ProbabilityTheory (eval_scaledMvHermite exists_integrable_exp_piGaussianReal
  mem_totalDegMultiIndexFinset_iff mvPolynomialEvalLp_scaledMvHermite
  orthonormal_scaledGaussianHermitePiBasis piGaussianReal scaledGaussianHermitePiBasis
  scaledMvHermite totalDegMultiIndexFinset totalDegSubmodule_eq_span_scaledMvHermite
  totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis)

namespace MeasureTheory

section LowDegreeProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate expressing that `g ∈ totalDegSubspaceLp hexp D` represents the degree-`D`
$L^2(\nu)$-projection of the likelihood ratio `dμ/dν` via polynomial moments. -/
def IsLowDegreeLikelihoodRatio (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) (g : Lp ℝ 2 ν) : Prop :=
  g ∈ totalDegSubspaceLp hexp D ∧
    ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
        ⟪g, mvPolynomialEvalLp hexp p⟫ = ∫ x, MvPolynomial.eval x p ∂μ

/-- Definitional unfolding of `MeasureTheory.IsLowDegreeLikelihoodRatio`. -/
lemma isLowDegreeLikelihoodRatio_def (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) (g : Lp ℝ 2 ν) :
    IsLowDegreeLikelihoodRatio μ ν hexp D g =
      (g ∈ totalDegSubspaceLp hexp D ∧
        ∀ p ∈ totalDegSubmodule ι D,
          Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
            ⟪g, mvPolynomialEvalLp hexp p⟫ = ∫ x, MvPolynomial.eval x p ∂μ) := by
  rfl

/-- Iff characterization of `MeasureTheory.IsLowDegreeLikelihoodRatio`. -/
lemma isLowDegreeLikelihoodRatio_iff {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} :
    IsLowDegreeLikelihoodRatio μ ν hexp D g ↔
      g ∈ totalDegSubspaceLp hexp D ∧
        ∀ p ∈ totalDegSubmodule ι D,
          Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
            ⟪g, mvPolynomialEvalLp hexp p⟫ = ∫ x, MvPolynomial.eval x p ∂μ := by
  exact Iff.rfl

/-- Any `IsLowDegreeLikelihoodRatio` witness lies in `totalDegSubspaceLp hexp D`. -/
theorem IsLowDegreeLikelihoodRatio.mem_totalDegSubspaceLp {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g) :
    g ∈ totalDegSubspaceLp hexp D :=
  (isLowDegreeLikelihoodRatio_iff.mp hg).1

/-- Any polynomial of degree at most `D` is `μ`-integrable under `IsLowDegreeLikelihoodRatio`. -/
theorem IsLowDegreeLikelihoodRatio.integrable_eval {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ totalDegSubmodule ι D) :
    Integrable (fun x ↦ MvPolynomial.eval x p) μ :=
  ((isLowDegreeLikelihoodRatio_iff.mp hg).2 p hp).1

/-- Riesz pairing identity for `IsLowDegreeLikelihoodRatio` against polynomials of degree `≤ D`. -/
theorem IsLowDegreeLikelihoodRatio.inner_mvPolynomialEvalLp_eq {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ totalDegSubmodule ι D) :
    ⟪g, mvPolynomialEvalLp hexp p⟫ = ∫ x, MvPolynomial.eval x p ∂μ :=
  ((isLowDegreeLikelihoodRatio_iff.mp hg).2 p hp).2

/-- Uniqueness of the degree-`D` likelihood ratio projection in `Lp ℝ 2 ν`. -/
theorem IsLowDegreeLikelihoodRatio.eq {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g₁ g₂ : Lp ℝ 2 ν}
    (hg₁ : IsLowDegreeLikelihoodRatio μ ν hexp D g₁)
    (hg₂ : IsLowDegreeLikelihoodRatio μ ν hexp D g₂) :
    g₁ = g₂ := by
  have hdiff : g₁ - g₂ ∈ totalDegSubspaceLp hexp D :=
    (totalDegSubspaceLp hexp D).sub_mem hg₁.mem_totalDegSubspaceLp hg₂.mem_totalDegSubspaceLp
  rw [totalDegSubspaceLp_def, Submodule.mem_map] at hdiff
  rcases hdiff with ⟨q, hq, hq_eq⟩
  have hnorm_sq : ‖g₁ - g₂‖ ^ 2 = 0 := by
    calc ‖g₁ - g₂‖ ^ 2
        = ⟪g₁ - g₂, g₁ - g₂⟫ := (real_inner_self_eq_norm_sq (g₁ - g₂)).symm
      _ = ⟪g₁ - g₂, mvPolynomialEvalLp hexp q⟫ := by rw [hq_eq]
      _ = ⟪g₁, mvPolynomialEvalLp hexp q⟫ - ⟪g₂, mvPolynomialEvalLp hexp q⟫ :=
          inner_sub_left g₁ g₂ (mvPolynomialEvalLp hexp q)
      _ = (∫ x, MvPolynomial.eval x q ∂μ) - ∫ x, MvPolynomial.eval x q ∂μ := by
          rw [hg₁.inner_mvPolynomialEvalLp_eq hq, hg₂.inner_mvPolynomialEvalLp_eq hq]
      _ = 0 := sub_self _
  have hnorm0 : ‖g₁ - g₂‖ = 0 := by nlinarith [norm_nonneg (g₁ - g₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

omit [DecidableEq ι] in
private lemma norm_sq_mvPolynomialEvalLp {ν : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (p : MvPolynomial ι ℝ) :
    ‖mvPolynomialEvalLp hexp p‖ ^ 2 = ∫ x, MvPolynomial.eval x p ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mvPolynomialEvalLp hexp p] with x hx
  simp [hx, sq]

omit [DecidableEq ι] in
private lemma norm_mvPolynomialEvalLp_one {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν) :
    ‖mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ))‖ = 1 := by
  have hsq : ‖mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ))‖ ^ 2 = 1 := by
    rw [norm_sq_mvPolynomialEvalLp]
    simp
  nlinarith [norm_nonneg (mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ)))]

/-- For probability measures `μ, ν`, every degree-`D` projection satisfies `1 ≤ ‖g‖`. -/
theorem IsLowDegreeLikelihoodRatio.one_le_norm {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g) :
    1 ≤ ‖g‖ := by
  have h1 : (MvPolynomial.C (1 : ℝ) : MvPolynomial ι ℝ) ∈ totalDegSubmodule ι D :=
    mem_totalDegSubmodule_iff.mpr (by simp)
  have hinner := hg.inner_mvPolynomialEvalLp_eq h1
  simp only [MvPolynomial.eval_C, integral_const, probReal_univ, smul_eq_mul, mul_one] at hinner
  have hcs := real_inner_le_norm g (mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ)))
  rw [norm_mvPolynomialEvalLp_one hexp, mul_one, hinner] at hcs
  exact hcs

/-- For probability measures `μ, ν`, every degree-`D` projection satisfies `1 ≤ ‖g‖ ^ 2`. -/
theorem IsLowDegreeLikelihoodRatio.one_le_norm_sq {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g) :
    1 ≤ ‖g‖ ^ 2 := by
  have h := hg.one_le_norm
  nlinarith

/-- Cauchy–Schwarz bound on `|∫ p dμ|` in terms of `‖g‖` and `‖mvPolynomialEvalLp hexp p‖`. -/
theorem IsLowDegreeLikelihoodRatio.integral_eval_le_norm_mul {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ totalDegSubmodule ι D) :
    |∫ x, MvPolynomial.eval x p ∂μ| ≤ ‖g‖ * ‖mvPolynomialEvalLp hexp p‖ := by
  rw [← hg.inner_mvPolynomialEvalLp_eq hp]
  exact abs_real_inner_le_norm g (mvPolynomialEvalLp hexp p)

/-- Squared Cauchy–Schwarz bound `(∫ p dμ)^2 ≤ ‖g‖^2 * ∫ p^2 dν` for polynomials of degree
at most `D`. -/
theorem IsLowDegreeLikelihoodRatio.sq_integral_eval_le {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ totalDegSubmodule ι D) :
    (∫ x, MvPolynomial.eval x p ∂μ) ^ 2 ≤ ‖g‖ ^ 2 * ∫ x, MvPolynomial.eval x p ^ 2 ∂ν := by
  have h := hg.integral_eval_le_norm_mul hp
  have hsq : |∫ x, MvPolynomial.eval x p ∂μ| ^ 2 ≤ (‖g‖ * ‖mvPolynomialEvalLp hexp p‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, norm_sq_mvPolynomialEvalLp] at hsq
  exact hsq

/-- Unit-sphere variational characterization of `‖g‖` for `IsLowDegreeLikelihoodRatio`. -/
theorem IsLowDegreeLikelihoodRatio.isGreatest_integral_unitSphere {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g) :
    IsGreatest
      {r : ℝ | ∃ p ∈ totalDegSubmodule ι D,
        ∫ x, MvPolynomial.eval x p ^ 2 ∂ν = 1 ∧ r = ∫ x, MvPolynomial.eval x p ∂μ}
      ‖g‖ := by
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le zero_lt_one hg.one_le_norm
  refine ⟨?_, ?_⟩
  · have hmem := hg.mem_totalDegSubspaceLp
    rw [totalDegSubspaceLp_def, Submodule.mem_map] at hmem
    rcases hmem with ⟨p₀, hp₀, hp₀_eq⟩
    refine ⟨‖g‖⁻¹ • p₀, (totalDegSubmodule ι D).smul_mem _ hp₀, ?_, ?_⟩
    · rw [← norm_sq_mvPolynomialEvalLp hexp, map_smul, hp₀_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hg_pos), mul_pow, inv_pow]
      field_simp [hg_pos.ne']
    · rw [← hg.inner_mvPolynomialEvalLp_eq ((totalDegSubmodule ι D).smul_mem _ hp₀),
        map_smul, hp₀_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
  · rintro r ⟨p, hp, hp_norm, rfl⟩
    have hnorm : ‖mvPolynomialEvalLp hexp p‖ = 1 := by
      have hsq : ‖mvPolynomialEvalLp hexp p‖ ^ 2 = 1 := by
        rw [norm_sq_mvPolynomialEvalLp, hp_norm]
      nlinarith [norm_nonneg (mvPolynomialEvalLp hexp p)]
    have hle := hg.integral_eval_le_norm_mul hp
    rw [hnorm, mul_one] at hle
    exact le_trans (le_abs_self _) hle

/-- Existence of a degree-`D` $L^2(\nu)$-projection of the likelihood ratio `dμ/dν`. -/
def HasLowDegreeLikelihoodRatio (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) : Prop :=
  ∃ g, IsLowDegreeLikelihoodRatio μ ν hexp D g

/-- Definitional unfolding of `MeasureTheory.HasLowDegreeLikelihoodRatio`. -/
lemma hasLowDegreeLikelihoodRatio_def (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    HasLowDegreeLikelihoodRatio μ ν hexp D =
      (∃ g, IsLowDegreeLikelihoodRatio μ ν hexp D g) := by
  rfl

/-- Iff characterization of `MeasureTheory.HasLowDegreeLikelihoodRatio`. -/
lemma hasLowDegreeLikelihoodRatio_iff {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} :
    HasLowDegreeLikelihoodRatio μ ν hexp D ↔
      ∃ g, IsLowDegreeLikelihoodRatio μ ν hexp D g := by
  exact Iff.rfl

/-- Canonical degree-`D` likelihood ratio projection in `Lp ℝ 2 ν` (returning `0` when
`¬ HasLowDegreeLikelihoodRatio μ ν hexp D`). -/
noncomputable def lowDegreeLikelihoodRatio (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) : Lp ℝ 2 ν := by
  classical
  exact if h : HasLowDegreeLikelihoodRatio μ ν hexp D then
    Classical.choose (hasLowDegreeLikelihoodRatio_iff.mp h) else 0

/-- Definitional unfolding of `MeasureTheory.lowDegreeLikelihoodRatio`. -/
lemma lowDegreeLikelihoodRatio_def (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeLikelihoodRatio μ ν hexp D =
      (by
        classical
        exact if h : HasLowDegreeLikelihoodRatio μ ν hexp D then
          Classical.choose (hasLowDegreeLikelihoodRatio_iff.mp h) else 0) := by
  unfold lowDegreeLikelihoodRatio; rfl

/-- The canonical `lowDegreeLikelihoodRatio` satisfies `IsLowDegreeLikelihoodRatio` when it
exists. -/
theorem isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    IsLowDegreeLikelihoodRatio μ ν hexp D (lowDegreeLikelihoodRatio μ ν hexp D) := by
  classical
  rw [lowDegreeLikelihoodRatio_def]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (hasLowDegreeLikelihoodRatio_iff.mp h)

/-- When no degree-`D` likelihood ratio projection exists, `lowDegreeLikelihoodRatio` is `0`. -/
theorem lowDegreeLikelihoodRatio_eq_zero_of_not {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : ¬ HasLowDegreeLikelihoodRatio μ ν hexp D) :
    lowDegreeLikelihoodRatio μ ν hexp D = 0 := by
  classical
  rw [lowDegreeLikelihoodRatio_def]
  simp only [h, ↓reduceDIte]

/-- The canonical `lowDegreeLikelihoodRatio` always belongs to `totalDegSubspaceLp hexp D`. -/
theorem lowDegreeLikelihoodRatio_mem (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeLikelihoodRatio μ ν hexp D ∈ totalDegSubspaceLp hexp D := by
  by_cases h : HasLowDegreeLikelihoodRatio μ ν hexp D
  · exact (isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h).mem_totalDegSubspaceLp
  · rw [lowDegreeLikelihoodRatio_eq_zero_of_not h]
    exact (totalDegSubspaceLp hexp D).zero_mem

/-- Any witness satisfying `IsLowDegreeLikelihoodRatio` equals `lowDegreeLikelihoodRatio`. -/
theorem lowDegreeLikelihoodRatio_eq_of_is {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} {g : Lp ℝ 2 ν} (hg : IsLowDegreeLikelihoodRatio μ ν hexp D g) :
    lowDegreeLikelihoodRatio μ ν hexp D = g :=
  (isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio
    (hasLowDegreeLikelihoodRatio_iff.mpr ⟨g, hg⟩)).eq hg

/-- Riesz inner-product pairing formula for the canonical `lowDegreeLikelihoodRatio`. -/
theorem inner_lowDegreeLikelihoodRatio_eq {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D)
    {p : MvPolynomial ι ℝ} (hp : p ∈ totalDegSubmodule ι D) :
    ⟪lowDegreeLikelihoodRatio μ ν hexp D, mvPolynomialEvalLp hexp p⟫ =
      ∫ x, MvPolynomial.eval x p ∂μ :=
  (isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h).inner_mvPolynomialEvalLp_eq hp

/-- The constant polynomial `1` is the degree-`D` likelihood ratio projection of `ν` onto itself.
-/
theorem isLowDegreeLikelihoodRatio_self (ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    IsLowDegreeLikelihoodRatio ν ν hexp D
      (mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ))) := by
  rw [isLowDegreeLikelihoodRatio_iff]
  refine ⟨?_, ?_⟩
  · rw [totalDegSubspaceLp_def]
    exact Submodule.mem_map_of_mem (mem_totalDegSubmodule_iff.mpr (by simp))
  · intro p _
    refine ⟨integrable_mvPolynomial_of_exists_integrable_exp hexp p, ?_⟩
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ)),
      coeFn_mvPolynomialEvalLp hexp p] with x hx1 hxp
    rw [hx1, hxp]
    simp [mul_comm]

/-- A measure always admits a degree-`D` likelihood ratio projection with respect to itself. -/
@[simp]
theorem hasLowDegreeLikelihoodRatio_self (ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    HasLowDegreeLikelihoodRatio ν ν hexp D :=
  hasLowDegreeLikelihoodRatio_iff.mpr ⟨_, isLowDegreeLikelihoodRatio_self ν hexp D⟩

/-- The canonical degree-`D` likelihood ratio projection of `ν` with respect to itself is `1`. -/
@[simp]
theorem lowDegreeLikelihoodRatio_self (ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeLikelihoodRatio ν ν hexp D =
      mvPolynomialEvalLp hexp (MvPolynomial.C (1 : ℝ)) :=
  lowDegreeLikelihoodRatio_eq_of_is (isLowDegreeLikelihoodRatio_self ν hexp D)

private lemma isLowDegreeLikelihoodRatio_starProjection_rnDeriv {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    (hχ : chiSqDiv μ ν ≠ ∞) (D : ℕ) :
    let _ : IsFiniteMeasure ν := isFiniteMeasure_of_exists_integrable_exp hexp
    IsLowDegreeLikelihoodRatio μ ν hexp D
      ((totalDegSubspaceLp hexp D).starProjection
        ((memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).toLp fun x ↦ (μ.rnDeriv ν x).toReal)) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_exists_integrable_exp hexp
  let L : Lp ℝ 2 ν := (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).toLp
    fun x ↦ (μ.rnDeriv ν x).toReal
  rw [isLowDegreeLikelihoodRatio_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.starProjection_apply]
    exact SetLike.coe_mem _
  · intro p hp
    refine ⟨integrable_of_memLp_two_of_chiSqDiv_ne_top
      (memLp_mvPolynomial_of_exists_integrable_exp hexp p) hχ, ?_⟩
    have hmem : mvPolynomialEvalLp hexp p ∈ totalDegSubspaceLp hexp D := by
      rw [totalDegSubspaceLp_def]
      exact Submodule.mem_map_of_mem hp
    have hproj : ⟪L - (totalDegSubspaceLp hexp D).starProjection L,
        mvPolynomialEvalLp hexp p⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero L (mvPolynomialEvalLp hexp p) hmem
    rw [inner_sub_left, sub_eq_zero] at hproj
    rw [← hproj, L2.inner_def, integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ),
      coeFn_mvPolynomialEvalLp hexp p] with x hxL hxp
    simp [L, hxL, hxp, mul_comm]

/-- Finite $\chi^2$-divergence implies existence of the degree-`D` likelihood ratio projection. -/
theorem hasLowDegreeLikelihoodRatio_of_chiSqDiv_ne_top {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    (hχ : chiSqDiv μ ν ≠ ∞) (D : ℕ) :
    HasLowDegreeLikelihoodRatio μ ν hexp D :=
  hasLowDegreeLikelihoodRatio_iff.mpr
    ⟨_, isLowDegreeLikelihoodRatio_starProjection_rnDeriv hχ D⟩

/-- When `chiSqDiv μ ν ≠ ∞`, `lowDegreeLikelihoodRatio μ ν hexp D` equals the orthogonal projection
of `dμ/dν` onto `totalDegSubspaceLp hexp D`. -/
theorem lowDegreeLikelihoodRatio_eq_starProjection_rnDeriv {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    (hχ : chiSqDiv μ ν ≠ ∞) (D : ℕ) :
    let _ : IsFiniteMeasure ν := isFiniteMeasure_of_exists_integrable_exp hexp
    lowDegreeLikelihoodRatio μ ν hexp D =
      (totalDegSubspaceLp hexp D).starProjection
        ((memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).toLp fun x ↦ (μ.rnDeriv ν x).toReal) :=
  lowDegreeLikelihoodRatio_eq_of_is (isLowDegreeLikelihoodRatio_starProjection_rnDeriv hχ D)

private lemma isLowDegreeLikelihoodRatio_starProjection_of_le {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (h₂ : HasLowDegreeLikelihoodRatio μ ν hexp D₂) :
    IsLowDegreeLikelihoodRatio μ ν hexp D₁
      ((totalDegSubspaceLp hexp D₁).starProjection
        (lowDegreeLikelihoodRatio μ ν hexp D₂)) := by
  have hg₂ := isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h₂
  rw [isLowDegreeLikelihoodRatio_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.starProjection_apply]
    exact SetLike.coe_mem _
  · intro p hp
    have hp₂ : p ∈ totalDegSubmodule ι D₂ :=
      mem_totalDegSubmodule_iff.mpr
        (le_trans (mem_totalDegSubmodule_iff.mp hp) hD)
    refine ⟨hg₂.integrable_eval hp₂, ?_⟩
    have hmem : mvPolynomialEvalLp hexp p ∈ totalDegSubspaceLp hexp D₁ := by
      rw [totalDegSubspaceLp_def]
      exact Submodule.mem_map_of_mem hp
    have hproj : ⟪lowDegreeLikelihoodRatio μ ν hexp D₂ -
        (totalDegSubspaceLp hexp D₁).starProjection (lowDegreeLikelihoodRatio μ ν hexp D₂),
        mvPolynomialEvalLp hexp p⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ (mvPolynomialEvalLp hexp p) hmem
    rw [inner_sub_left, sub_eq_zero] at hproj
    rw [← hproj]
    exact hg₂.inner_mvPolynomialEvalLp_eq hp₂

/-- Monotonicity of existence of the degree-`D` likelihood ratio projection in the cutoff `D`. -/
theorem HasLowDegreeLikelihoodRatio.mono {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (h₂ : HasLowDegreeLikelihoodRatio μ ν hexp D₂) :
    HasLowDegreeLikelihoodRatio μ ν hexp D₁ :=
  hasLowDegreeLikelihoodRatio_iff.mpr ⟨_, isLowDegreeLikelihoodRatio_starProjection_of_le hD h₂⟩

/-- Projection compatibility: lowering degree from `D₂` to `D₁ ≤ D₂` applies `starProjection`. -/
theorem lowDegreeLikelihoodRatio_eq_starProjection_of_le {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (h₂ : HasLowDegreeLikelihoodRatio μ ν hexp D₂) :
    lowDegreeLikelihoodRatio μ ν hexp D₁ =
      (totalDegSubspaceLp hexp D₁).starProjection (lowDegreeLikelihoodRatio μ ν hexp D₂) :=
  lowDegreeLikelihoodRatio_eq_of_is (isLowDegreeLikelihoodRatio_starProjection_of_le hD h₂)

/-- Degree-`D` low-degree $\chi^2$-divergence $\chi^2_{\le D}(\mu \Vert \nu)$ on `ι → ℝ`.
Takes value `⊤` when `¬ HasLowDegreeLikelihoodRatio μ ν hexp D`. -/
noncomputable def lowDegreeChiSqDiv (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) : ℝ≥0∞ := by
  classical
  exact if HasLowDegreeLikelihoodRatio μ ν hexp D then
    ENNReal.ofReal (‖lowDegreeLikelihoodRatio μ ν hexp D‖ ^ 2 - 1)
  else ⊤

/-- Definitional unfolding of `MeasureTheory.lowDegreeChiSqDiv`. -/
lemma lowDegreeChiSqDiv_def (μ ν : Measure (ι → ℝ))
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeChiSqDiv μ ν hexp D =
      (by
        classical
        exact if HasLowDegreeLikelihoodRatio μ ν hexp D then
          ENNReal.ofReal (‖lowDegreeLikelihoodRatio μ ν hexp D‖ ^ 2 - 1)
        else ⊤) := by
  unfold lowDegreeChiSqDiv; rfl

/-- Explicit `ENNReal.ofReal` formula for `lowDegreeChiSqDiv` when the projection exists. -/
theorem lowDegreeChiSqDiv_eq_ofReal {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    lowDegreeChiSqDiv μ ν hexp D =
      ENNReal.ofReal (‖lowDegreeLikelihoodRatio μ ν hexp D‖ ^ 2 - 1) := by
  classical
  rw [lowDegreeChiSqDiv_def]
  simp only [h, ↓reduceIte]

/-- When no degree-`D` likelihood ratio projection exists, `lowDegreeChiSqDiv` equals `⊤`. -/
theorem lowDegreeChiSqDiv_eq_top {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : ¬ HasLowDegreeLikelihoodRatio μ ν hexp D) :
    lowDegreeChiSqDiv μ ν hexp D = ⊤ := by
  classical
  rw [lowDegreeChiSqDiv_def]
  simp only [h, ↓reduceIte]

/-- Finiteness of `lowDegreeChiSqDiv` under `HasLowDegreeLikelihoodRatio`. -/
theorem lowDegreeChiSqDiv_ne_top {μ ν : Measure (ι → ℝ)}
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    lowDegreeChiSqDiv μ ν hexp D ≠ ∞ := by
  rw [lowDegreeChiSqDiv_eq_ofReal h]
  exact ENNReal.ofReal_ne_top

/-- Real-valued formula `(lowDegreeChiSqDiv μ ν hexp D).toReal = ‖L^{≤D}‖^2 - 1`. -/
theorem toReal_lowDegreeChiSqDiv {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    (lowDegreeChiSqDiv μ ν hexp D).toReal =
      ‖lowDegreeLikelihoodRatio μ ν hexp D‖ ^ 2 - 1 := by
  have hg := isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h
  rw [lowDegreeChiSqDiv_eq_ofReal h, ENNReal.toReal_ofReal (sub_nonneg.mpr hg.one_le_norm_sq)]

/-- Real-valued formula `(lowDegreeChiSqDiv μ ν hexp D).toReal + 1 = ‖L^{≤D}‖^2`. -/
theorem toReal_lowDegreeChiSqDiv_add_one {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    (lowDegreeChiSqDiv μ ν hexp D).toReal + 1 =
      ‖lowDegreeLikelihoodRatio μ ν hexp D‖ ^ 2 := by
  rw [toReal_lowDegreeChiSqDiv h]
  ring

/-- The degree-`D` low-degree $\chi^2$-divergence of a probability measure from itself is zero. -/
@[simp]
theorem lowDegreeChiSqDiv_self (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeChiSqDiv ν ν hexp D = 0 := by
  rw [lowDegreeChiSqDiv_eq_ofReal (hasLowDegreeLikelihoodRatio_self ν hexp D),
    lowDegreeLikelihoodRatio_self, norm_mvPolynomialEvalLp_one hexp]
  norm_num

/-- Monotonicity of `lowDegreeChiSqDiv` in the polynomial degree bound `D`. -/
theorem lowDegreeChiSqDiv_mono {μ ν : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    lowDegreeChiSqDiv μ ν hexp D₁ ≤ lowDegreeChiSqDiv μ ν hexp D₂ := by
  by_cases h₂ : HasLowDegreeLikelihoodRatio μ ν hexp D₂
  · have h₁ : HasLowDegreeLikelihoodRatio μ ν hexp D₁ := h₂.mono hD
    rw [lowDegreeChiSqDiv_eq_ofReal h₁, lowDegreeChiSqDiv_eq_ofReal h₂,
      lowDegreeLikelihoodRatio_eq_starProjection_of_le hD h₂]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm := Submodule.norm_starProjection_apply_le (totalDegSubspaceLp hexp D₁)
      (lowDegreeLikelihoodRatio μ ν hexp D₂)
    have hsq : ‖(totalDegSubspaceLp hexp D₁).starProjection
        (lowDegreeLikelihoodRatio μ ν hexp D₂)‖ ^ 2 ≤
        ‖lowDegreeLikelihoodRatio μ ν hexp D₂‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  · rw [lowDegreeChiSqDiv_eq_top h₂]
    exact le_top

/-- Unconditional domination $\chi^2_{\le D}(\mu \Vert \nu) \le \chi^2(\mu \Vert \nu)$ for
probability measures. -/
theorem lowDegreeChiSqDiv_le_chiSqDiv (μ ν : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν)
    (D : ℕ) :
    lowDegreeChiSqDiv μ ν hexp D ≤ chiSqDiv μ ν := by
  by_cases hχ : chiSqDiv μ ν = ⊤
  · rw [hχ]; exact le_top
  · have h := hasLowDegreeLikelihoodRatio_of_chiSqDiv_ne_top (hexp := hexp) hχ D
    rw [lowDegreeChiSqDiv_eq_ofReal h, lowDegreeLikelihoodRatio_eq_starProjection_rnDeriv hχ D]
    let L : Lp ℝ 2 ν := (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).toLp
      fun x ↦ (μ.rnDeriv ν x).toReal
    have hL_norm : ‖L‖ ^ 2 = (chiSqDiv μ ν).toReal + 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ x, inner ℝ (L x) (L x) ∂ν
          = ∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν := by
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ)]
                with x hx
              simp [L, hx, sq]
        _ = (chiSqDiv μ ν).toReal + 1 := integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ
    have hproj_le : ‖(totalDegSubspaceLp hexp D).starProjection L‖ ^ 2 - 1 ≤
        (chiSqDiv μ ν).toReal := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (Submodule.norm_starProjection_apply_le (totalDegSubspaceLp hexp D) L) 2
      linarith
    calc ENNReal.ofReal (‖(totalDegSubspaceLp hexp D).starProjection L‖ ^ 2 - 1)
        ≤ ENNReal.ofReal (chiSqDiv μ ν).toReal := ENNReal.ofReal_le_ofReal hproj_le
      _ = chiSqDiv μ ν := ENNReal.ofReal_toReal hχ

/-- Unit-sphere variational characterization of `(lowDegreeChiSqDiv μ ν hexp D).toReal`. -/
theorem isGreatest_sq_integral_unitSphere_lowDegreeChiSqDiv {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    IsGreatest
      {r : ℝ | ∃ p ∈ totalDegSubmodule ι D,
        ∫ x, MvPolynomial.eval x p ^ 2 ∂ν = 1 ∧ r = (∫ x, MvPolynomial.eval x p ∂μ) ^ 2 - 1}
      (lowDegreeChiSqDiv μ ν hexp D).toReal := by
  have hg := isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h
  have hmax := hg.isGreatest_integral_unitSphere
  rw [toReal_lowDegreeChiSqDiv h]
  refine ⟨?_, ?_⟩
  · rcases hmax.1 with ⟨p, hp, hp_norm, hval⟩
    exact ⟨p, hp, hp_norm, by rw [← hval]⟩
  · rintro r ⟨p, hp, hp_norm, rfl⟩
    have hle := hg.sq_integral_eval_le hp
    rw [hp_norm, mul_one] at hle
    linarith

end LowDegreeProjection

section HermiteParseval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sq_sum_smul_orthonormal {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : κ → E} (hv : Orthonormal ℝ v)
    (s : Finset κ) (c : κ → ℝ) :
    ‖∑ a ∈ s, c a • v a‖ ^ 2 = ∑ a ∈ s, c a ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  have hsum : ∑ b ∈ s, ⟪v a, c b • v b⟫ = c a := by
    rw [Finset.sum_congr rfl fun b _ ↦ real_inner_smul_right _ _ _]
    have hite : ∀ b ∈ s, c b * ⟪v a, v b⟫ = if a = b then c a else 0 := by
      intro b _
      rw [(orthonormal_iff_ite.mp hv) a b]
      split_ifs with hab
      · subst hab; ring
      · ring
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  rw [hsum, sq]

/-- Explicit Hermite-basis representation of the degree-`D` likelihood ratio projection against a
product Gaussian null measure `piGaussianReal μ₀ v₀` requiring only degree-`D` `μ`-integrability
(without needing `chiSqDiv μ ν ≠ ∞`). -/
theorem isLowDegreeLikelihoodRatio_piGaussianReal_sum (μ : Measure (ι → ℝ))
    (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    IsLowDegreeLikelihoodRatio μ (piGaussianReal μ₀ v₀)
      (exists_integrable_exp_piGaussianReal μ₀ v₀) D
      (∑ a ∈ totalDegMultiIndexFinset ι D,
        (∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
          (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) ∂μ) •
          scaledGaussianHermitePiBasis ℝ μ₀ v₀ hv a) := by
  let hexp := exists_integrable_exp_piGaussianReal μ₀ v₀
  let b := scaledGaussianHermitePiBasis ℝ μ₀ v₀ hv
  let c : (ι → ℕ) → ℝ := fun a ↦
    ∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
      (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) ∂μ
  let g : Lp ℝ 2 (piGaussianReal μ₀ v₀) := ∑ a ∈ totalDegMultiIndexFinset ι D, c a • b a
  rw [isLowDegreeLikelihoodRatio_iff]
  refine ⟨?_, ?_⟩
  · rw [totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis μ₀ v₀ hv hexp D]
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro p hp
    refine ⟨hmom p hp, ?_⟩
    have hp_span : p ∈ Submodule.span ℝ ((fun a ↦ scaledMvHermite μ₀ v₀ a) ''
        ↑(totalDegMultiIndexFinset ι D)) := by
      rwa [← totalDegSubmodule_eq_span_scaledMvHermite μ₀ v₀ hv D]
    induction hp_span using Submodule.span_induction with
    | mem q hq =>
        rcases hq with ⟨a, ha, rfl⟩
        rw [mvPolynomialEvalLp_scaledMvHermite μ₀ v₀ hv hexp a, real_inner_smul_right]
        have hinner : ⟪g, b a⟫ = c a := by
          dsimp only [g, b]
          exact (orthonormal_scaledGaussianHermitePiBasis ℝ μ₀ v₀ hv).inner_left_sum c ha
        rw [hinner]
        have hscale_ne : ∀ i : ι, Real.sqrt ((a i).factorial : ℝ) ≠ 0 := fun i ↦ by positivity
        calc (∏ i, Real.sqrt ((a i).factorial : ℝ)) * c a
            = ∫ x, (∏ i, Real.sqrt ((a i).factorial : ℝ)) *
                (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
                  (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) ∂μ := by
                rw [← integral_const_mul]
          _ = ∫ x, MvPolynomial.eval x (scaledMvHermite μ₀ v₀ a) ∂μ := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
                dsimp only
                rw [← Finset.prod_mul_distrib, eval_scaledMvHermite]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                exact mul_div_cancel₀ _ (hscale_ne i)
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ ih₁ ih₂ =>
        have hq₁' : q₁ ∈ totalDegSubmodule ι D := by
          rw [totalDegSubmodule_eq_span_scaledMvHermite μ₀ v₀ hv D]; exact hq₁
        have hq₂' : q₂ ∈ totalDegSubmodule ι D := by
          rw [totalDegSubmodule_eq_span_scaledMvHermite μ₀ v₀ hv D]; exact hq₂
        have hi₁ := hmom q₁ hq₁'
        have hi₂ := hmom q₂ hq₂'
        rw [map_add, inner_add_right, ih₁ hq₁', ih₂ hq₂']
        have heval : (fun x ↦ MvPolynomial.eval x (q₁ + q₂)) =
            fun x ↦ MvPolynomial.eval x q₁ + MvPolynomial.eval x q₂ := by
          ext x; simp
        rw [heval]
        exact (integral_add hi₁ hi₂).symm
    | smul r q hq ih =>
        have hq' : q ∈ totalDegSubmodule ι D := by
          rw [totalDegSubmodule_eq_span_scaledMvHermite μ₀ v₀ hv D]; exact hq
        rw [map_smul, real_inner_smul_right, ih hq']
        have heval : (fun x ↦ MvPolynomial.eval x (r • q)) =
            fun x ↦ r * MvPolynomial.eval x q := by
          ext x; simp
        rw [heval]
        exact (integral_const_mul r _).symm

/-- Existence of the degree-`D` likelihood ratio projection against `piGaussianReal μ₀ v₀` under
degree-`D` `μ`-integrability. -/
theorem hasLowDegreeLikelihoodRatio_piGaussianReal_of_integrable (μ : Measure (ι → ℝ))
    (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    HasLowDegreeLikelihoodRatio μ (piGaussianReal μ₀ v₀)
      (exists_integrable_exp_piGaussianReal μ₀ v₀) D :=
  hasLowDegreeLikelihoodRatio_iff.mpr
    ⟨_, isLowDegreeLikelihoodRatio_piGaussianReal_sum μ μ₀ v₀ hv D hmom⟩

/-- Explicit Hermite-basis expansion of `lowDegreeLikelihoodRatio` against `piGaussianReal μ₀ v₀`.
-/
theorem lowDegreeLikelihoodRatio_piGaussianReal_eq_sum (μ : Measure (ι → ℝ))
    (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    lowDegreeLikelihoodRatio μ (piGaussianReal μ₀ v₀)
        (exists_integrable_exp_piGaussianReal μ₀ v₀) D =
      ∑ a ∈ totalDegMultiIndexFinset ι D,
        (∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
          (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) ∂μ) •
          scaledGaussianHermitePiBasis ℝ μ₀ v₀ hv a :=
  lowDegreeLikelihoodRatio_eq_of_is
    (isLowDegreeLikelihoodRatio_piGaussianReal_sum μ μ₀ v₀ hv D hmom)

/-- Squared $L^2(\nu)$-norm of `lowDegreeLikelihoodRatio` against `piGaussianReal μ₀ v₀` in the
orthonormal Hermite basis. -/
theorem norm_sq_lowDegreeLikelihoodRatio_piGaussianReal (μ : Measure (ι → ℝ))
    (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    ‖lowDegreeLikelihoodRatio μ (piGaussianReal μ₀ v₀)
        (exists_integrable_exp_piGaussianReal μ₀ v₀) D‖ ^ 2 =
      ∑ a ∈ totalDegMultiIndexFinset ι D,
        (1 / ∏ i, ((a i).factorial : ℝ)) *
          (∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
            (Polynomial.hermite (a i))) ∂μ) ^ 2 := by
  rw [lowDegreeLikelihoodRatio_piGaussianReal_eq_sum μ μ₀ v₀ hv D hmom]
  rw [norm_sq_sum_smul_orthonormal (orthonormal_scaledGaussianHermitePiBasis ℝ μ₀ v₀ hv)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfn : (fun x : ι → ℝ ↦ ∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
      (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) =
      fun x ↦ (∏ i, Real.sqrt ((a i).factorial : ℝ))⁻¹ *
        ∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
          (Polynomial.hermite (a i)) := by
    ext x
    rw [Finset.prod_div_distrib, inv_mul_eq_div]
  rw [hfn, integral_const_mul, mul_pow, inv_pow, ← Finset.prod_pow]
  have hsq : ∀ i : ι, Real.sqrt ((a i).factorial : ℝ) ^ 2 = ((a i).factorial : ℝ) :=
    fun i ↦ Real.sq_sqrt (by positivity)
  simp_rw [hsq, one_div]

/-- Multivariate Hermite Parseval identity for $\chi^2_{\le D}$ against a product Gaussian null
measure `piGaussianReal μ₀ v₀`. -/
theorem lowDegreeChiSqDiv_piGaussianReal_eq_ofReal_sum (μ : Measure (ι → ℝ))
    (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    lowDegreeChiSqDiv μ (piGaussianReal μ₀ v₀)
        (exists_integrable_exp_piGaussianReal μ₀ v₀) D =
      ENNReal.ofReal ((∑ a ∈ totalDegMultiIndexFinset ι D,
        (1 / ∏ i, ((a i).factorial : ℝ)) *
          (∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
            (Polynomial.hermite (a i))) ∂μ) ^ 2) - 1) := by
  have h := hasLowDegreeLikelihoodRatio_piGaussianReal_of_integrable μ μ₀ v₀ hv D hmom
  rw [lowDegreeChiSqDiv_eq_ofReal h,
    norm_sq_lowDegreeLikelihoodRatio_piGaussianReal μ μ₀ v₀ hv D hmom]

/-- Real-valued Parseval identity for $\chi^2_{\le D}(\mu \Vert \nu) + 1$ against
`piGaussianReal μ₀ v₀`. -/
theorem toReal_lowDegreeChiSqDiv_piGaussianReal_add_one (μ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] (μ₀ : ι → ℝ) (v₀ : ι → ℝ≥0) (hv : ∀ i, 0 < v₀ i) (D : ℕ)
    (hmom : ∀ p ∈ totalDegSubmodule ι D,
      Integrable (fun x ↦ MvPolynomial.eval x p) μ) :
    (lowDegreeChiSqDiv μ (piGaussianReal μ₀ v₀)
        (exists_integrable_exp_piGaussianReal μ₀ v₀) D).toReal + 1 =
      ∑ a ∈ totalDegMultiIndexFinset ι D,
        (1 / ∏ i, ((a i).factorial : ℝ)) *
          (∫ x, (∏ i, Polynomial.aeval ((x i - μ₀ i) / Real.sqrt (v₀ i : ℝ))
            (Polynomial.hermite (a i))) ∂μ) ^ 2 := by
  have h := hasLowDegreeLikelihoodRatio_piGaussianReal_of_integrable μ μ₀ v₀ hv D hmom
  rw [toReal_lowDegreeChiSqDiv_add_one h,
    norm_sq_lowDegreeLikelihoodRatio_piGaussianReal μ μ₀ v₀ hv D hmom]

/-- Non-vacuity witness showing a singular probability measure `Measure.dirac (fun _ ↦ 1)` against
standard normal `piGaussianReal 0 (fun _ ↦ 1)` on `Fin 1 → ℝ` has `lowDegreeChiSqDiv ... 1 = 1`
(`0 < 1 < ∞`), even though `chiSqDiv = ∞`. -/
theorem fin_one_dirac_lowDegreeChiSqDiv_witness :
    let μ : Measure (Fin 1 → ℝ) := Measure.dirac (fun _ ↦ 1)
    let ν : Measure (Fin 1 → ℝ) := piGaussianReal 0 (fun _ ↦ 1)
    (0 : ℝ≥0∞) <
        lowDegreeChiSqDiv μ ν (exists_integrable_exp_piGaussianReal 0 (fun _ ↦ 1)) 1 ∧
      lowDegreeChiSqDiv μ ν (exists_integrable_exp_piGaussianReal 0 (fun _ ↦ 1)) 1 < ⊤ := by
  dsimp only
  have hv : ∀ i : Fin 1, (0 : ℝ≥0) < (fun _ : Fin 1 ↦ (1 : ℝ≥0)) i := fun _ ↦ zero_lt_one
  have hmom : ∀ p ∈ totalDegSubmodule (Fin 1) 1,
      Integrable (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x p)
        (Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ))) :=
    fun p _ ↦ integrable_dirac eNorm_lt_top
  have hval : lowDegreeChiSqDiv (Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ)))
      (piGaussianReal (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ≥0)))
      (exists_integrable_exp_piGaussianReal (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ≥0))) 1 =
      1 := by
    rw [lowDegreeChiSqDiv_piGaussianReal_eq_ofReal_sum _ (0 : Fin 1 → ℝ)
      (fun _ : Fin 1 ↦ (1 : ℝ≥0)) hv 1 hmom]
    have hfin : totalDegMultiIndexFinset (Fin 1) 1 =
        {(fun _ : Fin 1 ↦ (0 : ℕ)), (fun _ : Fin 1 ↦ (1 : ℕ))} := by
      ext a
      rw [mem_totalDegMultiIndexFinset_iff]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_one]
      omega
    rw [hfin]
    have hne : (fun _ : Fin 1 ↦ (0 : ℕ)) ≠ (fun _ : Fin 1 ↦ (1 : ℕ)) := by
      intro heq
      have := congrFun heq 0
      omega
    rw [Finset.sum_pair hne]
    simp [Polynomial.hermite_zero, integral_dirac]
  rw [hval]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

end HermiteParseval

end MeasureTheory
