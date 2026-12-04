module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Markov Semigroups on $L^1(\mu)$, Doeblin Minorization, and Weighted $L^2$ Contraction

This module develops the general functional-analytic theory of Markov (stochastic) strongly
continuous one-parameter semigroups acting on the real Banach lattice $L^1(E, \mu)$ over an
arbitrary measure space $(E, \mu)$:

1. **Mass functional, zero-mass subspace $L^1_0(\mu)$, and probability densities**:
   the bounded linear integral functional `l1IntegralCLM`, its closed kernel `zeroMassSubspace`,
   the balanced positive/negative part mass identities on `zeroMassSubspace`, and the closed convex
   set of $L^1$ probability densities `IsLpProbDensity`.
2. **Markov $C_0$-semigroups on $L^1(\mu)$ (`IsMarkovL1Semigroup`)**:
   positivity preservation and mass conservation on
   `TauCeti.Semigroups.StronglyContinuousSemigroup` over `Lp ℝ 1 μ`, construction from a bare
   operator family on $[0, \infty)`, order monotonicity, pointwise modulus domination
   $|S(t)f| \le S(t)|f|$, $L^1$ contraction `‖S(t)f‖ ≤ ‖f‖`, invariance of `zeroMassSubspace`
   and `IsLpProbDensity`, and joint continuity on `[0, ∞) × Lp ℝ 1 μ`.
3. **Asymptotic stability and Doeblin minorization (`IsAsymptoticallyStableL1`,
   `HasL1DoeblinMinorization`)**:
   equivalence of zero-mass decay with convergence to an invariant probability density, uniqueness
   of invariant probability densities under asymptotic stability, and Doeblin's $L^1$ exponential
   mixing and unique-invariant-density theorem via Banach's fixed-point theorem.
4. **Weighted $L^2(\psi^{-1}\,\mathrm{d}\mu)$ quadratic functional (`MemWeightedL2`,
   `weightedL2ENormSq`, `invDensityL2Norm`)**:
   Cauchy–Schwarz $L^1$-norm domination `‖f‖ ≤ invDensityL2Norm μ ψ f` and quadratic Jensen
   contraction `invDensityL2Norm μ ψ (S.realOperator t f) ≤ invDensityL2Norm μ ψ f` relative to an
   almost-everywhere positive invariant probability density.

## Main declarations

* `ProbabilityTheory.l1IntegralCLM`, `ProbabilityTheory.zeroMassSubspace`,
  `ProbabilityTheory.IsLpProbDensity`.
* `ProbabilityTheory.IsMarkovL1Semigroup`, `ProbabilityTheory.mkStronglyContinuousSemigroupOfIci`,
  `ProbabilityTheory.IsMarkovL1Semigroup.norm_realOperator_le`,
  `ProbabilityTheory.IsMarkovL1Semigroup.toContractionSemigroup`,
  `ProbabilityTheory.IsMarkovL1Semigroup.continuous_uncurry`,
  `ProbabilityTheory.IsMarkovL1Semigroup.continuousOn_realOperator_uncurry`.
* `ProbabilityTheory.IsInvariantLpProbDensity`, `ProbabilityTheory.IsAsymptoticallyStableL1`,
  `ProbabilityTheory.HasL1DoeblinMinorization`,
  `ProbabilityTheory.HasL1DoeblinMinorization.norm_realOperator_le_exp`,
  `ProbabilityTheory.HasL1DoeblinMinorization.existsUnique_invariant_probDensity`.
* `ProbabilityTheory.MemWeightedL2`, `ProbabilityTheory.weightedL2ENormSq`,
  `ProbabilityTheory.invDensityL2Norm`, `ProbabilityTheory.norm_le_invDensityL2Norm`,
  `ProbabilityTheory.IsMarkovL1Semigroup.memWeightedL2_realOperator`,
  `ProbabilityTheory.IsMarkovL1Semigroup.invDensityL2Norm_realOperator_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Mass functional, zero-mass subspace $L^1_0(\mu)$, and probability densities -/

section ZeroMassAndDensities

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_coeFn_lp1 {μ : Measure E} (f : Lp ℝ 1 μ) :
    Integrable (f : E → ℝ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

private lemma norm_lp1_eq_integral_abs {μ : Measure E} (f : Lp ℝ 1 μ) :
    ‖f‖ = ∫ x, |f x| ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← integral_toReal (Lp.aestronglyMeasurable f).eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)])

private lemma lp1_smul_nonneg {μ : Measure E} {c : ℝ} (hc : 0 ≤ c) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    0 ≤ c • f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
  rw [Pi.zero_apply, hx, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc hfx

private lemma lp1_add_nonneg {μ : Measure E} {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ f + g := by
  rw [← Lp.coeFn_nonneg] at hf hg ⊢
  filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx
  rw [Pi.zero_apply, hx, Pi.add_apply]
  exact add_nonneg hfx hgx

/-- The continuous linear mass functional $f \mapsto \int_E f\,\mathrm{d}\mu$ on $L^1(E, \mu)$. -/
def l1IntegralCLM (μ : Measure E) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        simpa only [Pi.add_apply] using
          integral_add (integrable_coeFn_lp1 f) (integrable_coeFn_lp1 g)
      map_smul' := fun c f ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c f), RingHom.id_apply, smul_eq_mul]
        simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (f : E → ℝ) }
    1
    (fun f ↦ by
      rw [one_mul, norm_lp1_eq_integral_abs]
      exact (norm_integral_le_integral_norm (f : E → ℝ)).trans_eq
        (by simp [Real.norm_eq_abs]))

@[simp]
lemma l1IntegralCLM_apply (μ : Measure E) (f : Lp ℝ 1 μ) :
    l1IntegralCLM μ f = ∫ x, f x ∂μ := rfl

/-- Bound $|\int_E f\,\mathrm{d}\mu| \le \|f\|_{L^1(\mu)}$ for $f \in L^1(E, \mu)$. -/
theorem abs_integral_lp1_le_norm {μ : Measure E} (f : Lp ℝ 1 μ) :
    |∫ x, f x ∂μ| ≤ ‖f‖ := by
  rw [norm_lp1_eq_integral_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f : E → ℝ)

/-- For $0 \le f$ in $L^1(E, \mu)$, the $L^1$ norm equals $\int_E f\,\mathrm{d}\mu$. -/
theorem norm_lp1_eq_integral_of_nonneg {μ : Measure E} {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    ‖f‖ = ∫ x, f x ∂μ := by
  rw [norm_lp1_eq_integral_abs]
  have hnn : 0 ≤ᵐ[μ] (f : E → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  refine integral_congr_ae (hnn.mono fun _ hx ↦ ?_)
  exact abs_of_nonneg hx

/-- The closed subspace $L^1_0(E, \mu) = \{f \in L^1(E, \mu) : \int_E f\,\mathrm{d}\mu = 0\}$ of
zero-mass integrable functions. -/
def zeroMassSubspace (μ : Measure E) : Submodule ℝ (Lp ℝ 1 μ) :=
  LinearMap.ker (l1IntegralCLM μ).toLinearMap

theorem zeroMassSubspace_def (μ : Measure E) :
    zeroMassSubspace μ = LinearMap.ker (l1IntegralCLM μ).toLinearMap := rfl

@[simp]
lemma mem_zeroMassSubspace_iff {μ : Measure E} {f : Lp ℝ 1 μ} :
    f ∈ zeroMassSubspace μ ↔ ∫ x, f x ∂μ = 0 := Iff.rfl

/-- The zero-mass subspace $L^1_0(E, \mu)$ is closed in $L^1(E, \mu)$. -/
theorem isClosed_zeroMassSubspace (μ : Measure E) :
    IsClosed (zeroMassSubspace μ : Set (Lp ℝ 1 μ)) :=
  (l1IntegralCLM μ).isClosed_ker

/-- A function $\psi \in L^1(E, \mu)$ is an **$L^1$ probability density** if $\psi \ge 0$
$\mu$-a.e. and $\int_E \psi\,\mathrm{d}\mu = 1$. -/
def IsLpProbDensity (μ : Measure E) (ψ : Lp ℝ 1 μ) : Prop :=
  0 ≤ ψ ∧ ∫ x, ψ x ∂μ = 1

theorem isLpProbDensity_def (μ : Measure E) (ψ : Lp ℝ 1 μ) :
    IsLpProbDensity μ ψ = (0 ≤ ψ ∧ ∫ x, ψ x ∂μ = 1) := rfl

theorem isLpProbDensity_iff_ae {μ : Measure E} {ψ : Lp ℝ 1 μ} :
    IsLpProbDensity μ ψ ↔ (0 ≤ᵐ[μ] (ψ : E → ℝ)) ∧ ∫ x, ψ x ∂μ = 1 := by
  rw [IsLpProbDensity, ← Lp.coeFn_nonneg]

/-- Every $L^1$ probability density has unit $L^1$ norm. -/
theorem IsLpProbDensity.norm_eq_one {μ : Measure E} {ψ : Lp ℝ 1 μ}
    (hψ : IsLpProbDensity μ ψ) : ‖ψ‖ = 1 := by
  rw [norm_lp1_eq_integral_of_nonneg hψ.1, hψ.2]

/-- Every $L^1$ probability density is nonzero. -/
theorem IsLpProbDensity.ne_zero {μ : Measure E} {ψ : Lp ℝ 1 μ}
    (hψ : IsLpProbDensity μ ψ) : ψ ≠ 0 := by
  intro h0
  have h1 := hψ.norm_eq_one
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Subtracting $(\int f\,\mathrm{d}\mu)\,\psi$ for unit-mass $\psi$ gives zero mass. -/
theorem sub_integral_smul_mem_zeroMassSubspace {μ : Measure E} (f : Lp ℝ 1 μ)
    {ψ : Lp ℝ 1 μ} (hψ : ∫ x, ψ x ∂μ = 1) :
    f - (∫ x, f x ∂μ) • ψ ∈ zeroMassSubspace μ := by
  rw [mem_zeroMassSubspace_iff]
  change l1IntegralCLM μ (f - (∫ x, f x ∂μ) • ψ) = 0
  rw [map_sub, map_smul, l1IntegralCLM_apply, l1IntegralCLM_apply, smul_eq_mul, hψ, mul_one,
    sub_self]

/-- The difference of two $L^1$ probability densities belongs to $L^1_0(E, \mu)$. -/
theorem IsLpProbDensity.sub_mem_zeroMassSubspace {μ : Measure E} {φ ψ : Lp ℝ 1 μ}
    (hφ : IsLpProbDensity μ φ) (hψ : IsLpProbDensity μ ψ) :
    φ - ψ ∈ zeroMassSubspace μ := by
  rw [mem_zeroMassSubspace_iff]
  change l1IntegralCLM μ (φ - ψ) = 0
  rw [map_sub, l1IntegralCLM_apply, l1IntegralCLM_apply, hφ.2, hψ.2, sub_self]

/-- The set of $L^1$ probability densities is closed in $L^1(E, \mu)$. -/
theorem isClosed_setOf_isLpProbDensity (μ : Measure E) :
    IsClosed {ψ : Lp ℝ 1 μ | IsLpProbDensity μ ψ} := by
  change IsClosed ({ψ : Lp ℝ 1 μ | (0 : Lp ℝ 1 μ) ≤ ψ} ∩
    {ψ : Lp ℝ 1 μ | l1IntegralCLM μ ψ = 1})
  exact (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 1 μ ↦ (0 : Lp ℝ 1 μ))
    continuous_id).inter
    (isClosed_eq (l1IntegralCLM μ).continuous
      (continuous_const : Continuous fun _ : Lp ℝ 1 μ ↦ (1 : ℝ)))

private lemma posPart_sub_negPart_lp1 {μ : Measure E} (w : Lp ℝ 1 μ) :
    (w ⊔ 0) - ((-w) ⊔ 0) = w := by
  ext1
  filter_upwards [Lp.coeFn_sub (w ⊔ 0) ((-w) ⊔ 0), Lp.coeFn_sup w 0,
    Lp.coeFn_sup (-w) 0, Lp.coeFn_neg w, Lp.coeFn_zero ℝ 1 μ] with x hsub h1 h2 hneg h0
  rw [hsub, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
    Pi.zero_apply]
  exact max_zero_sub_max_neg_zero_eq_self (w x)

private lemma posPart_add_negPart_lp1 {μ : Measure E} (w : Lp ℝ 1 μ) :
    (w ⊔ 0) + ((-w) ⊔ 0) = |w| := by
  ext1
  filter_upwards [Lp.coeFn_add (w ⊔ 0) ((-w) ⊔ 0), Lp.coeFn_sup w 0,
    Lp.coeFn_sup (-w) 0, Lp.coeFn_neg w, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_abs w]
    with x hadd h1 h2 hneg h0 habs
  rw [hadd, Pi.add_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
    Pi.zero_apply, habs]
  rcases le_total 0 (w x) with hwx | hwx
  · rw [max_eq_left hwx, max_eq_right (neg_nonpos.mpr hwx), add_zero, abs_of_nonneg hwx]
  · rw [max_eq_right hwx, max_eq_left (neg_nonneg.mpr hwx), zero_add, abs_of_nonpos hwx]

/-- For $w \in L^1_0(E, \mu)$, the positive part $w^+ = w \sqcup 0$ has mass $\frac{1}{2}\|w\|$. -/
theorem integral_posPart_eq_half_norm_of_mem_zeroMassSubspace {μ : Measure E} {w : Lp ℝ 1 μ}
    (hw : w ∈ zeroMassSubspace μ) :
    ∫ x, ((w ⊔ 0 : Lp ℝ 1 μ) : E → ℝ) x ∂μ = ‖w‖ / 2 := by
  have hdiff : l1IntegralCLM μ ((w ⊔ 0) - ((-w) ⊔ 0)) = 0 := by
    rw [posPart_sub_negPart_lp1]
    exact hw
  rw [map_sub] at hdiff
  have hsum : l1IntegralCLM μ ((w ⊔ 0) + ((-w) ⊔ 0)) = ‖w‖ := by
    rw [posPart_add_negPart_lp1, l1IntegralCLM_apply, norm_lp1_eq_integral_abs]
    exact integral_congr_ae (Lp.coeFn_abs w)
  rw [map_add] at hsum
  simp only [l1IntegralCLM_apply] at hdiff hsum
  linarith

/-- For $w \in L^1_0(E, \mu)$, the negative part $w^- = (-w) \sqcup 0$ carries mass
$\frac{1}{2}\|w\|$. -/
theorem integral_negPart_eq_half_norm_of_mem_zeroMassSubspace {μ : Measure E} {w : Lp ℝ 1 μ}
    (hw : w ∈ zeroMassSubspace μ) :
    ∫ x, (((-w) ⊔ 0 : Lp ℝ 1 μ) : E → ℝ) x ∂μ = ‖w‖ / 2 := by
  have hdiff : l1IntegralCLM μ ((w ⊔ 0) - ((-w) ⊔ 0)) = 0 := by
    rw [posPart_sub_negPart_lp1]
    exact hw
  rw [map_sub] at hdiff
  have hpos := integral_posPart_eq_half_norm_of_mem_zeroMassSubspace hw
  simp only [l1IntegralCLM_apply] at hdiff
  linarith

end ZeroMassAndDensities

/-! ### 2. Markov $C_0$-semigroups on $L^1(\mu)$ -/

section MarkovL1Semigroup

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Construct a `StronglyContinuousSemigroup` on `X` from a family `op : ℝ → X →L[ℝ] X` indexed by
nonnegative reals satisfying `op 0 = id`, `op (t + s) = op t ∘ op s` for `t, s ≥ 0`, and right
continuity at `0`. -/
def mkStronglyContinuousSemigroupOfIci {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (op : ℝ → X →L[ℝ] X)
    (h_zero : op 0 = ContinuousLinearMap.id ℝ X)
    (h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t))
    (h_cont : ∀ x : X, Tendsto (fun t : ℝ ↦ op t x) (𝓝[≥] 0) (𝓝 x)) :
    TauCeti.Semigroups.StronglyContinuousSemigroup X where
  toFun t := op (t : ℝ)
  map_zero' := by simpa only [NNReal.coe_zero] using h_zero
  map_add' s t := by
    simpa only [NNReal.coe_add] using h_add (s : ℝ) (t : ℝ) s.coe_nonneg t.coe_nonneg
  continuousAt_zero' x := by
    rw [ContinuousAt, NNReal.coe_zero, h_zero, ContinuousLinearMap.id_apply]
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 0) (𝓝[≥] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (NNReal.continuous_coe.tendsto 0) (Eventually.of_forall fun t ↦ t.coe_nonneg)
    exact (h_cont x).comp hcoe

@[simp]
lemma mkStronglyContinuousSemigroupOfIci_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (op : ℝ → X →L[ℝ] X)
    (h_zero : op 0 = ContinuousLinearMap.id ℝ X)
    (h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t))
    (h_cont : ∀ x : X, Tendsto (fun t : ℝ ↦ op t x) (𝓝[≥] 0) (𝓝 x)) (t : ℝ≥0) :
    mkStronglyContinuousSemigroupOfIci op h_zero h_add h_cont t = op (t : ℝ) := rfl

lemma mkStronglyContinuousSemigroupOfIci_realOperator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (op : ℝ → X →L[ℝ] X)
    (h_zero : op 0 = ContinuousLinearMap.id ℝ X)
    (h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t))
    (h_cont : ∀ x : X, Tendsto (fun t : ℝ ↦ op t x) (𝓝[≥] 0) (𝓝 x)) {t : ℝ} (ht : 0 ≤ t) :
    (mkStronglyContinuousSemigroupOfIci op h_zero h_add h_cont).realOperator t = op t := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    mkStronglyContinuousSemigroupOfIci_apply, Real.coe_toNNReal t ht]

/-- A strongly continuous semigroup $S$ on $L^1(E, \mu)$ is a **Markov $L^1$ semigroup**
(stochastic semigroup) if it preserves nonnegativity and conserves total integral mass for all
$t \ge 0$. -/
def IsMarkovL1Semigroup
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) : Prop :=
  (∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), 0 ≤ f → 0 ≤ S t f) ∧
    (∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), ∫ x, S t f x ∂μ = ∫ x, f x ∂μ)

theorem isMarkovL1Semigroup_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) :
    IsMarkovL1Semigroup S =
      ((∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), 0 ≤ f → 0 ≤ S t f) ∧
        (∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), ∫ x, S t f x ∂μ = ∫ x, f x ∂μ)) := rfl

/-- Characterization of `IsMarkovL1Semigroup` via almost-everywhere nonnegativity. -/
theorem isMarkovL1Semigroup_iff_ae
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)} :
    IsMarkovL1Semigroup S ↔
      (∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), 0 ≤ᵐ[μ] (f : E → ℝ) → 0 ≤ᵐ[μ] (S t f : E → ℝ)) ∧
        (∀ (t : ℝ≥0) (f : Lp ℝ 1 μ), ∫ x, S t f x ∂μ = ∫ x, f x ∂μ) := by
  simp only [IsMarkovL1Semigroup, ← Lp.coeFn_nonneg]

/-- Nonnegativity preservation for `S.realOperator t` at arbitrary $t \in \mathbb{R}$. -/
theorem IsMarkovL1Semigroup.realOperator_nonneg
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    0 ≤ S.realOperator t f := by
  rw [S.realOperator_def]
  exact hS.1 t.toNNReal f hf

/-- Almost-everywhere nonnegativity preservation for `S.realOperator t`. -/
theorem IsMarkovL1Semigroup.realOperator_nonneg_ae
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {f : Lp ℝ 1 μ} (hf : 0 ≤ᵐ[μ] (f : E → ℝ)) :
    0 ≤ᵐ[μ] (S.realOperator t f : E → ℝ) :=
  (Lp.coeFn_nonneg _).mpr (hS.realOperator_nonneg t ((Lp.coeFn_nonneg f).mp hf))

/-- Order monotonicity of `S.realOperator t` on $L^1(E, \mu)$. -/
theorem IsMarkovL1Semigroup.realOperator_mono
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {f g : Lp ℝ 1 μ} (hfg : f ≤ g) :
    S.realOperator t f ≤ S.realOperator t g := by
  have hsub : 0 ≤ S.realOperator t (g - f) := hS.realOperator_nonneg t (sub_nonneg.mpr hfg)
  rwa [map_sub, sub_nonneg] at hsub

/-- Mass conservation $\int S(t)f\,\mathrm{d}\mu = \int f\,\mathrm{d}\mu$ for all $t$. -/
theorem IsMarkovL1Semigroup.integral_realOperator
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) (f : Lp ℝ 1 μ) :
    ∫ x, S.realOperator t f x ∂μ = ∫ x, f x ∂μ := by
  rw [S.realOperator_def]
  exact hS.2 t.toNNReal f

/-- Lattice modulus inequality $|S(t)f| \le S(t)|f|$ in $L^1(E, \mu)$. -/
theorem IsMarkovL1Semigroup.abs_realOperator_le
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) (f : Lp ℝ 1 μ) :
    |S.realOperator t f| ≤ S.realOperator t |f| := by
  have hle1 : f ≤ |f| := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_abs f] with x hx
    rw [hx]
    exact le_abs_self (f x)
  have hle2 : -|f| ≤ f := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_neg |f|, Lp.coeFn_abs f] with x hneg hx
    rw [hneg, Pi.neg_apply, hx]
    exact neg_abs_le (f x)
  have hm1 := (Lp.coeFn_le _ _).mpr (hS.realOperator_mono t hle1)
  have hm2 := hS.realOperator_mono t hle2
  rw [map_neg] at hm2
  have hm2' := (Lp.coeFn_le _ _).mpr hm2
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_abs (S.realOperator t f),
    Lp.coeFn_neg (S.realOperator t |f|), hm1, hm2'] with x habs hneg h1 h2
  rw [habs]
  rw [hneg, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨h2, h1⟩

/-- Every Markov $L^1$ semigroup is an $L^1$ contraction: $\|S(t)f\| \le \|f\|$. -/
theorem IsMarkovL1Semigroup.norm_realOperator_le
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) (f : Lp ℝ 1 μ) :
    ‖S.realOperator t f‖ ≤ ‖f‖ := by
  have habs : ((|S.realOperator t f| : Lp ℝ 1 μ) : E → ℝ) ≤ᵐ[μ]
      (S.realOperator t |f| : E → ℝ) :=
    (Lp.coeFn_le _ _).mpr (hS.abs_realOperator_le t f)
  calc ‖S.realOperator t f‖
      = ∫ x, |S.realOperator t f x| ∂μ := norm_lp1_eq_integral_abs _
    _ = ∫ x, ((|S.realOperator t f| : Lp ℝ 1 μ) : E → ℝ) x ∂μ :=
        integral_congr_ae (Lp.coeFn_abs _).symm
    _ ≤ ∫ x, S.realOperator t |f| x ∂μ :=
        integral_mono_ae (integrable_coeFn_lp1 _) (integrable_coeFn_lp1 _) habs
    _ = ∫ x, (|f| : Lp ℝ 1 μ) x ∂μ := hS.integral_realOperator t |f|
    _ = ∫ x, |f x| ∂μ := integral_congr_ae (Lp.coeFn_abs f)
    _ = ‖f‖ := (norm_lp1_eq_integral_abs f).symm

/-- Operator-norm bound $\|S(t)\|_{\mathrm{op}} \le 1$ for a Markov $L^1$ semigroup. -/
theorem IsMarkovL1Semigroup.opNorm_realOperator_le_one
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) :
    ‖S.realOperator t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using hS.norm_realOperator_le t f

/-- Isometric action on the nonnegative cone: if $0 \le f$, then $\|S(t)f\| = \|f\|$. -/
theorem IsMarkovL1Semigroup.norm_realOperator_eq_of_nonneg
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    ‖S.realOperator t f‖ = ‖f‖ := by
  rw [norm_lp1_eq_integral_of_nonneg (hS.realOperator_nonneg t hf),
    hS.integral_realOperator t f, norm_lp1_eq_integral_of_nonneg hf]

/-- Upgrade a Markov $L^1$ semigroup to a `TauCeti.Semigroups.ContractionSemigroup`. -/
def IsMarkovL1Semigroup.toContractionSemigroup
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 1 μ) where
  toStronglyContinuousSemigroup := S
  contracting t := by
    change ‖S t‖ ≤ 1
    simpa only [S.realOperator_coe] using hS.opNorm_realOperator_le_one (t : ℝ)

/-- Invariance of the zero-mass subspace $L^1_0(E, \mu)$ under a Markov $L^1$ semigroup. -/
theorem IsMarkovL1Semigroup.mem_zeroMassSubspace
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {w : Lp ℝ 1 μ} (hw : w ∈ zeroMassSubspace μ) :
    S.realOperator t w ∈ zeroMassSubspace μ := by
  rw [mem_zeroMassSubspace_iff] at hw ⊢
  rw [hS.integral_realOperator t w, hw]

/-- Invariance of $L^1$ probability densities under a Markov $L^1$ semigroup. -/
theorem IsMarkovL1Semigroup.isLpProbDensity
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) (t : ℝ) {ψ : Lp ℝ 1 μ} (hψ : IsLpProbDensity μ ψ) :
    IsLpProbDensity μ (S.realOperator t ψ) :=
  ⟨hS.realOperator_nonneg t hψ.1, by rw [hS.integral_realOperator t ψ, hψ.2]⟩

/-- Joint continuity of $(t, f) \mapsto S.realOperator\;t\;f$ on $\mathbb{R} \times L^1(\mu)$. -/
theorem IsMarkovL1Semigroup.continuous_realOperator_uncurry
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) :
    Continuous (fun p : ℝ × Lp ℝ 1 μ ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ S.realOperator t f₀) t₀ :=
    (S.continuous_realOperator_apply f₀).continuousAt
  rcases Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, ht₀⟩
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  rintro ⟨t, f⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨ht, hf⟩
  have ht' : dist t t₀ < δ₁ := ht.trans_le (min_le_left _ _)
  have hf' : dist f f₀ < ε / 2 := hf.trans_le (min_le_right _ _)
  have h1 : ‖S.realOperator t (f - f₀)‖ ≤ ‖f - f₀‖ := hS.norm_realOperator_le t (f - f₀)
  have h2 : ‖S.realOperator t f₀ - S.realOperator t₀ f₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using ht₀ ht'
  have h3 : ‖f - f₀‖ < ε / 2 := by simpa only [dist_eq_norm] using hf'
  rw [dist_eq_norm]
  calc ‖S.realOperator t f - S.realOperator t₀ f₀‖
      = ‖S.realOperator t (f - f₀) + (S.realOperator t f₀ - S.realOperator t₀ f₀)‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖S.realOperator t (f - f₀)‖ + ‖S.realOperator t f₀ - S.realOperator t₀ f₀‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h1.trans h3.le) h2
    _ = ε := add_halves ε

/-- Joint continuity of $(t, f) \mapsto S\;t\;f$ on $\mathbb{R}_{\ge 0} \times L^1(E, \mu)$. -/
theorem IsMarkovL1Semigroup.continuous_uncurry
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) :
    Continuous (fun p : ℝ≥0 × Lp ℝ 1 μ ↦ S p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × Lp ℝ 1 μ ↦ S p.1 p.2) =
      (fun p : ℝ × Lp ℝ 1 μ ↦ S.realOperator p.1 p.2) ∘
        (fun p : ℝ≥0 × Lp ℝ 1 μ ↦ ((p.1 : ℝ), p.2)) := by
    ext ⟨t, f⟩
    simp [S.realOperator_coe]
  rw [heq]
  exact hS.continuous_realOperator_uncurry.comp
    (NNReal.continuous_coe.prodMap continuous_id)

/-- Joint continuity on $[0, \infty) \times L^1(E, \mu)$. -/
theorem IsMarkovL1Semigroup.continuousOn_realOperator_uncurry
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) :
    ContinuousOn (fun p : ℝ × Lp ℝ 1 μ ↦ S.realOperator p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) :=
  hS.continuous_realOperator_uncurry.continuousOn

/-- The identity semigroup on $L^1(E, \mu)$ is a Markov $L^1$ semigroup. -/
theorem isMarkovL1Semigroup_id (μ : Measure E) :
    IsMarkovL1Semigroup (TauCeti.Semigroups.StronglyContinuousSemigroup.id (Lp ℝ 1 μ)) := by
  refine ⟨fun _ _ hf ↦ ?_, fun _ _ ↦ ?_⟩
  · simpa using hf
  · simp

end MarkovL1Semigroup

/-! ### 3. Invariant probability densities, asymptotic stability, and Doeblin minorization -/

section DoeblinAndStability

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- A function $\psi \in L^1(E, \mu)$ is an **invariant probability density** of $S$ if $\psi$ is
an $L^1$ probability density and $S(t)\psi = \psi$ for all $t \ge 0$. -/
def IsInvariantLpProbDensity
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) (ψ : Lp ℝ 1 μ) : Prop :=
  IsLpProbDensity μ ψ ∧ ∀ t : ℝ≥0, S t ψ = ψ

theorem isInvariantLpProbDensity_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) (ψ : Lp ℝ 1 μ) :
    IsInvariantLpProbDensity S ψ = (IsLpProbDensity μ ψ ∧ ∀ t : ℝ≥0, S t ψ = ψ) := rfl

theorem IsInvariantLpProbDensity.realOperator_eq
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)} {ψ : Lp ℝ 1 μ}
    (hψ : IsInvariantLpProbDensity S ψ) (t : ℝ) :
    S.realOperator t ψ = ψ := by
  rw [S.realOperator_def]
  exact hψ.2 t.toNNReal

/-- A semigroup $S$ on $L^1(E, \mu)$ is **asymptotically stable on $L^1_0(\mu)$** (forgets
zero-mass perturbations) if $\|S(t)w\| \to 0$ as $t \to \infty$ for every $w \in L^1_0(E, \mu)$. -/
def IsAsymptoticallyStableL1
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) : Prop :=
  ∀ w ∈ zeroMassSubspace μ, Tendsto (fun t : ℝ ↦ S.realOperator t w) atTop (𝓝 0)

theorem isAsymptoticallyStableL1_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)) :
    IsAsymptoticallyStableL1 S =
      (∀ w ∈ zeroMassSubspace μ, Tendsto (fun t : ℝ ↦ S.realOperator t w) atTop (𝓝 0)) := rfl

/-- When $S$ admits an invariant probability density $\psi$, zero-mass asymptotic stability is
equivalent to $S(t)f \to (\int f\,\mathrm{d}\mu)\,\psi$ in $L^1(E, \mu)$ for every $f \in L^1$. -/
theorem isAsymptoticallyStableL1_iff_tendsto_smul_invariant
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)} {ψ : Lp ℝ 1 μ}
    (hψ : IsInvariantLpProbDensity S ψ) :
    IsAsymptoticallyStableL1 S ↔
      ∀ f : Lp ℝ 1 μ,
        Tendsto (fun t : ℝ ↦ S.realOperator t f - (∫ x, f x ∂μ) • ψ) atTop (𝓝 0) := by
  constructor
  · intro hstab f
    have hw : f - (∫ x, f x ∂μ) • ψ ∈ zeroMassSubspace μ :=
      sub_integral_smul_mem_zeroMassSubspace f hψ.1.2
    have hlim := hstab (f - (∫ x, f x ∂μ) • ψ) hw
    refine hlim.congr fun t ↦ ?_
    rw [map_sub, map_smul, hψ.realOperator_eq t]
  · intro hconv w hw
    rw [mem_zeroMassSubspace_iff] at hw
    simpa only [hw, zero_smul, sub_zero] using hconv w

/-- Uniqueness of invariant probability densities when $S$ forgets zero-mass perturbations. -/
theorem IsAsymptoticallyStableL1.invariant_probDensity_unique
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hstab : IsAsymptoticallyStableL1 S) {ψ₁ ψ₂ : Lp ℝ 1 μ}
    (h₁ : IsInvariantLpProbDensity S ψ₁) (h₂ : IsInvariantLpProbDensity S ψ₂) :
    ψ₁ = ψ₂ := by
  have hw : ψ₁ - ψ₂ ∈ zeroMassSubspace μ := h₁.1.sub_mem_zeroMassSubspace h₂.1
  have hlim := hstab (ψ₁ - ψ₂) hw
  have hconst : (fun t : ℝ ↦ S.realOperator t (ψ₁ - ψ₂)) = fun _ ↦ ψ₁ - ψ₂ := by
    ext t
    rw [map_sub, h₁.realOperator_eq t, h₂.realOperator_eq t]
  rw [hconst] at hlim
  exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp hlim)

/-- A semigroup $S$ on $L^1(E, \mu)$ satisfies **Doeblin's $L^1$ minorization condition** at
horizon $\tau > 0$ with constant $c > 0$ and minorizing probability density $\phi \in L^1(E, \mu)$
if $S(\tau)f \ge c \bigl(\int_E f\,\mathrm{d}\mu\bigr)\phi$ for every nonnegative $f \in L^1$. -/
def HasL1DoeblinMinorization
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ))
    (τ c : ℝ) (φ : Lp ℝ 1 μ) : Prop :=
  0 < τ ∧ 0 < c ∧ IsLpProbDensity μ φ ∧
    ∀ f : Lp ℝ 1 μ, 0 ≤ f → (c * ∫ x, f x ∂μ) • φ ≤ S.realOperator τ f

theorem hasL1DoeblinMinorization_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ))
    (τ c : ℝ) (φ : Lp ℝ 1 μ) :
    HasL1DoeblinMinorization S τ c φ =
      (0 < τ ∧ 0 < c ∧ IsLpProbDensity μ φ ∧
        ∀ f : Lp ℝ 1 μ, 0 ≤ f → (c * ∫ x, f x ∂μ) • φ ≤ S.realOperator τ f) := rfl

/-- Under Doeblin's $L^1$ minorization condition for a Markov semigroup, $c \le 1$. -/
theorem HasL1DoeblinMinorization.le_one
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {τ c : ℝ} {φ : Lp ℝ 1 μ}
    (hD : HasL1DoeblinMinorization S τ c φ) : c ≤ 1 := by
  rcases hD with ⟨_, _, hφ, hmin⟩
  have hle : (c * ∫ x, φ x ∂μ) • φ ≤ S.realOperator τ φ := hmin φ hφ.1
  rw [hφ.2, mul_one] at hle
  have hint : ∫ x, ((c • φ : Lp ℝ 1 μ) : E → ℝ) x ∂μ ≤ ∫ x, S.realOperator τ φ x ∂μ :=
    integral_mono_ae (integrable_coeFn_lp1 _) (integrable_coeFn_lp1 _) ((Lp.coeFn_le _ _).mpr hle)
  have hlhs : ∫ x, ((c • φ : Lp ℝ 1 μ) : E → ℝ) x ∂μ = c := by
    change l1IntegralCLM μ (c • φ) = c
    rw [map_smul, l1IntegralCLM_apply, hφ.2, smul_eq_mul, mul_one]
  rw [hlhs, hS.integral_realOperator τ φ, hφ.2] at hint
  exact hint

/-- One-step Doeblin contraction on $L^1_0(E, \mu)$: with $\bar{c} = \min(c, 1/2)$,
$\|S(\tau)w\| \le (1 - \bar{c})\|w\|$ for every $w \in L^1_0(E, \mu)$. -/
theorem HasL1DoeblinMinorization.norm_realOperator_tau_le
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {τ c : ℝ} {φ : Lp ℝ 1 μ}
    (hD : HasL1DoeblinMinorization S τ c φ) {w : Lp ℝ 1 μ} (hw : w ∈ zeroMassSubspace μ) :
    ‖S.realOperator τ w‖ ≤ (1 - min c (1 / 2)) * ‖w‖ := by
  rcases hD with ⟨_, _, hφ, hmin⟩
  set cbar : ℝ := min c (1 / 2)
  have hcbar_le_c : cbar ≤ c := min_le_left _ _
  have hwpos_nn : 0 ≤ (w ⊔ 0 : Lp ℝ 1 μ) := le_sup_right
  have hwneg_nn : 0 ≤ ((-w) ⊔ 0 : Lp ℝ 1 μ) := le_sup_right
  have h_floor_le : ∀ {v : Lp ℝ 1 μ}, 0 ≤ v → ∫ x, v x ∂μ = ‖w‖ / 2 →
      (cbar * (‖w‖ / 2)) • φ ≤ S.realOperator τ v := by
    intro v hv hv_int
    have h1 : (cbar * (‖w‖ / 2)) • φ ≤ (c * (‖w‖ / 2)) • φ := by
      have hsub : 0 ≤ ((c - cbar) * (‖w‖ / 2)) • φ :=
        lp1_smul_nonneg
          (mul_nonneg (sub_nonneg.mpr hcbar_le_c) (div_nonneg (norm_nonneg w) zero_le_two))
          hφ.1
      have heq : (c * (‖w‖ / 2)) • φ - (cbar * (‖w‖ / 2)) • φ =
          ((c - cbar) * (‖w‖ / 2)) • φ := by
        rw [← sub_smul, sub_mul]
      exact sub_nonneg.mp (heq ▸ hsub)
    exact h1.trans (hv_int ▸ hmin v hv)
  have hpos_le := h_floor_le hwpos_nn (integral_posPart_eq_half_norm_of_mem_zeroMassSubspace hw)
  have hneg_le := h_floor_le hwneg_nn (integral_negPart_eq_half_norm_of_mem_zeroMassSubspace hw)
  set floor : Lp ℝ 1 μ := (cbar * (‖w‖ / 2)) • φ
  set hplus : Lp ℝ 1 μ := S.realOperator τ (w ⊔ 0) - floor
  set hminus : Lp ℝ 1 μ := S.realOperator τ ((-w) ⊔ 0) - floor
  have hhplus_nn : 0 ≤ hplus := sub_nonneg.mpr hpos_le
  have hhminus_nn : 0 ≤ hminus := sub_nonneg.mpr hneg_le
  have hdecomp : S.realOperator τ w = hplus - hminus := by
    have hw_eq := (posPart_sub_negPart_lp1 w).symm
    calc S.realOperator τ w
        = S.realOperator τ ((w ⊔ 0) - ((-w) ⊔ 0)) := congrArg (S.realOperator τ) hw_eq
      _ = S.realOperator τ (w ⊔ 0) - S.realOperator τ ((-w) ⊔ 0) := map_sub _ _ _
      _ = hplus - hminus := by simp [hplus, hminus]
  have hnorm_plus : ‖hplus‖ = (1 - cbar) * (‖w‖ / 2) := by
    rw [norm_lp1_eq_integral_of_nonneg hhplus_nn]
    change l1IntegralCLM μ (S.realOperator τ (w ⊔ 0) - (cbar * (‖w‖ / 2)) • φ) = _
    rw [map_sub, map_smul, l1IntegralCLM_apply, l1IntegralCLM_apply,
      hS.integral_realOperator τ (w ⊔ 0),
      integral_posPart_eq_half_norm_of_mem_zeroMassSubspace hw, hφ.2, smul_eq_mul, mul_one]
    ring
  have hnorm_minus : ‖hminus‖ = (1 - cbar) * (‖w‖ / 2) := by
    rw [norm_lp1_eq_integral_of_nonneg hhminus_nn]
    change l1IntegralCLM μ (S.realOperator τ ((-w) ⊔ 0) - (cbar * (‖w‖ / 2)) • φ) = _
    rw [map_sub, map_smul, l1IntegralCLM_apply, l1IntegralCLM_apply,
      hS.integral_realOperator τ ((-w) ⊔ 0),
      integral_negPart_eq_half_norm_of_mem_zeroMassSubspace hw, hφ.2, smul_eq_mul, mul_one]
    ring
  calc ‖S.realOperator τ w‖
      = ‖hplus - hminus‖ := congrArg norm hdecomp
    _ ≤ ‖hplus‖ + ‖hminus‖ := norm_sub_le _ _
    _ = (1 - cbar) * ‖w‖ := by linarith

/-- Doeblin exponential mixing on $L^1_0(E, \mu)$: with $\bar{c} = \min(c, 1/2)$,
$C = (1 - \bar{c})^{-1}$, and $\lambda = -\tau^{-1}\log(1 - \bar{c}) \ge \bar{c}/\tau > 0$,
$\|S(t)w\| \le C e^{-\lambda t}\|w\|$ for all $t \ge 0$ and $w \in L^1_0(E, \mu)$. -/
theorem HasL1DoeblinMinorization.norm_realOperator_le_exp
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {τ c : ℝ} {φ : Lp ℝ 1 μ}
    (hD : HasL1DoeblinMinorization S τ c φ) :
    let cbar := min c (1 / 2)
    let C := 1 / (1 - cbar)
    let lam := -Real.log (1 - cbar) / τ
    cbar / τ ≤ lam ∧ 0 < lam ∧ 1 ≤ C ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃w : Lp ℝ 1 μ⦄, w ∈ zeroMassSubspace μ →
        ‖S.realOperator t w‖ ≤ C * Real.exp (-lam * t) * ‖w‖ := by
  intro cbar C lam
  have hτ : 0 < τ := hD.1
  have hc : 0 < c := hD.2.1
  have hcbar_pos : 0 < cbar := lt_min hc (by norm_num)
  have hcbar_le_half : cbar ≤ 1 / 2 := min_le_right _ _
  have h1mc_pos : 0 < 1 - cbar := by linarith
  have h1mc_lt_one : 1 - cbar < 1 := by linarith
  have hlog_le : Real.log (1 - cbar) ≤ -cbar := by
    have hle := Real.log_le_sub_one_of_pos h1mc_pos
    linarith
  have hlam_ge : cbar / τ ≤ lam := by
    dsimp only [lam]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos hcbar_pos hτ) hlam_ge
  have hC_ge : 1 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ h1mc_pos, one_mul]
    linarith
  refine ⟨hlam_ge, hlam_pos, hC_ge, ?_⟩
  intro t ht w hw
  have hiter : ∀ m : ℕ, ‖S.realOperator ((m : ℝ) * τ) w‖ ≤ (1 - cbar) ^ m * ‖w‖ := by
    intro m
    induction m with
    | zero =>
      simp [S.realOperator_zero]
    | succ m ih =>
      have hm_nn : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
      have hadd : ((m + 1 : ℕ) : ℝ) * τ = τ + (m : ℝ) * τ := by push_cast; ring
      rw [hadd, S.realOperator_add_apply τ ((m : ℝ) * τ) hτ.le hm_nn w]
      have hwm : S.realOperator ((m : ℝ) * τ) w ∈ zeroMassSubspace μ :=
        hS.mem_zeroMassSubspace _ hw
      calc ‖S.realOperator τ (S.realOperator ((m : ℝ) * τ) w)‖
          ≤ (1 - cbar) * ‖S.realOperator ((m : ℝ) * τ) w‖ :=
            hD.norm_realOperator_tau_le hS hwm
        _ ≤ (1 - cbar) * ((1 - cbar) ^ m * ‖w‖) := mul_le_mul_of_nonneg_left ih h1mc_pos.le
        _ = (1 - cbar) ^ (m + 1) * ‖w‖ := by rw [pow_succ']; ring
  set m : ℕ := ⌊t / τ⌋₊
  set s : ℝ := t - (m : ℝ) * τ
  have hm_le : (m : ℝ) ≤ t / τ := Nat.floor_le (div_nonneg ht hτ.le)
  have hlt_m1 : t / τ < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / τ)
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    have hmul : (m : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp hm_le
    linarith
  have ht_decomp : t = s + (m : ℝ) * τ := by ring
  have hm_nn : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
  have hpow_le : (1 - cbar) ^ m ≤ C * Real.exp (-lam * t) := by
    have hpow_eq : (1 - cbar) ^ m = Real.exp ((m : ℝ) * Real.log (1 - cbar)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mc_pos, mul_comm]
    have hC_eq : C = Real.exp (-Real.log (1 - cbar)) := by
      dsimp only [C]
      rw [Real.exp_neg, Real.exp_log h1mc_pos, one_div]
    rw [hpow_eq, hC_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog_neg : Real.log (1 - cbar) < 0 := Real.log_neg h1mc_pos h1mc_lt_one
    have hm1_gt : t / τ - 1 < (m : ℝ) := by linarith
    have hmul_le : (m : ℝ) * Real.log (1 - cbar) ≤ (t / τ - 1) * Real.log (1 - cbar) :=
      le_of_lt (mul_lt_mul_of_neg_right hm1_gt hlog_neg)
    have hrhs : -Real.log (1 - cbar) + -lam * t = (t / τ - 1) * Real.log (1 - cbar) := by
      dsimp only [lam]
      field_simp [hτ.ne']
      ring
    linarith
  calc ‖S.realOperator t w‖
      = ‖S.realOperator (s + (m : ℝ) * τ) w‖ := by rw [← ht_decomp]
    _ = ‖S.realOperator s (S.realOperator ((m : ℝ) * τ) w)‖ := by
        rw [S.realOperator_add_apply s ((m : ℝ) * τ) hs_nn hm_nn w]
    _ ≤ ‖S.realOperator ((m : ℝ) * τ) w‖ := hS.norm_realOperator_le s _
    _ ≤ (1 - cbar) ^ m * ‖w‖ := hiter m
    _ ≤ C * Real.exp (-lam * t) * ‖w‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg w)

/-- Every semigroup satisfying Doeblin's $L^1$ minorization is asymptotically stable on $L^1_0$. -/
theorem HasL1DoeblinMinorization.isAsymptoticallyStableL1
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {τ c : ℝ} {φ : Lp ℝ 1 μ}
    (hD : HasL1DoeblinMinorization S τ c φ) :
    IsAsymptoticallyStableL1 S := by
  rcases hD.norm_realOperator_le_exp hS with ⟨_, hlam_pos, _, hbound⟩
  set lam : ℝ := -Real.log (1 - min c (1 / 2)) / τ
  set C : ℝ := 1 / (1 - min c (1 / 2))
  intro w hw
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound ht hw) ?_
  have hlin : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ ↦ t * lam) atTop atTop :=
      tendsto_id.atTop_mul_const hlam_pos
    refine (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using (hexp.const_mul C).mul_const ‖w‖

/-- Existence and uniqueness of an invariant $L^1$ probability density $\psi \ge c \phi$ under
Doeblin's $L^1$ minorization condition. -/
theorem HasL1DoeblinMinorization.existsUnique_invariant_probDensity
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {τ c : ℝ} {φ : Lp ℝ 1 μ}
    (hD : HasL1DoeblinMinorization S τ c φ) :
    ∃! ψ : Lp ℝ 1 μ, IsInvariantLpProbDensity S ψ ∧ c • φ ≤ ψ := by
  have hτ : 0 < τ := hD.1
  have hc : 0 < c := hD.2.1
  have hφ : IsLpProbDensity μ φ := hD.2.2.1
  set cbar : ℝ := min c (1 / 2)
  have hcbar_pos : 0 < cbar := lt_min hc (by norm_num)
  have hcbar_le_half : cbar ≤ 1 / 2 := min_le_right _ _
  have h1mc_nn : 0 ≤ 1 - cbar := by linarith
  have h1mc_lt : 1 - cbar < 1 := by linarith
  set PSet : Set (Lp ℝ 1 μ) := {f : Lp ℝ 1 μ | IsLpProbDensity μ f}
  have hP_closed : IsClosed PSet := isClosed_setOf_isLpProbDensity μ
  have _ : CompleteSpace PSet := hP_closed.completeSpace_coe
  have _ : Nonempty PSet := ⟨⟨φ, hφ⟩⟩
  let Tmap : PSet → PSet := fun f ↦ ⟨S.realOperator τ f.1, hS.isLpProbDensity τ f.2⟩
  let K : ℝ≥0 := ⟨1 - cbar, h1mc_nn⟩
  have hK_lt : K < 1 := Subtype.mk_lt_mk.mpr h1mc_lt
  have hContract : ContractingWith K Tmap := by
    refine ⟨hK_lt, ?_⟩
    intro f g
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (1 - cbar) :=
      (ENNReal.ofReal_eq_coe_nnreal h1mc_nn).symm
    rw [hK_eq, ← ENNReal.ofReal_mul h1mc_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖S.realOperator τ f.1 - S.realOperator τ g.1‖ ≤ (1 - cbar) * ‖f.1 - g.1‖
    rw [← map_sub]
    exact hD.norm_realOperator_tau_le hS (f.2.sub_mem_zeroMassSubspace g.2)
  let ψSub : PSet := ContractingWith.fixedPoint Tmap hContract
  let ψ : Lp ℝ 1 μ := ψSub.1
  have hψ_prob : IsLpProbDensity μ ψ := ψSub.2
  have hψ_tau : S.realOperator τ ψ = ψ :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hContract)
  have hψ_inv : IsInvariantLpProbDensity S ψ := by
    refine ⟨hψ_prob, fun t ↦ ?_⟩
    have hSt_prob : IsLpProbDensity μ (S t ψ) := by
      simpa only [S.realOperator_coe] using hS.isLpProbDensity (t : ℝ) hψ_prob
    have hSt_fp : Tmap ⟨S t ψ, hSt_prob⟩ = ⟨S t ψ, hSt_prob⟩ := by
      apply Subtype.ext
      change S.realOperator τ (S t ψ) = S t ψ
      rw [← S.realOperator_coe t, ← S.realOperator_add_apply τ (t : ℝ) hτ.le t.coe_nonneg ψ,
        add_comm, S.realOperator_add_apply (t : ℝ) τ t.coe_nonneg hτ.le ψ, hψ_tau]
    exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hContract hSt_fp)
  have hψ_ge : c • φ ≤ ψ := by
    have hmin := hD.2.2.2 ψ hψ_prob.1
    rwa [hψ_prob.2, mul_one, hψ_tau] at hmin
  refine ⟨ψ, ⟨hψ_inv, hψ_ge⟩, ?_⟩
  rintro ψ' ⟨hψ'_inv, _⟩
  exact (hD.isAsymptoticallyStableL1 hS).invariant_probDensity_unique hψ'_inv hψ_inv

end DoeblinAndStability

/-! ### 4. Weighted $L^2(\psi^{-1}\,\mathrm{d}\mu)$ norm and quadratic Jensen contraction -/

section WeightedL2

variable {E : Type*} [MeasurableSpace E]

/-- Membership of $f \in L^1(E, \mu)$ in the weighted space
$H_\psi = \{f \in L^1(E, \mu) : \int_E f(x)^2 / \psi(x)\,\mathrm{d}\mu(x) < \infty\}$. -/
def MemWeightedL2 (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) : Prop :=
  Integrable (fun x ↦ (f x) ^ 2 / ψ x) μ

theorem memWeightedL2_def (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) :
    MemWeightedL2 μ ψ f = Integrable (fun x ↦ (f x) ^ 2 / ψ x) μ := rfl

/-- Extended-real squared weighted norm
$\int_E^- \mathrm{ofReal}(f(x)^2/\psi(x))\,\mathrm{d}\mu$. -/
def weightedL2ENormSq (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((f x) ^ 2 / ψ x) ∂μ

theorem weightedL2ENormSq_def (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) :
    weightedL2ENormSq μ ψ f = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2 / ψ x) ∂μ := rfl

/-- Weighted norm $\|f\|_\psi := \bigl(\int_E f(x)^2 / \psi(x)\,\mathrm{d}\mu(x)\bigr)^{1/2}$. -/
def invDensityL2Norm (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) : ℝ :=
  Real.sqrt (∫ x, (f x) ^ 2 / ψ x ∂μ)

theorem invDensityL2Norm_def (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) :
    invDensityL2Norm μ ψ f = Real.sqrt (∫ x, (f x) ^ 2 / ψ x ∂μ) := rfl

theorem invDensityL2Norm_nonneg (μ : Measure E) (ψ : E → ℝ) (f : Lp ℝ 1 μ) :
    0 ≤ invDensityL2Norm μ ψ f :=
  Real.sqrt_nonneg _

@[simp]
lemma memWeightedL2_zero (μ : Measure E) (ψ : E → ℝ) :
    MemWeightedL2 μ ψ (0 : Lp ℝ 1 μ) := by
  rw [MemWeightedL2]
  refine (integrable_zero E ℝ μ).congr ?_
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
  change 0 = ((0 : Lp ℝ 1 μ) : E → ℝ) x ^ 2 / ψ x
  rw [hx, Pi.zero_apply]
  simp

@[simp]
lemma invDensityL2Norm_zero (μ : Measure E) (ψ : E → ℝ) :
    invDensityL2Norm μ ψ (0 : Lp ℝ 1 μ) = 0 := by
  rw [invDensityL2Norm]
  have hz : ∫ x, ((0 : Lp ℝ 1 μ) x) ^ 2 / ψ x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    change ((0 : Lp ℝ 1 μ) : E → ℝ) x ^ 2 / ψ x = 0
    rw [hx, Pi.zero_apply]
    simp
  rw [hz, Real.sqrt_zero]

/-- Characterization of `MemWeightedL2` via `weightedL2ENormSq < ⊤` when $\psi > 0$ a.e. -/
theorem memWeightedL2_iff_weightedL2ENormSq_lt_top {μ : Measure E} {ψ : E → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ μ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x) (f : Lp ℝ 1 μ) :
    MemWeightedL2 μ ψ f ↔ weightedL2ENormSq μ ψ f < ⊤ := by
  have hasm : AEStronglyMeasurable (fun x ↦ (f x) ^ 2 / ψ x) μ :=
    (((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2).div
      hψ_meas.aemeasurable).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun x ↦ (f x) ^ 2 / ψ x :=
    hψ_pos.mono fun x hx ↦ div_nonneg (sq_nonneg _) hx.le
  have heq : (∫⁻ x, ‖(f x) ^ 2 / ψ x‖ₑ ∂μ) = weightedL2ENormSq μ ψ f := by
    rw [weightedL2ENormSq]
    refine lintegral_congr_ae (hnn.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [Real.eNorm_eq_ofReal hx]
  rw [MemWeightedL2, Integrable, hasFiniteIntegral_iff_eNorm, heq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hasm, h⟩⟩

/-- Unit weighted norm $\|\psi\|_\psi = 1$ of an almost-everywhere positive probability density. -/
theorem invDensityL2Norm_self_eq_one {μ : Measure E} {ψ : E → ℝ} {ψLp : Lp ℝ 1 μ}
    (hψ_ae : (ψLp : E → ℝ) =ᵐ[μ] ψ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x)
    (hψ_prob : IsLpProbDensity μ ψLp) :
    MemWeightedL2 μ ψ ψLp ∧ invDensityL2Norm μ ψ ψLp = 1 := by
  have heq : (fun x ↦ (ψLp x) ^ 2 / ψ x) =ᵐ[μ] (ψLp : E → ℝ) := by
    filter_upwards [hψ_ae, hψ_pos] with x hx hpos
    rw [hx, sq, mul_div_cancel_right₀ _ hpos.ne']
  refine ⟨(integrable_coeFn_lp1 ψLp).congr heq.symm, ?_⟩
  rw [invDensityL2Norm, integral_congr_ae heq, hψ_prob.2, Real.sqrt_one]

/-- Cauchy–Schwarz domination $\|f\|_{L^1(\mu)} \le \|f\|_\psi$ for $f \in H_\psi$ against an
almost-everywhere positive probability density $\psi$. -/
theorem norm_le_invDensityL2Norm {μ : Measure E} {ψ : E → ℝ}
    (hψ_int : Integrable ψ μ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x) (hψ_mass : ∫ x, ψ x ∂μ = 1)
    {f : Lp ℝ 1 μ} (hf : MemWeightedL2 μ ψ f) :
    ‖f‖ ≤ invDensityL2Norm μ ψ f := by
  set A : ℝ := invDensityL2Norm μ ψ f
  have hsq_nn : 0 ≤ᵐ[μ] fun x ↦ (f x) ^ 2 / ψ x :=
    hψ_pos.mono fun x hx ↦ div_nonneg (sq_nonneg _) hx.le
  have hint_nn : 0 ≤ ∫ x, (f x) ^ 2 / ψ x ∂μ := integral_nonneg_of_ae hsq_nn
  have hA_sq : A ^ 2 = ∫ x, (f x) ^ 2 / ψ x ∂μ := Real.sq_sqrt hint_nn
  rcases eq_or_lt_of_le (invDensityL2Norm_nonneg μ ψ f) with hA0 | hA_pos
  · have hzero_int : ∫ x, (f x) ^ 2 / ψ x ∂μ = 0 := by
      have hA0' : A = 0 := hA0.symm
      rw [← hA_sq, hA0']
      ring
    have hzero_ae : (fun x ↦ (f x) ^ 2 / ψ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hsq_nn hf).mp hzero_int
    have hf_zero : ∫ x, |f x| ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero_ae, hψ_pos] with x hx hpos
      have hsq0 : (f x) ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right hpos.ne'
      simp [sq_eq_zero_iff.mp hsq0]
    rw [norm_lp1_eq_integral_abs, hf_zero]
    exact invDensityL2Norm_nonneg μ ψ f
  · have hA_pos' : 0 < A := hA_pos
    have hbound : (fun x ↦ |f x|) ≤ᵐ[μ]
        fun x ↦ (1 / (2 * A)) * ((f x) ^ 2 / ψ x) + (A / 2) * ψ x := by
      filter_upwards [hψ_pos] with x hpos
      have hnonneg : 0 ≤ (|f x| - A * ψ x) ^ 2 / (2 * A * ψ x) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (1 / (2 * A)) * ((f x) ^ 2 / ψ x) + (A / 2) * ψ x - |f x| =
          (|f x| - A * ψ x) ^ 2 / (2 * A * ψ x) := by
        have hneA : A ≠ 0 := hA_pos'.ne'
        have hneψ : ψ x ≠ 0 := hpos.ne'
        have hfsq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
        field_simp [hneA, hneψ]
        linarith [hfsq]
      linarith
    rw [norm_lp1_eq_integral_abs]
    calc ∫ x, |f x| ∂μ
        ≤ ∫ x, ((1 / (2 * A)) * ((f x) ^ 2 / ψ x) + (A / 2) * ψ x) ∂μ :=
          integral_mono_ae (integrable_coeFn_lp1 f).abs
            ((hf.const_mul (1 / (2 * A))).add (hψ_int.const_mul (A / 2))) hbound
      _ = (1 / (2 * A)) * (∫ x, (f x) ^ 2 / ψ x ∂μ) + (A / 2) * ∫ x, ψ x ∂μ := by
          rw [integral_add (hf.const_mul _) (hψ_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (1 / (2 * A)) * A ^ 2 + (A / 2) * 1 := by rw [hA_sq, hψ_mass]
      _ = A := by
          have hneA : A ≠ 0 := hA_pos'.ne'
          field_simp [hneA]
          ring

/-- Pointwise quadratic Jensen inequality and weighted-$L^2$ contraction for a Markov $L^1$
semigroup $S$ with an almost-everywhere positive invariant probability density $\psi$: if
$f \in H_\psi$, then $S(t)f \in H_\psi$ and $\|S(t)f\|_\psi \le \|f\|_\psi$ for all $t$. -/
theorem IsMarkovL1Semigroup.memWeightedL2_and_norm_le
    {μ : Measure E} {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {ψ : E → ℝ} {ψLp : Lp ℝ 1 μ}
    (hψ_ae : (ψLp : E → ℝ) =ᵐ[μ] ψ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x)
    (hψ_inv : IsInvariantLpProbDensity S ψLp) (t : ℝ)
    {f : Lp ℝ 1 μ} (hf : MemWeightedL2 μ ψ f) :
    MemWeightedL2 μ ψ (S.realOperator t f) ∧
      invDensityL2Norm μ ψ (S.realOperator t f) ≤ invDensityL2Norm μ ψ f := by
  have hq_mem : MemLp (fun x ↦ (f x) ^ 2 / ψ x) 1 μ := memLp_one_iff_integrable.mpr hf
  let qLp : Lp ℝ 1 μ := hq_mem.toLp (fun x ↦ (f x) ^ 2 / ψ x)
  have hq_coe : (qLp : E → ℝ) =ᵐ[μ] fun x ↦ (f x) ^ 2 / ψ x := hq_mem.coeFn_toLp
  have hquad_rat : ∀ r : ℚ,
      0 ≤ᵐ[μ] fun x ↦ S.realOperator t qLp x - 2 * (r : ℝ) * S.realOperator t f x +
        (r : ℝ) ^ 2 * ψ x := by
    intro r
    have hcomb_nn : 0 ≤ qLp - (2 * (r : ℝ)) • f + ((r : ℝ) ^ 2) • ψLp := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_add (qLp - (2 * (r : ℝ)) • f) (((r : ℝ) ^ 2) • ψLp),
        Lp.coeFn_sub qLp ((2 * (r : ℝ)) • f), Lp.coeFn_smul (2 * (r : ℝ)) f,
        Lp.coeFn_smul ((r : ℝ) ^ 2) ψLp, hq_coe, hψ_ae, hψ_pos]
        with x hadd hsub hsm1 hsm2 hq hxψ hpos
      rw [Pi.zero_apply, hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm1, hsm2,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hq, hxψ]
      have hid : (f x) ^ 2 / ψ x - 2 * (r : ℝ) * f x + (r : ℝ) ^ 2 * ψ x =
          (f x - (r : ℝ) * ψ x) ^ 2 / ψ x := by
        have hne : ψ x ≠ 0 := hpos.ne'
        field_simp [hne]
        ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) hpos.le
    have hmap := (Lp.coeFn_nonneg _).mpr (hS.realOperator_nonneg t hcomb_nn)
    rw [map_add, map_sub, map_smul, map_smul, hψ_inv.realOperator_eq t] at hmap
    filter_upwards [hmap,
      Lp.coeFn_add (S.realOperator t qLp - (2 * (r : ℝ)) • S.realOperator t f)
        (((r : ℝ) ^ 2) • ψLp),
      Lp.coeFn_sub (S.realOperator t qLp) ((2 * (r : ℝ)) • S.realOperator t f),
      Lp.coeFn_smul (2 * (r : ℝ)) (S.realOperator t f),
      Lp.coeFn_smul ((r : ℝ) ^ 2) ψLp, hψ_ae]
      with x hm hadd hsub hsm1 hsm2 hxψ
    rw [Pi.zero_apply, hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm1, hsm2,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hxψ] at hm
    exact hm
  have hquad_all : ∀ᵐ x ∂μ, ∀ r : ℚ,
      0 ≤ S.realOperator t qLp x - 2 * (r : ℝ) * S.realOperator t f x + (r : ℝ) ^ 2 * ψ x :=
    ae_all_iff.mpr hquad_rat
  have hjensen : ∀ᵐ x ∂μ, (S.realOperator t f x) ^ 2 / ψ x ≤ S.realOperator t qLp x := by
    filter_upwards [hquad_all, hψ_pos] with x hall hpos
    have hcont : Continuous (fun z : ℝ ↦
        S.realOperator t qLp x - 2 * z * S.realOperator t f x + z ^ 2 * ψ x) := by fun_prop
    have hclosed : IsClosed {z : ℝ |
        0 ≤ S.realOperator t qLp x - 2 * z * S.realOperator t f x + z ^ 2 * ψ x} :=
      isClosed_le continuous_const hcont
    have hreal : ∀ θ : ℝ,
        0 ≤ S.realOperator t qLp x - 2 * θ * S.realOperator t f x + θ ^ 2 * ψ x :=
      fun θ ↦ Rat.denseRange_cast.induction_on θ hclosed hall
    have hspec := hreal (S.realOperator t f x / ψ x)
    have hsimp : S.realOperator t qLp x -
        2 * (S.realOperator t f x / ψ x) * S.realOperator t f x +
        (S.realOperator t f x / ψ x) ^ 2 * ψ x =
        S.realOperator t qLp x - (S.realOperator t f x) ^ 2 / ψ x := by
      have hne : ψ x ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    rw [hsimp] at hspec
    linarith
  have hψ_meas : AEStronglyMeasurable ψ μ := (Lp.aestronglyMeasurable ψLp).congr hψ_ae
  have hSq_meas : AEStronglyMeasurable (fun x ↦ (S.realOperator t f x) ^ 2 / ψ x) μ :=
    (((Lp.aestronglyMeasurable (S.realOperator t f)).aemeasurable.pow_const 2).div
      hψ_meas.aemeasurable).aestronglyMeasurable
  have hSq_nn : 0 ≤ᵐ[μ] fun x ↦ (S.realOperator t f x) ^ 2 / ψ x :=
    hψ_pos.mono fun x hx ↦ div_nonneg (sq_nonneg _) hx.le
  have hSq_int : Integrable (fun x ↦ (S.realOperator t f x) ^ 2 / ψ x) μ := by
    refine Integrable.mono' (integrable_coeFn_lp1 (S.realOperator t qLp)) hSq_meas ?_
    filter_upwards [hjensen, hSq_nn] with x hj hnn
    rw [Real.norm_of_nonneg hnn]
    exact hj
  refine ⟨hSq_int, ?_⟩
  rw [invDensityL2Norm, invDensityL2Norm]
  apply Real.sqrt_le_sqrt
  calc ∫ x, (S.realOperator t f x) ^ 2 / ψ x ∂μ
      ≤ ∫ x, S.realOperator t qLp x ∂μ :=
        integral_mono_ae hSq_int (integrable_coeFn_lp1 _) hjensen
    _ = ∫ x, qLp x ∂μ := hS.integral_realOperator t qLp
    _ = ∫ x, (f x) ^ 2 / ψ x ∂μ := integral_congr_ae hq_coe

/-- Invariance of $H_\psi$ under a Markov $L^1$ semigroup fixing $\psi > 0$ a.e. -/
theorem IsMarkovL1Semigroup.memWeightedL2_realOperator
    {μ : Measure E} {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {ψ : E → ℝ} {ψLp : Lp ℝ 1 μ}
    (hψ_ae : (ψLp : E → ℝ) =ᵐ[μ] ψ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x)
    (hψ_inv : IsInvariantLpProbDensity S ψLp) (t : ℝ)
    {f : Lp ℝ 1 μ} (hf : MemWeightedL2 μ ψ f) :
    MemWeightedL2 μ ψ (S.realOperator t f) :=
  (hS.memWeightedL2_and_norm_le hψ_ae hψ_pos hψ_inv t hf).1

/-- Contraction $\|S(t)f\|_\psi \le \|f\|_\psi$ in the weighted norm. -/
theorem IsMarkovL1Semigroup.invDensityL2Norm_realOperator_le
    {μ : Measure E} {S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μ)}
    (hS : IsMarkovL1Semigroup S) {ψ : E → ℝ} {ψLp : Lp ℝ 1 μ}
    (hψ_ae : (ψLp : E → ℝ) =ᵐ[μ] ψ) (hψ_pos : ∀ᵐ x ∂μ, 0 < ψ x)
    (hψ_inv : IsInvariantLpProbDensity S ψLp) (t : ℝ)
    {f : Lp ℝ 1 μ} (hf : MemWeightedL2 μ ψ f) :
    invDensityL2Norm μ ψ (S.realOperator t f) ≤ invDensityL2Norm μ ψ f :=
  (hS.memWeightedL2_and_norm_le hψ_ae hψ_pos hψ_inv t hf).2

/-- Concrete non-vacuity witness: on the two-point space `Bool` equipped with the uniform
probability measure $\frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, the
relaxation semigroup $S(t)f = e^{-t}f + (1 - e^{-t})\bigl(\int f\bigr)\phi$ is a Markov $L^1$
semigroup satisfying Doeblin's minorization condition at $\tau = 1$. -/
theorem exists_bool_markovL1Semigroup_doeblin_witness :
    ∃ (μB : Measure Bool) (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 1 μB))
        (φ : Lp ℝ 1 μB),
      IsProbabilityMeasure μB ∧
        IsMarkovL1Semigroup S ∧
        HasL1DoeblinMinorization S 1 (1 - Real.exp (-1)) φ ∧
        IsInvariantLpProbDensity S φ := by
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp only [μB, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have _ : IsProbabilityMeasure μB := hprob
  let φ : Lp ℝ 1 μB := Lp.const 1 μB (1 : ℝ)
  have hφ_nn : 0 ≤ φ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_const 1 μB (1 : ℝ)] with b hb
    rw [Pi.zero_apply, hb]
    exact zero_le_one
  have hφ_int : ∫ b, φ b ∂μB = 1 := by
    rw [integral_congr_ae (Lp.coeFn_const 1 μB (1 : ℝ))]
    simp only [Function.const_apply, integral_const, smul_eq_mul, mul_one, probReal_univ]
  have hφ_prob : IsLpProbDensity μB φ := ⟨hφ_nn, hφ_int⟩
  let P : Lp ℝ 1 μB →L[ℝ] Lp ℝ 1 μB := (l1IntegralCLM μB).smulRight φ
  let op : ℝ → Lp ℝ 1 μB →L[ℝ] Lp ℝ 1 μB := fun t ↦
    Real.exp (-t) • ContinuousLinearMap.id ℝ (Lp ℝ 1 μB) + (1 - Real.exp (-t)) • P
  have hP_idemp : P.comp P = P := by
    ext1 f
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      map_smul, l1IntegralCLM_apply, hφ_int, one_smul]
  have hop_zero : op 0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 μB) := by
    simp [op]
  have hop_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t) := by
    intro s t _ _
    ext1 f
    simp only [op, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul]
    have hPP : P (P f) = P f := DFunLike.congr_fun hP_idemp f
    rw [hPP, show -(s + t) = -s + -t by ring, Real.exp_add]
    module
  have hop_cont : ∀ f : Lp ℝ 1 μB, Tendsto (fun t : ℝ ↦ op t f) (𝓝[≥] 0) (𝓝 f) := by
    intro f
    have hc : Continuous (fun t : ℝ ↦ op t f) := by
      dsimp only [op]
      fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ op t f) (𝓝[≥] 0) (𝓝 (op 0 f)) :=
      hc.continuousAt.continuousWithinAt
    rwa [hop_zero, ContinuousLinearMap.id_apply] at hlim
  let S := mkStronglyContinuousSemigroupOfIci op hop_zero hop_add hop_cont
  have hS_markov : IsMarkovL1Semigroup S := by
    refine ⟨fun t f hf ↦ ?_, fun t f ↦ ?_⟩
    · rw [mkStronglyContinuousSemigroupOfIci_apply]
      dsimp only [op, P]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, l1IntegralCLM_apply]
      have hexp_nn : 0 ≤ Real.exp (-(t : ℝ)) := (Real.exp_pos _).le
      have h1m_nn : 0 ≤ 1 - Real.exp (-(t : ℝ)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
      have hint_nn : 0 ≤ ∫ b, f b ∂μB := by
        rw [← norm_lp1_eq_integral_of_nonneg hf]
        exact norm_nonneg f
      exact lp1_add_nonneg (lp1_smul_nonneg hexp_nn hf)
        (lp1_smul_nonneg h1m_nn (lp1_smul_nonneg hint_nn hφ_nn))
    · rw [mkStronglyContinuousSemigroupOfIci_apply]
      change l1IntegralCLM μB (op (t : ℝ) f) = l1IntegralCLM μB f
      dsimp only [op, P]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        l1IntegralCLM_apply, hφ_int, smul_eq_mul, mul_one]
      ring
  have hDoeb : HasL1DoeblinMinorization S 1 (1 - Real.exp (-1)) φ := by
    refine ⟨zero_lt_one, sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)), hφ_prob, ?_⟩
    intro f hf
    rw [mkStronglyContinuousSemigroupOfIci_realOperator op hop_zero hop_add hop_cont zero_le_one]
    dsimp only [op, P]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, l1IntegralCLM_apply, smul_smul]
    exact le_add_of_nonneg_left (lp1_smul_nonneg (Real.exp_pos _).le hf)
  have hInv : IsInvariantLpProbDensity S φ := by
    refine ⟨hφ_prob, fun t ↦ ?_⟩
    rw [mkStronglyContinuousSemigroupOfIci_apply]
    dsimp only [op, P]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, l1IntegralCLM_apply, hφ_int, one_smul]
    module
  exact ⟨μB, S, φ, hprob, hS_markov, hDoeb, hInv⟩

end WeightedL2

end ProbabilityTheory
