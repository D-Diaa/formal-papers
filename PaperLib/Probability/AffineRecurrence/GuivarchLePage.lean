module

public import PaperLib.Probability.AffineRecurrence.Semigroup
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Meta.Megatheorem

/-!
# The Guivarc'h–Le Page Power-Law Tail Megatheorem for Affine Stochastic Recurrences

Canonical missing-pillar `megatheorem` for Guivarc'h and Le Page (2016, Theorem 5.2) /
Buraczewski, Damek, and Mikosch (2016, Theorem 4.4.18) characterizing multivariate regular
variation and directional Pareto tails of the unique causal stationary solution to an i.i.d.
multivariate affine stochastic recurrence equation $V_t = M_t V_{t-1} + Q_t$, together with its
`@[megatheorem_corollary]` consequences and hypothesis-sharpness counterexamples (under standard
Lean axioms) showing
that both the affine fixed-point exclusion and the unit spectral moment root condition are
indispensable.

## Main declarations

- Canonical megatheorem (`namespace ProbabilityTheory.AffineRecurrence`):
  `guivarch_le_page_affine_sre`.
- `@[megatheorem_corollary]` consequences:
  `isMultivariateRegularlyVarying_causalSolution`,
  `guivarch_le_page_affine_sre_of_momentSpectralRadius`,
  `isRegularlyVarying_norm_causalSolution`,
  `exists_pos_directional_tail_causalSolution`.
- Hypothesis-sharpness counterexamples (under standard Lean axioms):
  `exists_homogeneous_trap_counterexample`,
  `exists_uniform_contraction_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory.AffineRecurrence

/-! ### 1. Canonical Guivarc'h–Le Page Power-Law Tail Megatheorem -/

/-- **Guivarc'h–Le Page Theorem for Multivariate Affine Stochastic Recurrence Equations**
(Guivarc'h & Le Page, *Ann. Inst. Henri Poincaré Probab. Stat.* **52**(2) (2016), 503–574,
Theorem 5.2; Buraczewski, Damek & Mikosch, *Stochastic Models with Power-Law Tails*, Springer
(2016), Theorem 4.4.18).

Let $((M_s, Q_s))_{s \in \mathbb{Z}}$ be an i.i.d. sequence of random affine pairs in
$M_\iota(\mathbb{R}) \times \mathbb{R}^\iota$ on a probability space $(\Omega, \mathcal{F}, \mu)$
over a nonempty finite index type $\iota$, with marginal matrix law $\nu = \mu \circ M_0^{-1}$.
Assume:
1. negative top Lyapunov exponent (`HasNegativeTopLyapunov M μ`);
2. strong irreducibility and proximality of $\Gamma(\mathrm{supp}\,\nu)$ (`SatisfiesConditionIP`);
3. non-arithmeticity of the log-dominant-eigenvalue spectrum of invertible proximal elements in
   $\Gamma(\mathrm{supp}\,\nu)$;
4. strict positivity $\alpha > 0$ and unit spectral moment root
   $\inf_{n \ge 1} (\mathbb{E}\|M_1 \cdots M_n\|^\alpha)^{1/n} = 1$;
5. almost-sure invertibility $\det M_0 \ne 0$;
6. absence of deterministic affine fixed points $\mu\{M_0 x + Q_0 = x\} < 1$ for every
   $x \in \mathbb{R}^\iota$; and
7. $\exists \delta > 0$ with finite moments $\mathbb{E}\|M_0\|^{\alpha + \delta}$,
   $\mathbb{E}[\|M_0\|^\alpha \|M_0^{-1}\|^\delta]$, and $\mathbb{E}\|Q_0\|_2^{\alpha + \delta}$.

Then for every $t \in \mathbb{Z}$, the causal affine recurrence solution
$V_t(\omega) = \sum_{k=0}^\infty M_t(\omega) \cdots M_{t-k+1}(\omega) Q_{t-k}(\omega)$ is
multivariate regularly varying of index $\alpha$ on `EuclideanSpace ℝ ι`, and admits a nonnegative
directional tail-scale function $c : \mathbb{S}^\iota \to \mathbb{R}$ that is strictly positive in
at least one unit direction $y_0 \in \mathbb{S}^\iota$. -/
megatheorem guivarch_le_page_affine_sre
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} {α : ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hIP : SatisfiesConditionIP (μ.map (M 0)))
    (hNonArith : ∀ τ : ℝ, τ ≠ 0 →
      ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
        ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
          Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1)
    (hα : 0 < α)
    (hRoot :
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ α ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (M 0 ω).det)
    (hNoFix : ∀ x : ι → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1)
    (hMom : ∃ δ : ℝ, 0 < δ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ (α + δ)) μ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ α * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
      Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ (α + δ)) μ)
    (t : ℤ) :
    IsMultivariateRegularlyVarying μ (fun ω ↦ toLp 2 (causalSolution M Q t ω)) α ∧
      ∃ c : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ,
        (∀ y, 0 ≤ c y) ∧ (∃ y₀, 0 < c y₀) ∧
        ∀ y : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          Tendsto
            (fun x ↦ x ^ α *
              μ.real {ω | x < inner ℝ (y : EuclideanSpace ℝ ι) (toLp 2 (causalSolution M Q t ω))})
            atTop (𝓝 (c y))

/-! ### 2. `@[megatheorem_corollary]` Consequences -/

/-- Polar multivariate regular variation projection of `guivarch_le_page_affine_sre`. -/
@[megatheorem_corollary]
theorem isMultivariateRegularlyVarying_causalSolution
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} {α : ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hIP : SatisfiesConditionIP (μ.map (M 0)))
    (hNonArith : ∀ τ : ℝ, τ ≠ 0 →
      ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
        ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
          Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1)
    (hα : 0 < α)
    (hRoot :
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ α ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (M 0 ω).det)
    (hNoFix : ∀ x : ι → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1)
    (hMom : ∃ δ : ℝ, 0 < δ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ (α + δ)) μ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ α * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
      Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ (α + δ)) μ)
    (t : ℤ) :
    IsMultivariateRegularlyVarying μ (fun ω ↦ toLp 2 (causalSolution M Q t ω)) α :=
  (guivarch_le_page_affine_sre hIndep hIdent hLyap hIP hNonArith hα hRoot hDet hNoFix hMom t).1

/-- Variant of `guivarch_le_page_affine_sre` accepting `momentSpectralRadius (μ.map (M 0)) α = 1`
directly on the marginal matrix law. -/
@[megatheorem_corollary]
theorem guivarch_le_page_affine_sre_of_momentSpectralRadius
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} {α : ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hIP : SatisfiesConditionIP (μ.map (M 0)))
    (hNonArith : ∀ τ : ℝ, τ ≠ 0 →
      ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
        ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
          Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1)
    (hα : 0 < α)
    (hRadius : momentSpectralRadius (μ.map (M 0)) α = 1)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (M 0 ω).det)
    (hNoFix : ∀ x : ι → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1)
    (hMom : ∃ δ : ℝ, 0 < δ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ (α + δ)) μ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ α * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
      Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ (α + δ)) μ)
    (t : ℤ) :
    IsMultivariateRegularlyVarying μ (fun ω ↦ toLp 2 (causalSolution M Q t ω)) α ∧
      ∃ c : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ,
        (∀ y, 0 ≤ c y) ∧ (∃ y₀, 0 < c y₀) ∧
        ∀ y : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          Tendsto
            (fun x ↦ x ^ α *
              μ.real {ω | x < inner ℝ (y : EuclideanSpace ℝ ι) (toLp 2 (causalSolution M Q t ω))})
            atTop (𝓝 (c y)) := by
  have hM_indep : iIndepFun M μ :=
    hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hM_ident : ∀ k, IdentDistrib (M k) (M 0) μ μ :=
    fun k ↦ (hIdent k).comp measurable_fst
  have hRoot :
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ α ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1 := by
    rwa [← momentSpectralRadius_eq_matrixProd hM_indep hM_ident rfl α]
  exact guivarch_le_page_affine_sre hIndep hIdent hLyap hIP hNonArith hα hRoot hDet hNoFix hMom t

/-- Karamata regular variation of index $-\alpha$ for the radial upper tail
$x \mapsto \mu.\mathrm{real}\{\|V_t\|_2 > x\}$ of the causal affine solution. -/
@[megatheorem_corollary]
theorem isRegularlyVarying_norm_causalSolution
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} {α : ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hIP : SatisfiesConditionIP (μ.map (M 0)))
    (hNonArith : ∀ τ : ℝ, τ ≠ 0 →
      ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
        ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
          Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1)
    (hα : 0 < α)
    (hRoot :
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ α ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (M 0 ω).det)
    (hNoFix : ∀ x : ι → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1)
    (hMom : ∃ δ : ℝ, 0 < δ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ (α + δ)) μ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ α * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
      Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ (α + δ)) μ)
    (t : ℤ) :
    Asymptotics.IsRegularlyVarying
      (fun x ↦ μ.real {ω | x < ‖toLp 2 (causalSolution M Q t ω)‖}) (-α) :=
  (isMultivariateRegularlyVarying_causalSolution
    hIndep hIdent hLyap hIP hNonArith hα hRoot hDet hNoFix hMom t).isRegularlyVarying_norm

/-- Existence of a unit direction $y_0 \in \mathbb{S}^\iota$ along which $\langle y_0, V_t \rangle$
exhibits a non-degenerate power-law upper tail $c_0 x^{-\alpha}$ with $c_0 > 0$. -/
@[megatheorem_corollary]
theorem exists_pos_directional_tail_causalSolution
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} {α : ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hIP : SatisfiesConditionIP (μ.map (M 0)))
    (hNonArith : ∀ τ : ℝ, τ ≠ 0 →
      ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
        ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
          Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1)
    (hα : 0 < α)
    (hRoot :
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ α ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (M 0 ω).det)
    (hNoFix : ∀ x : ι → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1)
    (hMom : ∃ δ : ℝ, 0 < δ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ (α + δ)) μ ∧
      Integrable (fun ω ↦ ‖M 0 ω‖ ^ α * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
      Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ (α + δ)) μ)
    (t : ℤ) :
    ∃ (y₀ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (c₀ : ℝ),
      0 < c₀ ∧
      Tendsto
        (fun x ↦ x ^ α *
          μ.real {ω | x < inner ℝ (y₀ : EuclideanSpace ℝ ι) (toLp 2 (causalSolution M Q t ω))})
        atTop (𝓝 c₀) := by
  obtain ⟨c, _, ⟨y₀, hy₀⟩, hlim⟩ :=
    (guivarch_le_page_affine_sre hIndep hIdent hLyap hIP hNonArith hα hRoot hDet hNoFix hMom t).2
  exact ⟨y₀, c y₀, hy₀, hlim y₀⟩

/-! ### 3. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private lemma mem_support_map_of_pos_atom {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν₀ : Measure α}
    (f : α → Matrix (Fin 1) (Fin 1) ℝ) (a : α) (ha : 0 < ν₀ {a}) :
    f a ∈ (ν₀.map f).support := by
  have : SecondCountableTopology (Matrix (Fin 1) (Fin 1) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 1 → ℝ))
  have : BorelSpace (Matrix (Fin 1) (Fin 1) ℝ) := Pi.borelSpace
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVsub, hVopen, hfaV⟩ := mem_nhds_iff.mp hU
  have hmeasf : Measurable f := measurable_of_finite f
  calc 0 < ν₀ {a} := ha
    _ ≤ ν₀ (f ⁻¹' V) := measure_mono (singleton_subset_iff.mpr hfaV)
    _ = (ν₀.map f) V := (Measure.map_apply hmeasf hVopen.measurableSet).symm
    _ ≤ (ν₀.map f) U := measure_mono hVsub

private lemma integral_uniformOn_univ {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (g : α → ℝ) :
    ∫ a, g a ∂(uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ)⁻¹ * ∑ a, g a := by
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ a : α, (uniformOn (Set.univ : Set α)).real {a} = (Fintype.card α : ℝ)⁻¹ := by
    intro a
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]

private lemma measurePreserving_eval_identDistrib {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] (s : ℤ) :
    IdentDistrib (Function.eval s : (ℤ → α) → α) (Function.eval (0 : ℤ))
      (Measure.infinitePi (fun _ : ℤ ↦ ν₀)) (Measure.infinitePi (fun _ : ℤ ↦ ν₀)) :=
  { aemeasurable_fst := (measurable_pi_apply s).aemeasurable
    aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
    map_eq :=
      ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν₀) s).map_eq).trans
        ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν₀) 0).map_eq).symm }

private noncomputable def trapScale : Fin 6 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1 / 2
  | 4 => 3 / 2
  | 5 => 5 / 2

private lemma trapScale_pos (a : Fin 6) : 0 < trapScale a := by
  fin_cases a <;> norm_num [trapScale]

private lemma trapScale_le (a : Fin 6) : trapScale a ≤ 5 / 2 := by
  fin_cases a <;> norm_num [trapScale]

private lemma matrixProd_smul_one_fin1 (s : ℤ → ℝ) (n : ℕ) :
    matrixProd (fun k ↦ (s k • 1 : Matrix (Fin 1) (Fin 1) ℝ)) n =
      (∏ i ∈ Finset.range n, s ((i : ℤ) + 1)) • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matrixProd_succ, ih, Finset.prod_range_succ, smul_mul_smul_comm, mul_one]

/-- **Sharpness (under standard Lean axioms) of Fixed-Point Exclusion (`hNoFix`)**:
On $\iota = \mathrm{Fin}\,1$ and $\Omega = (\mathrm{Fin}\,6)^{\mathbb{Z}}$ equipped with the
two-sided product of the uniform measure on `Fin 6`, the homogeneous i.i.d. system with
$M_s(\omega) = c(\omega_s) I_1$ ($c \in \{1/2, 1/2, 1/2, 1/2, 3/2, 5/2\}$) and $Q_s \equiv 0$
satisfies every hypothesis of `guivarch_le_page_affine_sre` at $\alpha = 1$ **except** `hNoFix`
(since $M_0 \cdot 0 + Q_0 = 0$ identically), while the causal solution $V_t \equiv 0$ fails
`IsMultivariateRegularlyVarying` for every tail index $\beta \in \mathbb{R}$. -/
theorem exists_homogeneous_trap_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : ℤ → Ω → Matrix (Fin 1) (Fin 1) ℝ) (Q : ℤ → Ω → Fin 1 → ℝ),
      iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ ∧
      (∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ) ∧
      HasNegativeTopLyapunov M μ ∧
      SatisfiesConditionIP (μ.map (M 0)) ∧
      (∀ τ : ℝ, τ ≠ 0 →
        ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
          ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
            Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1) ∧
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ) ^ ((n.1 : ℝ)⁻¹)) = 1 ∧
      (∀ᵐ ω ∂μ, IsUnit (M 0 ω).det) ∧
      (∃ δ : ℝ, 0 < δ ∧
        Integrable (fun ω ↦ ‖M 0 ω‖ ^ ((1 : ℝ) + δ)) μ ∧
        Integrable (fun ω ↦ ‖M 0 ω‖ ^ (1 : ℝ) * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
        Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ ((1 : ℝ) + δ)) μ) ∧
      (∃ x : Fin 1 → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} = 1) ∧
      ∀ (t : ℤ) (β : ℝ),
        ¬ IsMultivariateRegularlyVarying μ (fun ω ↦ toLp 2 (causalSolution M Q t ω)) β := by
  let ν₀ : Measure (Fin 6) := uniformOn Set.univ
  let Ω := ℤ → Fin 6
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℤ ↦ ν₀)
  let mMat : Fin 6 → Matrix (Fin 1) (Fin 1) ℝ := fun a ↦ trapScale a • 1
  let M : ℤ → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun s ω ↦ mMat (ω s)
  let Q : ℤ → Ω → Fin 1 → ℝ := fun _ _ ↦ 0
  have heval_mp : ∀ s : ℤ, MeasurePreserving (Function.eval s) μ ν₀ :=
    fun s ↦ measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν₀) s
  have hcoord_indep : iIndepFun (fun s (ω : Ω) ↦ ω s) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ measurable_pi_apply s)]
    rw [Measure.map_id']
    exact congrArg Measure.infinitePi (funext fun s ↦ ((heval_mp s).map_eq).symm)
  have hmMat_meas : Measurable mMat := measurable_of_finite mMat
  have hM_meas : ∀ s, Measurable (M s) := fun s ↦ hmMat_meas.comp (measurable_pi_apply s)
  have hMQ_indep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ :=
    hcoord_indep.comp (fun _ a ↦ (mMat a, (0 : Fin 1 → ℝ))) (fun _ ↦ measurable_of_finite _)
  have hMQ_ident : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ :=
    fun s ↦ (measurePreserving_eval_identDistrib ν₀ s).comp
      (measurable_of_finite fun a ↦ (mMat a, 0))
  have hmap_M0 : μ.map (M 0) = ν₀.map mMat := by
    change μ.map (mMat ∘ Function.eval 0) = ν₀.map mMat
    rw [← Measure.map_map hmMat_meas (measurable_pi_apply 0), (heval_mp 0).map_eq]
  refine ⟨Ω, inferInstance, μ, inferInstance, M, Q, hMQ_indep, hMQ_ident, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- (1) HasNegativeTopLyapunov M μ (k = 1, L = log 2)
    refine ⟨1, Nat.one_pos, Real.log 2, (Real.log_pos (by norm_num)).le, ?_⟩
    have hcomp : (fun ω : Ω ↦ truncLog (Real.log 2) ‖matrixProd (M · ω) 1‖) =
        (fun a : Fin 6 ↦ Real.log (trapScale a)) ∘ Function.eval 1 := by
      ext ω
      simp only [matrixProd_one, M, mMat, opNorm_smul_one, abs_of_pos (trapScale_pos (ω 1)),
        truncLog_pos (trapScale_pos (ω 1)), Function.comp_apply]
      refine max_eq_left ?_
      have hmin : (1 / 2 : ℝ) ≤ trapScale (ω 1) := by
        rcases (by omega : ω 1 = 0 ∨ ω 1 = 1 ∨ ω 1 = 2 ∨ ω 1 = 3 ∨ ω 1 = 4 ∨ ω 1 = 5) with
          h | h | h | h | h | h <;> rw [h] <;> norm_num [trapScale]
      calc -Real.log 2 = Real.log (1 / 2 : ℝ) := by simp [Real.log_inv]
        _ ≤ Real.log (trapScale (ω 1)) := Real.log_le_log (by norm_num) hmin
    have hint_eval :
        ∫ ω : Ω, (fun a : Fin 6 ↦ Real.log (trapScale a)) (Function.eval 1 ω) ∂μ =
          ∫ a : Fin 6, Real.log (trapScale a) ∂ν₀ := by
      rw [← (heval_mp 1).map_eq, integral_map (measurable_pi_apply 1).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [hcomp, show (fun a : Fin 6 ↦ Real.log (trapScale a)) ∘ Function.eval 1 =
        (fun ω : Ω ↦ (fun a : Fin 6 ↦ Real.log (trapScale a)) (Function.eval 1 ω)) by rfl,
      hint_eval, integral_uniformOn_univ]
    have hsum : (∑ a : Fin 6, Real.log (trapScale a)) < 0 := by
      rw [Fin.sum_univ_six]
      have hprod_pos : ∀ x y : ℝ, 0 < x → 0 < y → Real.log x + Real.log y = Real.log (x * y) :=
        fun x y hx hy ↦ (Real.log_mul hx.ne' hy.ne').symm
      have hcalc : Real.log (trapScale 0) + Real.log (trapScale 1) + Real.log (trapScale 2) +
          Real.log (trapScale 3) + Real.log (trapScale 4) + Real.log (trapScale 5) =
          Real.log (15 / 64 : ℝ) := by
        simp only [trapScale]
        rw [hprod_pos _ _ (by norm_num) (by norm_num),
          hprod_pos _ _ (by norm_num) (by norm_num),
          hprod_pos _ _ (by norm_num) (by norm_num),
          hprod_pos _ _ (by norm_num) (by norm_num),
          hprod_pos _ _ (by norm_num) (by norm_num)]
        norm_num
      rw [hcalc]
      exact Real.log_neg (by norm_num) (by norm_num)
    exact mul_neg_of_pos_of_neg (by norm_num) hsum
  · -- (2) SatisfiesConditionIP
    have : IsProbabilityMeasure (μ.map (M 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hM_meas 0).aemeasurable).mpr inferInstance
    exact satisfiesConditionIP_of_unique (μ.map (M 0))
  · -- (3) Non-arithmeticity via 1/2 I₁ (at a = 0) and 3/2 I₁ (at a = 4)
    intro τ hτ
    have h0_pos : 0 < ν₀ {(0 : Fin 6)} := by
      dsimp only [ν₀]
      rw [uniformOn_univ, Measure.count_singleton]
      exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
    have h4_pos : 0 < ν₀ {(4 : Fin 6)} := by
      dsimp only [ν₀]
      rw [uniformOn_univ, Measure.count_singleton]
      exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
    have h0_supp : mMat 0 ∈ (μ.map (M 0)).support := by
      rw [hmap_M0]; exact mem_support_map_of_pos_atom mMat 0 h0_pos
    have h4_supp : mMat 4 ∈ (μ.map (M 0)).support := by
      rw [hmap_M0]; exact mem_support_map_of_pos_atom mMat 4 h4_pos
    rcases exp_I_mul_log_two_or_three_div_two_ne_one hτ with h12 | h32
    · refine ⟨mMat 0, mem_matrixSemigroup_of_mem h0_supp, isProximalMatrix_of_unique _, ?_, ?_⟩
      · rw [isUnit_iff_ne_zero]; simp [mMat, trapScale]
      · have hdom : |dominantRealEigenvalue (mMat 0) (isProximalMatrix_of_unique _)| = 1 / 2 := by
          rw [dominantRealEigenvalue_of_unique]; norm_num [mMat, trapScale]
        rwa [hdom]
    · refine ⟨mMat 4, mem_matrixSemigroup_of_mem h4_supp, isProximalMatrix_of_unique _, ?_, ?_⟩
      · rw [isUnit_iff_ne_zero]; simp [mMat, trapScale]
      · have hdom : |dominantRealEigenvalue (mMat 4) (isProximalMatrix_of_unique _)| = 3 / 2 := by
          rw [dominantRealEigenvalue_of_unique]; norm_num [mMat, trapScale]
        rwa [hdom]
  · -- (4) Unit spectral moment root at α = 1
    have h1 : ∀ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ) ^ ((n.1 : ℝ)⁻¹) = 1 := by
      intro n
      have hidx_indep : iIndepFun (fun i : Fin n.1 ↦ fun ω : Ω ↦ ω ((i.1 : ℤ) + 1)) μ :=
        hcoord_indep.precomp fun i j hij ↦ Fin.ext (by omega)
      let proj : Ω → Fin n.1 → Fin 6 := fun ω i ↦ ω ((i.1 : ℤ) + 1)
      have hm_fn : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hmap_fin : μ.map proj = Measure.pi (fun _ : Fin n.1 ↦ ν₀) := by
        rw [(iIndepFun_iff_map_fun_eq_pi_map
          (fun i ↦ (measurable_pi_apply _).aemeasurable)).mp hidx_indep]
        congr 1; funext i; exact (heval_mp ((i.1 : ℤ) + 1)).map_eq
      have hint_eq : ∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ =
          ∫ x : Fin n.1 → Fin 6, ∏ i : Fin n.1, trapScale (x i)
            ∂(Measure.pi fun _ : Fin n.1 ↦ ν₀) := by
        let gprod : (Fin n.1 → Fin 6) → ℝ := fun x ↦ ∏ i : Fin n.1, trapScale (x i)
        have hcomp_prod : (fun ω : Ω ↦ ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ)) = gprod ∘ proj := by
          ext ω
          simp only [Function.comp_apply, gprod, proj, Real.rpow_one]
          have hMprod : matrixProd (M · ω) n.1 =
              (∏ i ∈ Finset.range n.1, trapScale (ω ((i : ℤ) + 1))) • 1 :=
            matrixProd_smul_one_fin1 (fun k ↦ trapScale (ω k)) n.1
          rw [hMprod, opNorm_smul_one, abs_of_pos (Finset.prod_pos fun i _ ↦ trapScale_pos _),
            ← Fin.prod_univ_eq_prod_range]
        calc ∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ
            = ∫ ω, gprod (proj ω) ∂μ := by rw [hcomp_prod]; rfl
          _ = ∫ x, gprod x ∂(μ.map proj) :=
              (integral_map hm_fn.aemeasurable
                (measurable_of_finite gprod).aestronglyMeasurable).symm
          _ = ∫ x, gprod x ∂(Measure.pi fun _ : Fin n.1 ↦ ν₀) := by rw [hmap_fin]
      have hmean : ∫ a, trapScale a ∂ν₀ = 1 := by
        rw [integral_uniformOn_univ, Fin.sum_univ_six]
        norm_num [trapScale]
      rw [hint_eq, integral_fintype_prod_eq_pow trapScale, hmean, one_pow, Real.one_rpow]
    simp_rw [h1, ciInf_const]
  · -- (5) Almost-sure invertibility
    refine ae_of_all _ fun ω ↦ ?_
    rw [isUnit_iff_ne_zero]
    simp [M, mMat, (trapScale_pos (ω 0)).ne']
  · -- (6) Moment integrability with δ = 1
    refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
    · refine Integrable.of_bound
        (((measurable_opNorm.comp (hM_meas 0)).pow_const _).aestronglyMeasurable)
        ((5 / 2 : ℝ) ^ (2 : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      have hnorm : ‖M 0 ω‖ = trapScale (ω 0) := by
        simp [M, mMat, abs_of_pos (trapScale_pos (ω 0))]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm,
        show (1 : ℝ) + 1 = 2 by norm_num]
      exact Real.rpow_le_rpow (trapScale_pos _).le (trapScale_le _) (by norm_num)
    · refine Integrable.of_bound
        (((measurable_opNorm.comp (hM_meas 0)).pow_const (1 : ℝ)).mul
          ((measurable_opNorm.comp ((measurable_of_finite fun a ↦ (mMat a)⁻¹).comp
            (measurable_pi_apply 0))).pow_const (1 : ℝ))).aestronglyMeasurable
        5 (ae_of_all _ fun ω ↦ ?_)
      have hnorm : ‖M 0 ω‖ = trapScale (ω 0) := by
        simp [M, mMat, abs_of_pos (trapScale_pos (ω 0))]
      have hinv_mat : (M 0 ω)⁻¹ = (trapScale (ω 0))⁻¹ • 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [M, mMat]
      have hnorm_inv : ‖(M 0 ω)⁻¹‖ = (trapScale (ω 0))⁻¹ := by
        rw [hinv_mat, opNorm_smul_one, abs_of_pos (inv_pos.mpr (trapScale_pos _))]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), hnorm, hnorm_inv, Real.rpow_one, Real.rpow_one,
        mul_inv_cancel₀ (trapScale_pos _).ne']
      norm_num
    · have hq0 : (fun ω : Ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ ((1 : ℝ) + 1)) = fun _ ↦ 0 := by
        ext ω; simp [Q]
      rw [hq0]
      exact integrable_zero _ _ μ
  · -- (7) Failure of hNoFix at x = 0
    refine ⟨0, ?_⟩
    have hset : {ω : Ω | M 0 ω *ᵥ (0 : Fin 1 → ℝ) + Q 0 ω = 0} = Set.univ := by
      ext ω; simp [Q]
    rw [hset, measure_univ]
  · -- (8) Failure of IsMultivariateRegularlyVarying for all t, β
    intro t β
    have hzero : (fun ω : Ω ↦ toLp 2 (causalSolution M Q t ω)) = fun _ ↦ 0 := by
      ext ω i; simp [Q]
    rw [hzero]
    exact not_isMultivariateRegularlyVarying_zero μ β

private noncomputable def contractScale : Bool → ℝ
  | false => 1 / 3
  | true => 1 / 2

private lemma contractScale_pos (b : Bool) : 0 < contractScale b := by
  cases b <;> norm_num [contractScale]

private lemma contractScale_le_half (b : Bool) : contractScale b ≤ 1 / 2 := by
  cases b <;> norm_num [contractScale]

/-- **Sharpness (under standard Lean axioms) of the Unit Spectral Moment Root (`hRoot`)**:
On $\iota = \mathrm{Fin}\,1$ and $\Omega = \mathrm{Bool}^{\mathbb{Z}}$ equipped with the two-sided
fair Bernoulli product measure, the affine i.i.d. system with $M_s(\omega) = c(\omega_s) I_1$
($c(\mathtt{false}) = 1/3$, $c(\mathtt{true}) = 1/2$) and $Q_s(\omega) \equiv 1$ satisfies every
hypothesis of `guivarch_le_page_affine_sre` at $\alpha = 1$ **except** `hRoot` (since
$\kappa_\nu(1) = 5/12 < 1$), while $\|V_t(\omega)\|_2 \le 2$ everywhere on $\Omega$, so $V_t$ fails
`IsMultivariateRegularlyVarying` for every tail index $\beta \in \mathbb{R}$. -/
theorem exists_uniform_contraction_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : ℤ → Ω → Matrix (Fin 1) (Fin 1) ℝ) (Q : ℤ → Ω → Fin 1 → ℝ),
      iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ ∧
      (∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ) ∧
      HasNegativeTopLyapunov M μ ∧
      SatisfiesConditionIP (μ.map (M 0)) ∧
      (∀ τ : ℝ, τ ≠ 0 →
        ∃ g ∈ matrixSemigroup (μ.map (M 0)).support,
          ∃ hg : IsProximalMatrix g, IsUnit g.det ∧
            Complex.exp (Complex.I * τ * Real.log |dominantRealEigenvalue g hg|) ≠ 1) ∧
      (∀ᵐ ω ∂μ, IsUnit (M 0 ω).det) ∧
      (∀ x : Fin 1 → ℝ, μ {ω | M 0 ω *ᵥ x + Q 0 ω = x} < 1) ∧
      (∃ δ : ℝ, 0 < δ ∧
        Integrable (fun ω ↦ ‖M 0 ω‖ ^ ((1 : ℝ) + δ)) μ ∧
        Integrable (fun ω ↦ ‖M 0 ω‖ ^ (1 : ℝ) * ‖(M 0 ω)⁻¹‖ ^ δ) μ ∧
        Integrable (fun ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ ((1 : ℝ) + δ)) μ) ∧
      (⨅ n : {n : ℕ // 0 < n},
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ) ^ ((n.1 : ℝ)⁻¹)) < 1 ∧
      ∀ (t : ℤ) (β : ℝ),
        ¬ IsMultivariateRegularlyVarying μ (fun ω ↦ toLp 2 (causalSolution M Q t ω)) β := by
  let ν₀ : Measure Bool := uniformOn Set.univ
  let Ω := ℤ → Bool
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℤ ↦ ν₀)
  let mMat : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun b ↦ contractScale b • 1
  let qVec : Fin 1 → ℝ := fun _ ↦ 1
  let M : ℤ → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun s ω ↦ mMat (ω s)
  let Q : ℤ → Ω → Fin 1 → ℝ := fun _ _ ↦ qVec
  have heval_mp : ∀ s : ℤ, MeasurePreserving (Function.eval s) μ ν₀ :=
    fun s ↦ measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν₀) s
  have hcoord_indep : iIndepFun (fun s (ω : Ω) ↦ ω s) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ measurable_pi_apply s)]
    rw [Measure.map_id']
    exact congrArg Measure.infinitePi (funext fun s ↦ ((heval_mp s).map_eq).symm)
  have hmMat_meas : Measurable mMat := measurable_of_finite mMat
  have hM_meas : ∀ s, Measurable (M s) := fun s ↦ hmMat_meas.comp (measurable_pi_apply s)
  have hMQ_indep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ :=
    hcoord_indep.comp (fun _ b ↦ (mMat b, qVec)) (fun _ ↦ measurable_of_finite _)
  have hMQ_ident : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ :=
    fun s ↦ (measurePreserving_eval_identDistrib ν₀ s).comp
      (measurable_of_finite fun b ↦ (mMat b, qVec))
  have hmap_M0 : μ.map (M 0) = ν₀.map mMat := by
    change μ.map (mMat ∘ Function.eval 0) = ν₀.map mMat
    rw [← Measure.map_map hmMat_meas (measurable_pi_apply 0), (heval_mp 0).map_eq]
  refine ⟨Ω, inferInstance, μ, inferInstance, M, Q, hMQ_indep, hMQ_ident, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- (1) HasNegativeTopLyapunov M μ (k = 1, L = log 3)
    refine ⟨1, Nat.one_pos, Real.log 3, (Real.log_pos (by norm_num)).le, ?_⟩
    have hcomp : (fun ω : Ω ↦ truncLog (Real.log 3) ‖matrixProd (M · ω) 1‖) =
        (fun b : Bool ↦ Real.log (contractScale b)) ∘ Function.eval 1 := by
      ext ω
      simp only [matrixProd_one, M, mMat, opNorm_smul_one, abs_of_pos (contractScale_pos (ω 1)),
        truncLog_pos (contractScale_pos (ω 1)), Function.comp_apply]
      refine max_eq_left ?_
      cases (ω 1)
      · simp [contractScale, Real.log_inv]
      · simp [contractScale, Real.log_inv]
        linarith [Real.log_lt_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)]
    have hint_eval :
        ∫ ω : Ω, (fun b : Bool ↦ Real.log (contractScale b)) (Function.eval 1 ω) ∂μ =
          ∫ b : Bool, Real.log (contractScale b) ∂ν₀ := by
      rw [← (heval_mp 1).map_eq, integral_map (measurable_pi_apply 1).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [hcomp, show (fun b : Bool ↦ Real.log (contractScale b)) ∘ Function.eval 1 =
        (fun ω : Ω ↦ (fun b : Bool ↦ Real.log (contractScale b)) (Function.eval 1 ω)) by rfl,
      hint_eval, integral_uniformOn_univ]
    have hsum : (∑ b : Bool, Real.log (contractScale b)) < 0 := by
      have hf : Real.log (contractScale false) < 0 :=
        Real.log_neg (by norm_num [contractScale]) (by norm_num [contractScale])
      have ht : Real.log (contractScale true) < 0 :=
        Real.log_neg (by norm_num [contractScale]) (by norm_num [contractScale])
      simpa [Fintype.sum_bool] using add_neg ht hf
    exact mul_neg_of_pos_of_neg (by norm_num) hsum
  · -- (2) SatisfiesConditionIP
    have : IsProbabilityMeasure (μ.map (M 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hM_meas 0).aemeasurable).mpr inferInstance
    exact satisfiesConditionIP_of_unique (μ.map (M 0))
  · -- (3) Non-arithmeticity via 1/2 I₁ (true) and 1/3 I₁ (false)
    intro τ hτ
    have hf_supp : mMat false ∈ (μ.map (M 0)).support := by
      rw [hmap_M0]
      exact mem_support_map_of_pos_atom mMat false (by
        dsimp only [ν₀]; rw [uniformOn_univ, Measure.count_singleton]
        exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _))
    have ht_supp : mMat true ∈ (μ.map (M 0)).support := by
      rw [hmap_M0]
      exact mem_support_map_of_pos_atom mMat true (by
        dsimp only [ν₀]; rw [uniformOn_univ, Measure.count_singleton]
        exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _))
    rcases exp_I_mul_log_two_or_three_ne_one (neg_ne_zero.mpr hτ) with h2 | h3
    · refine ⟨mMat true, mem_matrixSemigroup_of_mem ht_supp, isProximalMatrix_of_unique _, ?_, ?_⟩
      · rw [isUnit_iff_ne_zero]; simp [mMat, contractScale]
      · have hdom : |dominantRealEigenvalue (mMat true) (isProximalMatrix_of_unique _)| = 1 / 2 :=
          by rw [dominantRealEigenvalue_of_unique]; norm_num [mMat, contractScale]
        rw [hdom, one_div, Real.log_inv]
        convert h2 using 2; push_cast; ring
    · refine ⟨mMat false, mem_matrixSemigroup_of_mem hf_supp, isProximalMatrix_of_unique _, ?_, ?_⟩
      · rw [isUnit_iff_ne_zero]; simp [mMat, contractScale]
      · have hdom : |dominantRealEigenvalue (mMat false) (isProximalMatrix_of_unique _)| = 1 / 3 :=
          by rw [dominantRealEigenvalue_of_unique]; norm_num [mMat, contractScale]
        rw [hdom, one_div, Real.log_inv]
        convert h3 using 2; push_cast; ring
  · -- (4) Almost-sure invertibility
    refine ae_of_all _ fun ω ↦ ?_
    rw [isUnit_iff_ne_zero]; simp [M, mMat, (contractScale_pos (ω 0)).ne']
  · -- (5) Absence of deterministic affine fixed points: μ {M_0 x + Q_0 = x} ≤ 1/2 < 1
    intro x
    have hnot_both : ¬ (mMat false *ᵥ x + qVec = x ∧ mMat true *ᵥ x + qVec = x) := by
      rintro ⟨hf, ht⟩
      have hf0 := congr_fun hf 0
      have ht0 := congr_fun ht 0
      simp only [mMat, contractScale, qVec, Pi.add_apply, Matrix.smul_mulVec, one_mulVec,
        Pi.smul_apply, smul_eq_mul] at hf0 ht0
      linarith
    have hsub : {ω : Ω | M 0 ω *ᵥ x + Q 0 ω = x} ⊆ Function.eval 0 ⁻¹' ({false} : Set Bool) ∨
        {ω : Ω | M 0 ω *ᵥ x + Q 0 ω = x} ⊆ Function.eval 0 ⁻¹' ({true} : Set Bool) := by
      by_cases hfx : mMat false *ᵥ x + qVec = x
      · left; intro ω hω
        simp only [mem_ofPred_eq, M, Q] at hω
        cases h0 : ω 0
        · simp [h0]
        · rw [h0] at hω; exact False.elim (hnot_both ⟨hfx, hω⟩)
      · right; intro ω hω
        simp only [mem_ofPred_eq, M, Q] at hω
        cases h0 : ω 0
        · rw [h0] at hω; exact False.elim (hfx hω)
        · simp [h0]
    have hνf : ν₀ {false} = 1 / 2 := by
      dsimp only [ν₀]; rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool]; norm_num
    have hνt : ν₀ {true} = 1 / 2 := by
      dsimp only [ν₀]; rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool]; norm_num
    rcases hsub with hsub_f | hsub_t
    · calc μ {ω : Ω | M 0 ω *ᵥ x + Q 0 ω = x}
          ≤ μ (Function.eval 0 ⁻¹' ({false} : Set Bool)) := measure_mono hsub_f
        _ = ν₀ {false} :=
            (heval_mp 0).measure_preimage (MeasurableSet.singleton false).nullMeasurableSet
        _ = 1 / 2 := hνf
        _ < 1 := by norm_num
    · calc μ {ω : Ω | M 0 ω *ᵥ x + Q 0 ω = x}
          ≤ μ (Function.eval 0 ⁻¹' ({true} : Set Bool)) := measure_mono hsub_t
        _ = ν₀ {true} :=
            (heval_mp 0).measure_preimage (MeasurableSet.singleton true).nullMeasurableSet
        _ = 1 / 2 := hνt
        _ < 1 := by norm_num
  · -- (6) Moment integrability with δ = 1
    refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
    · refine Integrable.of_bound
        (((measurable_opNorm.comp (hM_meas 0)).pow_const _).aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ ?_)
      have hnorm : ‖M 0 ω‖ = contractScale (ω 0) := by
        simp [M, mMat, abs_of_pos (contractScale_pos (ω 0))]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm,
        show (1 : ℝ) + 1 = 2 by norm_num]
      exact (Real.rpow_le_rpow (contractScale_pos _).le (contractScale_le_half _)
        (by norm_num)).trans (by norm_num)
    · refine Integrable.of_bound
        (((measurable_opNorm.comp (hM_meas 0)).pow_const (1 : ℝ)).mul
          ((measurable_opNorm.comp ((measurable_of_finite fun b ↦ (mMat b)⁻¹).comp
            (measurable_pi_apply 0))).pow_const (1 : ℝ))).aestronglyMeasurable
        2 (ae_of_all _ fun ω ↦ ?_)
      have hnorm : ‖M 0 ω‖ = contractScale (ω 0) := by
        simp [M, mMat, abs_of_pos (contractScale_pos (ω 0))]
      have hinv_mat : (M 0 ω)⁻¹ = (contractScale (ω 0))⁻¹ • 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [M, mMat]
      have hnorm_inv : ‖(M 0 ω)⁻¹‖ = (contractScale (ω 0))⁻¹ := by
        rw [hinv_mat, opNorm_smul_one, abs_of_pos (inv_pos.mpr (contractScale_pos _))]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), hnorm, hnorm_inv, Real.rpow_one, Real.rpow_one,
        mul_inv_cancel₀ (contractScale_pos _).ne']
      norm_num
    · have hq_const : (fun ω : Ω ↦ ‖toLp 2 (Q 0 ω)‖ ^ ((1 : ℝ) + 1)) = fun _ ↦ 1 := by
        ext ω
        have hq : ‖toLp 2 qVec‖ = 1 := by
          rw [PiLp.norm_eq_of_L2]; simp [qVec]
        simp [Q, hq]
      rw [hq_const]
      exact integrable_const (1 : ℝ)
  · -- (7) Spectral moment root < 1 (bounded above by n = 1 value 5 / 12 < 1)
    have hbdd : BddBelow (Set.range fun n : {n : ℕ // 0 < n} ↦
        (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ) ^ ((n.1 : ℝ)⁻¹)) :=
      ⟨0, by
        rintro _ ⟨n, rfl⟩
        exact Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _) _⟩
    have hn1 : (∫ ω, ‖matrixProd (M · ω) (1 : ℕ)‖ ^ (1 : ℝ) ∂μ) ^ (((1 : ℕ) : ℝ)⁻¹) = 5 / 12 := by
      have hint_eval : ∫ ω : Ω, ‖matrixProd (M · ω) (1 : ℕ)‖ ^ (1 : ℝ) ∂μ =
          ∫ b : Bool, contractScale b ∂ν₀ := by
        have hcomp : (fun ω : Ω ↦ ‖matrixProd (M · ω) (1 : ℕ)‖ ^ (1 : ℝ)) =
            contractScale ∘ Function.eval 1 := by
          ext ω; simp [M, mMat, abs_of_pos (contractScale_pos (ω 1))]
        calc ∫ ω, ‖matrixProd (M · ω) (1 : ℕ)‖ ^ (1 : ℝ) ∂μ
            = ∫ ω, contractScale (Function.eval 1 ω) ∂μ := by rw [hcomp]; rfl
          _ = ∫ b, contractScale b ∂(μ.map (Function.eval 1)) :=
              (integral_map (measurable_pi_apply 1).aemeasurable
                (measurable_of_finite _).aestronglyMeasurable).symm
          _ = ∫ b, contractScale b ∂ν₀ := by rw [(heval_mp 1).map_eq]
      rw [Nat.cast_one, inv_one, Real.rpow_one, hint_eval, integral_uniformOn_univ,
        Fintype.sum_bool]
      norm_num [contractScale]
    calc (⨅ n : {n : ℕ // 0 < n},
          (∫ ω, ‖matrixProd (M · ω) n.1‖ ^ (1 : ℝ) ∂μ) ^ ((n.1 : ℝ)⁻¹))
        ≤ (∫ ω, ‖matrixProd (M · ω) (⟨1, Nat.one_pos⟩ : {n : ℕ // 0 < n}).1‖ ^ (1 : ℝ) ∂μ) ^
            ((((⟨1, Nat.one_pos⟩ : {n : ℕ // 0 < n}).1 : ℝ))⁻¹) := ciInf_le hbdd ⟨1, Nat.one_pos⟩
      _ = 5 / 12 := hn1
      _ < 1 := by norm_num
  · -- (8) Bounded support ‖V_t(ω)‖₂ ≤ 2 precludes regular variation for every β
    intro t β hrv
    have hbound : ∀ ω : Ω, ‖toLp 2 (causalSolution M Q t ω)‖ ≤ 2 := by
      intro ω
      have hterm_le : ∀ k : ℕ, ‖(sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0‖ ≤ (1 / 2 : ℝ) ^ k := by
        intro k
        have hq_norm : ‖toLp 2 (Q (t - k) ω)‖ = 1 := by
          rw [PiLp.norm_eq_of_L2]; simp [Q, qVec]
        calc ‖(sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0‖
            ≤ ‖sreProd (M · ω) t k *ᵥ Q (t - k) ω‖ := norm_le_pi_norm _ 0
          _ ≤ ‖sreProd (M · ω) t k‖ * ‖toLp 2 (Q (t - k) ω)‖ :=
              norm_mulVec_le_opNorm_mul_norm_toLp _ _
          _ = ‖sreProd (M · ω) t k‖ := by rw [hq_norm, mul_one]
          _ ≤ ∏ i ∈ Finset.range k, ‖M (t - i) ω‖ := norm_sreProd_le_prod _ t k
          _ ≤ ∏ _i ∈ Finset.range k, (1 / 2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
              simpa [M, mMat, abs_of_pos (contractScale_pos _)] using
                contractScale_le_half (ω (t - i))
          _ = (1 / 2 : ℝ) ^ k := by simp
      have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum_coord : Summable (fun k : ℕ ↦ (sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0) :=
        Summable.of_norm_bounded hgeom hterm_le
      have hcoord_le : |causalSolution M Q t ω 0| ≤ 2 := by
        have heval : causalSolution M Q t ω 0 =
            ∑' k : ℕ, (sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0 := by
          have hsum_vec : Summable (fun k : ℕ ↦ sreProd (M · ω) t k *ᵥ Q (t - k) ω) :=
            Pi.summable.mpr fun i ↦ by fin_cases i; exact hsum_coord
          exact HasSum.tsum_eq (Pi.hasSum.mp hsum_vec.hasSum 0) |>.symm
        rw [heval, ← Real.norm_eq_abs]
        calc ‖∑' k : ℕ, (sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0‖
            ≤ ∑' k : ℕ, ‖(sreProd (M · ω) t k *ᵥ Q (t - k) ω) 0‖ :=
              norm_tsum_le_tsum_norm hsum_coord.norm
          _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
              Summable.tsum_le_tsum hterm_le hsum_coord.norm hgeom
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hnorm_l2 : ‖toLp 2 (causalSolution M Q t ω)‖ = |causalSolution M Q t ω 0| := by
        rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
      rwa [hnorm_l2]
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Asymptotics.isRegularlyVarying_iff.mp
      hrv.isRegularlyVarying_norm).1
    have hpos := hM₀ (max M₀ 2) (le_max_left M₀ 2)
    have hbound2 : ∀ ω : Ω, ¬ max M₀ 2 < ‖toLp 2 (causalSolution M Q t ω)‖ :=
      fun ω ↦ not_lt_of_ge ((hbound ω).trans (le_max_right M₀ 2))
    have hempty : {ω : Ω | max M₀ 2 < ‖toLp 2 (causalSolution M Q t ω)‖} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hbound2
    rw [hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos

end SharpnessCounterexamples

end ProbabilityTheory.AffineRecurrence
