module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Filtering.ParticleConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Multinomial Feynman–Kac Particle Central Limit Theorem

This module proves Del Moral's central limit theorem for sequential multinomial Feynman–Kac
particle empirical prediction measures $\eta_t^S$, Boltzmann–Gibbs updated empirical measures
$\widehat{\eta}_t^S = \Psi_{G_t}(\eta_t^S)$, and terminal importance-reweighted empirical measures
$\Psi_g(\eta_t^S)$ under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.feynmanKacPredTestFun`: backward-propagated centered observable
  $h_i^{(t)}(x) = \frac{G_{i,t}(x)}{\eta_i(G_{i,t})}(P_{i,t} h(x) - \eta_t(h))$.
- `ProbabilityTheory.feynmanKacAsympVar`, `ProbabilityTheory.feynmanKacAsympVarNN`,
  `ProbabilityTheory.feynmanKacReweightedAsympVar`,
  `ProbabilityTheory.feynmanKacReweightedAsympVarNN`,
  `ProbabilityTheory.feynmanKacWeightedAsympVar`, `ProbabilityTheory.feynmanKacWeightedAsympVarNN`:
  Del Moral's generational asymptotic variances for prediction, general terminal Boltzmann–Gibbs
  reweighting, and model-updated empirical measures.
- `ProbabilityTheory.tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleEmpirical_sub`:
  multinomial Feynman–Kac particle prediction CLT in `TendstoInDistribution` and
  `ProbabilityMeasure ℝ` weak-convergence forms.
- `ProbabilityTheory.tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub`:
  Boltzmann–Gibbs terminal-reweighted and model-updated particle CLTs in both forms.
-/

@[expose] public section

open Filter MeasureTheory Preorder Real Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators Topology

namespace ProbabilityTheory

section AsymptoticVarianceAndCLT

variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
/-- Backward-propagated centered test function at generation $i \le t$ for $h : E_t \to \mathbb{R}$:
$h_i^{(t)}(x) = \frac{G_{i,t}(x)}{\eta_i(G_{i,t})} (P_{i,t} h(x) - \eta_t(h))$. -/
noncomputable def feynmanKacPredTestFun (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (i t : ℕ) (h : E t → ℝ) (x : E i) : ℝ :=
  (feynmanKacCompPotential M G i t x /
      measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t)) *
    (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
      measureEval (feynmanKacFlow η₀ M G t) h)

/-- Definitional unfolding of `feynmanKacPredTestFun`. -/
lemma feynmanKacPredTestFun_def (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (i t : ℕ) (h : E t → ℝ) (x : E i) :
    feynmanKacPredTestFun η₀ M G i t h x =
      (feynmanKacCompPotential M G i t x /
          measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t)) *
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
          measureEval (feynmanKacFlow η₀ M G t) h) := rfl

/-- Asymptotic variance $\sigma_t^2(h) = \sum_{i=0}^t \eta_i((h_i^{(t)} - \eta_i(h_i^{(t)}))^2)$
for the multinomial Feynman–Kac prediction CLT at generation $t$. -/
noncomputable def feynmanKacAsympVar (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1),
    measureEval (feynmanKacFlow η₀ M G i) fun x ↦
      (feynmanKacPredTestFun η₀ M G i t h x -
        measureEval (feynmanKacFlow η₀ M G i) (feynmanKacPredTestFun η₀ M G i t h)) ^ 2

/-- Definitional unfolding of `feynmanKacAsympVar`. -/
lemma feynmanKacAsympVar_def (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    feynmanKacAsympVar η₀ M G t h =
      ∑ i ∈ Finset.range (t + 1),
        measureEval (feynmanKacFlow η₀ M G i) fun x ↦
          (feynmanKacPredTestFun η₀ M G i t h x -
            measureEval (feynmanKacFlow η₀ M G i) (feynmanKacPredTestFun η₀ M G i t h)) ^ 2 := rfl

/-- Nonnegativity of `feynmanKacAsympVar`. -/
lemma feynmanKacAsympVar_nonneg (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    0 ≤ feynmanKacAsympVar η₀ M G t h := by
  rw [feynmanKacAsympVar_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegative real (`ℝ≥0`) version of `feynmanKacAsympVar`. -/
noncomputable def feynmanKacAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) : ℝ≥0 :=
  ⟨feynmanKacAsympVar η₀ M G t h, feynmanKacAsympVar_nonneg η₀ M G t h⟩

/-- Coercion of `feynmanKacAsympVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_feynmanKacAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    (feynmanKacAsympVarNN η₀ M G t h : ℝ) = feynmanKacAsympVar η₀ M G t h := rfl

/-- Asymptotic variance for a terminal Boltzmann–Gibbs reweighted empirical measure
$\Psi_g(\eta_t^S)(h)$ with arbitrary positive bounded measurable weight $g : E_t \to \mathbb{R}$,
defined as `feynmanKacAsympVar` applied to $\frac{g(x)}{\eta_t(g)}(h(x) - \Psi_g(\eta_t)(h))$. -/
noncomputable def feynmanKacReweightedAsympVar (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (g h : E t → ℝ) : ℝ :=
  feynmanKacAsympVar η₀ M G t fun x ↦
    (g x / measureEval (feynmanKacFlow η₀ M G t) g) *
      (h x - measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h)

/-- Definitional unfolding of `feynmanKacReweightedAsympVar`. -/
lemma feynmanKacReweightedAsympVar_def (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (g h : E t → ℝ) :
    feynmanKacReweightedAsympVar η₀ M G t g h =
      feynmanKacAsympVar η₀ M G t fun x ↦
        (g x / measureEval (feynmanKacFlow η₀ M G t) g) *
          (h x - measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h) := rfl

/-- Nonnegativity of `feynmanKacReweightedAsympVar`. -/
lemma feynmanKacReweightedAsympVar_nonneg (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (g h : E t → ℝ) :
    0 ≤ feynmanKacReweightedAsympVar η₀ M G t g h :=
  feynmanKacAsympVar_nonneg η₀ M G t _

/-- Nonnegative real (`ℝ≥0`) version of `feynmanKacReweightedAsympVar`. -/
noncomputable def feynmanKacReweightedAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (g h : E t → ℝ) : ℝ≥0 :=
  ⟨feynmanKacReweightedAsympVar η₀ M G t g h, feynmanKacReweightedAsympVar_nonneg η₀ M G t g h⟩

/-- Coercion of `feynmanKacReweightedAsympVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_feynmanKacReweightedAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (g h : E t → ℝ) :
    (feynmanKacReweightedAsympVarNN η₀ M G t g h : ℝ) =
      feynmanKacReweightedAsympVar η₀ M G t g h := rfl

/-- Asymptotic variance $\widehat{\sigma}_t^2(h)$ for the Boltzmann–Gibbs updated empirical
measure $\widehat{\eta}_t^S = \Psi_{G_t}(\eta_t^S)$. -/
noncomputable def feynmanKacWeightedAsympVar (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) : ℝ :=
  feynmanKacReweightedAsympVar η₀ M G t (G t) h

/-- Definitional unfolding of `feynmanKacWeightedAsympVar`. -/
lemma feynmanKacWeightedAsympVar_def (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    feynmanKacWeightedAsympVar η₀ M G t h =
      feynmanKacReweightedAsympVar η₀ M G t (G t) h := rfl

/-- Nonnegativity of `feynmanKacWeightedAsympVar`. -/
lemma feynmanKacWeightedAsympVar_nonneg (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    0 ≤ feynmanKacWeightedAsympVar η₀ M G t h :=
  feynmanKacReweightedAsympVar_nonneg η₀ M G t (G t) h

/-- Nonnegative real (`ℝ≥0`) version of `feynmanKacWeightedAsympVar`. -/
noncomputable def feynmanKacWeightedAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) : ℝ≥0 :=
  feynmanKacReweightedAsympVarNN η₀ M G t (G t) h

/-- Coercion of `feynmanKacWeightedAsympVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_feynmanKacWeightedAsympVarNN (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) :
    (feynmanKacWeightedAsympVarNN η₀ M G t h : ℝ) =
      feynmanKacWeightedAsympVar η₀ M G t h := rfl

private lemma measureEval_pos_of_pos_clt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : IsBoundedMeasurable g) (hpos : ∀ x, 0 < g x) :
    0 < measureEval μ g := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hg.integrable_finite).mpr ?_
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun x ↦ (hpos x).ne']
  simp

private lemma isBoundedMeasurable_sub_const_clt {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) (c : ℝ) : IsBoundedMeasurable (fun x ↦ f x - c) := by
  rcases hf with ⟨hfm, B, hB⟩
  exact ⟨hfm.sub measurable_const, B + |c|, fun x ↦ (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩

private lemma isBoundedMeasurable_sq_clt {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun x ↦ f x ^ 2) := by
  rcases hf with ⟨hfm, B, hB⟩
  exact ⟨hfm.pow_const 2, B ^ 2, fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg (f x)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2⟩

/-- Bounded measurability of `feynmanKacPredTestFun`. -/
lemma isBoundedMeasurable_feynmanKacPredTestFun {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (feynmanKacPredTestFun η₀ M G i t h) := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have hG := isBoundedMeasurable_feynmanKacCompPotential hreg hit
  have hP := isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hh
  have hfn : feynmanKacPredTestFun η₀ M G i t h =
      fun x ↦ ((measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t))⁻¹ *
          feynmanKacCompPotential M G i t x) *
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
          measureEval (feynmanKacFlow η₀ M G t) h) := by
    ext x; rw [feynmanKacPredTestFun_def]; ring
  rw [hfn]
  exact (hG.const_mul _).mul (isBoundedMeasurable_sub_const_clt hP _)

/-- At the terminal generation `i = t`, `feynmanKacPredTestFun η₀ M G t t h x = h x - η_t(h)`. -/
lemma feynmanKacPredTestFun_self {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    (x : E t) :
    feynmanKacPredTestFun η₀ M G t t h x = h x - measureEval (feynmanKacFlow η₀ M G t) h := by
  have := isProbabilityMeasure_feynmanKacFlow hreg t
  rw [feynmanKacPredTestFun_def]
  have hpot1 : feynmanKacCompPotential M G t t = fun _ ↦ (1 : ℝ) := by
    ext y; simp [feynmanKacCompPotential_def, feynmanKacCompPotentialKernel_def]
  have hP_id : feynmanKacMarkovKernel M G t t x = Measure.dirac x := by
    have hpt := feynmanKacCompPotentialKernel_univ_pos_lt_top hreg (le_refl t) x
    rw [feynmanKacMarkovKernel_apply_of_pos_lt_top M G hpt.1 hpt.2]
    simp [feynmanKacCompPotentialKernel_def, Kernel.id_apply]
  have hkh : kernelMarkovOp (feynmanKacMarkovKernel M G t t) h x = h x := by
    rw [kernelMarkovOp_apply, hP_id]
    exact measureEval_dirac hh.1 x
  have hm1 : measureEval (feynmanKacFlow η₀ M G t) (fun _ : E t ↦ (1 : ℝ)) = 1 := by
    simp [measureEval_apply]
  rw [hpot1, hm1, div_one, one_mul, hkh]

/-- Centering identity: $\eta_i(h_i^{(t)}) = 0$ for every $i \le t$. -/
lemma measureEval_feynmanKacPredTestFun_eq_zero {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    measureEval (feynmanKacFlow η₀ M G i) (feynmanKacPredTestFun η₀ M G i t h) = 0 := by
  have := isProbabilityMeasure_feynmanKacFlow hreg i
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have hG := isBoundedMeasurable_feynmanKacCompPotential hreg hit
  have hGpos := measureEval_feynmanKacCompPotential_pos hreg hit (feynmanKacFlow η₀ M G i)
  have hP := isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hh
  have hbg_eval : measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t)
        (feynmanKacFlow η₀ M G i)) (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h) =
      measureEval (feynmanKacFlow η₀ M G t) h := by
    rw [feynmanKacFlow_eq_semigroup η₀ M G hit,
      measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit _ hh]
  have hfn : feynmanKacPredTestFun η₀ M G i t h = fun x ↦
      (measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t))⁻¹ *
        (feynmanKacCompPotential M G i t x *
          (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
            measureEval (feynmanKacFlow η₀ M G t) h)) := by
    ext x; rw [feynmanKacPredTestFun_def]; ring
  rw [hfn, measureEval_const_mul, ← hbg_eval,
    measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero hG
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le) hGpos hP, mul_zero]

/-- Exact semigroup difference decomposition isolating the linear backward-propagated term
$h_i^{(t)}$ and the second-order centering remainder: for any probability measures $\mu, \nu$ on
$E_i$,
$\Phi_{i,t}(\mu)(h) - \Phi_{i,t}(\nu)(h) = \frac{\eta_i(G_{i,t})}{\mu(G_{i,t})}
((\mu - \nu)(h_i^{(t)}) + \frac{(\Phi_{i,t}(\nu)(h) - \eta_t(h))}{\eta_i(G_{i,t})}
(\nu(G_{i,t}) - \mu(G_{i,t})))$. -/
theorem measureEval_feynmanKacSemigroup_sub_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    (μ ν : Measure (E i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    measureEval (feynmanKacSemigroup M G i t μ) h -
        measureEval (feynmanKacSemigroup M G i t ν) h =
      (measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t) /
        measureEval μ (feynmanKacCompPotential M G i t)) *
        (measureEval μ (feynmanKacPredTestFun η₀ M G i t h) -
          measureEval ν (feynmanKacPredTestFun η₀ M G i t h)) +
      ((measureEval (feynmanKacSemigroup M G i t ν) h -
          measureEval (feynmanKacFlow η₀ M G t) h) /
        measureEval μ (feynmanKacCompPotential M G i t)) *
        (measureEval ν (feynmanKacCompPotential M G i t) -
          measureEval μ (feynmanKacCompPotential M G i t)) := by
  have := isProbabilityMeasure_feynmanKacFlow hreg i
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have hG := isBoundedMeasurable_feynmanKacCompPotential hreg hit
  have hP := isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hh
  have hG_μ : 0 < measureEval μ (feynmanKacCompPotential M G i t) :=
    measureEval_feynmanKacCompPotential_pos hreg hit μ
  have hG_ν : 0 < measureEval ν (feynmanKacCompPotential M G i t) :=
    measureEval_feynmanKacCompPotential_pos hreg hit ν
  have hG_η : 0 < measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t) :=
    measureEval_feynmanKacCompPotential_pos hreg hit _
  let c := measureEval (feynmanKacFlow η₀ M G t) h
  have hexp : ∀ (ρ : Measure (E i)), [IsProbabilityMeasure ρ] →
      measureEval ρ (feynmanKacPredTestFun η₀ M G i t h) =
        (measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t))⁻¹ *
          (measureEval ρ (fun x ↦ feynmanKacCompPotential M G i t x *
              kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x) -
            c * measureEval ρ (feynmanKacCompPotential M G i t)) := fun ρ _ ↦ by
    have hfn : feynmanKacPredTestFun η₀ M G i t h = fun x ↦
        (measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t))⁻¹ *
          (feynmanKacCompPotential M G i t x *
            kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
            c * feynmanKacCompPotential M G i t x) := by
      ext x; rw [feynmanKacPredTestFun_def]; dsimp [c]; ring
    have hsub := measureEval_sub (μ := ρ)
      (f := fun x ↦ feynmanKacCompPotential M G i t x *
        kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x)
      (g := fun x ↦ c * feynmanKacCompPotential M G i t x)
      (hG.mul hP).integrable_finite (hG.const_mul c).integrable_finite
    rw [hfn, measureEval_const_mul, hsub, measureEval_const_mul]
  change measureEval (feynmanKacSemigroup M G i t μ) h -
      measureEval (feynmanKacSemigroup M G i t ν) h =
    (measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t) /
      measureEval μ (feynmanKacCompPotential M G i t)) *
      (measureEval μ (feynmanKacPredTestFun η₀ M G i t h) -
        measureEval ν (feynmanKacPredTestFun η₀ M G i t h)) +
    ((measureEval (feynmanKacSemigroup M G i t ν) h - c) /
      measureEval μ (feynmanKacCompPotential M G i t)) *
      (measureEval ν (feynmanKacCompPotential M G i t) -
        measureEval μ (feynmanKacCompPotential M G i t))
  rw [measureEval_feynmanKacSemigroup_eq_div hreg hit μ hh,
    measureEval_feynmanKacSemigroup_eq_div hreg hit ν hh, hexp μ, hexp ν]
  field_simp [hG_μ.ne', hG_ν.ne', hG_η.ne']
  ring

/-- Exact telescoping decomposition of $(\eta_t^S - \eta_t)(h)$ into the backward-propagated
local martingale differences $(\eta_i^S - \widehat{\eta}_i^S)(h_i^{(t)})$ and quadratic centering
remainders. -/
theorem measureEval_feynmanKacParticleEmpirical_sub_eq_sum {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    {h : E t → ℝ} (hh : IsBoundedMeasurable h) (ω : FeynmanKacParticleSpace E S) :
    measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h =
      ∑ i ∈ Finset.range (t + 1),
        ((measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t) /
          measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacCompPotential M G i t)) *
          (measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacPredTestFun η₀ M G i t h) -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
              (feynmanKacPredTestFun η₀ M G i t h)) +
        ((measureEval (feynmanKacSemigroup M G i t
            (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)) h -
            measureEval (feynmanKacFlow η₀ M G t) h) /
          measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacCompPotential M G i t)) *
          (measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) (feynmanKacCompPotential M G i t) -
            measureEval (feynmanKacParticleEmpirical E S i ω)
              (feynmanKacCompPotential M G i t))) := by
  have : ∀ s, IsProbabilityMeasure (feynmanKacParticleEmpirical E S s ω) :=
    fun s ↦ isProbabilityMeasure_feynmanKacParticleEmpirical hS s ω
  rw [measureEval_sub_feynmanKacFlow_eq_sum η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
  exact measureEval_feynmanKacSemigroup_sub_eq hreg hit _ _ hh

private noncomputable def fkMartingaleEntry (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (t : ℕ) (h : E t → ℝ) (S m : ℕ) (ω : FeynmanKacParticleSpace E S) : ℝ :=
  if hS : 1 ≤ S then
    let i := m / S
    let j : Fin S := ⟨m % S, Nat.mod_lt m hS⟩
    (√(S : ℝ))⁻¹ * feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) ω
  else 0

private lemma fkMartingaleEntry_of_pos {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (t : ℕ) (h : E t → ℝ) {S : ℕ} (hS : 1 ≤ S) (i : ℕ) (j : Fin S)
    (ω : FeynmanKacParticleSpace E S) :
    fkMartingaleEntry η₀ M G t h S (i * S + j.1) ω =
      (√(S : ℝ))⁻¹ *
        feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) ω := by
  have hdiv : (i * S + j.1) / S = i := by
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt j.2, zero_add]
  have hmod : (i * S + j.1) % S = j.1 := by
    rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  dsimp [fkMartingaleEntry]
  rw [dite_eq_left hS]
  have hfin : (⟨(i * S + j.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hmod
  rw [hfin]
  generalize (i * S + j.1) / S = q at hdiv
  subst hdiv
  rfl

private lemma sum_range_mul_eq_sum_fin {S : ℕ} (f : ℕ → ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range (r * S), f m =
      ∑ i ∈ Finset.range r, ∑ j : Fin S, f (i * S + j.1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range (fun x ↦ f (r * S + x)) S]

private lemma sum_range_fkMartingaleEntry {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    {S : ℕ} (hS : 1 ≤ S) (ω : FeynmanKacParticleSpace E S) :
    ∑ m ∈ Finset.range ((t + 1) * S), fkMartingaleEntry η₀ M G t h S m ω =
      √(S : ℝ) * ∑ i ∈ Finset.range (t + 1),
        (measureEval (feynmanKacParticleEmpirical E S i ω)
            (feynmanKacPredTestFun η₀ M G i t h) -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
            (feynmanKacPredTestFun η₀ M G i t h)) := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hsqrt_pos : 0 < √(S : ℝ) := Real.sqrt_pos.mpr hSpos
  rw [sum_range_mul_eq_sum_fin _ (t + 1)]
  simp_rw [fkMartingaleEntry_of_pos t h hS]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbm := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
  rw [← Finset.mul_sum, measureEval_feynmanKacParticleEmpirical hS i ω hbm.1]
  simp only [feynmanKacParticleDiff_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt_sq : √(S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hSpos.le
  field_simp [hSpos.ne', hsqrt_pos.ne']
  rw [hsqrt_sq]

private lemma isMartingaleDiffArray_fkMartingaleEntry {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    IsMartingaleDiffArray (fkMartingaleEntry η₀ M G t h)
      (fun S ↦ feynmanKacParticleFiltration E S) (fun S ↦ (t + 1) * S)
      (fun S ↦ feynmanKacParticleLaw η₀ M G S) := by
  rw [isMartingaleDiffArray_iff]
  intro S m hm
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · simp at hm
  have hS : 1 ≤ S := hS_pos
  have hdiv : m / S < t + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
  have hit : m / S ≤ t := Nat.lt_succ_iff.mp hdiv
  let i := m / S
  let j : Fin S := ⟨m % S, Nat.mod_lt m hS⟩
  have hm_eq : i * S + j.1 = m := by
    change m / S * S + m % S = m
    rw [mul_comm]; exact Nat.div_add_mod m S
  have hbm_fun := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
  have : IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hmeas_amb := isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hbm_fun
  have hpt : fkMartingaleEntry η₀ M G t h S m =
      fun ω ↦ (√(S : ℝ))⁻¹ *
        feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) ω := by
    ext ω; dsimp [fkMartingaleEntry]; rw [dite_eq_left hS]
  have hfilt_meas : Measurable[feynmanKacParticleFiltration E S (m + 1)]
      (fkMartingaleEntry η₀ M G t h S m) := by
    rw [hpt, ← hm_eq]
    have hm1 : Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)]
        (fun ω ↦ feynmanKacPredTestFun η₀ M G i t h (feynmanKacParticle E S i j ω)) :=
      hbm_fun.1.comp (measurable_feynmanKacParticle_immediate j)
    have hm2 := measurable_measureEval_feynmanKacPredRef hreg hS i hbm_fun
      (i * S + j.1 + 1) (by omega)
    exact measurable_const.mul (hm1.sub hm2)
  have hbm_entry : IsBoundedMeasurable (fkMartingaleEntry η₀ M G t h S m) := by
    rw [hpt]; exact hmeas_amb.const_mul (√(S : ℝ))⁻¹
  refine ⟨hfilt_meas.stronglyMeasurable, ?_, hbm_entry.integrable_finite, ?_⟩
  · exact (memLp_two_iff_integrable_sq hbm_entry.1.aestronglyMeasurable).mpr
      (isBoundedMeasurable_sq_clt hbm_entry).integrable_finite
  · have hsmul : fkMartingaleEntry η₀ M G t h S m =
        (√(S : ℝ))⁻¹ •
          feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) := by
      ext ω; rw [hpt]; rfl
    rw [hsmul, ← hm_eq]
    refine (condExp_smul (√(S : ℝ))⁻¹ _ _).trans ?_
    filter_upwards [condExp_feynmanKacParticleDiff_ae_eq_zero hreg S i j hbm_fun] with ω hω
    change (√(S : ℝ))⁻¹ * ((feynmanKacParticleLaw η₀ M G S)[
      feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) |
        feynmanKacParticleFiltration E S (i * S + j.1)] ω) = 0
    rw [hω, Pi.zero_apply, mul_zero]

private lemma tendsto_prob_measureEval_feynmanKacPredRef_sub {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (i : ℕ) {φ : E i → ℝ} (hφ : IsBoundedMeasurable φ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real
        {ω | ε ≤ |measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ -
          measureEval (feynmanKacFlow η₀ M G i) φ|})
      atTop (𝓝 0) := by
  cases i with
  | zero =>
    refine tendsto_const_nhds.congr fun S ↦ ?_
    rw [show {ω : FeynmanKacParticleSpace E S |
        ε ≤ |measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) 0) φ -
          measureEval (feynmanKacFlow η₀ M G 0) φ|} = ∅ by
      ext ω; simp [feynmanKacPredRef_zero, feynmanKacFlow_zero, not_le_of_gt hε], measureReal_empty]
  | succ k =>
    have := hreg.2.1 k
    have := isProbabilityMeasure_feynmanKacFlow hreg k
    have := isProbabilityMeasure_feynmanKacFlow hreg (k + 1)
    have hGk := hreg.2.2.1 k
    have hz₀_pos : 0 < measureEval (feynmanKacFlow η₀ M G k) (G k) :=
      measureEval_pos_of_pos_clt hGk (hreg.2.2.2 k)
    have : IsProbabilityMeasure (boltzmannGibbs (G k) (feynmanKacFlow η₀ M G k)) :=
      isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hreg.2.2.2 k x).le) hGk.integrable_finite
        hz₀_pos
    have hMk := isBoundedMeasurable_kernelMarkovOp (M k) hφ
    have hstep_lim : measureEval (feynmanKacFlow η₀ M G (k + 1)) φ =
        measureEval (boltzmannGibbs (G k) (feynmanKacFlow η₀ M G k)) (kernelMarkovOp (M k) φ) := by
      rw [feynmanKacFlow_succ, feynmanKacStep_def, measureEval_bind hφ.integrable_finite]
    have hprob := tendsto_measureReal_abs_measureEval_feynmanKacParticleWeighted_sub_ge
      hreg k hMk ε hε
    refine hprob.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS k ω
    rw [feynmanKacPredRef_succ, feynmanKacStep_def, ← feynmanKacParticleWeighted_def,
      measureEval_bind hφ.integrable_finite, hstep_lim]

private lemma tendsto_prob_finsetSum_abs_sub {ι : Type*} (s : Finset ι)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ι → ∀ n, Ω n → ℝ} {c : ι → ℝ}
    (hX : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X i n ω - c i|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ i ∈ s, X i n ω) - ∑ i ∈ s, c i|}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | ε ≤ |(∑ i ∈ (∅ : Finset ι), X i n ω) - ∑ i ∈ (∅ : Finset ι), c i|} = ∅ by
      ext ω; simp [not_le_of_gt hε], measureReal_empty]
  | insert a u hau ih =>
    intro ε hε
    have ha := hX a (Finset.mem_insert_self a u) (ε / 2) (half_pos hε)
    have hu := ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using ha.add hu)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_insert hau] at hω ⊢
    by_contra! hlt
    have htri : |(X a n ω + ∑ i ∈ u, X i n ω) - (c a + ∑ i ∈ u, c i)| ≤
        |X a n ω - c a| + |(∑ i ∈ u, X i n ω) - ∑ i ∈ u, c i| := by
      rw [show (X a n ω + ∑ i ∈ u, X i n ω) - (c a + ∑ i ∈ u, c i) =
        (X a n ω - c a) + ((∑ i ∈ u, X i n ω) - ∑ i ∈ u, c i) by ring]
      exact abs_add_le _ _
    linarith

private lemma tendsto_prob_finsetSum_abs {ι : Type*} (s : Finset ι)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ι → ∀ n, Ω n → ℝ}
    (hX : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X i n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |∑ i ∈ s, X i n ω|}) atTop (𝓝 0) := by
  simpa using tendsto_prob_finsetSum_abs_sub s (c := fun _ ↦ 0) (by simpa using hX)

/-- General product lemma: if $A_n \to 0$ in probability and $\mathbb{E}[B_n^2] \le C$ eventually,
then $A_n B_n \to 0$ in probability. -/
private lemma tendsto_prob_mul_of_prob_zero_of_l2_bdd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A B : ∀ n, Ω n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |A n ω|}) atTop (𝓝 0))
    (hB_bm : ∀ᶠ n in atTop, IsBoundedMeasurable (B n))
    (hB_l2 : ∀ᶠ n in atTop, ∫ ω, (B n ω) ^ 2 ∂P n ≤ C) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω * B n ω|}) atTop (𝓝 0) := by
  intro η hη
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let K : ℝ := Real.sqrt ((C + 1) / (γ / 2)) + 1
  have hK_pos : 0 < K := by positivity
  have hCK : C / K ^ 2 < γ / 2 := by
    have hnn : 0 ≤ (C + 1) / (γ / 2) := by positivity
    have hgt : Real.sqrt ((C + 1) / (γ / 2)) < K := by dsimp [K]; linarith
    have hsq : (C + 1) / (γ / 2) < K ^ 2 := by
      rw [← Real.sq_sqrt hnn]
      exact pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    rw [div_lt_iff₀ (sq_pos_of_pos hK_pos)]
    linarith [(div_lt_iff₀ (half_pos hγ)).mp hsq]
  have hA_lim := (Metric.tendsto_nhds.mp (hA (η / K) (div_pos hη hK_pos))) (γ / 2) (half_pos hγ)
  filter_upwards [hA_lim, hB_bm, hB_l2] with n hnA hBm hBl2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnA ⊢
  have hsub : {ω | η ≤ |A n ω * B n ω|} ⊆ {ω | η / K ≤ |A n ω|} ∪ {ω | K ≤ |B n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rw [abs_mul] at hω
    have hmul : |A n ω| * |B n ω| < (η / K) * K :=
      mul_lt_mul'' hlt.1 hlt.2 (abs_nonneg _) (abs_nonneg _)
    rw [div_mul_cancel₀ η hK_pos.ne'] at hmul
    linarith
  have hmarkov : (P n).real {ω | K ≤ |B n ω|} ≤ C / K ^ 2 := by
    have hB2_int := (isBoundedMeasurable_sq_clt hBm).integrable_finite (μ := P n)
    have hBm_set : MeasurableSet {ω | K ≤ |B n ω|} := measurableSet_le measurable_const hBm.1.norm
    rw [le_div_iff₀ (sq_pos_of_pos hK_pos), mul_comm]
    calc K ^ 2 * (P n).real {ω | K ≤ |B n ω|}
        = ∫ _ in {ω | K ≤ |B n ω|}, K ^ 2 ∂P n := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | K ≤ |B n ω|}, (B n ω) ^ 2 ∂P n :=
          setIntegral_mono_on (integrable_const _) hB2_int.integrableOn hBm_set fun ω hω ↦ by
            have := pow_le_pow_left₀ hK_pos.le hω 2; rwa [sq_abs] at this
      _ ≤ ∫ ω, (B n ω) ^ 2 ∂P n := setIntegral_le_integral hB2_int (.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ C := hBl2
  have hunion : (P n).real {ω | η ≤ |A n ω * B n ω|} ≤
      (P n).real {ω | η / K ≤ |A n ω|} + (P n).real {ω | K ≤ |B n ω|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

private lemma tendstoInDistribution_empirical_aux
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G)
    [∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S)]
    (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h)) P') :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h))
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' := by
  let ξ := fkMartingaleEntry η₀ M G t h
  let ℱ := fun S ↦ feynmanKacParticleFiltration E S
  let k : ℕ → ℕ := fun S ↦ (t + 1) * S
  have hξ := isMartingaleDiffArray_fkMartingaleEntry hreg t hh
  let B : ℝ := ∑ i ∈ Finset.range (t + 1), osc (feynmanKacPredTestFun η₀ M G i t h)
  let Mbound : ℕ → ℝ := fun S ↦ if S = 0 then 0 else (√(S : ℝ))⁻¹ * B
  have hM_tendsto : Tendsto Mbound atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun S : ℕ ↦ (√(S : ℝ))⁻¹ * B) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 0 * B by ring]
      exact (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const B
    refine hsqrt_inv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    simp [Mbound, Nat.pos_iff_ne_zero.mp hS]
  have hbdd : ∀ S, ∀ m < k S, ∀ᵐ ω ∂feynmanKacParticleLaw η₀ M G S, |ξ S m ω| ≤ Mbound S := by
    intro S m hm
    rcases Nat.eq_zero_or_pos S with rfl | hS_pos
    · simp [k] at hm
    have hS : 1 ≤ S := hS_pos
    refine Eventually.of_forall fun ω ↦ ?_
    have hdiv : m / S < t + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
    let i := m / S
    let j : Fin S := ⟨m % S, Nat.mod_lt m hS⟩
    have hit : i ≤ t := Nat.lt_succ_iff.mp hdiv
    have hbm := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
    have hpt : ξ S m ω = (√(S : ℝ))⁻¹ *
        feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) ω := by
      dsimp [ξ, fkMartingaleEntry]; rw [dite_eq_left hS]
    rw [hpt, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hM : Mbound S = (√(S : ℝ))⁻¹ * B := by simp [Mbound, hS_pos.ne']
    rw [hM]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact (abs_feynmanKacParticleDiff_le_osc hreg S i j hbm ω).trans
      (Finset.single_le_sum (fun r _ ↦ osc_nonneg (feynmanKacPredTestFun η₀ M G r t h))
        (Finset.mem_range.mpr hdiv))
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real
        {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k (fun S ↦ feynmanKacParticleLaw η₀ M G S) S ω -
          (feynmanKacAsympVarNN η₀ M G t h : ℝ)|})
        atTop (𝓝 0) := by
    intro ε hε
    let V_i : ℕ → ∀ S, FeynmanKacParticleSpace E S → ℝ := fun i S ω ↦
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      let φ := feynmanKacPredTestFun η₀ M G i t h
      measureEval μ (fun x ↦ (φ x - measureEval μ φ) ^ 2)
    let v_i : ℕ → ℝ := fun i ↦
      measureEval (feynmanKacFlow η₀ M G i) fun x ↦
        (feynmanKacPredTestFun η₀ M G i t h x -
          measureEval (feynmanKacFlow η₀ M G i) (feynmanKacPredTestFun η₀ M G i t h)) ^ 2
    have hV_ae : ∀ S : ℕ, 1 ≤ S →
        rowPredictableQuadVar ξ ℱ k (fun S ↦ feynmanKacParticleLaw η₀ M G S) S
          =ᵐ[feynmanKacParticleLaw η₀ M G S] fun ω ↦ ∑ i ∈ Finset.range (t + 1), V_i i S ω := by
      intro S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have hm_ae : ∀ m : Fin (k S), ∀ᵐ ω ∂feynmanKacParticleLaw η₀ M G S,
          ((feynmanKacParticleLaw η₀ M G S)[fun ω' ↦ ξ S m.1 ω' ^ 2 | ℱ S m.1]) ω =
            (S : ℝ)⁻¹ * V_i (m.1 / S) S ω := fun m ↦ by
        let i := m.1 / S
        let j : Fin S := ⟨m.1 % S, Nat.mod_lt m.1 hS⟩
        have hm_eq : i * S + j.1 = m.1 := by
          change m.1 / S * S + m.1 % S = m.1
          rw [mul_comm]; exact Nat.div_add_mod m.1 S
        have hit : i ≤ t :=
          Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact m.2))
        have hbm := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
        have hsq_pt : (fun ω' ↦ ξ S m.1 ω' ^ 2) =
            (S : ℝ)⁻¹ • fun ω' ↦ (feynmanKacParticleDiff η₀ M G S i j
              (feynmanKacPredTestFun η₀ M G i t h) ω') ^ 2 := by
          ext ω'
          change (fkMartingaleEntry η₀ M G t h S m.1 ω') ^ 2 =
            (S : ℝ)⁻¹ * (feynmanKacParticleDiff η₀ M G S i j
              (feynmanKacPredTestFun η₀ M G i t h) ω') ^ 2
          dsimp [fkMartingaleEntry]
          rw [dite_eq_left hS, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg S)]
        have hdiv : (i * S + j.1) / S = i := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt j.2, zero_add]
        rw [hsq_pt, ← hm_eq]
        refine (condExp_smul (S : ℝ)⁻¹ _ _).trans ?_
        filter_upwards [condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hbm] with ω hω
        change (S : ℝ)⁻¹ * ((feynmanKacParticleLaw η₀ M G S)[fun ω' ↦
          (feynmanKacParticleDiff η₀ M G S i j (feynmanKacPredTestFun η₀ M G i t h) ω') ^ 2 |
            feynmanKacParticleFiltration E S (i * S + j.1)] ω) =
          (S : ℝ)⁻¹ * V_i ((i * S + j.1) / S) S ω
        rw [hdiv, hω]
      filter_upwards [eventually_all.mpr hm_ae] with ω hω
      rw [rowPredictableQuadVar_def]
      dsimp [k]
      rw [sum_range_mul_eq_sum_fin _ (t + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < t + 1 := Finset.mem_range.mp hi
      have hinner : ∀ j : Fin S,
          ((feynmanKacParticleLaw η₀ M G S)[fun ω' ↦ ξ S (i * S + j.1) ω' ^ 2 |
            ℱ S (i * S + j.1)]) ω = (S : ℝ)⁻¹ * V_i i S ω := fun j ↦ by
        have hm_lt : i * S + j.1 < k S := by
          have : i * S + j.1 < (i + 1) * S := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.2 _
          exact this.trans_le (Nat.mul_le_mul_right S hi_lt)
        have hdiv : (i * S + j.1) / S = i := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt j.2, zero_add]
        simpa [hdiv] using hω ⟨i * S + j.1, hm_lt⟩
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul]
    have hV_i_prob : ∀ i ∈ Finset.range (t + 1), ∀ η : ℝ, 0 < η →
        Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | η ≤ |V_i i S ω - v_i i|})
          atTop (𝓝 0) := by
      intro i hi η hη
      have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      let φ := feynmanKacPredTestFun η₀ M G i t h
      have hφ := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
      have hφ2 := isBoundedMeasurable_sq_clt hφ
      let c₀ : ℝ := measureEval (feynmanKacFlow η₀ M G i) φ
      have hprob_1 := tendsto_prob_measureEval_feynmanKacPredRef_sub hreg i hφ
      have hprob_2 := tendsto_prob_measureEval_feynmanKacPredRef_sub hreg i hφ2
      have hv_eq : ∀ (ν : Measure (E i)), [IsProbabilityMeasure ν] →
          measureEval ν (fun x ↦ (φ x - measureEval ν φ) ^ 2) =
            measureEval ν (fun x ↦ φ x ^ 2) - (measureEval ν φ) ^ 2 := fun ν _ ↦ by
        have h1 := measureEval_add (μ := ν)
          (f := fun x ↦ φ x ^ 2 - 2 * measureEval ν φ * φ x) (g := fun _ ↦ (measureEval ν φ) ^ 2)
          (hφ2.sub (hφ.const_mul _)).integrable_finite (integrable_const _)
        have h2 := measureEval_sub (μ := ν)
          (f := fun x ↦ φ x ^ 2) (g := fun x ↦ 2 * measureEval ν φ * φ x)
          hφ2.integrable_finite (hφ.const_mul _).integrable_finite
        have hfn : (fun x ↦ (φ x - measureEval ν φ) ^ 2) =
            fun x ↦ (φ x ^ 2 - 2 * measureEval ν φ * φ x) + (measureEval ν φ) ^ 2 := by
          ext x; ring
        rw [hfn, h1, h2, measureEval_const_mul, measureEval_const]
        ring
      have hpt_id : ∀ S : ℕ, 1 ≤ S → ∀ ω,
          V_i i S ω - v_i i =
            (measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) (fun x ↦ φ x ^ 2) -
               measureEval (feynmanKacFlow η₀ M G i) (fun x ↦ φ x ^ 2)) -
            ((measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ) ^ 2 - c₀ ^ 2) := by
        intro S hS ω
        have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
        have := isProbabilityMeasure_feynmanKacFlow hreg i
        dsimp only [V_i, v_i, φ, c₀]
        rw [hv_eq _, hv_eq (feynmanKacFlow η₀ M G i)]
        ring
      let B1 : ℝ := supNorm φ + |c₀| + 1
      have hB1 : 0 < B1 := by linarith [supNorm_nonneg φ, abs_nonneg c₀]
      have hδ2 : 0 < η / (2 * B1) := by positivity
      have h1 := hprob_2 (η / 2) (half_pos hη)
      have h2 := hprob_1 (min 1 (η / (2 * B1))) (lt_min zero_lt_one hδ2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [add_zero] using h1.add h2)
      filter_upwards [eventually_ge_atTop 1] with S hS
      refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot
      have h_sq_diff : |(measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ) ^ 2 - c₀ ^ 2| < η / 2 := by
        have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
        have hm := abs_measureEval_le_supNorm
          (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
          hφ.bddAbove_abs
        have hsum_le : |measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ + c₀| ≤ B1 :=
          (abs_add_le _ _).trans (by linarith)
        rw [sq_sub_sq, abs_mul]
        calc |measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ + c₀| *
            |measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ - c₀|
            ≤ B1 * |measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ - c₀| :=
              mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
          _ < B1 * (η / (2 * B1)) :=
              mul_lt_mul_of_pos_left (hnot.2.trans_le (min_le_right _ _)) hB1
          _ = η / 2 := by field_simp [hB1.ne']
      rw [hpt_id S hS ω] at hω
      have htri := abs_sub
        (measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) (fun x ↦ φ x ^ 2) -
          measureEval (feynmanKacFlow η₀ M G i) (fun x ↦ φ x ^ 2))
        ((measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) φ) ^ 2 - c₀ ^ 2)
      linarith [htri, hnot.1, h_sq_diff]
    have hV_sum := tendsto_prob_finsetSum_abs_sub (Finset.range (t + 1)) hV_i_prob ε hε
    refine hV_sum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    refine measureReal_congr ((hV_ae S hS).mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, hω, coe_feynmanKacAsympVarNN, feynmanKacAsympVar_def, v_i]
  have hmart_clt : TendstoInDistribution
      (fun S ω ↦ ∑ m ∈ Finset.range (k S), ξ S m ω)
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' :=
    hξ.tendstoInDistribution_sum hM_tendsto hbdd hV_prob hZ
  have hY_aem : ∀ S : ℕ, AEMeasurable
      (fun ω ↦ √(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h))
      (feynmanKacParticleLaw η₀ M G S) := fun S ↦ by
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
      exact aemeasurable_const
    · exact (measurable_const.mul
        ((isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical hS t hh).1.sub
          measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hmart_clt hY_aem fun ε hε ↦ ?_
  let R1 : ℕ → ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun i S ω ↦
    if 1 ≤ S then
      ((measureEval (feynmanKacFlow η₀ M G i) (feynmanKacCompPotential M G i t) /
          measureEval (feynmanKacParticleEmpirical E S i ω)
            (feynmanKacCompPotential M G i t)) - 1) *
        (√(S : ℝ) *
          (measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacPredTestFun η₀ M G i t h) -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
              (feynmanKacPredTestFun η₀ M G i t h)))
    else 0
  let R2 : ℕ → ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun i S ω ↦
    if 1 ≤ S then
      ((measureEval (feynmanKacSemigroup M G i t
          (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)) h -
          measureEval (feynmanKacFlow η₀ M G t) h) /
        measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacCompPotential M G i t)) *
        (√(S : ℝ) *
          (measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) (feynmanKacCompPotential M G i t) -
            measureEval (feynmanKacParticleEmpirical E S i ω)
              (feynmanKacCompPotential M G i t)))
    else 0
  have hloc_l2_bdd : ∀ i : ℕ, ∀ {ψ : E i → ℝ}, IsBoundedMeasurable ψ →
      (∀ᶠ S in atTop, IsBoundedMeasurable (fun ω : FeynmanKacParticleSpace E S ↦
        √(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S i ω) ψ -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ))) ∧
      (∀ᶠ S in atTop, ∫ ω, (√(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S i ω) ψ -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ)) ^ 2
          ∂feynmanKacParticleLaw η₀ M G S ≤ osc ψ ^ 2 / 4) := by
    intro i ψ hψ
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with S hS
      have hpred_bm : IsBoundedMeasurable (fun ω ↦
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ) :=
        ⟨(measurable_measureEval_feynmanKacPredRef hreg hS i hψ (i * S) le_rfl).mono
            ((feynmanKacParticleFiltration E S).le _) le_rfl, supNorm ψ, fun ω ↦ by
          have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
          exact abs_measureEval_le_supNorm _ hψ.bddAbove_abs⟩
      exact ((isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical hS i hψ).sub
        hpred_bm).const_mul (√(S : ℝ))
    · filter_upwards [eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have hpt : (fun ω : FeynmanKacParticleSpace E S ↦
          (√(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S i ω) ψ -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ)) ^ 2) =
          fun ω ↦ (S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S i ω) ψ -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ) ^ 2 := by
        ext ω; rw [mul_pow, Real.sq_sqrt hSpos.le]
      rw [hpt, integral_const_mul]
      have hle := (integral_sq_feynmanKacParticleLocalError hreg hS i hψ).2
      calc (S : ℝ) * ∫ ω, (measureEval (feynmanKacParticleEmpirical E S i ω) ψ -
              measureEval (feynmanKacPredRef η₀ M G
                (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) ψ) ^ 2
              ∂feynmanKacParticleLaw η₀ M G S
          ≤ (S : ℝ) * (osc ψ ^ 2 / (4 * (S : ℝ))) := mul_le_mul_of_nonneg_left hle hSpos.le
        _ = osc ψ ^ 2 / 4 := by field_simp [hSpos.ne']
  have hR1_prob : ∀ i ∈ Finset.range (t + 1), ∀ η : ℝ, 0 < η →
      Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | η ≤ |R1 i S ω|})
        atTop (𝓝 0) := by
    intro i hi η hη
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have := isProbabilityMeasure_feynmanKacFlow hreg i
    let Git := feynmanKacCompPotential M G i t
    let φ := feynmanKacPredTestFun η₀ M G i t h
    have hGit := isBoundedMeasurable_feynmanKacCompPotential hreg hit
    have hφ := isBoundedMeasurable_feynmanKacPredTestFun hreg hit hh
    let z₀ : ℝ := measureEval (feynmanKacFlow η₀ M G i) Git
    have hz₀_pos : 0 < z₀ := measureEval_feynmanKacCompPotential_pos hreg hit _
    let A1 : ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun S ω ↦
      if 1 ≤ S then (z₀ / measureEval (feynmanKacParticleEmpirical E S i ω) Git) - 1 else 0
    have hA1_prob : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | δ ≤ |A1 S ω|}) atTop (𝓝 0) := by
      intro δ hδ
      let r := min (z₀ / 2) ((z₀ / 2) * δ)
      have hr : 0 < r := by positivity
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (tendsto_measureReal_abs_measureEval_feynmanKacParticleEmpirical_sub_ge hreg i hGit r hr)
      filter_upwards [eventually_ge_atTop 1] with S hS
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, A1, ite_eq_left hS] at hω ⊢
      by_contra! hlt
      have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS i ω
      let zS := measureEval (feynmanKacParticleEmpirical E S i ω) Git
      have hzS_pos : 0 < zS := measureEval_feynmanKacCompPotential_pos hreg hit _
      have h1 : |zS - z₀| < z₀ / 2 := hlt.trans_le (min_le_left _ _)
      have hzS_ge : z₀ / 2 ≤ zS := by linarith [(abs_lt.mp h1).1]
      have h2 : |zS - z₀| < (z₀ / 2) * δ := hlt.trans_le (min_le_right _ _)
      have hrat : |z₀ / zS - 1| < δ := by
        rw [div_sub_one hzS_pos.ne', abs_div, abs_of_pos hzS_pos, abs_sub_comm,
          div_lt_iff₀ hzS_pos]
        linarith [mul_le_mul_of_nonneg_left hzS_ge hδ.le]
      exact not_lt_of_ge hω hrat
    have hloc := hloc_l2_bdd i hφ
    have hprod := tendsto_prob_mul_of_prob_zero_of_l2_bdd (by positivity)
      hA1_prob hloc.1 hloc.2 η hη
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    congr 1; ext ω; simp [R1, A1, ite_eq_left hS, Git, z₀]
  have hR2_prob : ∀ i ∈ Finset.range (t + 1), ∀ η : ℝ, 0 < η →
      Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | η ≤ |R2 i S ω|})
        atTop (𝓝 0) := by
    intro i hi η hη
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have := isProbabilityMeasure_feynmanKacFlow hreg i
    have := isProbabilityMeasure_feynmanKacFlow hreg t
    have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
    let Git := feynmanKacCompPotential M G i t
    have hGit := isBoundedMeasurable_feynmanKacCompPotential hreg hit
    let z₀ : ℝ := measureEval (feynmanKacFlow η₀ M G i) Git
    have hz₀_pos : 0 < z₀ := measureEval_feynmanKacCompPotential_pos hreg hit _
    let A2 : ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun S ω ↦
      if 1 ≤ S then
        (measureEval (feynmanKacSemigroup M G i t
            (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)) h -
            measureEval (feynmanKacFlow η₀ M G t) h) /
          measureEval (feynmanKacParticleEmpirical E S i ω) Git
      else 0
    have hA2_prob : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | δ ≤ |A2 S ω|}) atTop (𝓝 0) := by
      intro δ hδ
      let num_fn : E i → ℝ := fun x ↦ Git x *
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
          measureEval (feynmanKacFlow η₀ M G t) h)
      have hnum_bm : IsBoundedMeasurable num_fn :=
        hGit.mul (isBoundedMeasurable_sub_const_clt
          (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hh) _)
      have hnum_zero : measureEval (feynmanKacFlow η₀ M G i) num_fn = 0 := by
        have hfn : num_fn = fun x ↦ z₀ * feynmanKacPredTestFun η₀ M G i t h x := by
          ext x
          rw [feynmanKacPredTestFun_def]
          have hz_ne : measureEval (feynmanKacFlow η₀ M G i)
              (feynmanKacCompPotential M G i t) ≠ 0 := hz₀_pos.ne'
          dsimp only [num_fn, z₀, Git]
          field_simp [hz_ne]
        rw [hfn, measureEval_const_mul, measureEval_feynmanKacPredTestFun_eq_zero hreg hit hh,
          mul_zero]
      let rG := z₀ / 2
      let rN := (z₀ ^ 2 / 4) * δ
      have hp1 := tendsto_measureReal_abs_measureEval_feynmanKacParticleEmpirical_sub_ge
        hreg i hGit rG (half_pos hz₀_pos)
      have hp2 := tendsto_prob_measureEval_feynmanKacPredRef_sub
        hreg i hGit rG (half_pos hz₀_pos)
      have hp3 := tendsto_prob_measureEval_feynmanKacPredRef_sub
        hreg i hnum_bm rN (by positivity)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [add_zero] using (hp1.add hp2).add hp3)
      filter_upwards [eventually_ge_atTop 1] with S hS
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
      simp only [Set.mem_ofPred_eq, Set.mem_union, A2, ite_eq_left hS] at hω ⊢
      by_contra! hlt
      have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS i ω
      have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      let μ_pred := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      let z_emp := measureEval (feynmanKacParticleEmpirical E S i ω) Git
      let z_pred := measureEval μ_pred Git
      have hz_emp_pos : 0 < z_emp := measureEval_feynmanKacCompPotential_pos hreg hit _
      have hz_pred_pos : 0 < z_pred := measureEval_feynmanKacCompPotential_pos hreg hit _
      have hz_emp_ge : z₀ / 2 ≤ z_emp := by
        have h1 : |z_emp - z₀| < z₀ / 2 := hlt.1.1
        linarith [(abs_lt.mp h1).1]
      have hz_pred_ge : z₀ / 2 ≤ z_pred := by
        have h2 : |z_pred - z₀| < z₀ / 2 := hlt.1.2
        linarith [(abs_lt.mp h2).1]
      have hsem_id : measureEval (feynmanKacSemigroup M G i t μ_pred) h -
          measureEval (feynmanKacFlow η₀ M G t) h =
          measureEval μ_pred num_fn / z_pred := by
        rw [measureEval_feynmanKacSemigroup_eq_div hreg hit μ_pred hh]
        have hfn : num_fn = fun x ↦ Git x * kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x -
            measureEval (feynmanKacFlow η₀ M G t) h * Git x := by
          ext x; dsimp only [num_fn]; ring
        have hsub := measureEval_sub (μ := μ_pred)
          (f := fun x ↦ Git x * kernelMarkovOp (feynmanKacMarkovKernel M G i t) h x)
          (g := fun x ↦ measureEval (feynmanKacFlow η₀ M G t) h * Git x)
          (hGit.mul (isBoundedMeasurable_kernelMarkovOp _ hh)).integrable_finite
          (hGit.const_mul _).integrable_finite
        rw [hfn, hsub, measureEval_const_mul]
        dsimp only [z_pred, Git] at hz_pred_pos ⊢
        field_simp [hz_pred_pos.ne']
      have hnum_lt : |measureEval μ_pred num_fn| < (z₀ ^ 2 / 4) * δ := by
        have h3 : |measureEval μ_pred num_fn - measureEval (feynmanKacFlow η₀ M G i) num_fn| <
            (z₀ ^ 2 / 4) * δ := hlt.2
        rwa [hnum_zero, sub_zero] at h3
      have hden_ge : z₀ ^ 2 / 4 ≤ z_pred * z_emp := by
        have := mul_le_mul hz_pred_ge hz_emp_ge (by positivity) (le_of_lt hz_pred_pos)
        linarith
      have htot_lt : |(measureEval (feynmanKacSemigroup M G i t μ_pred) h -
          measureEval (feynmanKacFlow η₀ M G t) h) / z_emp| < δ := by
        rw [hsem_id, div_div, abs_div, abs_of_pos (mul_pos hz_pred_pos hz_emp_pos),
          div_lt_iff₀ (mul_pos hz_pred_pos hz_emp_pos)]
        exact hnum_lt.trans_le (by nlinarith [hδ.le])
      exact not_lt_of_ge hω htot_lt
    let B2 : ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun S ω ↦
      -(√(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S i ω) Git -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) Git))
    have hloc := hloc_l2_bdd i hGit
    have hB2_bm : ∀ᶠ S in atTop, IsBoundedMeasurable (B2 S) := by
      filter_upwards [hloc.1] with S hbm
      have hfn : B2 S = (-1 : ℝ) • fun ω ↦ √(S : ℝ) *
          (measureEval (feynmanKacParticleEmpirical E S i ω) Git -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) Git) := by
        ext ω; simp [B2]
      rw [hfn]; exact hbm.const_mul (-1)
    have hB2_l2 : ∀ᶠ S in atTop, ∫ ω, (B2 S ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S ≤
        osc Git ^ 2 / 4 := by
      filter_upwards [hloc.2] with S hl2
      simpa only [B2, neg_sq] using hl2
    have hprod := tendsto_prob_mul_of_prob_zero_of_l2_bdd (by positivity)
      hA2_prob hB2_bm hB2_l2 η hη
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hpt : ∀ ω, A2 S ω * B2 S ω = R2 i S ω := fun ω ↦ by
      dsimp only [R2, A2, B2, Git]
      rw [ite_eq_left hS, ite_eq_left hS]
      ring
    simp_rw [hpt]
  have hsum_R1 := tendsto_prob_finsetSum_abs (Finset.range (t + 1)) hR1_prob (ε / 2) (half_pos hε)
  have hsum_R2 := tendsto_prob_finsetSum_abs (Finset.range (t + 1)) hR2_prob (ε / 2) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hsum_R1.add hsum_R2)
  filter_upwards [eventually_ge_atTop 1] with S hS
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rw [Real.dist_eq] at hω
  have hid : √(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h) -
      ∑ m ∈ Finset.range (k S), ξ S m ω =
      (∑ i ∈ Finset.range (t + 1), R1 i S ω) + ∑ i ∈ Finset.range (t + 1), R2 i S ω := by
    dsimp only [k, ξ]
    rw [measureEval_feynmanKacParticleEmpirical_sub_eq_sum hreg hS t hh ω,
      sum_range_fkMartingaleEntry hreg t hh hS ω, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [R1, R2]
    rw [ite_eq_left hS, ite_eq_left hS]
    ring
  rw [hid] at hω
  by_contra! hlt
  linarith [abs_add_le (∑ i ∈ Finset.range (t + 1), R1 i S ω)
    (∑ i ∈ Finset.range (t + 1), R2 i S ω)]

/-- **Multinomial Feynman–Kac Particle Central Limit Theorem (Prediction Measures,
`TendstoInDistribution` form)**: under `IsRegularFeynmanKac η₀ M G`, for every horizon
$t \in \mathbb{N}$, bounded measurable $h \in \mathcal{B}_b(E_t)$, and centered Gaussian random
variable $Z \sim \mathcal{N}(0, \sigma_t^2(h))$,
$\sqrt{S}(\eta_t^S(h) - \eta_t(h)) \xrightarrow{d} Z$ as $S \to \infty$. -/
theorem tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleEmpirical_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h)) P') :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h))
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  exact tendstoInDistribution_empirical_aux hreg t hh hZ

/-- **Multinomial Feynman–Kac Particle Central Limit Theorem (Prediction Measures,
`ProbabilityMeasure ℝ` weak-convergence form)**. -/
theorem tendsto_probabilityMeasure_sqrt_mul_measureEval_feynmanKacParticleEmpirical_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(feynmanKacParticleLaw η₀ M G S).map
        (fun ω ↦ √((S : ℕ) : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) h -
          measureEval (feynmanKacFlow η₀ M G t) h)),
        (Measure.isProbabilityMeasure_map_iff
          ((tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleEmpirical_sub hreg t hh
            (HasLaw.id (μ := gaussianReal 0
              (feynmanKacAsympVarNN η₀ M G t h)))).forall_aemeasurable S)).mpr
          (isProbabilityMeasure_feynmanKacParticleLaw hreg S)⟩)
      atTop (𝓝 ⟨gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h), inferInstance⟩) := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hclt := tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleEmpirical_sub hreg t hh
    (HasLaw.id (μ := gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h)))
  have hlim : (⟨(gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h)).map (id : ℝ → ℝ),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t h), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hlim] using hclt.tendsto

private lemma tendstoInDistribution_boltzmannGibbs_empirical_aux
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G)
    [∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S)]
    (t : ℕ) {g h : E t → ℝ} (hg : IsBoundedMeasurable g) (hg_pos : ∀ x, 0 < g x)
    (hh : IsBoundedMeasurable h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h)) P') :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h -
          measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h))
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' := by
  have := isProbabilityMeasure_feynmanKacFlow hreg t
  let z₀ : ℝ := measureEval (feynmanKacFlow η₀ M G t) g
  have hz₀_pos : 0 < z₀ := measureEval_pos_of_pos_clt hg hg_pos
  let c_lim : ℝ := measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h
  let φ : E t → ℝ := fun x ↦ (g x / z₀) * (h x - c_lim)
  have hφ_bm : IsBoundedMeasurable φ := by
    have hfn : φ = fun x ↦ (z₀⁻¹ * g x) * (h x - c_lim) := by ext x; dsimp [φ]; ring
    rw [hfn]; exact (hg.const_mul _).mul (isBoundedMeasurable_sub_const_clt hh c_lim)
  have hφ_zero : measureEval (feynmanKacFlow η₀ M G t) φ = 0 := by
    have hfn : φ = fun x ↦ z₀⁻¹ * (g x * (h x - c_lim)) := by ext x; dsimp [φ]; ring
    rw [hfn, measureEval_const_mul, measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero hg
      (fun x ↦ (hg_pos x).le) hz₀_pos hh, mul_zero]
  have hZ_φ : HasLaw Z (gaussianReal 0 (feynmanKacAsympVarNN η₀ M G t φ)) P' := hZ
  have hnum_clt := tendstoInDistribution_empirical_aux hreg t hφ_bm hZ_φ
  let s : ∀ S : ℕ, FeynmanKacParticleSpace E S → ℝ := fun S ω ↦
    if 1 ≤ S then measureEval (feynmanKacParticleEmpirical E S t ω) g / z₀ else 1
  have hs_aem : ∀ S : ℕ, AEMeasurable (s S) (feynmanKacParticleLaw η₀ M G S) := fun S ↦ by
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · have hs0 : s 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [s]
      rw [hs0]; exact aemeasurable_const
    · simp only [s, ite_eq_left (Nat.succ_le_of_lt hS)]
      exact ((isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical hS t hg).1.div_const
        z₀).aemeasurable
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real {ω | ε ≤ |s S ω - 1|})
        atTop (𝓝 0) := fun ε hε ↦ by
    have hg_prob := tendsto_measureReal_abs_measureEval_feynmanKacParticleEmpirical_sub_ge
      hreg t hg (z₀ * ε) (mul_pos hz₀_pos hε)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg_prob
    filter_upwards [eventually_ge_atTop 1] with S hS
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, s, ite_eq_left hS] at hω ⊢
    rw [div_sub_one hz₀_pos.ne', abs_div, abs_of_pos hz₀_pos, le_div_iff₀ hz₀_pos, mul_comm] at hω
    exact hω
  have hdiv_clt := hnum_clt.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero hs_aem hs_prob
  have hZ1 : (fun ω' ↦ Z ω' / (1 : ℝ)) = Z := by ext ω'; simp
  rw [hZ1] at hdiv_clt
  have htarget_aem : ∀ S : ℕ, AEMeasurable
      (fun ω ↦ √((S : ℕ) : ℝ) *
        (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h - c_lim))
      (feynmanKacParticleLaw η₀ M G S) := fun S ↦ by
    rcases Nat.eq_zero_or_pos S with rfl | hS_pos
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact aemeasurable_const
    · have hS : 1 ≤ S := hS_pos
      have hfn : (fun ω ↦ measureEval (boltzmannGibbs g
          (feynmanKacParticleEmpirical E S t ω)) h) = fun ω ↦
          measureEval (feynmanKacParticleEmpirical E S t ω) (fun x ↦ g x * h x) /
            measureEval (feynmanKacParticleEmpirical E S t ω) g := by
        ext ω
        have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
        exact measureEval_boltzmannGibbs hg.1 (fun x ↦ (hg_pos x).le)
          (measureEval_pos_of_pos_clt hg hg_pos) h
      have hm1 := isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical hS t (hg.mul hh)
      have hm2 := isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical hS t hg
      refine (measurable_const.mul (Measurable.sub ?_ measurable_const)).aemeasurable
      rw [hfn]; exact hm1.1.div hm2.1
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv_clt htarget_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  have hpt : ∀ ω : FeynmanKacParticleSpace E S,
      √(S : ℝ) * (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h - c_lim) =
        (√(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) φ -
          measureEval (feynmanKacFlow η₀ M G t) φ)) / s S ω := fun ω ↦ by
    have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
    have hzS_pos : 0 < measureEval (feynmanKacParticleEmpirical E S t ω) g :=
      measureEval_pos_of_pos_clt hg hg_pos
    rw [hφ_zero, sub_zero]
    simp only [s, ite_eq_left hS]
    rw [measureEval_boltzmannGibbs hg.1 (fun x ↦ (hg_pos x).le) hzS_pos h]
    have hfn : φ = fun x ↦ z₀⁻¹ * (g x * h x - c_lim * g x) := by ext x; dsimp [φ]; ring
    have hsub := measureEval_sub (μ := feynmanKacParticleEmpirical E S t ω)
      (f := fun x ↦ g x * h x) (g := fun x ↦ c_lim * g x)
      (hg.mul hh).integrable_finite (hg.const_mul c_lim).integrable_finite
    rw [hfn, measureEval_const_mul, hsub, measureEval_const_mul]
    field_simp [hzS_pos.ne', hz₀_pos.ne']
  have hempty : {ω : FeynmanKacParticleSpace E S |
      ε ≤ dist (√(S : ℝ) *
        (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h - c_lim))
        ((√(S : ℝ) * (measureEval (feynmanKacParticleEmpirical E S t ω) φ -
          measureEval (feynmanKacFlow η₀ M G t) φ)) / s S ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hpt ω, dist_self]; exact hε
  rw [hempty, measureReal_empty]

/-- **Terminal Importance-Reweighted Feynman–Kac Particle Central Limit Theorem
(`TendstoInDistribution` form)**: for any positive bounded measurable terminal weight
$g : E_t \to \mathbb{R}$ and bounded measurable $h : E_t \to \mathbb{R}$,
$\sqrt{S}(\Psi_g(\eta_t^S)(h) - \Psi_g(\eta_t)(h)) \xrightarrow{d}
\mathcal{N}(0, V_t^{\mathrm{FK}}(\varphi_g))$. -/
theorem tendstoInDistribution_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {g h : E t → ℝ}
    (hg : IsBoundedMeasurable g) (hg_pos : ∀ x, 0 < g x) (hh : IsBoundedMeasurable h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h)) P') :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h -
          measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h))
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  exact tendstoInDistribution_boltzmannGibbs_empirical_aux hreg t hg hg_pos hh hZ

/-- **Terminal Importance-Reweighted Feynman–Kac Particle Central Limit Theorem
(`ProbabilityMeasure ℝ` weak-convergence form)**. -/
theorem
    tendsto_probabilityMeasure_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {g h : E t → ℝ}
    (hg : IsBoundedMeasurable g) (hg_pos : ∀ x, 0 < g x) (hh : IsBoundedMeasurable h) :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(feynmanKacParticleLaw η₀ M G S).map
        (fun ω ↦ √((S : ℕ) : ℝ) *
          (measureEval (boltzmannGibbs g (feynmanKacParticleEmpirical E S t ω)) h -
            measureEval (boltzmannGibbs g (feynmanKacFlow η₀ M G t)) h)),
        (Measure.isProbabilityMeasure_map_iff (by
  exact (tendstoInDistribution_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
    hreg t hg hg_pos hh (HasLaw.id (μ := gaussianReal 0
      (feynmanKacReweightedAsympVarNN η₀ M G t g h)))).forall_aemeasurable S)).mpr
          (isProbabilityMeasure_feynmanKacParticleLaw hreg S)⟩)
      atTop (𝓝 ⟨gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h), inferInstance⟩) := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hclt :=
    tendstoInDistribution_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
      hreg t hg hg_pos hh
      (HasLaw.id (μ := gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h)))
  have hlim : (⟨(gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h)).map (id : ℝ → ℝ),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 (feynmanKacReweightedAsympVarNN η₀ M G t g h), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hlim] using hclt.tendsto

/-- **Boltzmann–Gibbs Updated Multinomial Feynman–Kac Particle Central Limit Theorem
(`TendstoInDistribution` form)**: under `IsRegularFeynmanKac η₀ M G`,
$\sqrt{S}(\widehat{\eta}_t^S(h) - \Psi_{G_t}(\eta_t)(h)) \xrightarrow{d}
\mathcal{N}(0, \widehat{\sigma}_t^2(h))$. -/
theorem tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (feynmanKacWeightedAsympVarNN η₀ M G t h)) P') :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (measureEval (feynmanKacParticleWeighted E G S t ω) h -
          measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h))
      atTop Z (fun S ↦ feynmanKacParticleLaw η₀ M G S) P' := by
  simpa only [feynmanKacParticleWeighted_def] using
    tendstoInDistribution_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
      hreg t (hreg.2.2.1 t) (hreg.2.2.2 t) hh hZ

/-- **Boltzmann–Gibbs Updated Multinomial Feynman–Kac Particle Central Limit Theorem
(`ProbabilityMeasure ℝ` weak-convergence form)**. -/
theorem tendsto_probabilityMeasure_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    let _ : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(feynmanKacParticleLaw η₀ M G S).map
        (fun ω ↦ √((S : ℕ) : ℝ) *
          (measureEval (feynmanKacParticleWeighted E G S t ω) h -
            measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h)),
        (Measure.isProbabilityMeasure_map_iff
          ((tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub hreg t hh
            (HasLaw.id (μ := gaussianReal 0
              (feynmanKacWeightedAsympVarNN η₀ M G t h)))).forall_aemeasurable S)).mpr
          (isProbabilityMeasure_feynmanKacParticleLaw hreg S)⟩)
      atTop (𝓝 ⟨gaussianReal 0 (feynmanKacWeightedAsympVarNN η₀ M G t h), inferInstance⟩) := by
  simpa only [feynmanKacParticleWeighted_def, feynmanKacWeightedAsympVarNN] using
    tendsto_probabilityMeasure_sqrt_mul_measureEval_boltzmannGibbs_feynmanKacParticleEmpirical_sub
      hreg t (hreg.2.2.1 t) (hreg.2.2.2 t) hh

end AsymptoticVarianceAndCLT

end ProbabilityTheory
