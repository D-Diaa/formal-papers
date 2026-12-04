module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.BernoulliBoundedDifferences
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Probability.Concentration.EfronStein
public import TauCeti.Probability.Moments.SubGaussian.Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Bennett–Bernstein, Efron–Stein Bounded-Differences, and Matrix Sub-Gaussian Bridges

Cross-stack interoperability theorems across `Mathlib`, `TauCeti`, and `PaperLib` under
standard Lean axioms:
1. **Bennett–Bernstein & Poisson**: strict monotonicity of the rate gap, tail-ratio antitonicity,
   unified Bennett–Bernstein concentration bridges, and Poisson tails.
2. **Efron–Stein & Bernoulli**: jackknife resampling identity, real Efron–Stein inequality,
   `efronStein_boundedDiff_variance_le`, `bernoulliMeasure` variance, and Kearns–Saul chain.
3. **Matrix Sub-Gaussian & Polarization**: closed-threshold spectral tails, symmetric/Hermitian
   quadratic-form polarization and $\varepsilon$-net reductions, and symmetric Wigner tail bounds.
4. **Non-Vacuity & Sharpness Witnesses**: Rademacher Bennett–Bernstein, `Fin 2 → Bool` at
   `p = 1 / 4`, `2 × 2` Pauli Hermitian, and symmetric Rademacher Wigner witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal Topology

universe u

namespace ProbabilityTheory.SubGaussianInterop

/-! ### 1. Bennett–Bernstein Monotone Domination & Poisson Rate Bridge -/

section BennettBernstein

private lemma bernsteinRate_eq_rat {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + x / 3)) = (3 / 2 : ℝ) * (x - 3 + 9 / (3 + x)) := by
  have h3x : 3 + x ≠ 0 := by linarith
  have hden : 2 * (1 + x / 3) ≠ 0 := by linarith
  field_simp [h3x, hden]; ring

private lemma hasDerivAt_bennettRate_ici {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u :=
    ((hasDerivAt_id' u).const_add 1).congr_deriv (by ring)
  have hsub := (h1.mul (h1.log h1u.ne')).sub (hasDerivAt_id' u)
  rw [show bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x from funext bennettRate_def]
  exact hsub.congr_deriv (by field_simp [h1u.ne']; ring)

/-- **Strict monotonicity of the Bennett–Bernstein rate gap**: the function
`u ↦ bennettRate u - u ^ 2 / (2 * (1 + u / 3))` is strictly increasing on `[0, ∞)`. -/
theorem bennett_bernstein_gap_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ bennettRate u - u ^ 2 / (2 * (1 + u / 3))) (Set.Ici 0) := by
  let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * (x - 3 + 9 / (3 + x))
  let D : ℝ → ℝ := fun x ↦ bennettRate x - B x
  let D1 : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)
  have hD_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt D (D1 x) x := fun x hx ↦ by
    have h3x : (3 + x : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 + y) 1 x :=
      ((hasDerivAt_id' x).const_add 3).congr_deriv (by ring)
    have h9 : HasDerivAt (fun y : ℝ ↦ 9 / (3 + y)) (-9 / (3 + x) ^ 2) x :=
      ((hasDerivAt_const x (9 : ℝ)).div h1 h3x).congr_deriv (by ring)
    have hB : HasDerivAt B ((3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)) x :=
      ((((hasDerivAt_id' x).sub_const 3).add h9).const_mul (3 / 2)).congr_deriv (by ring)
    exact (hasDerivAt_bennettRate_ici (by linarith)).sub hB
  have hD1_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt D1 (x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith
    have h3x : 0 < 3 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      (((hasDerivAt_id' x).const_add 1).log h1x.ne').congr_deriv (by ring)
    have hsq : HasDerivAt (fun y : ℝ ↦ (3 + y) ^ 2) (2 * (3 + x)) x :=
      (((hasDerivAt_id' x).const_add 3).pow 2).congr_deriv (by ring)
    have h9 := (hasDerivAt_const x (9 : ℝ)).div hsq (pow_ne_zero 2 h3x.ne')
    have hrat : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * (1 - 9 / (3 + y) ^ 2))
        (27 / (3 + x) ^ 3) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub h9).const_mul (3 / 2)).congr_deriv
        (by field_simp [h3x.ne']; ring)
    exact (hlog.sub hrat).congr_deriv (by field_simp [h1x.ne', h3x.ne']; ring)
  have hD1_cont : ContinuousOn D1 (Ici 0) :=
    (ContinuousOn.log (by fun_prop) fun x (hx : 0 ≤ x) ↦ by linarith).sub
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
        (by fun_prop) fun x (hx : 0 ≤ x) ↦ pow_ne_zero 2 (by linarith))))
  have hD1_mono : StrictMonoOn D1 (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hD1_cont fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hD1_deriv x hx).deriv]; positivity
  have hD1_zero : D1 0 = 0 := by dsimp only [D1]; norm_num
  have hD_mono : StrictMonoOn D (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x (hx : 0 ≤ x) ↦ (hD_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hD_deriv x hx.le).deriv, ← hD1_zero]
        exact hD1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
  intro x hx y hy hxy
  dsimp only; rw [bernsteinRate_eq_rat hx, bernsteinRate_eq_rat hy]
  exact hD_mono hx hy hxy

/-- Strict positivity of the Bennett–Bernstein rate gap on `(0, ∞)`. -/
theorem bennett_bernstein_gap_pos {u : ℝ} (hu : 0 < u) :
    0 < bennettRate u - u ^ 2 / (2 * (1 + u / 3)) := by
  have h0 : bennettRate 0 - (0 : ℝ) ^ 2 / (2 * (1 + 0 / 3)) = 0 := by simp [bennettRate_zero]
  rw [← h0]; exact bennett_bernstein_gap_strictMonoOn (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu

/-- **Strict antitonicity of the Bennett-to-Bernstein tail ratio**: for `b > 0` and `v > 0`, the
ratio of Bennett's exponential tail bound to Bernstein's exponential tail bound is strictly
decreasing on `[0, ∞)`. -/
theorem bennett_bernstein_tailRatio_strictAntiOn {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    StrictAntiOn (fun ε : ℝ ↦ Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) /
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))) (Set.Ici 0) := by
  have hrew (ε : ℝ) (hε : 0 ≤ ε) :
      Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) /
          Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) =
        Real.exp (-(v / b ^ 2) *
          (bennettRate (b * ε / v) - (b * ε / v) ^ 2 / (2 * (1 + (b * ε / v) / 3)))) := by
    rw [← Real.exp_sub]; congr 1
    have hden1 : 2 * (1 + b * ε / v / 3) ≠ 0 := by positivity
    have hden2 : 2 * (v + b * ε / 3) ≠ 0 := by positivity
    field_simp [hb.ne', hv.ne', hden1, hden2]; ring
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only; rw [hrew ε₁ hε₁, hrew ε₂ hε₂, Real.exp_lt_exp]
  have hgap := bennett_bernstein_gap_strictMonoOn
    (div_nonneg (mul_nonneg hb.le hε₁) hv.le) (div_nonneg (mul_nonneg hb.le hε₂) hv.le)
    (by gcongr : b * ε₁ / v < b * ε₂ / v)
  linarith [mul_lt_mul_of_pos_left hgap (by positivity : 0 < v / b ^ 2)]

/-- At `ε = 0`, the Bennett-to-Bernstein tail ratio equals `1`. -/
theorem bennett_bernstein_tailRatio_zero (b v : ℝ) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * 0 / v)) /
        Real.exp (-(0 : ℝ) ^ 2 / (2 * (v + b * 0 / 3))) = 1 := by
  simp [bennettRate_zero]

/-- For `b > 0`, `v > 0`, and `ε > 0`, the Bennett-to-Bernstein tail ratio is strictly less than
`1`. -/
theorem bennett_bernstein_tailRatio_lt_one {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v) (hε : 0 < ε) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) /
        Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) < 1 := by
  rw [← bennett_bernstein_tailRatio_zero b v]
  exact bennett_bernstein_tailRatio_strictAntiOn hb hv (le_rfl : (0 : ℝ) ∈ Ici 0) hε.le hε

/-- **Bennett–Bernstein concentration bridge**: for mutually independent centered `L²(μ)` random
variables `(X i)_{i ∈ s}` with `X i ≤ b` a.e. (`0 < b`) and positive total second moment `v > 0`,
Bennett's exponential upper-tail bound holds and dominates Bernstein's tail bound. -/
theorem bennett_dominates_bernstein_bridge {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {b ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b)
    (hv : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
        Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) ∧
      Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) ≤
        Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) :=
  ⟨h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos hv hε,
    exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv hε⟩

/-- **Strict Bennett–Bernstein concentration bridge** for `ε > 0`. -/
theorem bennett_strictly_dominates_bernstein_bridge {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b)
    (hv : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
        Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) ∧
      Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) <
        Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) :=
  ⟨h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos hv hε.le,
    exp_neg_bennettRate_lt_exp_neg_bernstein hb_pos hv hε⟩

/-- **Two-sided Bennett–Bernstein concentration bridge** under `|X i| ≤ b` a.e. -/
theorem bennett_dominates_bernstein_twoSided_bridge {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hb_pos : 0 < b)
    (hv : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
        2 * Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) ∧
      2 * Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
          bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) ≤
        2 * Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) :=
  ⟨h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hX hmean hb hb_pos hv hε,
    mul_le_mul_of_nonneg_left (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv hε) two_pos.le⟩

/-- **Poisson Bennett–Bernstein bridge**: for `r > 0` and `t ≥ 0`, the centered Poisson upper tail
is bounded by Bennett's rate, which dominates the unit-step Bernstein tail bound. -/
theorem poisson_bennett_dominates_bernstein {r : ℝ≥0} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
        Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) ∧
      Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) ≤
        Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) :=
  ⟨poissonMeasure_real_sub_ge_le hr ht,
    by simpa using exp_neg_bennettRate_le_exp_neg_bernstein one_pos (NNReal.coe_pos.mpr hr) ht⟩

/-- **Strict Poisson Bennett–Bernstein bridge** for `t > 0`. -/
theorem poisson_bennett_strictly_dominates_bernstein {r : ℝ≥0} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
        Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) ∧
      Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) <
        Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) :=
  ⟨poissonMeasure_real_sub_ge_le hr ht.le,
    by simpa using exp_neg_bennettRate_lt_exp_neg_bernstein one_pos (NNReal.coe_pos.mpr hr) ht⟩

end BennettBernstein

/-! ### 2. Efron–Stein Jackknife Variance Control & Bernoulli Refinement -/

section EfronSteinVariance

/-- **Single-coordinate jackknife resampling variance identity**: for a square-integrable
real-valued random variable `g` on a probability space `(β, ν)`,
`Var[g; ν] = (1 / 2) * ∫ z, (g z.1 - g z.2) ^ 2 ∂(ν.prod ν)`. -/
theorem variance_eq_half_integral_sq_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : MemLp g 2 ν) :
    Var[g; ν] = (1 / 2 : ℝ) * ∫ z, (g z.1 - g z.2) ^ 2 ∂(ν.prod ν) := by
  have hprod := TauCeti.integral_norm_sub_sq_prod (μ := ν) hg
  simp only [Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at hprod
  rw [variance_eq_sub hg, hprod]; simp only [Pi.pow_apply]; ring

private lemma memLp_two_of_bernoulliMeasure {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (a b : β) (q : unitInterval) (g : β → ℝ) :
    MemLp g 2 (bernoulliMeasure a b q) := by
  classical
  let g₀ : β → ℝ := fun z ↦ if z = a then g a else g b
  have hae : g₀ =ᵐ[bernoulliMeasure a b q] g := by
    filter_upwards [ae_mem_pair_bernoulliMeasure a b q] with z hz
    rcases Set.mem_insert_iff.mp hz with hza | hzb
    · simp [g₀, hza]
    · rw [Set.mem_singleton_iff.mp hzb]
      by_cases hba : b = a <;> simp [g₀, hba]
  refine MemLp.of_bound ((Measurable.ite (measurableSet_singleton a) measurable_const
    measurable_const).aestronglyMeasurable.congr hae) (|g a| + |g b|) ?_
  filter_upwards [ae_mem_pair_bernoulliMeasure a b q] with z hz
  rcases Set.mem_insert_iff.mp hz with hza | hzb
  · rw [hza]; simp [Real.norm_eq_abs, abs_nonneg (g b)]
  · rw [Set.mem_singleton_iff.mp hzb]; simp [Real.norm_eq_abs, abs_nonneg (g a)]

/-- **Exact variance formula under `bernoulliMeasure a b q`**: for every `g : β → ℝ` and every
`q : unitInterval`, `Var[g; bernoulliMeasure a b q] = q * (1 - q) * (g a - g b) ^ 2`. -/
theorem variance_bernoulliMeasure_eq {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (a b : β) (q : unitInterval) (g : β → ℝ) :
    Var[g; bernoulliMeasure a b q] = (q : ℝ) * (1 - (q : ℝ)) * (g a - g b) ^ 2 := by
  let ν := bernoulliMeasure a b q
  have hg : MemLp g 2 ν := memLp_two_of_bernoulliMeasure a b q g
  rw [variance_eq_half_integral_sq_sub hg]
  have hint : Integrable (fun z : β × β ↦ (g z.1 - g z.2) ^ 2) (ν.prod ν) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_sub_sq_prod
  rw [integral_prod _ hint]
  have hinner (y₁ : β) : ∫ y₂, (g y₁ - g y₂) ^ 2 ∂ν =
      (q : ℝ) * (g y₁ - g a) ^ 2 + (1 - (q : ℝ)) * (g y₁ - g b) ^ 2 := by
    rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]
  simp_rw [hinner]; rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring

private lemma lintegral_evariance_update_le_eLpNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ) ≤
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂Measure.pi μ := by
  have hpt : ∀ᵐ x ∂Measure.pi μ,
      evariance (fun y ↦ f (Function.update x i y)) (μ i) ≤
        ∫⁻ y, ‖f (Function.update x i y)‖ₑ ^ 2 ∂μ i := by
    filter_upwards [TauCeti.ae_memLp_pi_update μ i hL] with x hx
    rw [evariance_def' hx.aestronglyMeasurable]; exact tsub_le_self
  exact (lintegral_mono_ae hpt).trans_eq (TauCeti.lintegral_pi_update μ (hf.eNorm.pow_const 2) i)

private lemma lintegral_enorm_sq_ne_top_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hL : MemLp f 2 P) : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂P ≠ ∞ := by
  have hlt := hL.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hL.aestronglyMeasurable] at hlt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at hlt
  have hpow := ENNReal.pow_lt_top hlt (n := 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] at hpow
  exact hpow.ne

/-- **Real-valued Efron–Stein jackknife variance inequality**: for any square-integrable
measurable observable `f` on a finite product of probability spaces `(α i, μ i)`,
`Var[f; Measure.pi μ] ≤ ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ`. -/
theorem efronStein_jackknife_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ := by
  have hes := TauCeti.Probability.efronStein μ hf hL
  have htop := lintegral_enorm_sq_ne_top_of_memLp hL
  have hfin : ∀ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i)
      ∂Measure.pi μ ≠ ∞ := fun i ↦
    ((lintegral_evariance_update_le_eLpNorm_sq μ hf hL i).trans_lt htop.lt_top).ne
  have hmeas : ∀ i, Measurable (fun x ↦ evariance (fun y ↦ f (Function.update x i y)) (μ i)) :=
    fun i ↦ TauCeti.Probability.measurable_evariance_update μ i hf
  have hsum_ne_top :
      (∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hfin i).lt_top).ne
  have htoReal := ENNReal.toReal_mono hsum_ne_top hes
  rw [ENNReal.toReal_sum fun i _ ↦ hfin i] at htoReal
  refine htoReal.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (integral_toReal (hmeas i).aemeasurable (ae_lt_top (hmeas i) (hfin i))).symm

/-- **Extended-real Efron–Stein bounded-differences variance chain** in `ℝ≥0∞`. -/
theorem evariance_le_sum_efronStein_boundedDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    evariance f (Measure.pi μ) ≤
        ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ ∧
      ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
  refine ⟨TauCeti.Probability.efronStein μ hf (hbd.memLp μ hf 2), ?_⟩
  calc
    ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ
        ≤ ∑ i, ∫⁻ _ : ∀ j, α j, ENNReal.ofReal ((c i / 2) ^ 2) ∂Measure.pi μ := by
          refine Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ ?_
          have hsm : Measurable (fun y : α i ↦ f (Function.update x i y)) :=
            hf.comp (measurable_update x)
          have hslice_lp : MemLp (fun y : α i ↦ f (Function.update x i y)) 2 (μ i) :=
            MemLp.of_bound hsm.aestronglyMeasurable ((∑ j, c j) + |f x|) (ae_of_all _ fun y ↦ by
              simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x (Function.update x i y))
          rw [← ofReal_variance hslice_lp]
          exact ENNReal.ofReal_le_ofReal (variance_le_sq_of_abs_sub_le (μ i) hsm.aemeasurable
            fun y y' ↦ (hasBoundedDifferences_iff.mp hbd) i _ _ fun j hj ↦ by
              simp [Function.update_of_ne hj])
    _ = ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
        simp only [lintegral_const, measure_univ, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Two-step Efron–Stein bounded-differences jackknife variance chain**: explicitly factors
`Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2` through the sum of expected conditional
coordinate variances. -/
theorem efronStein_jackknife_boundedDiff_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi μ] ≤
        ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ ∧
      ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ ≤
        (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
  refine ⟨efronStein_jackknife_variance_le μ hf (hbd.memLp μ hf 2), ?_⟩
  have hpt (i : ι) (x : ∀ j, α j) : Var[fun y ↦ f (Function.update x i y); μ i] ≤ (c i / 2) ^ 2 :=
    variance_le_sq_of_abs_sub_le (μ i) (hf.comp (measurable_update x)).aemeasurable
      fun y y' ↦ (hasBoundedDifferences_iff.mp hbd) i _ _ fun j hj ↦ by
        simp [Function.update_of_ne hj]
  have hint_var (i : ι) :
      Integrable (fun x ↦ Var[fun y ↦ f (Function.update x i y); μ i]) (Measure.pi μ) :=
    (integrable_const ((c i / 2) ^ 2)).mono'
      (TauCeti.Probability.measurable_evariance_update μ i hf).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]; exact hpt i x)
  calc
    ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ
        ≤ ∑ i, ∫ _ : ∀ j, α j, (c i / 2) ^ 2 ∂Measure.pi μ :=
          Finset.sum_le_sum fun i _ ↦ integral_mono (hint_var i) (integrable_const _) (hpt i)
    _ = (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Efron–Stein bounded-differences variance inequality**:
`Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2` deduced through the Efron–Stein jackknife
variance chain. -/
theorem efronStein_boundedDiff_variance_le {ι : Type*} [Fintype ι] {α : ι → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi μ] ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
  classical
  exact (efronStein_jackknife_boundedDiff_chain μ hf hbd).1.trans
    (efronStein_jackknife_boundedDiff_chain μ hf hbd).2

/-- **Bernoulli-refined Efron–Stein variance inequality**: on a finite heterogeneous product of
Bernoulli distributions `bernoulliMeasure a b (p i)`, any measurable bounded-differences
observable `f` satisfies `Var[f; Measure.pi (fun i ↦ bernoulliMeasure a b (p i))] ≤
∑ i, p i * (1 - p i) * c i ^ 2`. -/
theorem efronStein_bernoulli_boundedDiff_variance_le {ι β : Type*} [Fintype ι]
    [MeasurableSpace β] [MeasurableSingletonClass β] (a b : β) (p : ι → unitInterval)
    {f : (ι → β) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi (fun i ↦ bernoulliMeasure a b (p i))] ≤
      ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2 := by
  classical
  let μ : ∀ _ : ι, Measure β := fun i ↦ bernoulliMeasure a b (p i)
  refine (efronStein_jackknife_variance_le μ hf (hbd.memLp μ hf 2)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpt (x : ι → β) :
      Var[fun y ↦ f (Function.update x i y); μ i] ≤ (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2 := by
    rw [variance_bernoulliMeasure_eq a b (p i) (fun y ↦ f (Function.update x i y))]
    have hosc : |f (Function.update x i a) - f (Function.update x i b)| ≤ c i :=
      (hasBoundedDifferences_iff.mp hbd) i _ _ fun j hj ↦ by simp [Function.update_of_ne hj]
    have hsq : (f (Function.update x i a) - f (Function.update x i b)) ^ 2 ≤ c i ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hosc 2
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (p i).2.1 (sub_nonneg.mpr (p i).2.2))
  have hint_var :
      Integrable (fun x ↦ Var[fun y ↦ f (Function.update x i y); μ i]) (Measure.pi μ) :=
    (integrable_const ((p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2)).mono'
      (TauCeti.Probability.measurable_evariance_update μ i hf).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]; exact hpt x)
  exact (integral_mono hint_var (integrable_const _) hpt).trans_eq (by simp)

/-- **Sharp variance-to-Kearns–Saul-to-Hoeffding comparison**: for every `p ∈ (0, 1)`,
`p * (1 - p) ≤ 2 * kearnsSaulConst p` and `2 * kearnsSaulConst p ≤ 1 / 4`. -/
theorem bernoulli_variance_factor_le_kearnsSaul {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (1 - p) ≤ 2 * kearnsSaulConst p ∧ 2 * kearnsSaulConst p ≤ 1 / 4 := by
  refine ⟨?_, by linarith [kearnsSaulConst_le_one_div_eight hp]⟩
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), kearnsSaulRatio p s ≤ kearnsSaulConst p := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs)]
    exact bernoulliCenteredCgf_le_kearnsSaul hp s
  linarith [le_of_tendsto (tendsto_kearnsSaulRatio_nhdsGT_zero hp) hbound]

/-- **Three-level Bernoulli variance comparison chain**: for `p i ∈ (0, 1)`,
`Var[f] ≤ ∑ i, p i * (1 - p i) * c i ^ 2 ≤ 2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2`
and `2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2 ≤ (1 / 4) * ∑ i, c i ^ 2`. -/
theorem efronStein_bernoulli_kearnsSaul_hoeffding_chain {ι β : Type*} [Fintype ι]
    [MeasurableSpace β] [MeasurableSingletonClass β] (a b : β) {p : ι → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ} (hf : Measurable f)
    {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi (fun i ↦ bernoulliMeasure a b (p i))] ≤
        ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2 ∧
      ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2 ≤
        2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2 ∧
      2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2 ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
  refine ⟨efronStein_bernoulli_boundedDiff_variance_le a b p hf hbd, ?_, ?_⟩
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (bernoulli_variance_factor_le_kearnsSaul (hp i)).1
      (sq_nonneg _)).trans_eq (by ring)
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (bernoulli_variance_factor_le_kearnsSaul (hp i)).2 (sq_nonneg _))

end EfronSteinVariance

/-! ### 3. Matrix Sub-Gaussian Spectral-Norm $\varepsilon$-Net & Hermitian Polarization Bridges -/

section MatrixSubGaussian

private noncomputable def rawMatOpNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : m → n → 𝕜) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)
    (Matrix.of M))‖

private lemma continuous_rawMatOpNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : Continuous (rawMatOpNorm (𝕜 := 𝕜) (m := m) (n := n)) :=
  (LinearMap.continuous_of_finiteDimensional
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).toLinearMap)).norm

private lemma aemeasurable_l2_opNorm {Ω 𝕜 m n : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω} {A : Ω → Matrix m n 𝕜}
    (hA : ∀ i j, AEMeasurable (fun ω ↦ A ω i j) μ) : AEMeasurable (fun ω ↦ ‖A ω‖) μ :=
  (continuous_rawMatOpNorm.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hA i j)).congr
    (ae_of_all μ fun ω ↦ (Matrix.l2_opNorm_def (A ω)).symm)

private lemma measureReal_le_of_aemeasurable_gt_chain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ)
    {thr : ℝ → ℝ} (hmono : StrictMono thr) (hcont : Continuous thr) {t : ℝ} (ht : 0 ≤ t)
    (hgt : ∀ s : ℝ, 0 ≤ s → μ.real {ω | thr s < f ω} ≤ 2 * Real.exp (-(s ^ 2))) :
    μ.real {ω | thr t ≤ f ω} ≤ 2 * Real.exp (-(t ^ 2)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (measureReal_mono (Set.subset_univ _)
    (measure_ne_top μ _)).trans_eq probReal_univ |>.trans
      (by norm_num)
  · let u : ℕ → ℝ := fun k ↦ t - t / ((k : ℝ) + 2)
    let S : ℕ → Set Ω := fun k ↦ {ω | thr (u k) < f ω}
    have hu_nonneg (k : ℕ) : 0 ≤ u k := by
      have := div_le_div_of_nonneg_left ht_pos.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
      dsimp only [u]; linarith
    have hu_lt (k : ℕ) : u k < t := by
      have : 0 < t / ((k : ℝ) + 2) := div_pos ht_pos (by positivity); dsimp only [u]; linarith
    have hu_mono : Monotone u := fun k₁ k₂ hk ↦ by
      have hk' : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.mpr hk
      have := div_le_div_of_nonneg_left ht_pos.le (by positivity)
        (by linarith : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2)
      dsimp only [u]; linarith
    have hu_tend : Tendsto u atTop (𝓝 t) := by
      simpa [u] using (tendsto_const_nhds (x := t)).sub ((tendsto_const_nhds (x := t)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hInter : (⋂ k : ℕ, S k) = {ω | thr t ≤ f ω} := by
      ext ω; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ le_of_tendsto_of_tendsto' ((hcont.tendsto t).comp hu_tend)
          tendsto_const_nhds fun k ↦ (h k).le, fun h k ↦ lt_of_lt_of_le (hmono (hu_lt k)) h⟩
    have hmeas_tend : Tendsto (fun k : ℕ ↦ μ.real (S k)) atTop (𝓝 (μ.real (⋂ k : ℕ, S k))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun _ ↦ hf.nullMeasurable measurableSet_Ioi)
          (fun _ _ hk _ hω ↦ lt_of_le_of_lt (hmono.monotone (hu_mono hk)) hω)
          ⟨0, measure_ne_top μ _⟩)
    have hrhs_tend :
        Tendsto (fun k : ℕ ↦ 2 * Real.exp (-(u k ^ 2))) atTop (𝓝 (2 * Real.exp (-(t ^ 2)))) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp ((hu_tend.pow 2).neg))
    rw [← hInter]
    exact le_of_tendsto_of_tendsto' hmeas_tend hrhs_tend fun k ↦ hgt (u k) (hu_nonneg k)

/-- **Closed-threshold matrix sub-Gaussian spectral-norm $\varepsilon$-net bound**: bridges
`TauCeti.Probability.Moments.SubGaussian.Matrix.iIndepFun.measureReal_matrix_l2_opNorm_gt_le` to
the closed deviation event `8 * K * (√|m| + √|n| + t) ≤ ‖A ω‖` for positive proxy `K > 0`. -/
theorem matrixSubGaussian_opNorm_epsilonNet_le {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix m n ℝ} (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    {K : ℝ≥0} (hK : 0 < K) (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) ≤
        ‖A ω‖} ≤ 2 * Real.exp (-(t ^ 2)) := by
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  exact measureReal_le_of_aemeasurable_gt_chain
    (aemeasurable_l2_opNorm fun i j ↦ (hA i j).aemeasurable)
    (fun s₁ s₂ h ↦ by gcongr) (by fun_prop) ht
    fun s hs ↦ hindep.measureReal_matrix_l2_opNorm_gt_le hA hs

/-- **Mean-shifted matrix sub-Gaussian spectral-norm deviation bound**: covers both `‖A ω - B‖`
and `|‖A ω‖ - ‖B‖|`. -/
theorem matrixSubGaussian_opNorm_sub_epsilonNet_le {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix m n ℝ} (B : Matrix m n ℝ)
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    {K : ℝ≥0} (hK : 0 < K)
    (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j - B i j) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) ≤
        ‖A ω - B‖} ≤ 2 * Real.exp (-(t ^ 2)) ∧
      μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) ≤
          |‖A ω‖ - ‖B‖|} ≤ 2 * Real.exp (-(t ^ 2)) := by
  have hindep_sub : iIndepFun (fun p : m × n ↦ fun ω ↦ (A ω - B) p.1 p.2) μ :=
    hindep.comp (fun p x ↦ x - B p.1 p.2) fun _ ↦ measurable_id.sub_const _
  have h1 := matrixSubGaussian_opNorm_epsilonNet_le (A := fun ω ↦ A ω - B) hindep_sub hK hA ht
  refine ⟨h1, le_trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)) h1⟩
  exact le_trans hω (abs_norm_sub_norm_le (A ω) B)

end MatrixSubGaussian

section QuadraticFormPolarization

private lemma rclike_symm_opNorm_le_of_quadForm_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ x : E, ‖inner 𝕜 x (T x)‖ ≤ M * ‖x‖ ^ 2) : ‖T‖ ≤ M := by
  have hpol_re (x y : E) : 4 * RCLike.re (inner 𝕜 y (T x)) =
      RCLike.re (inner 𝕜 (x + y) (T (x + y))) - RCLike.re (inner 𝕜 (x - y) (T (x - y))) := by
    have hsymm : inner 𝕜 x (T y) = starRingEnd 𝕜 (inner 𝕜 y (T x)) := by
      rw [← hT.apply_clm x y, inner_conj_symm]
    have hdiff : inner 𝕜 (x + y) (T (x + y)) - inner 𝕜 (x - y) (T (x - y)) =
        2 * (inner 𝕜 y (T x) + starRingEnd 𝕜 (inner 𝕜 y (T x))) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [hsymm]; ring
    rw [RCLike.add_conj] at hdiff
    have hre := congrArg RCLike.re hdiff
    rw [map_sub, ← mul_assoc, show (2 : 𝕜) * 2 = ((4 : ℝ) : 𝕜) by push_cast; ring,
      ← RCLike.ofReal_mul, RCLike.ofReal_re] at hre
    linarith
  have hunit_re {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      |RCLike.re (inner 𝕜 v (T u))| ≤ M := by
    have h4 : 4 * |RCLike.re (inner 𝕜 v (T u))| ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := by
      calc
        4 * |RCLike.re (inner 𝕜 v (T u))| = |4 * RCLike.re (inner 𝕜 v (T u))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |RCLike.re (inner 𝕜 (u + v) (T (u + v))) -
            RCLike.re (inner 𝕜 (u - v) (T (u - v)))| := by rw [hpol_re u v]
        _ ≤ ‖inner 𝕜 (u + v) (T (u + v))‖ + ‖inner 𝕜 (u - v) (T (u - v))‖ :=
          (abs_sub _ _).trans (add_le_add (RCLike.abs_re_le_norm _) (RCLike.abs_re_le_norm _))
        _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad (u + v)) (hquad (u - v))
    have hpara := parallelogram_law_with_norm 𝕜 u v
    have hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (1 - ‖u‖), sq_nonneg (1 - ‖v‖), norm_nonneg u, norm_nonneg v]
    linarith [show 4 * |RCLike.re (inner 𝕜 v (T u))| ≤ 4 * M by nlinarith]
  have hunit_bilin {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖inner 𝕜 v (T u)‖ ≤ M := by
    by_cases hz : inner 𝕜 v (T u) = 0
    · simpa [hz] using hM
    · let z : 𝕜 := inner 𝕜 v (T u); let c : 𝕜 := z / (‖z‖ : 𝕜)
      have hcv : ‖c • v‖ ≤ 1 := by
        rw [norm_smul, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz), one_mul]; exact hv
      have hrot : inner 𝕜 (c • v) (T u) = (‖z‖ : 𝕜) := by
        rw [inner_smul_left]; dsimp only [c, z]
        rw [map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd 𝕜 _) _,
          RCLike.mul_conj]
        have hnz : (‖inner 𝕜 v (T u)‖ : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
      have hle := hunit_re hu hcv
      rwa [hrot, RCLike.ofReal_re, abs_of_nonneg (norm_nonneg z)] at hle
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x ↦ ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr fun hx ↦ hTx (by simp [hx])
    have hTxnorm : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x; let v : E := ((‖T x‖⁻¹ : ℝ) : 𝕜) • T x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hxnorm.le),
        inv_mul_cancel₀ hxnorm.ne']
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hTxnorm.le),
        inv_mul_cancel₀ hTxnorm.ne']
    have hbilin := hunit_bilin hu.le hv.le
    have hval : inner 𝕜 v (T u) = ((‖T x‖ / ‖x‖ : ℝ) : 𝕜) := by
      dsimp only [u, v]
      rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.conj_ofReal]
      have hxC : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hxnorm.ne'
      have hTxC : (‖T x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hTxnorm.ne'
      push_cast; field_simp [hxC, hTxC]
    rwa [hval, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hTxnorm.le hxnorm.le),
      div_le_iff₀ hxnorm] at hbilin

/-- **Real symmetric polarization operator-norm bound**: if `A : Matrix n n ℝ` is symmetric and
`|⟪x, A x⟫| ≤ M ‖x‖ ^ 2` for all `x : EuclideanSpace ℝ n`, then `‖A‖ ≤ M`. -/
theorem symmMatrix_opNorm_le_of_quadForm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : EuclideanSpace ℝ n, |inner ℝ x (Matrix.toEuclideanLin A x)| ≤ M * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  exact rclike_symm_opNorm_le_of_quadForm_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)) hM fun x ↦ by
      change ‖inner ℝ x (Matrix.toEuclideanLin A x)‖ ≤ M * ‖x‖ ^ 2
      simpa only [Real.norm_eq_abs] using hquad x

/-- **Complex Hermitian polarization operator-norm bound**: if `A : Matrix n n ℂ` is Hermitian and
`‖⟪x, A x⟫‖ ≤ M ‖x‖ ^ 2` for all `x : EuclideanSpace ℂ n`, then `‖A‖ ≤ M`. -/
theorem hermitianMatrix_opNorm_le_of_quadForm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : EuclideanSpace ℂ n, ‖inner ℂ x (Matrix.toEuclideanLin A x)‖ ≤ M * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  exact rclike_symm_opNorm_le_of_quadForm_le (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hM hquad

private lemma inner_self_sub_norm_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) {η : ℝ} {x u : E}
    (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hxu : ‖x - u‖ ≤ η) :
    ‖inner 𝕜 x (T x) - inner 𝕜 u (T u)‖ ≤ 2 * η * ‖T‖ := by
  have hdecomp : inner 𝕜 x (T x) - inner 𝕜 u (T u) =
      inner 𝕜 (x - u) (T x) + inner 𝕜 u (T (x - u)) := by
    simp only [inner_sub_left, inner_sub_right, map_sub]; ring
  rw [hdecomp]
  calc
    ‖inner 𝕜 (x - u) (T x) + inner 𝕜 u (T (x - u))‖
        ≤ ‖x - u‖ * ‖T x‖ + ‖u‖ * ‖T (x - u)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ η * ‖T‖ + 1 * (‖T‖ * η) := add_le_add
        (mul_le_mul hxu ((T.le_opNorm x).trans (mul_le_of_le_one_right T.opNorm_nonneg hx))
          (norm_nonneg _) (hxu.trans' (norm_nonneg _)))
        (mul_le_mul hu ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxu T.opNorm_nonneg))
          (norm_nonneg _) zero_le_one)
    _ = 2 * η * ‖T‖ := by ring

private lemma quadForm_le_of_unit_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) {B : ℝ}
    (hunit : ∀ x : E, ‖x‖ = 1 → ‖inner 𝕜 x (T x)‖ ≤ B) (x : E) :
    ‖inner 𝕜 x (T x)‖ ≤ B * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have hx_eq : x = ((‖x‖ : ℝ) : 𝕜) • u := by
      dsimp only [u]; rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
        RCLike.ofReal_one, one_smul]
    have hscal : ‖inner 𝕜 x (T x)‖ = ‖x‖ ^ 2 * ‖inner 𝕜 u (T u)‖ := by
      nth_rw 1 [hx_eq]; nth_rw 2 [hx_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg hxpos.le]; ring
    rw [hscal, mul_comm B (‖x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hunit u hu) (sq_nonneg _)

private lemma rclike_symm_opNorm_le_of_isCover_sphere {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Set (EuclideanSpace 𝕜 n)} {M : ℝ} (hM0 : 0 ≤ M) (hN : N ⊆ Metric.closedBall 0 1)
    (hM : ∀ u ∈ N, ‖inner 𝕜 u (Matrix.toEuclideanLin A u)‖ ≤ M)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1) N) :
    ‖A‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := by
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hηreal : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
  have hden : 0 < 1 - 2 * (η : ℝ) := by linarith
  have hunit :
      ∀ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 → ‖inner 𝕜 x (T x)‖ ≤ M + 2 * (η : ℝ) * ‖T‖ := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hx)
    have herr := inner_self_sub_norm_le T hx.le (mem_closedBall_zero_iff.mp (hN hu)) hxu
    have hMu : ‖inner 𝕜 u (T u)‖ ≤ M := hM u hu
    have htri := abs_norm_sub_norm_le (inner 𝕜 x (T x)) (inner 𝕜 u (T u))
    linarith [(abs_le.mp htri).2]
  have hnorm : ‖A‖ ≤ M + 2 * (η : ℝ) * ‖A‖ := by
    have hT : ‖T‖ ≤ M + 2 * (η : ℝ) * ‖T‖ :=
      rclike_symm_opNorm_le_of_quadForm_le (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
        (by positivity) (quadForm_le_of_unit_le T hunit)
    rwa [Matrix.l2_opNorm_def A]
  have hsolve : (1 - 2 * (η : ℝ)) * ‖A‖ ≤ M := by linarith
  calc
    ‖A‖ = (1 - 2 * (η : ℝ))⁻¹ * ((1 - 2 * (η : ℝ)) * ‖A‖) := by field_simp [hden.ne']
    _ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := mul_le_mul_of_nonneg_left hsolve (inv_nonneg.mpr hden.le)

/-- **Single-sphere $\varepsilon$-net reduction for real symmetric matrices**: if `N` is an
`η`-net on the unit sphere of `EuclideanSpace ℝ n` (`η < 1 / 2`) contained in the closed unit
ball, and `|⟪u, A u⟫| ≤ M` for all `u ∈ N`, then `‖A‖ ≤ (1 - 2 * η)⁻¹ * M`. -/
theorem symmMatrix_opNorm_le_of_isCover_sphere {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Set (EuclideanSpace ℝ n)} {M : ℝ} (hM0 : 0 ≤ M) (hN : N ⊆ Metric.closedBall 0 1)
    (hM : ∀ u ∈ N, |inner ℝ u (Matrix.toEuclideanLin A u)| ≤ M)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ n) 1) N) :
    ‖A‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M :=
  rclike_symm_opNorm_le_of_isCover_sphere (Matrix.isHermitian_iff_isSymm.mpr hA) hη hM0 hN
    (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hM u hu) hcover

/-- **Single-sphere $\varepsilon$-net reduction for complex Hermitian matrices**: if `N` is an
`η`-net on the unit sphere of `EuclideanSpace ℂ n` (`η < 1 / 2`) contained in the closed unit
ball, and `‖⟪u, A u⟫‖ ≤ M` for all `u ∈ N`, then `‖A‖ ≤ (1 - 2 * η)⁻¹ * M`. -/
theorem hermitianMatrix_opNorm_le_of_isCover_sphere {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Set (EuclideanSpace ℂ n)} {M : ℝ} (hM0 : 0 ≤ M) (hN : N ⊆ Metric.closedBall 0 1)
    (hM : ∀ u ∈ N, ‖inner ℂ u (Matrix.toEuclideanLin A u)‖ ≤ M)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℂ n) 1) N) :
    ‖A‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M :=
  rclike_symm_opNorm_le_of_isCover_sphere hA hη hM0 hN hM hcover

end QuadraticFormPolarization

section ProbabilisticSymmHermitian

private lemma inner_toEuclideanLin_single {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (i j : n) :
    inner 𝕜 (EuclideanSpace.single i (1 : 𝕜))
        (Matrix.toEuclideanLin A (EuclideanSpace.single j (1 : 𝕜))) = A i j := by
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toLpLin_apply,
    Matrix.mulVec_single, PiLp.ofLp_single, MulOpposite.op_one, one_smul]; rfl

private lemma inner_toEuclideanLin_single_add {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (i j : n) (c : 𝕜) :
    inner 𝕜 (EuclideanSpace.single i (1 : 𝕜) + c • EuclideanSpace.single j (1 : 𝕜))
        (Matrix.toEuclideanLin A
          (EuclideanSpace.single i (1 : 𝕜) + c • EuclideanSpace.single j (1 : 𝕜))) =
      A i i + c * A i j + starRingEnd 𝕜 c * A j i + (starRingEnd 𝕜 c * c) * A j j := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_toEuclideanLin_single]; ring

private lemma norm_unit_pair {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {i j : n}
    (hij : i ≠ j) (c : 𝕜) (hc : ‖c‖ = 1) :
    ‖((1 / Real.sqrt 2 : ℝ) : 𝕜) •
        (EuclideanSpace.single i (1 : 𝕜) + c • EuclideanSpace.single j (1 : 𝕜))‖ = 1 := by
  let e₁ := EuclideanSpace.single i (1 : 𝕜); let e₂ := EuclideanSpace.single j (1 : 𝕜)
  have hperp : inner 𝕜 e₁ (c • e₂) = 0 := by
    simp [e₁, e₂, inner_smul_right, EuclideanSpace.inner_single_left, hij]
  have hsq : ‖e₁ + c • e₂‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := 𝕜) e₁ (c • e₂), hperp]; simp [e₁, e₂, norm_smul, hc]; norm_num
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    show ‖e₁ + c • e₂‖ = Real.sqrt 2 from (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (congrArg Real.sqrt hsq)]
  field_simp [Real.sqrt_ne_zero'.mpr two_pos]

private lemma inv_sqrt_two_mul_self : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt two_pos.le]

private lemma aemeasurable_symmMatrix_entries {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {μ : Measure Ω} {A : Ω → Matrix n n ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    {K : ℝ≥0}
    (hquad : ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ inner ℝ u (Matrix.toEuclideanLin (A ω) u)) (K ^ 2) μ) :
    ∀ i j, AEMeasurable (fun ω ↦ A ω i j) μ := by
  have hdiag (i : n) : AEMeasurable (fun ω ↦ A ω i i) μ := by
    simpa only [inner_toEuclideanLin_single] using
      (hquad _ (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1)).aemeasurable
  intro i j; by_cases hij : i = j
  · subst hij; exact hdiag i
  · let u : EuclideanSpace ℝ n := (1 / Real.sqrt 2 : ℝ) •
      (EuclideanSpace.single i (1 : ℝ) + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ))
    have hm := (hquad u (norm_unit_pair (𝕜 := ℝ) hij 1 (by simp))).aemeasurable
    have heq (ω : Ω) : inner ℝ u (Matrix.toEuclideanLin (A ω) u) =
        (1 / 2 : ℝ) * (A ω i i + 2 * A ω i j + A ω j j) := by
      dsimp only [u]; rw [map_smul, inner_smul_left, inner_smul_right,
        inner_toEuclideanLin_single_add (A ω) i j 1, (hSymm ω).apply j i]
      simp only [conj_trivial, one_mul, mul_one]; rw [← mul_assoc, inv_sqrt_two_mul_self]; ring
    have hm' : AEMeasurable (fun ω ↦ A ω i i + 2 * A ω i j + A ω j j) μ :=
      (hm.const_mul 2).congr (ae_of_all μ fun ω ↦ by dsimp only; rw [heq ω]; ring)
    exact (((hm'.sub (hdiag j)).sub (hdiag i)).const_mul (1 / 2 : ℝ)).congr
      (ae_of_all μ fun ω ↦ by simp only [Pi.sub_apply]; ring)

private lemma aemeasurable_hermitianMatrix_entries {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {μ : Measure Ω} {A : Ω → Matrix n n ℂ} (hHerm : ∀ ω, (A ω).IsHermitian)
    {K : ℝ≥0}
    (hquad : ∀ u : EuclideanSpace ℂ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)))
        (K ^ 2) μ) :
    ∀ i j, AEMeasurable (fun ω ↦ A ω i j) μ := by
  have hdiag_re (i : n) : AEMeasurable (fun ω ↦ (A ω i i).re) μ := by
    simpa only [inner_toEuclideanLin_single, RCLike.re_to_complex] using
      (hquad _ (by simp : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1)).aemeasurable
  have hre (i j : n) : AEMeasurable (fun ω ↦ (A ω i j).re) μ := by
    by_cases hij : i = j
    · subst hij; exact hdiag_re i
    · let u : EuclideanSpace ℂ n := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single i (1 : ℂ) + (1 : ℂ) • EuclideanSpace.single j (1 : ℂ))
      have hm := (hquad u (norm_unit_pair (𝕜 := ℂ) hij 1 (by simp))).aemeasurable
      have heq (ω : Ω) : RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)) =
          (1 / 2 : ℝ) * ((A ω i i).re + 2 * (A ω i j).re + (A ω j j).re) := by
        dsimp only [u]; rw [map_smul, inner_smul_left, inner_smul_right,
          inner_toEuclideanLin_single_add (A ω) i j (1 : ℂ)]
        have hji : (A ω j i).re = (A ω i j).re := by
          simpa using (congrArg Complex.re ((hHerm ω).apply j i)).symm
        simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, map_one, one_mul, mul_one, hji]
        rw [← mul_assoc, inv_sqrt_two_mul_self]; ring
      have hm' : AEMeasurable (fun ω ↦ (A ω i i).re + 2 * (A ω i j).re + (A ω j j).re) μ :=
        (hm.const_mul 2).congr (ae_of_all μ fun ω ↦ by dsimp only; rw [heq ω]; ring)
      exact (((hm'.sub (hdiag_re j)).sub (hdiag_re i)).const_mul (1 / 2 : ℝ)).congr
        (ae_of_all μ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have him (i j : n) : AEMeasurable (fun ω ↦ (A ω i j).im) μ := by
    by_cases hij : i = j
    · subst hij; exact aemeasurable_const.congr (ae_of_all μ fun ω ↦ by
        simpa using congrArg Complex.im (Matrix.IsHermitian.coe_re_apply_self (hHerm ω) i))
    · let u : EuclideanSpace ℂ n := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single i (1 : ℂ) + Complex.I • EuclideanSpace.single j (1 : ℂ))
      have hm := (hquad u (norm_unit_pair (𝕜 := ℂ) hij Complex.I Complex.norm_I)).aemeasurable
      have heq (ω : Ω) : RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)) =
          (1 / 2 : ℝ) * ((A ω i i).re - 2 * (A ω i j).im + (A ω j j).re) := by
        dsimp only [u]; rw [map_smul, inner_smul_left, inner_smul_right,
          inner_toEuclideanLin_single_add (A ω) i j Complex.I]
        have hji : (A ω j i).im = -(A ω i j).im := by
          simpa using (congrArg Complex.im ((hHerm ω).apply j i)).symm
        rw [show starRingEnd ℂ Complex.I * Complex.I = 1 by simp, Complex.conj_I]
        simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, neg_zero, one_mul, hji]
        rw [← mul_assoc, inv_sqrt_two_mul_self]; ring
      have hm' : AEMeasurable (fun ω ↦ (A ω i i).re - 2 * (A ω i j).im + (A ω j j).re) μ :=
        (hm.const_mul 2).congr (ae_of_all μ fun ω ↦ by dsimp only; rw [heq ω]; ring)
      exact (((hm'.sub (hdiag_re j)).sub (hdiag_re i)).const_mul (-1 / 2 : ℝ)).congr
        (ae_of_all μ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  intro i j
  exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hre i j)).add
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable (him i j)).mul_const
      Complex.I)).congr (ae_of_all μ fun ω ↦ Complex.re_add_im (A ω i j))

private lemma card_quarterNet_exp_le {k d : ℕ} {Ncard : ℝ} {t : ℝ} (hk : k ≤ 2) (ht : 0 ≤ t)
    (hc : Ncard ≤ 9 ^ (k * d)) :
    Ncard * Real.exp (-(8 * (Real.sqrt d + t) ^ 2)) ≤ Real.exp (-(t ^ 2)) := by
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
  have hpow : (9 : ℝ) ^ (k * d) ≤ Real.exp (3 * (k * d : ℕ)) :=
    (pow_le_pow_left₀ (by norm_num) h9 _).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have hkd : (3 * (k * d : ℕ) : ℝ) ≤ 6 * (d : ℝ) := by
    push_cast; have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsq : (d : ℝ) + t ^ 2 ≤ (Real.sqrt d + t) ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) ht]
  calc
    Ncard * Real.exp (-(8 * (Real.sqrt d + t) ^ 2))
        ≤ Real.exp (3 * (k * d : ℕ)) * Real.exp (-(8 * (Real.sqrt d + t) ^ 2)) := by
          gcongr; exact hc.trans hpow
    _ = Real.exp (3 * (k * d : ℕ) - 8 * (Real.sqrt d + t) ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(t ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

private lemma abs_hasSubgaussianMGF_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ≥0} (hK : (0 : ℝ) < K) (hX : HasSubgaussianMGF X (K ^ 2) μ)
    {s : ℝ} (hs : 0 ≤ s) : μ.real {ω | 4 * (K : ℝ) * s ≤ |X ω|} ≤ 2 * Real.exp (-(8 * s ^ 2)) := by
  have hexp : Real.exp (-(4 * (K : ℝ) * s) ^ 2 / (2 * ((K ^ 2 : ℝ≥0) : ℝ))) =
      Real.exp (-(8 * s ^ 2)) := by congr 1; rw [NNReal.coe_pow]; field_simp [hK.ne']; ring
  have hpos := hX.measure_ge_le (by positivity : 0 ≤ 4 * (K : ℝ) * s)
  have hneg := hX.neg.measure_ge_le (by positivity : 0 ≤ 4 * (K : ℝ) * s)
  rw [hexp] at hpos hneg
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hpos hneg).trans_eq (by ring))

private lemma rclike_quadForm_subGaussian_opNorm_le {Ω 𝕜 n : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix n n 𝕜} (hHerm : ∀ ω, (A ω).IsHermitian) {k : ℕ} (hk : k ≤ 2)
    (hfin : Module.finrank ℝ (EuclideanSpace 𝕜 n) = k * Fintype.card n) {K : ℝ≥0}
    (hquad : ∀ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)))
        (K ^ 2) μ)
    (hnet : ∀ (ω : Ω) {N : Set (EuclideanSpace 𝕜 n)} {M : ℝ}, 0 ≤ M →
      N ⊆ Metric.closedBall 0 1 →
      (∀ u ∈ N, ‖inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)‖ ≤ M) →
      Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1) N → ‖A ω‖ ≤ 2 * M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  obtain ⟨N, hNs, hNcover, hNc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace 𝕜 n) (η := (1 / 4 : ℝ≥0))
      (by norm_num)
  have hnorm_eq (ω : Ω) (u : EuclideanSpace 𝕜 n) :
      ‖inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)‖ =
        |RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u))| := by
    have him : RCLike.im (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)) = 0 :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hHerm ω)).im_inner_self_apply u
    rw [← RCLike.re_add_im (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)), him,
      RCLike.ofReal_zero, zero_mul, add_zero, RCLike.norm_ofReal, RCLike.ofReal_re]
  by_cases hK : K = 0
  · subst hK
    have hzero_all :
        ∀ᵐ ω ∂μ, ∀ u ∈ N, RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u)) = 0 :=
      (Filter.eventually_all_finset N).2 fun u hu ↦ by
        have hq := hquad u (mem_sphere_zero_iff_norm.mp (hNs hu))
        rw [zero_pow two_ne_zero] at hq
        exact hq.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {ω | (0 : ℝ) < ‖A ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hzero_all] with ω hω
      have hnorm := hnet ω le_rfl (hNs.trans Metric.sphere_subset_closedBall)
        (fun u hu ↦ by rw [hnorm_eq ω u]; simp [hω u hu]) hNcover
      exact not_lt.mpr (by linarith)
    simp only [NNReal.coe_zero, mul_zero, zero_mul, Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
  let s : ℝ := Real.sqrt (Fintype.card n) + t
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hNc' : (N.card : ℝ) ≤ 9 ^ (k * Fintype.card n) := by
    rw [hfin] at hNc; norm_num at hNc; exact hNc
  have hbad : {ω | 8 * (K : ℝ) * s < ‖A ω‖} ⊆ ⋃ u ∈ N,
      {ω | 4 * (K : ℝ) * s ≤ |RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u))|} := by
    intro ω hω; change 8 * (K : ℝ) * s < ‖A ω‖ at hω; by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hb := hnet ω (by positivity : 0 ≤ 4 * (K : ℝ) * s)
      (hNs.trans Metric.sphere_subset_closedBall)
      (fun u hu ↦ by rw [hnorm_eq ω u]; exact (hcon u hu).le) hNcover
    linarith
  calc
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) < ‖A ω‖}
        ≤ μ.real (⋃ u ∈ N,
            {ω | 4 * (K : ℝ) * s ≤ |RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u))|}) :=
          measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N,
        μ.real {ω | 4 * (K : ℝ) * s ≤ |RCLike.re (inner 𝕜 u (Matrix.toEuclideanLin (A ω) u))|} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ N, 2 * Real.exp (-(8 * s ^ 2)) := Finset.sum_le_sum fun u hu ↦
          abs_hasSubgaussianMGF_tail hKpos (hquad u (mem_sphere_zero_iff_norm.mp (hNs hu))) hs
    _ = 2 * ((N.card : ℝ) * Real.exp (-(8 * s ^ 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * Real.exp (-(t ^ 2)) :=
          mul_le_mul_of_nonneg_left (card_quarterNet_exp_le hk ht hNc') two_pos.le

/-- **Real symmetric quadratic-form sub-Gaussian spectral-norm tail bound (`<`)**: if `A ω` is
real symmetric and every unit quadratic form `⟪u, A ω u⟫` has `HasSubgaussianMGF` with proxy
`K ^ 2`, then `μ.real {ω | 8 * K * (√(card n) + t) < ‖A ω‖} ≤ 2 * exp (-(t ^ 2))` for `t ≥ 0`. -/
theorem symmMatrix_quadForm_subGaussian_opNorm_le {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix n n ℝ} (hSymm : ∀ ω, (A ω).IsSymm) {K : ℝ≥0}
    (hquad : ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ inner ℝ u (Matrix.toEuclideanLin (A ω) u)) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) :=
  rclike_quadForm_subGaussian_opNorm_le (fun ω ↦ Matrix.isHermitian_iff_isSymm.mpr (hSymm ω))
    (k := 1) (by norm_num) (by simp [finrank_euclideanSpace])
    (fun u hu ↦ by simpa only [RCLike.re_to_real] using hquad u hu)
    (fun ω {_ _} hM0 hN hM hcover ↦ by
      have hb := symmMatrix_opNorm_le_of_isCover_sphere (hSymm ω) (η := (1 / 4 : ℝ≥0))
        (by norm_num) hM0 hN (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hM u hu) hcover
      norm_num at hb; exact hb) ht

/-- **Real symmetric quadratic-form sub-Gaussian spectral-norm tail bound (`≤`)** for positive
proxy `K > 0`. -/
theorem symmMatrix_quadForm_subGaussian_opNorm_ge_le {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix n n ℝ} (hSymm : ∀ ω, (A ω).IsSymm) {K : ℝ≥0} (hK : 0 < K)
    (hquad : ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ inner ℝ u (Matrix.toEuclideanLin (A ω) u)) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) ≤ ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  exact measureReal_le_of_aemeasurable_gt_chain
    (aemeasurable_l2_opNorm (aemeasurable_symmMatrix_entries hSymm hquad))
    (fun s₁ s₂ h ↦ by gcongr) (by fun_prop) ht
    fun s hs ↦ symmMatrix_quadForm_subGaussian_opNorm_le hSymm hquad hs

/-- **Complex Hermitian quadratic-form sub-Gaussian spectral-norm tail bound (`<`)**: if `A ω` is
complex Hermitian and every unit real quadratic form `Re ⟪u, A ω u⟫` has `HasSubgaussianMGF`
with proxy `K ^ 2`, then `μ.real {ω | 8 * K * (√(card n) + t) < ‖A ω‖} ≤ 2 * exp (-(t ^ 2))`. -/
theorem hermitianMatrix_quadForm_subGaussian_opNorm_le {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix n n ℂ} (hHerm : ∀ ω, (A ω).IsHermitian) {K : ℝ≥0}
    (hquad : ∀ u : EuclideanSpace ℂ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)))
        (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) :=
  rclike_quadForm_subGaussian_opNorm_le hHerm (k := 2) le_rfl
    (by rw [finrank_real_of_complex, finrank_euclideanSpace]) hquad
    (fun ω {_ _} hM0 hN hM hcover ↦ by
      have hb := hermitianMatrix_opNorm_le_of_isCover_sphere (hHerm ω) (η := (1 / 4 : ℝ≥0))
        (by norm_num) hM0 hN hM hcover
      norm_num at hb; exact hb) ht

/-- **Complex Hermitian quadratic-form sub-Gaussian spectral-norm tail bound (`≤`)** for
positive proxy `K > 0`. -/
theorem hermitianMatrix_quadForm_subGaussian_opNorm_ge_le {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix n n ℂ} (hHerm : ∀ ω, (A ω).IsHermitian) {K : ℝ≥0} (hK : 0 < K)
    (hquad : ∀ u : EuclideanSpace ℂ n, ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)))
        (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * (K : ℝ) * (Real.sqrt (Fintype.card n) + t) ≤ ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  exact measureReal_le_of_aemeasurable_gt_chain
    (aemeasurable_l2_opNorm (aemeasurable_hermitianMatrix_entries hHerm hquad))
    (fun s₁ s₂ h ↦ by gcongr) (by fun_prop) ht
    fun s hs ↦ hermitianMatrix_quadForm_subGaussian_opNorm_le hHerm hquad hs

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by gcongr))

private lemma sum_fin_prod_eq_sum_upper {d : ℕ} (f : Fin d → Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, f i j =
      ∑ p : {p : Fin d × Fin d // p.1 ≤ p.2},
        (if p.1.1 = p.1.2 then f p.1.1 p.1.1 else f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  rw [← Fintype.sum_prod_type']
  have hsplit : ∑ q : Fin d × Fin d, f q.1 q.2 =
      (∑ q : Fin d × Fin d, if q.1 ≤ q.2 then f q.1 q.2 else 0) +
        (∑ q : Fin d × Fin d, if q.2 < q.1 then f q.1 q.2 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q.1 ≤ q.2 <;> simp [hq, not_le.mp]
  have hswap : (∑ q : Fin d × Fin d, if q.2 < q.1 then f q.1 q.2 else 0) =
      ∑ q : Fin d × Fin d, if q.1 < q.2 then f q.2 q.1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ ↦ rfl
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  have hcomb : (∑ q : Fin d × Fin d,
      ((if q.1 ≤ q.2 then f q.1 q.2 else 0) + (if q.1 < q.2 then f q.2 q.1 else 0))) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 ≤ q.2),
        (if q.1 = q.2 then f q.1 q.1 else f q.1 q.2 + f q.2 q.1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hle : q.1 ≤ q.2
    · rcases hle.eq_or_lt with heq | hlt
      · simp [heq]
      · simp [hle, hlt, hlt.ne]
    · simp [hle, (not_le.mp hle).not_gt]
  rw [hcomb]
  exact Finset.sum_subtype (Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 ≤ q.2))
    (fun _ ↦ by simp) _

/-- **Quadratic-form variance proxy for symmetric Wigner matrices**: if `A ω` is symmetric with
mutually independent upper-triangular entries having sub-Gaussian variance proxy `K ^ 2`, then
for every unit vector `u : EuclideanSpace ℝ (Fin d)`, `⟪u, A ω u⟫` has `HasSubgaussianMGF` with
variance proxy `2 * K ^ 2`. -/
theorem wignerSymmMatrix_quadForm_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    (hindep :
      iIndepFun (fun p : {p : Fin d × Fin d // p.1 ≤ p.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) μ)
    {K : ℝ≥0} (hA : ∀ i j : Fin d, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ u (Matrix.toEuclideanLin (A ω) u)) (2 * K ^ 2) μ := by
  let U := {p : Fin d × Fin d // p.1 ≤ p.2}
  let w : U → ℝ := fun p ↦ if p.1.1 = p.1.2 then u p.1.1 ^ 2 else 2 * u p.1.1 * u p.1.2
  have hinner_eq (ω : Ω) :
      inner ℝ u (Matrix.toEuclideanLin (A ω) u) = ∑ p : U, w p * A ω p.1.1 p.1.2 := by
    have hfull : inner ℝ u (Matrix.toEuclideanLin (A ω) u) =
        ∑ i : Fin d, ∑ j : Fin d, u i * u j * A ω i j := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfull, sum_fin_prod_eq_sum_upper]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [w]; split_ifs with heq
    · rw [heq]; ring
    · rw [(hSymm ω).apply p.1.1 p.1.2]; ring
  have hw_sq : ∑ p : U, w p ^ 2 ≤ 2 := by
    have husq : ∑ i : Fin d, u i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
    have hsum_sq : 2 * ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * u j ^ 2 = 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, husq, mul_one]
    rw [sum_fin_prod_eq_sum_upper, Finset.mul_sum] at hsum_sq
    rw [← hsum_sq]; refine Finset.sum_le_sum fun p _ ↦ ?_
    dsimp only [w]; split_ifs
    · linarith [pow_nonneg (sq_nonneg (u p.1.1)) 2, show (u p.1.1 ^ 2) ^ 2 = u p.1.1 ^ 4 by ring]
    · linarith [show (2 * u p.1.1 * u p.1.2) ^ 2 =
        2 * (u p.1.1 ^ 2 * u p.1.2 ^ 2 + u p.1.2 ^ 2 * u p.1.1 ^ 2) by ring]
  have hind : iIndepFun (fun p : U ↦ fun ω ↦ w p * A ω p.1.1 p.1.2) μ :=
    hindep.comp (fun p a ↦ w p * a) fun _ ↦ measurable_const.mul measurable_id
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    (fun (p : U) _ ↦ (hA p.1.1 p.1.2 p.2).const_mul (w p))
  refine (hasSubgaussianMGF_mono hsum ?_).congr (ae_of_all μ fun ω ↦ (hinner_eq ω).symm)
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  change ∑ p : U, w p ^ 2 * (K : ℝ) ^ 2 ≤ 2 * (K : ℝ) ^ 2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hw_sq (sq_nonneg (K : ℝ))

private lemma wigner_sqrt_two_mul_sq (K : ℝ≥0) :
    (Real.toNNReal (Real.sqrt 2) * K) ^ 2 = 2 * K ^ 2 := NNReal.coe_injective <| by
  rw [NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt two_pos.le, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow]

/-- **Symmetric Wigner matrix spectral-norm tail bound (`<`)**: for a symmetric random matrix
`A : Ω → Matrix (Fin d) (Fin d) ℝ` with mutually independent upper-triangular entries having
sub-Gaussian variance proxy `K ^ 2`,
`μ.real {ω | 8 * √2 * K * (√d + t) < ‖A ω‖} ≤ 2 * exp (-(t ^ 2))` for `t ≥ 0`. -/
theorem wignerSymmMatrix_subGaussian_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hindep :
      iIndepFun (fun p : {p : Fin d × Fin d // p.1 ≤ p.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) μ)
    {K : ℝ≥0} (hA : ∀ i j : Fin d, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * Real.sqrt 2 * (K : ℝ) * (Real.sqrt d + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  let K' : ℝ≥0 := Real.toNNReal (Real.sqrt 2) * K
  have hres := symmMatrix_quadForm_subGaussian_opNorm_le hSymm (K := K')
    (fun u hu ↦ wigner_sqrt_two_mul_sq K ▸
      wignerSymmMatrix_quadForm_hasSubgaussianMGF hSymm hindep hA u hu) ht
  have hK'val : (K' : ℝ) = Real.sqrt 2 * (K : ℝ) := by
    dsimp only [K']; rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
  rwa [show 8 * (K' : ℝ) * (Real.sqrt (Fintype.card (Fin d)) + t) =
    8 * Real.sqrt 2 * (K : ℝ) * (Real.sqrt d + t) by rw [hK'val, Fintype.card_fin]; ring] at hres

/-- **Symmetric Wigner matrix spectral-norm tail bound (`≤`)** for positive proxy `K > 0`. -/
theorem wignerSymmMatrix_subGaussian_opNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hindep :
      iIndepFun (fun p : {p : Fin d × Fin d // p.1 ≤ p.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) μ)
    {K : ℝ≥0} (hK : 0 < K)
    (hA : ∀ i j : Fin d, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * Real.sqrt 2 * (K : ℝ) * (Real.sqrt d + t) ≤ ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  let K' : ℝ≥0 := Real.toNNReal (Real.sqrt 2) * K
  have hK'val : (K' : ℝ) = Real.sqrt 2 * (K : ℝ) := by
    dsimp only [K']; rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
  have hK'_pos : 0 < K' := by
    rw [← NNReal.coe_pos, hK'val]; exact mul_pos (Real.sqrt_pos.mpr two_pos) (NNReal.coe_pos.mpr hK)
  have hres := symmMatrix_quadForm_subGaussian_opNorm_ge_le hSymm hK'_pos
    (fun u hu ↦ wigner_sqrt_two_mul_sq K ▸
      wignerSymmMatrix_quadForm_hasSubgaussianMGF hSymm hindep hA u hu) ht
  rwa [show 8 * (K' : ℝ) * (Real.sqrt (Fintype.card (Fin d)) + t) =
    8 * Real.sqrt 2 * (K : ℝ) * (Real.sqrt d + t) by rw [hK'val, Fintype.card_fin]; ring] at hres

end ProbabilisticSymmHermitian

/-! ### 4. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private lemma hasSubgaussianMGF_id_rademacher :
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, id x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := TauCeti.Probability.rademacherMeasure) (X := id) (a := -1) (b := 1)
    aemeasurable_id hae TauCeti.Probability.integral_id_rademacherMeasure
  rwa [show (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) from NNReal.coe_injective (by norm_num)]
    at hsg

/-- **Non-vacuity and sharpness witness for Bennett–Bernstein domination**: at `b = 1, v = 1`,
`ε = 1`, `bennettRate 1 > 3 / 8` and `exp (-bennettRate 1) < exp (-3 / 8)`; moreover, there exists
a `Fin 2` independent product space witnessing `bennett_strictly_dominates_bernstein_bridge`. -/
theorem bennett_bernstein_gap_witness_one :
    (3 / 8 : ℝ) < bennettRate 1 ∧
      Real.exp (-bennettRate 1) < Real.exp (-(3 / 8 : ℝ)) ∧
      ∃ (μ : Measure (Fin 2 → ℝ)), IsProbabilityMeasure μ ∧
        iIndepFun (fun i ω ↦ ω i) μ ∧
        (∑ i : Fin 2, ∫ ω, (ω i) ^ 2 ∂μ = 2) ∧
        μ.real {ω | (1 : ℝ) ≤ ∑ i : Fin 2, ω i} = 1 / 4 ∧
        μ.real {ω | (1 : ℝ) ≤ ∑ i : Fin 2, ω i} ≤
          Real.exp (-2 * bennettRate (1 / 2)) ∧
        Real.exp (-2 * bennettRate (1 / 2)) < Real.exp (-(1 : ℝ) / (2 * (2 + 1 / 3))) := by
  let μs : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ := Measure.pi μs
  have hind : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmem (i : Fin 2) : MemLp (fun ω : Fin 2 → ℝ ↦ ω i) 2 μ := by
    have h1 : MemLp id 2 (μs i) := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
    simpa [Function.comp_def] using h1.comp_measurePreserving (measurePreserving_eval μs i)
  have heval_meas (i : Fin 2) : AEMeasurable (fun ω : Fin 2 → ℝ ↦ ω i) μ :=
    (measurable_pi_apply i).aemeasurable
  have hmean (i : Fin 2) : μ[fun ω : Fin 2 → ℝ ↦ ω i] = 0 := by
    calc ∫ ω : Fin 2 → ℝ, ω i ∂μ
        = ∫ x : ℝ, id x ∂Measure.map (fun ω : Fin 2 → ℝ ↦ ω i) μ :=
          (integral_map (heval_meas i) measurable_id.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂μs i := by rw [(measurePreserving_eval μs i).map_eq]; rfl
      _ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hae_coord (i : Fin 2) : ∀ᵐ ω ∂μ, ω i = 1 ∨ ω i = -1 :=
    (measurePreserving_eval μs i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)
  have hb (i : Fin 2) : ∀ᵐ ω ∂μ, ω i ≤ (1 : ℝ) := by
    filter_upwards [hae_coord i] with ω hω
    rcases hω with hω | hω <;> norm_num [hω]
  have hv_i (i : Fin 2) : ∫ ω : Fin 2 → ℝ, (ω i) ^ 2 ∂μ = 1 := by
    calc ∫ ω : Fin 2 → ℝ, (ω i) ^ 2 ∂μ
        = ∫ x : ℝ, x ^ 2 ∂Measure.map (fun ω : Fin 2 → ℝ ↦ ω i) μ :=
          (integral_map (heval_meas i) (continuous_pow 2).measurable.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂μs i := by rw [(measurePreserving_eval μs i).map_eq]
      _ = 1 := TauCeti.Probability.integral_pow_rademacherMeasure 2
  have hv_sum : ∑ i : Fin 2, ∫ ω : Fin 2 → ℝ, (ω i) ^ 2 ∂μ = 2 := by simp [hv_i]
  have hbridge := bennett_strictly_dominates_bernstein_bridge hind (s := Finset.univ)
    (b := 1) (ε := 1) (fun i _ ↦ hmem i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i)
    zero_lt_one (by linarith [hv_sum]) zero_lt_one
  rw [hv_sum] at hbridge
  have htail_eq : μ.real {ω | (1 : ℝ) ≤ ∑ i : Fin 2, ω i} = 1 / 4 := by
    have hset : ({ω : Fin 2 → ℝ | (1 : ℝ) ≤ ∑ i : Fin 2, ω i} : Set (Fin 2 → ℝ)) =ᵐ[μ]
        (Set.univ.pi fun _ : Fin 2 ↦ ({(1 : ℝ)} : Set ℝ)) := by
      filter_upwards [hae_coord 0, hae_coord 1] with ω h0 h1
      rw [Fin.sum_univ_two, Set.mem_univ_pi]
      refine ⟨fun hsum i ↦ ?_, fun hmem' ↦ ?_⟩
      · fin_cases i <;> rcases h0 with r0 | r0 <;> rcases h1 with r1 | r1 <;>
          simp [r0, r1] at hsum ⊢ <;> linarith
      · simp only [Set.mem_singleton_iff] at hmem'; linarith [hmem' 0, hmem' 1]
    rw [measureReal_congr hset, Measure.real, Measure.pi_pi]
    simp [μs, TauCeti.Probability.rademacherMeasure_singleton]; norm_num
  have hgap1 : (3 / 8 : ℝ) < bennettRate 1 := by linarith [bennett_bernstein_gap_pos zero_lt_one]
  exact ⟨hgap1, Real.exp_lt_exp.mpr (by linarith), μ, inferInstance, hind, hv_sum, htail_eq,
    by simpa using hbridge.1, by simpa using hbridge.2⟩

/-- **Non-vacuity and strict 3-level variance comparison witness on `Fin 2 → Bool` at `p = 1 / 4`**:
`boolHammingTwo` is non-constant, has variance at most `3 / 8` under the Bernoulli product at
`p = 1 / 4`, and strictly separates `3 / 16 < 2 * kearnsSaulConst (1 / 4) < 1 / 4`. -/
theorem efronStein_bernoulli_hoeffding_witness_quarter :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let μ := Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false p)
    (∃ x x', boolHammingTwo x ≠ boolHammingTwo x') ∧
      Var[boolHammingTwo; μ] ≤ 3 / 8 ∧
      (3 / 16 : ℝ) < 2 * kearnsSaulConst (p : ℝ) ∧
      2 * kearnsSaulConst (p : ℝ) < 1 / 4 ∧
      (3 / 8 : ℝ) < 2 * ∑ _i : Fin 2, kearnsSaulConst (p : ℝ) * (1 : ℝ) ^ 2 ∧
      2 * ∑ _i : Fin 2, kearnsSaulConst (p : ℝ) * (1 : ℝ) ^ 2 <
        (1 / 4 : ℝ) * ∑ _i : Fin 2, (1 : ℝ) ^ 2 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μ := Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false p)
  have hbd : HasBoundedDifferences boolHammingTwo (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]; intro i x x' hxx'; fin_cases i
    · simp only [boolHammingTwo_apply, hxx' 1 (by decide), add_sub_add_right_eq_sub]
      cases x 0 <;> cases x' 0 <;> norm_num
    · simp only [boolHammingTwo_apply, hxx' 0 (by decide), add_sub_add_left_eq_sub]
      cases x 1 <;> cases x' 1 <;> norm_num
  have hvar : Var[boolHammingTwo; μ] ≤ 3 / 8 :=
    (efronStein_bernoulli_boundedDiff_variance_le true false (fun _ : Fin 2 ↦ p)
      (measurable_of_finite _) hbd).trans_eq (by rw [Fin.sum_univ_two]; norm_num [p])
  have hks_eq : kearnsSaulConst (p : ℝ) = 1 / (8 * Real.log 3) := by
    rw [kearnsSaulConst_of_ne (by norm_num [p]), bernoulliLogOdds_apply]; norm_num [p]; ring
  have hlog_gt1 : 1 < Real.log 3 :=
    (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hlog_lt : 3 * Real.log 3 < 4 := by
    have h27 : (27 : ℝ) < Real.exp 4 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (27 : ℝ) < 2.7 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) he 4)
    rw [← show Real.log 27 = 3 * Real.log 3 from
      (by rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num),
      Real.log_lt_iff_lt_exp (by norm_num)]
    exact h27
  have hlow : (3 / 16 : ℝ) < 2 * kearnsSaulConst (p : ℝ) := by
    rw [hks_eq, show 2 * (1 / (8 * Real.log 3)) = 1 / (4 * Real.log 3) by ring,
      div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hhigh : 2 * kearnsSaulConst (p : ℝ) < 1 / 4 := by
    rw [hks_eq, show 2 * (1 / (8 * Real.log 3)) = 1 / (4 * Real.log 3) by ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, by simp [boolHammingTwo_apply]; norm_num⟩, hvar, hlow,
    hhigh, ?_, ?_⟩ <;> simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow,
      mul_one] <;> linarith

/-- **Non-trivial `2 × 2` Hermitian Pauli-weighted matrix witness**: exhibits a probability measure
`μ` on `Fin 2 → ℝ` for which `A ω = ω 0 • σ_z + ω 1 • σ_x` is Hermitian, satisfies unit
quadratic-form sub-Gaussianity with proxy `1 ^ 2`, has `‖A (fun _ ↦ 1)‖ ≥ √2`, and obeys
`hermitianMatrix_quadForm_subGaussian_opNorm_le`. -/
theorem pauliHermitian_subGaussian_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ω ↦ !![(ω 0 : ℂ), (ω 1 : ℂ); (ω 1 : ℂ), -(ω 0 : ℂ)]
    ∃ (μ : Measure (Fin 2 → ℝ)), IsProbabilityMeasure μ ∧
      (∀ ω, (A ω).IsHermitian) ∧
      (∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        HasSubgaussianMGF (fun ω ↦ RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)))
          ((1 : ℝ≥0) ^ 2) μ) ∧
      Real.sqrt 2 ≤ ‖A (fun _ ↦ 1)‖ ∧ A (fun _ ↦ 1) ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | 8 * (1 : ℝ) * (Real.sqrt 2 + t) < ‖A ω‖} ≤ 2 * Real.exp (-(t ^ 2)) := by
  let μs : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ := Measure.pi μs
  let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun ω ↦ !![(ω 0 : ℂ), (ω 1 : ℂ); (ω 1 : ℂ), -(ω 0 : ℂ)]
  have hHerm : ∀ ω, (A ω).IsHermitian := fun ω ↦ Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, Complex.conj_ofReal]
  have hind : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hsg (i : Fin 2) : HasSubgaussianMGF (fun ω : Fin 2 → ℝ ↦ ω i) 1 μ := by
    simpa [Function.comp_def] using HasSubgaussianMGF.of_map (Y := fun ω : Fin 2 → ℝ ↦ ω i)
      (X := id) (measurable_pi_apply i).aemeasurable
      (by rw [(measurePreserving_eval μs i).map_eq]; exact hasSubgaussianMGF_id_rademacher)
  have hquad : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)))
        ((1 : ℝ≥0) ^ 2) μ := by
    intro u hu
    let a0 : ℝ := ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2
    let a1 : ℝ := 2 * (starRingEnd ℂ (u 0) * u 1).re
    have heq (ω : Fin 2 → ℝ) :
        RCLike.re (inner ℂ u (Matrix.toEuclideanLin (A ω) u)) = a0 * ω 0 + a1 * ω 1 := by
      have hid : inner ℂ u (Matrix.toEuclideanLin (A ω) u) =
          starRingEnd ℂ (u 0) * ((ω 0 : ℂ) * u 0 + (ω 1 : ℂ) * u 1) +
            starRingEnd ℂ (u 1) * ((ω 1 : ℂ) * u 0 - (ω 0 : ℂ) * u 1) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, RCLike.inner_apply, starRingEnd_apply, A, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      have hre_sq (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hre_cross : (starRingEnd ℂ (u 1) * u 0).re = (starRingEnd ℂ (u 0) * u 1).re := by
        rw [← show starRingEnd ℂ (starRingEnd ℂ (u 0) * u 1) = starRingEnd ℂ (u 1) * u 0 by
          simp [mul_comm], Complex.conj_re]
      have hmul_re (x y : ℂ) (r : ℝ) : (x * ((r : ℂ) * y)).re = r * (x * y).re := by
        rw [← mul_assoc, mul_comm x (r : ℂ), mul_assoc, Complex.re_ofReal_mul]
      rw [RCLike.re_to_complex, hid]
      have hre_exp :
          (starRingEnd ℂ (u 0) * ((ω 0 : ℂ) * u 0 + (ω 1 : ℂ) * u 1) +
              starRingEnd ℂ (u 1) * ((ω 1 : ℂ) * u 0 - (ω 0 : ℂ) * u 1)).re =
            ω 0 * ((starRingEnd ℂ (u 0) * u 0).re - (starRingEnd ℂ (u 1) * u 1).re) +
              ω 1 * ((starRingEnd ℂ (u 0) * u 1).re + (starRingEnd ℂ (u 1) * u 0).re) := by
        simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re, hmul_re]; ring
      rw [hre_exp, hre_sq, hre_sq, hre_cross]; dsimp only [a0, a1]; ring
    have ha_le : a0 ^ 2 + a1 ^ 2 ≤ 1 := by
      have hnorm_u : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
        rw [← Fin.sum_univ_two (fun i ↦ ‖u i‖ ^ 2), ← EuclideanSpace.norm_sq_eq, hu, one_pow]
      have hsq_re : ((starRingEnd ℂ (u 0) * u 1).re) ^ 2 ≤ ‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 :=
        ((sq_abs ((starRingEnd ℂ (u 0) * u 1).re)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
          (Complex.abs_re_le_norm (starRingEnd ℂ (u 0) * u 1)) 2).trans_eq (by simp [mul_pow])
      have ha1_sq : a1 ^ 2 ≤ 4 * ‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 := by
        dsimp only [a1]; linarith [show (2 * (starRingEnd ℂ (u 0) * u 1).re) ^ 2 =
          4 * ((starRingEnd ℂ (u 0) * u 1).re) ^ 2 by ring]
      have ha0_sq : a0 ^ 2 = (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) ^ 2 := rfl
      nlinarith [hnorm_u]
    have hind01 : (fun ω : Fin 2 → ℝ ↦ a0 * ω 0) ⟂ᵢ[μ] (fun ω : Fin 2 → ℝ ↦ a1 * ω 1) :=
      (hind.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    have hadd := ((hsg 0).const_mul a0).add_of_indepFun ((hsg 1).const_mul a1) hind01
    refine (hasSubgaussianMGF_mono hadd ?_).congr (ae_of_all μ fun ω ↦ (heq ω).symm)
    rw [← NNReal.coe_le_coe]
    change a0 ^ 2 * 1 + a1 ^ 2 * 1 ≤ (1 : ℝ) ^ 2
    linarith
  have hnorm_pos : Real.sqrt 2 ≤ ‖A (fun _ ↦ 1)‖ := by
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have hvec : ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) e0‖ = Real.sqrt 2 := by
      have hsq : ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) e0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0, A, Matrix.toLpLin_apply, Matrix.mulVec_single, Fin.sum_univ_two]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hle := (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (A (fun _ ↦ 1)))).le_opNorm e0
    change ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) e0‖ ≤
      ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A (fun _ ↦ 1))‖ * ‖e0‖ at hle
    rwa [hvec, show ‖e0‖ = 1 by simp [e0], mul_one, ← Matrix.l2_opNorm_def] at hle
  have hne : A (fun _ ↦ 1) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 0) 0; simp [A] at h1
  refine ⟨μ, inferInstance, hHerm, hquad, hnorm_pos, hne, fun t ht ↦ ?_⟩
  simpa using hermitianMatrix_quadForm_subGaussian_opNorm_le hHerm hquad ht

/-- **Non-trivial `2 × 2` symmetric Rademacher Wigner witness**: symmetric `2 × 2` matrix with
mutually independent upper-triangular Rademacher entries, nonzero operator norm, and explicit
`wignerSymmMatrix_subGaussian_opNorm_le` tail bound. -/
theorem wignerSymm_rademacher_witness :
    let U := {p : Fin 2 × Fin 2 // p.1 ≤ p.2}
    let A : (U → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ω i j ↦ if h : i ≤ j then ω ⟨(i, j), h⟩ else ω ⟨(j, i), le_of_not_ge h⟩
    ∃ (μ : Measure (U → ℝ)), IsProbabilityMeasure μ ∧
      (∀ ω, (A ω).IsSymm) ∧
      iIndepFun (fun p : U ↦ fun ω ↦ A ω p.1.1 p.1.2) μ ∧
      (∀ i j : Fin 2, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) ((1 : ℝ≥0) ^ 2) μ) ∧
      2 ≤ ‖A (fun _ ↦ 1)‖ ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | 8 * Real.sqrt 2 * (1 : ℝ) * (Real.sqrt 2 + t) < ‖A ω‖} ≤
          2 * Real.exp (-(t ^ 2)) := by
  let U := {p : Fin 2 × Fin 2 // p.1 ≤ p.2}
  let μs : U → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ := Measure.pi μs
  let A : (U → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω i j ↦ if h : i ≤ j then ω ⟨(i, j), h⟩ else ω ⟨(j, i), le_of_not_ge h⟩
  have hSymm : ∀ ω, (A ω).IsSymm := fun ω ↦ Matrix.ext fun i j ↦ by
    rw [Matrix.transpose_apply]; simp only [A]
    by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
    · simp [le_antisymm hij hji]
    · simp [hij, hji]
    · simp [hij, hji]
    · exact absurd (le_of_not_ge hij) hji
  have hind : iIndepFun (fun p : U ↦ fun ω ↦ A ω p.1.1 p.1.2) μ := by
    have hcoord : iIndepFun (fun p : U ↦ fun ω : U → ℝ ↦ ω p) μ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    convert hcoord using 2 with p ω; simp [A, p.2]
  have hA (i j : Fin 2) (hij : i ≤ j) :
      HasSubgaussianMGF (fun ω ↦ A ω i j) ((1 : ℝ≥0) ^ 2) μ := by
    have hof := HasSubgaussianMGF.of_map (Y := fun ω : U → ℝ ↦ ω ⟨(i, j), hij⟩) (X := id)
      (measurable_pi_apply _).aemeasurable
      (by rw [(measurePreserving_eval μs ⟨(i, j),
        hij⟩).map_eq]; exact hasSubgaussianMGF_id_rademacher)
    simpa [Function.comp_def, A, hij] using hof
  have hnorm : 2 ≤ ‖A (fun _ ↦ 1)‖ := by
    let u : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2 : ℝ) •
      (EuclideanSpace.single 0 (1 : ℝ) + (1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))
    have hu : ‖u‖ = 1 := norm_unit_pair (𝕜 := ℝ) (by decide : (0 : Fin 2) ≠ 1) 1 (by simp)
    have hA1 : A (fun _ ↦ 1) = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by ext i j; simp [A]
    have hvec : ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) u‖ = 2 := by
      have hsq : ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) u‖ ^ 2 = 4 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hcomp (k : Fin 2) : (Matrix.toEuclideanLin (A (fun _ ↦ 1)) u) k = Real.sqrt 2 := by
          rw [hA1]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, u, PiLp.smul_apply,
            PiLp.add_apply, PiLp.ofLp_single, smul_eq_mul, Matrix.of_apply]
          suffices h : (1 / Real.sqrt 2 : ℝ) * (1 + 0) + (1 / Real.sqrt 2) * (0 + 1) =
              Real.sqrt 2 by
            fin_cases k <;> simpa [Fin.sum_univ_two] using h
          rw [add_zero, zero_add, mul_one, ← two_mul, mul_one_div,
            div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos)]
          exact (Real.mul_self_sqrt two_pos.le).symm
        rw [Fin.sum_univ_two, hcomp 0, hcomp 1, Real.sq_sqrt two_pos.le]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq two_pos.le]
    have hle := (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (A (fun _ ↦ 1)))).le_opNorm u
    change ‖Matrix.toEuclideanLin (A (fun _ ↦ 1)) u‖ ≤
      ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A (fun _ ↦ 1))‖ * ‖u‖ at hle
    rwa [hvec, hu, mul_one, ← Matrix.l2_opNorm_def] at hle
  refine ⟨μ, inferInstance, hSymm, hind, hA, hnorm, fun t ht ↦ ?_⟩
  simpa using wignerSymmMatrix_subGaussian_opNorm_le hSymm hind hA ht

end Witnesses

end ProbabilityTheory.SubGaussianInterop
