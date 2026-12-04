module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Differentiability of the Squared 2-Wasserstein Distance and Optimal Displacements

This module develops first-order differential bounds for the squared quadratic Wasserstein
distance on a separable real Hilbert space `E` and characterizes the convex cone of optimal
displacements in `L²(μ; E)`.

Let `μ, ν ∈ TauCeti.WassersteinSpace 2 E` (`P₂(E)`) be Borel probability measures on `E` with
finite second moment, and let `ϑ` be a coupling of `μ` and `ν`. Disintegrating `ϑ` against its
first marginal `μ` produces the conditional Markov kernel `ϑ.condKernel`, whose averaged
displacement `barycentricDisplacement ϑ x = ∫ y, (x - y) ∂ϑ.condKernel x` defines an element
`barycentricDisplacementLp hϑ ∈ L²(μ; E)` satisfying:

1. **Pushforward variations along `id + h • F`**:
   `OptimalTransport.pushforwardAddSmul μ h F` pushes `μ` forward by `x ↦ x + h • F x` for
   `h : ℝ` and `F ∈ L²(μ; E)`, with quantitative `W₂` Lipschitz control
   `dist (pushforwardAddSmul μ h₁ F₁) (pushforwardAddSmul μ h₂ F₂) ≤ ‖h₁ • F₁ - h₂ • F₂‖` and
   joint continuity in `(h, F)`.
2. **Barycentric displacement (`OptimalTransport.barycentricDisplacementLp`)**:
   `‖barycentricDisplacementLp hϑ‖ ≤ √(∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ)` (hence `≤ dist μ ν` for optimal
   `ϑ`), and `⟪barycentricDisplacementLp hϑ, F⟫_ℝ = ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ` for every
   `F ∈ L²(μ; E)`.
3. **Upper differential bounds for `W₂² / 2` and `(1 / 2) log (1 + W₂²)`**
   (Ambrosio–Gigli–Savaré, *Gradient Flows*, 2nd ed., 2008, Theorem 10.2.2):
   for every `W₂`-optimal coupling `ϑ` of `μ` and `ν`,
   `(1 / 2) W₂(pushforwardAddSmul μ h F, ν)² - (1 / 2) W₂(μ, ν)²
     ≤ h ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ + (1 / 2) h² ‖F‖²`,
   together with the general three-plan upper bound and the logarithmic consequence for
   `(1 / 2) log (1 + W₂(·, ν)²)`.
4. **Optimal displacements and optimal displacement cone**
   (Jimenez–Marigonda–Quincampoix, *Calc. Var. PDE* 59 (2020), Lemmas 4–5):
   `OptimalTransport.IsOptimalDisplacement μ s` holds iff `x ↦ x - s x` is a Kantorovich optimal
   transport map for `edist²`, which is equivalent to almost-everywhere cyclical monotonicity of
   `(x, x - s x)`. Consequently, `barycentricDisplacementLp hϑ.toIsCoupling` is an optimal
   displacement whenever `ϑ` is `W₂`-optimal, the set of optimal displacements is closed, convex,
   star-shaped at `0`, and closed under summable sub-convex series, and
   `OptimalTransport.IsConeOptimalDisplacement μ` forms a convex cone closed under scaled summable
   nonnegative series.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `OptimalTransport.pushforwardAddSmul`, `OptimalTransport.coe_pushforwardAddSmul`,
  `OptimalTransport.pushforwardAddSmul_zero`, `OptimalTransport.pushforwardAddSmul_zero_right`,
  `OptimalTransport.dist_pushforwardAddSmul_smul_sub_le`,
  `OptimalTransport.dist_pushforwardAddSmul_sub_le`,
  `OptimalTransport.dist_pushforwardAddSmul_le`,
  `OptimalTransport.continuous_pushforwardAddSmul`,
  `OptimalTransport.tendsto_pushforwardAddSmul_zero`,
  `OptimalTransport.tendsto_pushforwardAddSmul_zero_joint`.
- `OptimalTransport.barycentricDisplacement`, `OptimalTransport.barycentricDisplacement_apply`,
  `OptimalTransport.barycentricDisplacement_memLp`,
  `OptimalTransport.barycentricDisplacementLp`,
  `OptimalTransport.barycentricDisplacementLp_coeFn`,
  `OptimalTransport.norm_barycentricDisplacementLp_le`,
  `OptimalTransport.norm_barycentricDisplacementLp_le_dist`,
  `OptimalTransport.inner_barycentricDisplacementLp`.
- `OptimalTransport.wasserstein_sq_pushforward_add_smul_le`,
  `OptimalTransport.wasserstein_sq_plan_upper_bound`,
  `OptimalTransport.log_one_add_wasserstein_sq_pushforward_add_smul_le`.
- `OptimalTransport.IsOptimalDisplacement`, `OptimalTransport.isOptimalDisplacement_def`,
  `OptimalTransport.IsConeOptimalDisplacement`, `OptimalTransport.isConeOptimalDisplacement_iff`,
  `OptimalTransport.IsOptimalDisplacement.isConeOptimalDisplacement`,
  `OptimalTransport.isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le`,
  `OptimalTransport.isOptimalDisplacement_zero`,
  `OptimalTransport.isOptimalDisplacement_barycentricDisplacementLp`,
  `OptimalTransport.isOptimalDisplacement_smul_of_mem_Icc`,
  `OptimalTransport.convex_setOf_isOptimalDisplacement`,
  `OptimalTransport.isClosed_setOf_isOptimalDisplacement`,
  `OptimalTransport.isOptimalDisplacement_finset_sum`,
  `OptimalTransport.isOptimalDisplacement_tsum`,
  `OptimalTransport.isConeOptimalDisplacement_zero`,
  `OptimalTransport.isConeOptimalDisplacement_smul`,
  `OptimalTransport.isConeOptimalDisplacement_add`,
  `OptimalTransport.convex_setOf_isConeOptimalDisplacement`,
  `OptimalTransport.isConeOptimalDisplacement_tsum_of_isOptimalDisplacement`,
  `OptimalTransport.isConeOptimalDisplacement_tsum`.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace OptimalTransport

section Helpers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real Hilbert space, `‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ` for every `F ∈ L²(μ; E)`. -/
private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Lp E 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) F F
  simpa only [real_inner_self_eq_norm_sq] using h

/-- For any finite family `x : Fin n → E` and permutation `σ`, the quadratic form
`∑ i, ⟪x i, x i - x (σ i)⟫_ℝ` is nonnegative, as twice it equals `∑ i, ‖x i - x (σ i)‖ ^ 2`. -/
private lemma sum_inner_sub_perm_nonneg {n : ℕ} (x : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    0 ≤ ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := by
  have h2 : 2 * ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ = ∑ i, ‖x i - x (σ i)‖ ^ 2 := by
    have hperm : ∑ i, ‖x (σ i)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ ‖x i‖ ^ 2)
    have hsub : ∑ i, ‖x i - x (σ i)‖ ^ 2 =
        ∑ i, ‖x i‖ ^ 2 - 2 * ∑ i, ⟪x i, x (σ i)⟫_ℝ + ∑ i, ‖x (σ i)‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hlhs : ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ = ∑ i, ‖x i‖ ^ 2 - ∑ i, ⟪x i, x (σ i)⟫_ℝ := by
      simp_rw [inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib]
    linarith
  have hnn : 0 ≤ ∑ i, ‖x i - x (σ i)‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- On a probability space, `(∫ y, f y ∂P) ^ 2 ≤ ∫ y, f y ^ 2 ∂P` whenever `f ^ 2` is integrable. -/
private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → ℝ} (hf1 : Integrable f P)
    (hf2 : Integrable (fun y ↦ f y ^ 2) P) :
    (∫ y, f y ∂P) ^ 2 ≤ ∫ y, f y ^ 2 ∂P := by
  set c : ℝ := ∫ y, f y ∂P
  have h0 : 0 ≤ ∫ y, (f y - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ y, (f y - c) ^ 2 ∂P =
      ∫ y, f y ^ 2 ∂P - 2 * c * ∫ y, f y ∂P + c ^ 2 := by
    have hpt : (fun y ↦ (f y - c) ^ 2) = fun y ↦ f y ^ 2 - (2 * c) * f y + c ^ 2 := by
      ext y; ring
    have h1 : Integrable (fun y ↦ f y ^ 2 - (2 * c) * f y) P := hf2.sub (hf1.const_mul (2 * c))
    rw [hpt, integral_add h1 (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const]
    simp [measureReal_def]
  linarith

/-- For `f, g ∈ L²(μ; E)`, their pointwise real inner product `x ↦ ⟪f x, g x⟫_ℝ` is integrable. -/
private lemma memLp_integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have hdom : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  refine hdom.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  exact norm_inner_le_norm (f x) (g x)

end Helpers

/-! ### 1. Pushforward along `id + h • F` -/

section PushforwardAddSmul

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- For `μ ∈ P₂(E)`, `h : ℝ`, and `F ∈ L²(μ; E)`, the map `x ↦ x + h • F x` lies in `L²(μ; E)`. -/
private lemma memLp_id_add_smul (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    MemLp (fun x ↦ x + h • F x) 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  μ.hasFiniteMoment.memLp_id.add ((Lp.memLp F).const_smul h)

/-- Pushforward of `μ ∈ P₂(E)` along the perturbation `x ↦ x + h • F x` for `h : ℝ` and
`F ∈ L²(μ; E)`. -/
noncomputable def pushforwardAddSmul (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    TauCeti.WassersteinSpace 2 E :=
  (TauCeti.exists_coe_eq_map_of_memLp (memLp_id_add_smul μ h F)).choose

/-- The underlying Borel measure of `pushforwardAddSmul μ h F` is the pushforward of `μ` along
`x ↦ x + h • F x`. -/
@[simp]
theorem coe_pushforwardAddSmul (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ((pushforwardAddSmul μ h F : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + h • F x) :=
  (TauCeti.exists_coe_eq_map_of_memLp (memLp_id_add_smul μ h F)).choose_spec

/-- Zero step size fixes `μ`: `pushforwardAddSmul μ 0 F = μ`. -/
@[simp]
theorem pushforwardAddSmul_zero (μ : TauCeti.WassersteinSpace 2 E)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    pushforwardAddSmul μ 0 F = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_pushforwardAddSmul]

/-- Zero vector field fixes `μ`: `pushforwardAddSmul μ h 0 = μ`. -/
@[simp]
theorem pushforwardAddSmul_zero_right (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ) :
    pushforwardAddSmul μ h 0 = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardAddSmul]
  have hcongr : (fun x ↦ x + h • (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x) =ᵐ[
      ((μ : ProbabilityMeasure E) : Measure E)] id := by
    filter_upwards [Lp.coeFn_zero E 2 ((μ : ProbabilityMeasure E) : Measure E)] with x hx
    simp only [hx, Pi.zero_apply, smul_zero, add_zero, id_eq]
  rw [Measure.map_congr hcongr, Measure.map_id]

section PushforwardAddSmulMetric

variable [CompleteSpace E]

/-- Quantitative `2`-Wasserstein comparison between two pushforward variations of `μ`:
`W₂((id + h₁ • F₁)_# μ, (id + h₂ • F₂)_# μ) ≤ ‖h₁ • F₁ - h₂ • F₂‖_{L²(μ)}`. -/
theorem dist_pushforwardAddSmul_smul_sub_le (μ : TauCeti.WassersteinSpace 2 E) (h₁ h₂ : ℝ)
    (F₁ F₂ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    dist (pushforwardAddSmul μ h₁ F₁) (pushforwardAddSmul μ h₂ F₂) ≤ ‖h₁ • F₁ - h₂ • F₂‖ := by
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let T₁ : E → E := fun x ↦ x + h₁ • F₁ x
  let T₂ : E → E := fun x ↦ x + h₂ • F₂ x
  have hT₁ : AEMeasurable T₁ m := (memLp_id_add_smul μ h₁ F₁).aestronglyMeasurable.aemeasurable
  have hT₂ : AEMeasurable T₂ m := (memLp_id_add_smul μ h₂ F₂).aestronglyMeasurable.aemeasurable
  have hπ : TauCeti.IsCoupling (m.map fun x ↦ (T₁ x, T₂ x))
      ((pushforwardAddSmul μ h₁ F₁ : ProbabilityMeasure E) : Measure E)
      ((pushforwardAddSmul μ h₂ F₂ : ProbabilityMeasure E) : Measure E) := by
    rw [coe_pushforwardAddSmul, coe_pushforwardAddSmul]
    exact TauCeti.isCoupling_map_prodMk_of_aemeasurable hT₁ hT₂ rfl rfl
  have hsq : dist (pushforwardAddSmul μ h₁ F₁) (pushforwardAddSmul μ h₂ F₂) ^ 2 ≤
      ‖h₁ • F₁ - h₂ • F₂‖ ^ 2 := by
    calc dist (pushforwardAddSmul μ h₁ F₁) (pushforwardAddSmul μ h₂ F₂) ^ 2
        ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(m.map fun x ↦ (T₁ x, T₂ x)) :=
          TauCeti.WassersteinSpace.dist_sq_le_integral hπ
      _ = ∫ x, ‖T₁ x - T₂ x‖ ^ 2 ∂m := by
          refine integral_map (hT₁.prodMk hT₂) ?_
          exact ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
      _ = ∫ x, ‖(h₁ • F₁ - h₂ • F₂) x‖ ^ 2 ∂m := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (h₁ • F₁) (h₂ • F₂), Lp.coeFn_smul h₁ F₁,
            Lp.coeFn_smul h₂ F₂] with x hsub hs₁ hs₂
          simp only [T₁, T₂, hsub, Pi.sub_apply, hs₁, hs₂, Pi.smul_apply]
          have : x + h₁ • F₁ x - (x + h₂ • F₂ x) = h₁ • F₁ x - h₂ • F₂ x := by abel
          rw [this]
      _ = ‖h₁ • F₁ - h₂ • F₂‖ ^ 2 := (lp_norm_sq_eq_integral _).symm
  nlinarith [dist_nonneg (x := pushforwardAddSmul μ h₁ F₁) (y := pushforwardAddSmul μ h₂ F₂),
    norm_nonneg (h₁ • F₁ - h₂ • F₂)]

/-- `2`-Wasserstein Lipschitz bound in the perturbation field at fixed step size `h`:
`W₂((id + h • F₁)_# μ, (id + h • F₂)_# μ) ≤ |h| * ‖F₁ - F₂‖_{L²(μ)}`. -/
theorem dist_pushforwardAddSmul_sub_le (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ)
    (F₁ F₂ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    dist (pushforwardAddSmul μ h F₁) (pushforwardAddSmul μ h F₂) ≤ |h| * ‖F₁ - F₂‖ := by
  simpa only [← smul_sub, norm_smul, Real.norm_eq_abs] using
    dist_pushforwardAddSmul_smul_sub_le μ h h F₁ F₂

/-- `2`-Wasserstein distance bound for a pushforward variation from `μ`:
`W₂((id + h • F)_# μ, μ) ≤ |h| * ‖F‖_{L²(μ)}`. -/
theorem dist_pushforwardAddSmul_le (μ : TauCeti.WassersteinSpace 2 E) (h : ℝ)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    dist (pushforwardAddSmul μ h F) μ ≤ |h| * ‖F‖ := by
  simpa only [pushforwardAddSmul_zero_right, sub_zero] using
    dist_pushforwardAddSmul_sub_le μ h F 0

/-- The pushforward variation `(h, F) ↦ pushforwardAddSmul μ h F` is jointly continuous from
`ℝ × L²(μ; E)` to `P₂(E)`. -/
theorem continuous_pushforwardAddSmul (μ : TauCeti.WassersteinSpace 2 E) :
    Continuous fun p : ℝ × Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      pushforwardAddSmul μ p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have hcont : Continuous (fun q : ℝ × Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      q.1 • q.2) := continuous_fst.smul continuous_snd
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont p ε hε
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  exact (dist_pushforwardAddSmul_smul_sub_le μ q.1 p.1 q.2 p.2).trans_lt
    (by simpa only [dist_eq_norm] using hball q hq)

/-- Joint convergence to `μ`: as `h → 0` and `F' → F` in `L²(μ; E)`,
`pushforwardAddSmul μ h F' → μ` in `P₂(E)`. -/
theorem tendsto_pushforwardAddSmul_zero_joint (μ : TauCeti.WassersteinSpace 2 E)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Tendsto (fun p : ℝ × Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      pushforwardAddSmul μ p.1 p.2) (𝓝 (0, F)) (𝓝 μ) := by
  have h := ((continuous_pushforwardAddSmul μ).continuousAt (x := (0, F))).tendsto
  simpa only [pushforwardAddSmul_zero] using h

/-- As `h → 0`, the pushforward variation `pushforwardAddSmul μ h F` converges to `μ` in `P₂(E)`. -/
theorem tendsto_pushforwardAddSmul_zero (μ : TauCeti.WassersteinSpace 2 E)
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Tendsto (fun h : ℝ ↦ pushforwardAddSmul μ h F) (𝓝 0) (𝓝 μ) :=
  (tendsto_pushforwardAddSmul_zero_joint μ F).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

end PushforwardAddSmulMetric

end PushforwardAddSmul

/-! ### 2. Barycentric Displacement of a Coupling -/

section BarycentricDisplacement

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The barycentric displacement vector field associated with a finite measure `ϑ` on `E × E`,
sending `x` to the conditional expectation `∫ y, (x - y) ∂ϑ.condKernel x`. -/
@[expose]
noncomputable def barycentricDisplacement (ϑ : Measure (E × E)) [IsFiniteMeasure ϑ] : E → E :=
  fun x ↦ ∫ y, (x - y) ∂ϑ.condKernel x

/-- Evaluation formula for `barycentricDisplacement`. -/
@[simp]
theorem barycentricDisplacement_apply (ϑ : Measure (E × E)) [IsFiniteMeasure ϑ] (x : E) :
    barycentricDisplacement ϑ x = ∫ y, (x - y) ∂ϑ.condKernel x :=
  rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- For a coupling `ϑ` of `μ, ν ∈ P₂(E)`, the displacement `(x, y) ↦ x - y` lies in `L²(ϑ; E)`. -/
private lemma memLp_fst_sub_snd {μ ν : TauCeti.WassersteinSpace 2 E} {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    MemLp (fun z : E × E ↦ z.1 - z.2) 2 ϑ := by
  have h1 : MemLp (fun z : E × E ↦ z.1) 2 ϑ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hϑ.measurePreserving_fst
  have h2 : MemLp (fun z : E × E ↦ z.2) 2 ϑ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hϑ.measurePreserving_snd
  exact h1.sub h2

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- For a coupling `ϑ` of `μ, ν ∈ P₂(E)`, `z ↦ ‖z.1 - z.2‖ ^ 2` is `ϑ`-integrable. -/
private lemma integrable_norm_sub_sq_of_isCoupling {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) ϑ :=
  (memLp_fst_sub_snd hϑ).norm.integrable_sq

/-- Pointwise Jensen bound on the barycentric displacement at a fiber `x`. -/
private lemma norm_barycentricDisplacement_sq_le {ϑ : Measure (E × E)} [IsFiniteMeasure ϑ] {x : E}
    (hx : Integrable (fun y ↦ ‖x - y‖ ^ 2) (ϑ.condKernel x)) :
    ‖barycentricDisplacement ϑ x‖ ^ 2 ≤ ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x := by
  have hx1 : Integrable (fun y ↦ ‖x - y‖) (ϑ.condKernel x) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hx)
      (continuous_const.sub continuous_id).norm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have h1 : ‖barycentricDisplacement ϑ x‖ ≤ ∫ y, ‖x - y‖ ∂ϑ.condKernel x :=
    norm_integral_le_integral_norm _
  have h2 : (∫ y, ‖x - y‖ ∂ϑ.condKernel x) ^ 2 ≤ ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x :=
    sq_integral_le_integral_sq hx1 hx
  nlinarith [norm_nonneg (barycentricDisplacement ϑ x)]

/-- For a coupling `ϑ` of `μ, ν ∈ P₂(E)`, the barycentric displacement lies in `L²(μ; E)`. -/
theorem barycentricDisplacement_memLp {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)} [IsFiniteMeasure ϑ]
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    MemLp (barycentricDisplacement ϑ) 2 ((μ : ProbabilityMeasure E) : Measure E) := by
  set m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  have hsm : StronglyMeasurable (barycentricDisplacement ϑ) :=
    (continuous_fst.sub continuous_snd).stronglyMeasurable.integral_kernel_prod_right
  have hsq : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (m ⊗ₘ ϑ.condKernel) := by
    rw [hϑ.compProd_condKernel]
    exact integrable_norm_sub_sq_of_isCoupling hϑ
  have hcomp := (Measure.integrable_compProd_iff hsq.aestronglyMeasurable).1 hsq
  have hcomp2 : Integrable (fun x ↦ ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x) m := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hcomp.2
  have hnorm_sq : Integrable (fun x ↦ ‖barycentricDisplacement ϑ x‖ ^ 2) m := by
    refine Integrable.mono' hcomp2 (hsm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hcomp.1] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_barycentricDisplacement_sq_le hx
  exact (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).2 hnorm_sq

/-- The barycentric displacement of a coupling `ϑ` between `μ, ν ∈ P₂(E)`, bundled as an element
of the Hilbert space `L²(μ; E)`. -/
noncomputable def barycentricDisplacementLp {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  have : IsFiniteMeasure ϑ := hϑ.isFiniteMeasure
  (barycentricDisplacement_memLp hϑ).toLp (barycentricDisplacement ϑ)

/-- `barycentricDisplacementLp hϑ` agrees `μ`-almost everywhere with `barycentricDisplacement ϑ`. -/
theorem barycentricDisplacementLp_coeFn {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)} [IsFiniteMeasure ϑ]
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    barycentricDisplacementLp hϑ =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
      barycentricDisplacement ϑ :=
  MemLp.coeFn_toLp (barycentricDisplacement_memLp hϑ)

/-- The `L²(μ)` norm of the barycentric displacement is bounded by the root-mean-square
displacement of the coupling:
`‖barycentricDisplacementLp hϑ‖ ≤ √(∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ)`. -/
theorem norm_barycentricDisplacementLp_le {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    ‖barycentricDisplacementLp hϑ‖ ≤ √(∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ) := by
  have : IsFiniteMeasure ϑ := hϑ.isFiniteMeasure
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  have hsq : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (m ⊗ₘ ϑ.condKernel) := by
    rw [hϑ.compProd_condKernel]
    exact integrable_norm_sub_sq_of_isCoupling hϑ
  have hcomp := (Measure.integrable_compProd_iff hsq.aestronglyMeasurable).1 hsq
  have hcomp2 : Integrable (fun x ↦ ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x) m := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hcomp.2
  have hrhs : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ = ∫ x, ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x ∂m := by
    calc ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ
        = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(m ⊗ₘ ϑ.condKernel) := by rw [hϑ.compProd_condKernel]
      _ = ∫ x, ∫ y, ‖x - y‖ ^ 2 ∂ϑ.condKernel x ∂m := Measure.integral_compProd hsq
  have hle : ‖barycentricDisplacementLp hϑ‖ ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ := by
    rw [lp_norm_sq_eq_integral, hrhs]
    have hcongr : ∫ x, ‖barycentricDisplacementLp hϑ x‖ ^ 2 ∂m =
        ∫ x, ‖barycentricDisplacement ϑ x‖ ^ 2 ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [barycentricDisplacementLp_coeFn hϑ] with x hx
      rw [hx]
    rw [hcongr]
    refine integral_mono_ae (barycentricDisplacement_memLp hϑ).norm.integrable_sq hcomp2 ?_
    filter_upwards [hcomp.1] with x hx
    exact norm_barycentricDisplacement_sq_le hx
  exact Real.le_sqrt_of_sq_le hle

/-- For a `W₂`-optimal coupling `ϑ` of `μ` and `ν`, the `L²(μ)` norm of the barycentric
displacement is bounded by `W₂(μ, ν)`. -/
theorem norm_barycentricDisplacementLp_le_dist {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ϑ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E)) :
    ‖barycentricDisplacementLp hϑ.toIsCoupling‖ ≤ dist μ ν := by
  have h := norm_barycentricDisplacementLp_le hϑ.toIsCoupling
  rw [← TauCeti.WassersteinSpace.dist_sq_eq_integral hϑ, Real.sqrt_sq dist_nonneg] at h
  exact h

/-- `L²(μ)` inner product identity for the barycentric displacement: for every `F ∈ L²(μ; E)`,
`⟪barycentricDisplacementLp hϑ, F⟫_ℝ = ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ`. -/
theorem inner_barycentricDisplacementLp {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsCoupling ϑ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ⟪barycentricDisplacementLp hϑ, F⟫_ℝ = ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ := by
  have : IsFiniteMeasure ϑ := hϑ.isFiniteMeasure
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  have hF_ϑ : MemLp (fun z : E × E ↦ F z.1) 2 ϑ :=
    (Lp.memLp F).comp_measurePreserving hϑ.measurePreserving_fst
  have hinner_int : Integrable (fun z : E × E ↦ ⟪z.1 - z.2, F z.1⟫_ℝ) (m ⊗ₘ ϑ.condKernel) := by
    rw [hϑ.compProd_condKernel]
    exact memLp_integrable_inner (memLp_fst_sub_snd hϑ) hF_ϑ
  have hsub_int : Integrable (fun z : E × E ↦ z.1 - z.2) (m ⊗ₘ ϑ.condKernel) := by
    rw [hϑ.compProd_condKernel]
    exact (memLp_fst_sub_snd hϑ).integrable one_le_two
  have hsub_ae := (Measure.integrable_compProd_iff hsub_int.aestronglyMeasurable).1 hsub_int
  have hrhs : ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ = ∫ x, ∫ y, ⟪x - y, F x⟫_ℝ ∂ϑ.condKernel x ∂m := by
    calc ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ
        = ∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂(m ⊗ₘ ϑ.condKernel) := by rw [hϑ.compProd_condKernel]
      _ = ∫ x, ∫ y, ⟪x - y, F x⟫_ℝ ∂ϑ.condKernel x ∂m := Measure.integral_compProd hinner_int
  rw [MeasureTheory.L2.inner_def, hrhs]
  refine integral_congr_ae ?_
  filter_upwards [barycentricDisplacementLp_coeFn hϑ, hsub_ae.1] with x hcoe hx
  rw [hcoe, barycentricDisplacement_apply]
  simpa only [real_inner_comm (F x)] using (integral_inner (𝕜 := ℝ) hx (F x)).symm

end BarycentricDisplacement

/-! ### 3. Upper Differential Bounds for `W₂² / 2` and `(1 / 2) log (1 + W₂²)` -/

section UpperDifferentialBounds

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Upper differential bound for `(1 / 2) W₂(·, ν)²` along pushforward variations**
(Ambrosio–Gigli–Savaré, *Gradient Flows*, 2nd ed., 2008, Theorem 10.2.2):
for any `W₂`-optimal coupling `ϑ` of `μ` and `ν`, `h : ℝ`, and `F ∈ L²(μ; E)`,
`(1 / 2) W₂((id + h • F)_# μ, ν)² - (1 / 2) W₂(μ, ν)²
  ≤ h ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ + (1 / 2) h² ‖F‖²`. -/
theorem wasserstein_sq_pushforward_add_smul_le {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ϑ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E))
    (h : ℝ) (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    (1 / 2 : ℝ) * dist (pushforwardAddSmul μ h F) ν ^ 2 - (1 / 2 : ℝ) * dist μ ν ^ 2 ≤
      h * ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ + (1 / 2 : ℝ) * h ^ 2 * ‖F‖ ^ 2 := by
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let n : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  let T : E → E := fun x ↦ x + h • F x
  have hTm : AEMeasurable T m := (memLp_id_add_smul μ h F).aestronglyMeasurable.aemeasurable
  have hπ : TauCeti.IsCoupling (ϑ.map (Prod.map T id))
      ((pushforwardAddSmul μ h F : ProbabilityMeasure E) : Measure E) n := by
    rw [coe_pushforwardAddSmul]
    simpa only [Measure.map_id] using hϑ.toIsCoupling.map₀ hTm aemeasurable_id
  have hF_ϑ : MemLp (fun z : E × E ↦ F z.1) 2 ϑ :=
    (Lp.memLp F).comp_measurePreserving hϑ.toIsCoupling.measurePreserving_fst
  have hi₁ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) ϑ :=
    integrable_norm_sub_sq_of_isCoupling hϑ.toIsCoupling
  have hi₂ : Integrable (fun z : E × E ↦ 2 * h * ⟪z.1 - z.2, F z.1⟫_ℝ) ϑ :=
    (memLp_integrable_inner (memLp_fst_sub_snd hϑ.toIsCoupling) hF_ϑ).const_mul (2 * h)
  have hi₁₂ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 + 2 * h * ⟪z.1 - z.2, F z.1⟫_ℝ) ϑ :=
    hi₁.add hi₂
  have hi₃ : Integrable (fun z : E × E ↦ h ^ 2 * ‖F z.1‖ ^ 2) ϑ :=
    hF_ϑ.norm.integrable_sq.const_mul (h ^ 2)
  have hFsq_asm : AEStronglyMeasurable (fun x : E ↦ ‖F x‖ ^ 2) m :=
    (Lp.aestronglyMeasurable F).norm.pow 2
  have hmap_aem : AEMeasurable (Prod.map T id) ϑ :=
    (hTm.comp_quasiMeasurePreserving
      hϑ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving).prodMk
      measurable_snd.aemeasurable
  have hstep : dist (pushforwardAddSmul μ h F) ν ^ 2 ≤
      dist μ ν ^ 2 + 2 * h * ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ +
        h ^ 2 * ‖F‖ ^ 2 := by
    calc dist (pushforwardAddSmul μ h F) ν ^ 2
        ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(ϑ.map (Prod.map T id)) :=
          TauCeti.WassersteinSpace.dist_sq_le_integral hπ
      _ = ∫ z, ‖T z.1 - z.2‖ ^ 2 ∂ϑ := by
          refine integral_map hmap_aem ?_
          exact ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
      _ = ∫ z, (‖z.1 - z.2‖ ^ 2 + 2 * h * ⟪z.1 - z.2, F z.1⟫_ℝ + h ^ 2 * ‖F z.1‖ ^ 2) ∂ϑ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          have hsub : T z.1 - z.2 = (z.1 - z.2) + h • F z.1 := by simp [T]; abel
          rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
          ring
      _ = (∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ) + 2 * h * (∫ z, ⟪z.1 - z.2, F z.1⟫_ℝ ∂ϑ) +
            h ^ 2 * (∫ z, ‖F z.1‖ ^ 2 ∂ϑ) := by
          rw [integral_add hi₁₂ hi₃, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
      _ = dist μ ν ^ 2 + 2 * h * ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ +
            h ^ 2 * ‖F‖ ^ 2 := by
          rw [← TauCeti.WassersteinSpace.dist_sq_eq_integral hϑ,
            ← inner_barycentricDisplacementLp hϑ.toIsCoupling F,
            hϑ.toIsCoupling.integral_comp_fst hFsq_asm, ← lp_norm_sq_eq_integral F]
  linarith

/-- **General three-plan upper differential bound for `(1 / 2) W₂(·, ν)²`**
(Ambrosio–Gigli–Savaré, *Gradient Flows*, 2nd ed., 2008, Theorem 10.2.2):
for any coupling `π` of `μ` and `μ'`, any `W₂`-optimal coupling `ϑ` of `μ` and `ν`, and any
three-plan `ϖ` on `E × E × E` projecting to `π` on `(1, 2)` and to `ϑ` on `(1, 3)`,
`(1 / 2) W₂(μ', ν)² - (1 / 2) W₂(μ, ν)² - ∫ ⟪x₁ - x₃, x₂ - x₁⟫ dϖ ≤ (1 / 2) ∫ ‖x₂ - x₁‖² dπ`. -/
theorem wasserstein_sq_plan_upper_bound {μ μ' ν : TauCeti.WassersteinSpace 2 E}
    {π ϑ : Measure (E × E)} {ϖ : Measure (E × E × E)}
    (hπ : TauCeti.IsCoupling π ((μ : ProbabilityMeasure E) : Measure E)
      ((μ' : ProbabilityMeasure E) : Measure E))
    (hϑ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ϑ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E))
    (hϖ₁ : ϖ.map (fun w ↦ (w.1, w.2.1)) = π)
    (hϖ₂ : ϖ.map (fun w ↦ (w.1, w.2.2)) = ϑ) :
    (1 / 2 : ℝ) * dist μ' ν ^ 2 - (1 / 2 : ℝ) * dist μ ν ^ 2 -
        ∫ w, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂ϖ ≤
      (1 / 2 : ℝ) * ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
  have hm₁₂ : Measurable (fun w : E × E × E ↦ (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm₁₃ : Measurable (fun w : E × E × E ↦ (w.1, w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm₂₃ : Measurable (fun w : E × E × E ↦ (w.2.1, w.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hmp₁₂ : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.1)) ϖ π := ⟨hm₁₂, hϖ₁⟩
  have hmp₁₃ : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.2)) ϖ ϑ := ⟨hm₁₃, hϖ₂⟩
  have hσ : TauCeti.IsCoupling (ϖ.map (fun w ↦ (w.2.1, w.2.2)))
      ((μ' : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hm₂₃]
      have hcomp : Prod.fst ∘ (fun w : E × E × E ↦ (w.2.1, w.2.2)) =
          Prod.snd ∘ (fun w : E × E × E ↦ (w.1, w.2.1)) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hm₁₂, hϖ₁]
      exact hπ.snd_eq
    · rw [Measure.snd, Measure.map_map measurable_snd hm₂₃]
      have hcomp : Prod.snd ∘ (fun w : E × E × E ↦ (w.2.1, w.2.2)) =
          Prod.snd ∘ (fun w : E × E × E ↦ (w.1, w.2.2)) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hm₁₃, hϖ₂]
      exact hϑ.toIsCoupling.snd_eq
  have hmem₁₃ : MemLp (fun w : E × E × E ↦ w.1 - w.2.2) 2 ϖ :=
    (memLp_fst_sub_snd hϑ.toIsCoupling).comp_measurePreserving hmp₁₃
  have hmem₂₁ : MemLp (fun w : E × E × E ↦ w.2.1 - w.1) 2 ϖ := by
    have hneg : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π := by
      convert (memLp_fst_sub_snd hπ).neg using 1
      ext z
      simp
    exact hneg.comp_measurePreserving hmp₁₂
  have hi₁ : Integrable (fun w : E × E × E ↦ ‖w.1 - w.2.2‖ ^ 2) ϖ := hmem₁₃.norm.integrable_sq
  have hi₂ : Integrable (fun w : E × E × E ↦ 2 * ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ) ϖ :=
    (memLp_integrable_inner hmem₁₃ hmem₂₁).const_mul 2
  have hi₁₂ : Integrable
      (fun w : E × E × E ↦ ‖w.1 - w.2.2‖ ^ 2 + 2 * ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ) ϖ :=
    hi₁.add hi₂
  have hi₃ : Integrable (fun w : E × E × E ↦ ‖w.2.1 - w.1‖ ^ 2) ϖ := hmem₂₁.norm.integrable_sq
  have hstep : dist μ' ν ^ 2 ≤
      dist μ ν ^ 2 + 2 * ∫ w, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂ϖ +
        ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
    calc dist μ' ν ^ 2
        ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(ϖ.map (fun w ↦ (w.2.1, w.2.2))) :=
          TauCeti.WassersteinSpace.dist_sq_le_integral hσ
      _ = ∫ w, ‖w.2.1 - w.2.2‖ ^ 2 ∂ϖ := by
          refine integral_map hm₂₃.aemeasurable ?_
          exact ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
      _ = ∫ w, (‖w.1 - w.2.2‖ ^ 2 + 2 * ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ +
            ‖w.2.1 - w.1‖ ^ 2) ∂ϖ := by
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          dsimp only
          have hsub : w.2.1 - w.2.2 = (w.1 - w.2.2) + (w.2.1 - w.1) := by abel
          rw [hsub, norm_add_sq_real]
      _ = (∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂ϖ) + 2 * (∫ w, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂ϖ) +
            ∫ w, ‖w.2.1 - w.1‖ ^ 2 ∂ϖ := by
          rw [integral_add hi₁₂ hi₃, integral_add hi₁ hi₂, integral_const_mul]
      _ = dist μ ν ^ 2 + 2 * ∫ w, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂ϖ +
            ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
          have h₁ : ∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂ϖ = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ϑ := by
            rw [← hϖ₂]
            exact (integral_map hm₁₃.aemeasurable
              ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable).symm
          have h₂ : ∫ w, ‖w.2.1 - w.1‖ ^ 2 ∂ϖ = ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
            rw [← hϖ₁]
            exact (integral_map hm₁₂.aemeasurable
              ((continuous_snd.sub continuous_fst).norm.pow 2).aestronglyMeasurable).symm
          rw [h₁, h₂, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hϑ]
  linarith

/-- **Upper differential bound for `(1 / 2) log (1 + W₂(·, ν)²)` along pushforward variations**:
combining `wasserstein_sq_pushforward_add_smul_le` with concavity of `log`. -/
theorem log_one_add_wasserstein_sq_pushforward_add_smul_le
    {μ ν : TauCeti.WassersteinSpace 2 E} {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ϑ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E))
    (h : ℝ) (F : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    (1 / 2 : ℝ) * Real.log (1 + dist (pushforwardAddSmul μ h F) ν ^ 2) -
        (1 / 2 : ℝ) * Real.log (1 + dist μ ν ^ 2) ≤
      (h * ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ + (1 / 2 : ℝ) * h ^ 2 * ‖F‖ ^ 2) /
        (1 + dist μ ν ^ 2) := by
  set a : ℝ := dist μ ν ^ 2
  set b : ℝ := dist (pushforwardAddSmul μ h F) ν ^ 2
  have ha : 0 < 1 + a := by positivity
  have hb : 0 < 1 + b := by positivity
  have hlog : Real.log (1 + b) - Real.log (1 + a) ≤ (b - a) / (1 + a) := by
    rw [← Real.log_div hb.ne' ha.ne']
    calc Real.log ((1 + b) / (1 + a))
        ≤ (1 + b) / (1 + a) - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      _ = (b - a) / (1 + a) := by field_simp [ha.ne']; ring
  have hdiff := wasserstein_sq_pushforward_add_smul_le hϑ h F
  calc (1 / 2 : ℝ) * Real.log (1 + b) - (1 / 2 : ℝ) * Real.log (1 + a)
      = (1 / 2 : ℝ) * (Real.log (1 + b) - Real.log (1 + a)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((b - a) / (1 + a)) := by nlinarith
    _ = ((1 / 2 : ℝ) * b - (1 / 2 : ℝ) * a) / (1 + a) := by ring
    _ ≤ (h * ⟪barycentricDisplacementLp hϑ.toIsCoupling, F⟫_ℝ + (1 / 2 : ℝ) * h ^ 2 * ‖F‖ ^ 2) /
          (1 + a) := div_le_div_of_nonneg_right hdiff ha.le

end UpperDifferentialBounds

/-! ### 4. Optimal Displacements and Optimal Displacement Cone -/

section OptimalDisplacementDefs

variable {E : Type u} [NormedAddCommGroup E] [MeasurableSpace E]

/-- An element `s ∈ L²(μ; E)` is an *optimal displacement* at `μ ∈ P₂(E)` when the map
`x ↦ x - s x` is a Kantorovich optimal transport map for the quadratic cost `edist²` from `μ`
to its pushforward `(id - s)_# μ`. -/
def IsOptimalDisplacement (μ : TauCeti.WassersteinSpace 2 E)
    (s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
    ((μ : ProbabilityMeasure E) : Measure E)
    (((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x - s x)) (fun x ↦ x - s x)

/-- Definition unfolding of `IsOptimalDisplacement`. -/
theorem isOptimalDisplacement_def (μ : TauCeti.WassersteinSpace 2 E)
    (s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsOptimalDisplacement μ s ↔
      TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        ((μ : ProbabilityMeasure E) : Measure E)
        (((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x - s x)) (fun x ↦ x - s x) :=
  Iff.rfl

end OptimalDisplacementDefs

section ConeOptimalDisplacementDefs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- An element `s ∈ L²(μ; E)` lies in the *optimal displacement cone* at `μ ∈ P₂(E)` if some
strictly positive scalar multiple `lam • s` is an optimal displacement. -/
def IsConeOptimalDisplacement (μ : TauCeti.WassersteinSpace 2 E)
    (s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ IsOptimalDisplacement μ (lam • s)

/-- Unfolding characterization of `IsConeOptimalDisplacement`. -/
theorem isConeOptimalDisplacement_iff (μ : TauCeti.WassersteinSpace 2 E)
    (s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsConeOptimalDisplacement μ s ↔ ∃ lam : ℝ, 0 < lam ∧ IsOptimalDisplacement μ (lam • s) :=
  Iff.rfl

/-- Every optimal displacement lies in the optimal displacement cone (with scale `1`). -/
theorem IsOptimalDisplacement.isConeOptimalDisplacement {μ : TauCeti.WassersteinSpace 2 E}
    {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hs : IsOptimalDisplacement μ s) :
    IsConeOptimalDisplacement μ s :=
  ⟨1, zero_lt_one, by simpa only [one_smul] using hs⟩

end ConeOptimalDisplacementDefs

section OptimalDisplacement

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Cyclical monotonicity characterization of optimal displacements**: `s ∈ L²(μ; E)` is an
optimal displacement at `μ ∈ P₂(E)` if and only if there is a full `μ`-measure set `A` on which
`∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ ≤ ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ` for every finite family
`x : Fin n → E` in `A` and every permutation `σ`. -/
theorem isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le
    (μ : TauCeti.WassersteinSpace 2 E)
    (s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsOptimalDisplacement μ s ↔
      ∃ A : Set E, (∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), x ∈ A) ∧
        ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ A) → ∀ σ : Equiv.Perm (Fin n),
          ∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ ≤ ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := by
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let T : E → E := fun x ↦ x - s x
  have hT_meas : Measurable T := measurable_id.sub (Lp.stronglyMeasurable s).measurable
  have hT_aem : AEMeasurable T m := hT_meas.aemeasurable
  have hT_memLp : MemLp T 2 m := μ.hasFiniteMoment.memLp_id.sub (Lp.memLp s)
  have hν_memLp : MemLp id 2 (m.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hT_aem).2 hT_memLp
  have hLaw : HasLaw T (m.map T) m := ⟨hT_aem, rfl⟩
  have hc_aem : AEMeasurable (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) (TauCeti.graphPlan T m) :=
    (measurable_edist.pow_const (2 : ℝ)).aemeasurable
  constructor
  · intro hs
    have hopt_edist : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (TauCeti.graphPlan T m) m (m.map T) :=
      (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hLaw hc_aem).1 hs
    have hopt_half : TauCeti.IsOptimalCoupling
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (TauCeti.graphPlan T m) m (m.map T) :=
      TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hopt_edist
    have hfin : TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        m (m.map T) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_graphPlan_map hT_aem) _)
      rw [(TauCeti.isCoupling_graphPlan_map hT_aem).lintegral_norm_sub_sq_div_two
        μ.hasFiniteMoment.memLp_id hν_memLp]
      exact ENNReal.ofReal_ne_top
    have hcm_supp : TauCeti.IsCyclicallyMonotone (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / 2)
        (TauCeti.graphPlan T m).support :=
      (TauCeti.isCyclicallyMonotone_ofReal_iff fun _ ↦ by positivity).1
        (hopt_half.isCyclicallyMonotone_support TauCeti.continuous_ofReal_norm_sub_sq_div_two hfin)
    have hcm_inner := TauCeti.isCyclicallyMonotone_norm_sub_sq_div_two_iff_forall_sum_inner_le.1
      hcm_supp
    refine ⟨{x | (x, T x) ∈ (TauCeti.graphPlan T m).support}, ?_, ?_⟩
    · exact TauCeti.ae_of_ae_graphPlan hT_aem (TauCeti.graphPlan T m).support_mem_ae
    · intro n x hx σ
      have hle := hcm_inner n x (fun i ↦ T (x i)) hx σ
      have h1 : ∑ i, ⟪x i, T (x (σ i))⟫_ℝ =
          ∑ i, ⟪x i, x (σ i)⟫_ℝ - ∑ i, ⟪x i, s (x (σ i))⟫_ℝ := by
        simp_rw [T, inner_sub_right, Finset.sum_sub_distrib]
      have h2 : ∑ i, ⟪x i, T (x i)⟫_ℝ =
          ∑ i, ⟪x i, x i⟫_ℝ - ∑ i, ⟪x i, s (x i)⟫_ℝ := by
        simp_rw [T, inner_sub_right, Finset.sum_sub_distrib]
      have h3 : ∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ =
          ∑ i, ⟪x i, s (x i)⟫_ℝ - ∑ i, ⟪x i, s (x (σ i))⟫_ℝ := by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib]
      have h4 : ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ =
          ∑ i, ⟪x i, x i⟫_ℝ - ∑ i, ⟪x i, x (σ i)⟫_ℝ := by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib]
      linarith
  · rintro ⟨A, hA, hcm⟩
    obtain ⟨N, hAN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hA)
    let B : Set E := Nᶜ
    have hB_meas : MeasurableSet B := hN_meas.compl
    have hBA : B ⊆ A := fun x hx ↦ by
      by_contra hnot
      exact hx (hAN hnot)
    have hB_ae : ∀ᵐ x ∂m, x ∈ B := by
      rw [ae_iff]
      simpa only [B, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hN_zero
    let S : Set (E × E) := {z : E × E | z.1 ∈ B ∧ z.2 = T z.1}
    have hS_meas : MeasurableSet S :=
      (measurable_fst hB_meas).inter
        (measurableSet_eq_fun measurable_snd (hT_meas.comp measurable_fst))
    have hS_ae : ∀ᵐ z ∂TauCeti.graphPlan T m, z ∈ S := by
      rw [TauCeti.ae_graphPlan_iff hT_aem (P := (· ∈ S)) hS_meas]
      filter_upwards [hB_ae] with x hx
      exact ⟨hx, rfl⟩
    have hS_cm : TauCeti.IsCyclicallyMonotone (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / 2) S := by
      rw [TauCeti.isCyclicallyMonotone_norm_sub_sq_div_two_iff_forall_sum_inner_le]
      intro n x y hxy σ
      have hxA : ∀ i, x i ∈ A := fun i ↦ hBA (hxy i).1
      have hy : ∀ i, y i = T (x i) := fun i ↦ (hxy i).2
      have hle := hcm n x hxA σ
      have h1 : ∑ i, ⟪x i, y (σ i)⟫_ℝ =
          ∑ i, ⟪x i, x (σ i)⟫_ℝ - ∑ i, ⟪x i, s (x (σ i))⟫_ℝ := by
        simp_rw [hy, T, inner_sub_right, Finset.sum_sub_distrib]
      have h2 : ∑ i, ⟪x i, y i⟫_ℝ =
          ∑ i, ⟪x i, x i⟫_ℝ - ∑ i, ⟪x i, s (x i)⟫_ℝ := by
        simp_rw [hy, T, inner_sub_right, Finset.sum_sub_distrib]
      have h3 : ∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ =
          ∑ i, ⟪x i, s (x i)⟫_ℝ - ∑ i, ⟪x i, s (x (σ i))⟫_ℝ := by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib]
      have h4 : ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ =
          ∑ i, ⟪x i, x i⟫_ℝ - ∑ i, ⟪x i, x (σ i)⟫_ℝ := by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib]
      linarith
    have hopt_half :=
      TauCeti.IsCoupling.isOptimalCoupling_of_isCyclicallyMonotone_norm_sub_sq_div_two
        (TauCeti.isCoupling_graphPlan_map hT_aem)
        μ.hasFiniteMoment.memLp_id hν_memLp hS_cm hS_ae
    have hopt_edist := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
    exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hLaw hc_aem).2 hopt_edist

/-- The zero displacement is always optimal. -/
@[simp]
theorem isOptimalDisplacement_zero (μ : TauCeti.WassersteinSpace 2 E) :
    IsOptimalDisplacement μ 0 := by
  rw [isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le]
  refine ⟨{x | (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x = 0},
    Lp.coeFn_zero E 2 ((μ : ProbabilityMeasure E) : Measure E), ?_⟩
  intro n x hx σ
  have hlhs : ∑ i, ⟪x i, (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (x i) -
      (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (x (σ i))⟫_ℝ = 0 := by
    simp only [Set.mem_ofPred_eq] at hx
    simp only [hx, sub_self, inner_zero_right, Finset.sum_const_zero]
  rw [hlhs]
  exact sum_inner_sub_perm_nonneg x σ

/-- The zero displacement lies in the optimal displacement cone. -/
@[simp]
theorem isConeOptimalDisplacement_zero (μ : TauCeti.WassersteinSpace 2 E) :
    IsConeOptimalDisplacement μ 0 :=
  (isOptimalDisplacement_zero μ).isConeOptimalDisplacement

/-- **Barycentric projection of a `W₂`-optimal coupling is an optimal displacement**
(Jimenez–Marigonda–Quincampoix, *Calc. Var. PDE* 59 (2020), Lemma 4):
if `ϑ` is a `W₂`-optimal coupling between `μ` and `ν`, then
`barycentricDisplacementLp hϑ.toIsCoupling` is an optimal displacement at `μ`. -/
theorem isOptimalDisplacement_barycentricDisplacementLp {μ ν : TauCeti.WassersteinSpace 2 E}
    {ϑ : Measure (E × E)}
    (hϑ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ϑ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E)) :
    IsOptimalDisplacement μ (barycentricDisplacementLp hϑ.toIsCoupling) := by
  have : IsFiniteMeasure ϑ := hϑ.toIsCoupling.isFiniteMeasure
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let n : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  let s : Lp E 2 m := barycentricDisplacementLp hϑ.toIsCoupling
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ϑ m n :=
    TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hϑ
  have hfin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) m n ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν
  have hcm_supp : TauCeti.IsCyclicallyMonotone (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / 2) ϑ.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff fun _ ↦ by positivity).1
      (hopt_half.isCyclicallyMonotone_support TauCeti.continuous_ofReal_norm_sub_sq_div_two hfin)
  have hcm_inner := TauCeti.isCyclicallyMonotone_norm_sub_sq_div_two_iff_forall_sum_inner_le.1
    hcm_supp
  have hsupp_ae : ∀ᵐ x ∂m, ∀ᵐ y ∂ϑ.condKernel x, (x, y) ∈ ϑ.support := by
    have hsm : MeasurableSet ϑ.support := ϑ.isClosed_support.measurableSet
    rw [← Measure.ae_compProd_iff (p := (· ∈ ϑ.support)) hsm,
      hϑ.toIsCoupling.compProd_condKernel]
    exact ϑ.support_mem_ae
  have hsnd_int : Integrable (fun z : E × E ↦ z.2) (m ⊗ₘ ϑ.condKernel) := by
    rw [hϑ.toIsCoupling.compProd_condKernel]
    exact (ν.hasFiniteMoment.memLp_id.comp_measurePreserving
      hϑ.toIsCoupling.measurePreserving_snd).integrable one_le_two
  have hid_ae : ∀ᵐ x ∂m, Integrable (fun y : E ↦ y) (ϑ.condKernel x) :=
    ((Measure.integrable_compProd_iff hsnd_int.aestronglyMeasurable).1 hsnd_int).1
  rw [isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le]
  refine ⟨{x | (∀ᵐ y ∂ϑ.condKernel x, (x, y) ∈ ϑ.support) ∧
      Integrable (fun y : E ↦ y) (ϑ.condKernel x) ∧
      s x = barycentricDisplacement ϑ x}, ?_, ?_⟩
  · filter_upwards [hsupp_ae, hid_ae, barycentricDisplacementLp_coeFn hϑ.toIsCoupling] with
      x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro n x hx σ
    let P : Measure (Fin n → E) := Measure.pi (fun i ↦ ϑ.condKernel (x i))
    have hT_eq : ∀ i, x i - s (x i) = ∫ y, y ∂ϑ.condKernel (x i) := by
      intro i
      rw [(hx i).2.2, barycentricDisplacement_apply,
        integral_sub (integrable_const (x i)) (hx i).2.1, integral_const]
      simp [measureReal_def]
    have hP_supp : ∀ᵐ y ∂P, ∀ i, (x i, y i) ∈ ϑ.support := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (fun j ↦ ϑ.condKernel (x j)) i).quasiMeasurePreserving.ae
        (hx i).1
    have hP_int : ∀ i j : Fin n, Integrable (fun y : Fin n → E ↦ ⟪x i, y j⟫_ℝ) P := fun i j ↦ by
      have hev := measurePreserving_eval (fun k ↦ ϑ.condKernel (x k)) j
      have hi : Integrable (fun z : E ↦ ⟪x i, z⟫_ℝ) (ϑ.condKernel (x j)) :=
        (hx j).2.1.const_inner (𝕜 := ℝ) (x i)
      exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hi).comp_measurePreserving hev)
    have hP_val : ∀ i j : Fin n,
        ∫ y, ⟪x i, y j⟫_ℝ ∂P = ⟪x i, x j - s (x j)⟫_ℝ := fun i j ↦ by
      have hev := measurePreserving_eval (fun k ↦ ϑ.condKernel (x k)) j
      have hmap : ∫ y, ⟪x i, y j⟫_ℝ ∂P = ∫ z, ⟪x i, z⟫_ℝ ∂ϑ.condKernel (x j) := by
        rw [← hev.map_eq]
        exact (integral_map (measurable_pi_apply j).aemeasurable
          (continuous_const.inner continuous_id).aestronglyMeasurable).symm
      rw [hmap, integral_inner (𝕜 := ℝ) (hx j).2.1 (x i), ← hT_eq j]
    have hle_int : ∫ y, (∑ i, ⟪x i, y (σ i)⟫_ℝ) ∂P ≤ ∫ y, (∑ i, ⟪x i, y i⟫_ℝ) ∂P := by
      refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hP_int i (σ i))
        (integrable_finsetSum _ fun i _ ↦ hP_int i i) ?_
      filter_upwards [hP_supp] with y hy
      exact hcm_inner n x y hy σ
    rw [integral_finsetSum _ fun i _ ↦ hP_int i (σ i),
      integral_finsetSum _ fun i _ ↦ hP_int i i] at hle_int
    simp_rw [hP_val, inner_sub_right, Finset.sum_sub_distrib] at hle_int
    have h3 : ∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ =
        ∑ i, ⟪x i, s (x i)⟫_ℝ - ∑ i, ⟪x i, s (x (σ i))⟫_ℝ := by
      simp_rw [inner_sub_right, Finset.sum_sub_distrib]
    have h4 : ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ =
        ∑ i, ⟪x i, x i⟫_ℝ - ∑ i, ⟪x i, x (σ i)⟫_ℝ := by
      simp_rw [inner_sub_right, Finset.sum_sub_distrib]
    linarith

/-- Optimal displacements are closed under scaling by `t ∈ [0, 1]`. -/
theorem isOptimalDisplacement_smul_of_mem_Icc {μ : TauCeti.WassersteinSpace 2 E}
    {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hs : IsOptimalDisplacement μ s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalDisplacement μ (t • s) := by
  rw [isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le] at hs ⊢
  obtain ⟨A, hA, hcm⟩ := hs
  refine ⟨A ∩ {x | (t • s) x = t • s x}, ?_, ?_⟩
  · filter_upwards [hA, Lp.coeFn_smul t s] with x hx hsm
    exact ⟨hx, hsm⟩
  · intro n x hx σ
    have hrewrite : ∑ i, ⟪x i, (t • s) (x i) - (t • s) (x (σ i))⟫_ℝ =
        t * ∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hx i).2, (hx (σ i)).2, ← smul_sub, inner_smul_right]
    rw [hrewrite]
    have h1 := hcm n x (fun i ↦ (hx i).1) σ
    have hnn := sum_inner_sub_perm_nonneg x σ
    nlinarith [ht.1, ht.2]

/-- The set of optimal displacements at `μ ∈ P₂(E)` is closed in `L²(μ; E)`. -/
theorem isClosed_setOf_isOptimalDisplacement (μ : TauCeti.WassersteinSpace 2 E) :
    IsClosed {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) |
      IsOptimalDisplacement μ s} := by
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  rw [← isSeqClosed_iff_isClosed]
  intro seq s hseq hlim
  have heLp : Tendsto (fun k ↦ eLpNorm ((seq k : E → E) - (s : E → E)) 2 m) atTop (𝓝 0) := by
    have hdist : Tendsto (fun k ↦ ENNReal.ofReal ‖seq k - s‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
    rw [ENNReal.ofReal_zero] at hdist
    refine hdist.congr fun k ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (seq k) s)
  have hmeas : TendstoInMeasure m (fun k x ↦ seq k x) atTop (fun x ↦ s x) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp
  obtain ⟨ns, _, hae_lim⟩ := hmeas.exists_seq_tendsto_ae
  have hcm_all : ∀ k, ∃ A : Set E, (∀ᵐ x ∂m, x ∈ A) ∧
      ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ A) → ∀ σ : Equiv.Perm (Fin n),
        ∑ i, ⟪x i, seq (ns k) (x i) - seq (ns k) (x (σ i))⟫_ℝ ≤
          ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := fun k ↦
    (isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le μ (seq (ns k))).1 (hseq (ns k))
  choose A hA_ae hA_cm using hcm_all
  change IsOptimalDisplacement μ s
  rw [isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le]
  refine ⟨(⋂ k, A k) ∩ {x | Tendsto (fun k ↦ seq (ns k) x) atTop (𝓝 (s x))}, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hA_ae, hae_lim] with x hx hlimx
    exact ⟨Set.mem_iInter.2 hx, hlimx⟩
  · intro n x hx σ
    have htend : Tendsto (fun k ↦ ∑ i, ⟪x i, seq (ns k) (x i) - seq (ns k) (x (σ i))⟫_ℝ)
        atTop (𝓝 (∑ i, ⟪x i, s (x i) - s (x (σ i))⟫_ℝ)) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact tendsto_const_nhds.inner (((hx i).2).sub (hx (σ i)).2)
    refine le_of_tendsto htend (.of_forall fun k ↦ ?_)
    exact hA_cm k n x (fun i ↦ Set.mem_iInter.1 (hx i).1 k) σ

/-- Finite nonnegative sub-convex combinations of optimal displacements remain optimal
displacements. -/
theorem isOptimalDisplacement_finset_sum {ι : Type*} {μ : TauCeti.WassersteinSpace 2 E}
    {I : Finset ι} {w : ι → ℝ} {s : ι → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hw : ∀ k ∈ I, 0 ≤ w k) (hw_le : ∑ k ∈ I, w k ≤ 1)
    (hs : ∀ k ∈ I, IsOptimalDisplacement μ (s k)) :
    IsOptimalDisplacement μ (∑ k ∈ I, w k • s k) := by
  classical
  let m : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  have hcm_all : ∀ k : I, ∃ A : Set E, (∀ᵐ x ∂m, x ∈ A) ∧
      ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ A) → ∀ σ : Equiv.Perm (Fin n),
        ∑ i, ⟪x i, s k.1 (x i) - s k.1 (x (σ i))⟫_ℝ ≤ ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := fun k ↦
    (isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le μ (s k.1)).1 (hs k.1 k.2)
  choose A hA_ae hA_cm using hcm_all
  have hsum_ae : ∀ᵐ x ∂m, (∑ k ∈ I, w k • s k) x = ∑ k ∈ I, w k • s k x := by
    have h1 := Lp.coeFn_fun_finsetSum I (fun k ↦ w k • s k)
    have h2 : ∀ᵐ x ∂m, ∀ k : I, (w k.1 • s k.1) x = w k.1 • s k.1 x :=
      ae_all_iff.2 fun k ↦ Lp.coeFn_smul (w k.1) (s k.1)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun k hk ↦ hx2 ⟨k, hk⟩
  rw [isOptimalDisplacement_iff_exists_ae_forall_sum_inner_le]
  refine ⟨(⋂ k : I, A k) ∩ {x | (∑ k ∈ I, w k • s k) x = ∑ k ∈ I, w k • s k x}, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hA_ae, hsum_ae] with x hx hsx
    exact ⟨Set.mem_iInter.2 hx, hsx⟩
  · intro n x hx σ
    have hrewrite :
        ∑ i, ⟪x i, (∑ k ∈ I, w k • s k) (x i) - (∑ k ∈ I, w k • s k) (x (σ i))⟫_ℝ =
          ∑ k ∈ I, w k * ∑ i, ⟪x i, s k (x i) - s k (x (σ i))⟫_ℝ := by
      have hterm : ∀ i, ⟪x i, (∑ k ∈ I, w k • s k) (x i) - (∑ k ∈ I, w k • s k) (x (σ i))⟫_ℝ =
          ∑ k ∈ I, w k * ⟪x i, s k (x i) - s k (x (σ i))⟫_ℝ := fun i ↦ by
        rw [(hx i).2, (hx (σ i)).2, ← Finset.sum_sub_distrib, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_sub, inner_smul_right]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hrewrite]
    calc ∑ k ∈ I, w k * ∑ i, ⟪x i, s k (x i) - s k (x (σ i))⟫_ℝ
        ≤ ∑ k ∈ I, w k * ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw k hk)
          exact hA_cm ⟨k, hk⟩ n x (fun i ↦ Set.mem_iInter.1 (hx i).1 ⟨k, hk⟩) σ
      _ = (∑ k ∈ I, w k) * ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ :=
          mul_le_mul_of_nonneg_right hw_le (sum_inner_sub_perm_nonneg x σ)
      _ = ∑ i, ⟪x i, x i - x (σ i)⟫_ℝ := one_mul _

/-- The set of optimal displacements at `μ ∈ P₂(E)` is convex. -/
theorem convex_setOf_isOptimalDisplacement (μ : TauCeti.WassersteinSpace 2 E) :
    Convex ℝ {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) |
      IsOptimalDisplacement μ s} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have h := isOptimalDisplacement_finset_sum (μ := μ) (I := Finset.univ)
    (w := ![a, b]) (s := ![s₁, s₂])
    (fun k _ ↦ by fin_cases k <;> simpa using ‹_›)
    (by simp [Fin.sum_univ_two, hab])
    (fun k _ ↦ by fin_cases k <;> simpa using ‹_›)
  simpa [Fin.sum_univ_two] using h

/-- **Infinite sub-convex series of optimal displacements**
(Jimenez–Marigonda–Quincampoix, *Calc. Var. PDE* 59 (2020), Lemma 5):
if each `s k` is an optimal displacement, `w k ≥ 0` is summable with `∑' k, w k ≤ 1`, and
`∑' k, w k • s k` converges in `L²(μ; E)`, then `∑' k, w k • s k` is an optimal displacement. -/
theorem isOptimalDisplacement_tsum {μ : TauCeti.WassersteinSpace 2 E} {w : ℕ → ℝ}
    {s : ℕ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1)
    (hs : ∀ k, IsOptimalDisplacement μ (s k))
    (hsum : Summable fun k ↦ w k • s k) :
    IsOptimalDisplacement μ (∑' k, w k • s k) := by
  have hpart : ∀ N : ℕ, IsOptimalDisplacement μ (∑ k ∈ Finset.range N, w k • s k) := fun N ↦
    isOptimalDisplacement_finset_sum (fun k _ ↦ hw k)
      ((hw_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hw k).trans hw_le)
      (fun k _ ↦ hs k)
  exact (isClosed_setOf_isOptimalDisplacement μ).mem_of_tendsto
    hsum.hasSum.tendsto_sum_nat (.of_forall hpart)

/-- The optimal displacement cone is closed under nonnegative scalar multiplication. -/
theorem isConeOptimalDisplacement_smul {μ : TauCeti.WassersteinSpace 2 E}
    {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hs : IsConeOptimalDisplacement μ s) {a : ℝ} (ha : 0 ≤ a) :
    IsConeOptimalDisplacement μ (a • s) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simpa only [zero_smul] using isConeOptimalDisplacement_zero μ
  · obtain ⟨lam, hlam, hopt⟩ := hs
    refine ⟨lam / a, div_pos hlam hpos, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hpos.ne']
    exact hopt

/-- The optimal displacement cone is closed under addition. -/
theorem isConeOptimalDisplacement_add {μ : TauCeti.WassersteinSpace 2 E}
    {s₁ s₂ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hs₁ : IsConeOptimalDisplacement μ s₁) (hs₂ : IsConeOptimalDisplacement μ s₂) :
    IsConeOptimalDisplacement μ (s₁ + s₂) := by
  obtain ⟨lam₁, hlam₁, hopt₁⟩ := hs₁
  obtain ⟨lam₂, hlam₂, hopt₂⟩ := hs₂
  set lam : ℝ := (lam₁⁻¹ + lam₂⁻¹)⁻¹
  have hden : 0 < lam₁⁻¹ + lam₂⁻¹ := add_pos (inv_pos.2 hlam₁) (inv_pos.2 hlam₂)
  have hlam : 0 < lam := inv_pos.2 hden
  refine ⟨lam, hlam, ?_⟩
  have hdecomp : lam • (s₁ + s₂) =
      (lam / lam₁) • (lam₁ • s₁) + (lam / lam₂) • (lam₂ • s₂) := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hlam₁.ne', div_mul_cancel₀ _ hlam₂.ne']
  rw [hdecomp]
  have hw₁ : 0 ≤ lam / lam₁ := div_nonneg hlam.le hlam₁.le
  have hw₂ : 0 ≤ lam / lam₂ := div_nonneg hlam.le hlam₂.le
  have hsum : lam / lam₁ + lam / lam₂ = 1 := by
    simp only [lam]
    field_simp [hlam₁.ne', hlam₂.ne', hden.ne']
  exact convex_setOf_isOptimalDisplacement μ hopt₁ hopt₂ hw₁ hw₂ hsum

/-- The optimal displacement cone at `μ ∈ P₂(E)` is a convex subset of `L²(μ; E)`. -/
theorem convex_setOf_isConeOptimalDisplacement (μ : TauCeti.WassersteinSpace 2 E) :
    Convex ℝ {s : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) |
      IsConeOptimalDisplacement μ s} := fun _ hs₁ _ hs₂ _ _ ha hb _ ↦
  isConeOptimalDisplacement_add (isConeOptimalDisplacement_smul hs₁ ha)
    (isConeOptimalDisplacement_smul hs₂ hb)

/-- Summable nonnegative series of optimal displacements lie in the optimal displacement cone
(Jimenez–Marigonda–Quincampoix, *Calc. Var. PDE* 59 (2020), Lemma 5). -/
theorem isConeOptimalDisplacement_tsum_of_isOptimalDisplacement
    {μ : TauCeti.WassersteinSpace 2 E} {w : ℕ → ℝ}
    {s : ℕ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    (hs : ∀ k, IsOptimalDisplacement μ (s k))
    (hsum : Summable fun k ↦ w k • s k) :
    IsConeOptimalDisplacement μ (∑' k, w k • s k) := by
  set W : ℝ := ∑' k, w k
  have hW_nonneg : 0 ≤ W := tsum_nonneg hw
  rcases hW_nonneg.eq_or_lt with hW0 | hWpos
  · have hw0 : ∀ k, w k = 0 := fun k ↦ by
      by_contra hne
      have hpos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hne)
      have hle : w k ≤ W := hw_sum.le_tsum k fun j _ ↦ hw j
      linarith
    have hzero : (∑' k, w k • s k) = 0 := by simp [hw0]
    rw [hzero]
    exact isConeOptimalDisplacement_zero μ
  · refine ⟨W⁻¹, inv_pos.2 hWpos, ?_⟩
    have hsmul : W⁻¹ • (∑' k, w k • s k) = ∑' k, (W⁻¹ * w k) • s k := by
      rw [← hsum.hasSum.const_smul W⁻¹ |>.tsum_eq]
      congr 1; ext k; rw [smul_smul]
    rw [hsmul]
    refine isOptimalDisplacement_tsum (fun k ↦ mul_nonneg (inv_nonneg.2 hWpos.le) (hw k))
      (hw_sum.mul_left W⁻¹) ?_ hs ?_
    · rw [tsum_mul_left, inv_mul_cancel₀ hWpos.ne']
    · simpa only [mul_smul] using hsum.const_smul W⁻¹

/-- Scaled summable nonnegative series in the optimal displacement cone remain in the cone
whenever the ratio of weights to optimal scaling factors is summable. -/
theorem isConeOptimalDisplacement_tsum {μ : TauCeti.WassersteinSpace 2 E}
    {w r : ℕ → ℝ} {s : ℕ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hr : ∀ k, 0 < r k) (hs : ∀ k, IsOptimalDisplacement μ (r k • s k))
    (hw : ∀ k, 0 ≤ w k) (hwr_sum : Summable fun k ↦ w k / r k)
    (hsum : Summable fun k ↦ w k • s k) :
    IsConeOptimalDisplacement μ (∑' k, w k • s k) := by
  have heq : (fun k ↦ w k • s k) = fun k ↦ (w k / r k) • (r k • s k) := by
    ext k
    rw [smul_smul, div_mul_cancel₀ _ (hr k).ne']
  rw [heq] at hsum ⊢
  exact isConeOptimalDisplacement_tsum_of_isOptimalDisplacement
    (fun k ↦ div_nonneg (hw k) (hr k).le) hwr_sum hs hsum

end OptimalDisplacement

end OptimalTransport
