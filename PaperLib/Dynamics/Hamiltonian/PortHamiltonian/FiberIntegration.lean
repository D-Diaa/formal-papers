module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Product-`L²` Fiber Integration, Pullback Adjointness, and Support Containment

Given measurable spaces `(α, μ)` and `(β, ν)` and a real normed or Banach space `E`, integrating a
function `f : α × β → E` over the second factor `(β, ν)` defines the base function
`x ↦ ∫ y, f (x, y) ∂ν`, while precomposing `v : α → E` with `Prod.fst` lifts `v` to the
fiber-constant function `(x, y) ↦ v x`. When `(β, ν)` is a finite measure space, these two
operations induce continuous linear operators between `Lp E 2 (μ.prod ν)` and `Lp E 2 μ` that are
mutually Hilbert-space adjoint whenever `μ` is s-finite (in particular, `σ`-finite) and `E` is a
real Hilbert space.

## Main declarations

- `PaperLib.MeasureTheory.MemLp.ae_memLp_snd`, `PaperLib.MeasureTheory.MemLp.ae_memLp_fst`:
  almost-everywhere slice membership in `Lᵖ` along both factors for `0 ≤ p ≤ ∞`.
- `PaperLib.MeasureTheory.norm_integral_sq_le_sq_integral_norm`,
  `PaperLib.MeasureTheory.MemLp.sq_integral_norm_le_measureReal_univ_mul_integral_norm_sq`,
  `PaperLib.MeasureTheory.MemLp.norm_integral_sq_le_measureReal_univ_mul_integral_norm_sq`: slice
  Cauchy–Schwarz bounds on finite measure spaces.
- `PaperLib.MeasureTheory.eLpNorm_integral_fiber_le`,
  `PaperLib.MeasureTheory.MemLp.integral_fiber`: `Lᵖ` seminorm and membership bounds for fiber
  integration when `1 ≤ p ≤ ∞` and `ν` is finite.
- `PaperLib.MeasureTheory.MemLp.integral_norm_integral_fiber_sq_le`,
  `PaperLib.MeasureTheory.MemLp.integral_sq_integral_norm_fiber_le`,
  `PaperLib.MeasureTheory.MemLp.integral_norm_integral_fiber_sq_le_measureReal_univ_mul`: iterated
  `L²` Cauchy–Schwarz inequality chain.
- `PaperLib.MeasureTheory.Lp.fiberIntegralCLM`, `PaperLib.MeasureTheory.Lp.fiberIntegralCLM_def`,
  `PaperLib.MeasureTheory.Lp.coeFn_fiberIntegralCLM`,
  `PaperLib.MeasureTheory.Lp.norm_fiberIntegralCLM_apply_sq_le`,
  `PaperLib.MeasureTheory.Lp.norm_fiberIntegralCLM_apply_le`,
  `PaperLib.MeasureTheory.Lp.norm_fiberIntegralCLM_le`,
  `PaperLib.MeasureTheory.Lp.norm_fiberIntegralCLM`: bounded fiber-integration operator
  `Lp E 2 (μ.prod ν) →L[ℝ] Lp E 2 μ` and its norm bounds.
- `PaperLib.MeasureTheory.Lp.fstPullbackCLM`, `PaperLib.MeasureTheory.Lp.fstPullbackCLM_def`,
  `PaperLib.MeasureTheory.Lp.coeFn_fstPullbackCLM`,
  `PaperLib.MeasureTheory.Lp.norm_fstPullbackCLM_apply`,
  `PaperLib.MeasureTheory.Lp.norm_fstPullbackCLM_apply_sq`,
  `PaperLib.MeasureTheory.Lp.fiberIntegralCLM_fstPullbackCLM`,
  `PaperLib.MeasureTheory.Lp.fiberIntegralCLM_comp_fstPullbackCLM`: bounded first-coordinate
  pullback operator `Lp E 2 μ →L[ℝ] Lp E 2 (μ.prod ν)`, exact norm scaling, and section identity.
- `PaperLib.MeasureTheory.Lp.inner_fstPullbackCLM_right`,
  `PaperLib.MeasureTheory.Lp.inner_fstPullbackCLM_left`,
  `PaperLib.MeasureTheory.Lp.adjoint_fstPullbackCLM`,
  `PaperLib.MeasureTheory.Lp.adjoint_fiberIntegralCLM`: Fubini inner-product duality and
  Hilbert-space adjointness `(fstPullbackCLM μ ν E).adjoint = fiberIntegralCLM μ ν E` and
  `(fiberIntegralCLM μ ν E).adjoint = fstPullbackCLM μ ν E`.
- `PaperLib.MeasureTheory.support_integral_fiber_subset`,
  `PaperLib.MeasureTheory.support_setIntegral_fiber_subset`,
  `PaperLib.MeasureTheory.tsupport_integral_fiber_subset_closure`,
  `PaperLib.MeasureTheory.tsupport_integral_fiber_subset`,
  `PaperLib.MeasureTheory.IsCompact.tsupport_setIntegral_fiber_subset`: algebraic and topological
  support non-expansion in the base variable.
- `PaperLib.MeasureTheory.Lp.norm_fiberIntegralCLM_const_one_Icc_sq`,
  `PaperLib.MeasureTheory.Lp.fiberIntegralCLM_snd_sub_one_Icc`,
  `PaperLib.MeasureTheory.memLp_two_indicator_Icc_mul_inv_Ici_not_integrable_fiber`: attainment and
  strictness witnesses on `[0, 1] × [0, 2]` and infinite-measure sharpness witness on `ℝ × ℝ`.
-/

public section

noncomputable section

open Filter Function Set
open scoped ENNReal NNReal Topology

/-! ### Slice `MemLp` membership and Cauchy–Schwarz estimates -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SliceMemLp

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [TopologicalSpace ε] [ContinuousENorm ε]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} {f : α × β → ε}

/-- If `f ∈ Lᵖ(μ ⊗ ν)` with `ν` s-finite (`0 ≤ p ≤ ∞`), then for `μ`-almost every `x : α` the
fiber slice `y ↦ f (x, y)` belongs to `Lᵖ(ν)`. -/
theorem MemLp.ae_memLp_snd [SFinite ν] (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) p ν :=
  hf.ae_memLp_prod_right

/-- If `f ∈ Lᵖ(μ ⊗ ν)` with both `μ` and `ν` s-finite (`0 ≤ p ≤ ∞`), then for `ν`-almost every
`y : β` the base slice `x ↦ f (x, y)` belongs to `Lᵖ(μ)`. -/
theorem MemLp.ae_memLp_fst [SFinite μ] [SFinite ν] (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x, y)) p μ :=
  MemLp.ae_memLp_snd (hf.comp_measurePreserving Measure.measurePreserving_swap)

end SliceMemLp

section SliceCauchySchwarz

variable {β E : Type*} [MeasurableSpace β] {ν : Measure β} [NormedAddCommGroup E]

/-- On a finite measure space `(β, ν)`, for any `g ∈ L²(ν; E)` the squared integral of `‖g‖` is
at most `ν.real Set.univ * ∫ y, ‖g y‖ ^ 2 ∂ν`. -/
theorem MemLp.sq_integral_norm_le_measureReal_univ_mul_integral_norm_sq [IsFiniteMeasure ν]
    {g : β → E} (hg : MemLp g 2 ν) :
    (∫ y, ‖g y‖ ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hg.norm (μ := ν)
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] using hcs

variable [NormedSpace ℝ E]

/-- Squaring the Bochner triangle inequality yields `‖∫ y, g y ∂ν‖ ^ 2 ≤ (∫ y, ‖g y‖ ∂ν) ^ 2` for
every function `g : β → E` and measure `ν`. -/
theorem norm_integral_sq_le_sq_integral_norm (g : β → E) :
    ‖∫ y, g y ∂ν‖ ^ 2 ≤ (∫ y, ‖g y‖ ∂ν) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2

/-- Slice Cauchy–Schwarz inequality on a finite measure space `(β, ν)`: for every `g ∈ L²(ν; E)`,
`‖∫ y, g y ∂ν‖ ^ 2 ≤ ν.real Set.univ * ∫ y, ‖g y‖ ^ 2 ∂ν`. -/
theorem MemLp.norm_integral_sq_le_measureReal_univ_mul_integral_norm_sq [IsFiniteMeasure ν]
    {g : β → E} (hg : MemLp g 2 ν) :
    ‖∫ y, g y ∂ν‖ ^ 2 ≤ ν.real Set.univ * ∫ y, ‖g y‖ ^ 2 ∂ν :=
  (norm_integral_sq_le_sq_integral_norm g).trans
    (MemLp.sq_integral_norm_le_measureReal_univ_mul_integral_norm_sq hg)

end SliceCauchySchwarz

section FiberLp

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]

/-- Second step of the iterated `L²` fiber-integration bound: when `μ` is s-finite and `ν` is
finite, for `f ∈ L²(μ ⊗ ν; E)`,
`∫ x, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ∂μ ≤ ν.real Set.univ * ∫ z, ‖f z‖ ^ 2 ∂(μ.prod ν)`. -/
theorem MemLp.integral_sq_integral_norm_fiber_le [SFinite μ] [IsFiniteMeasure ν] {f : α × β → E}
    (hf : MemLp f 2 (μ.prod ν)) :
    ∫ x, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ∂μ ≤ ν.real Set.univ * ∫ z, ‖f z‖ ^ 2 ∂(μ.prod ν) := by
  have hsq : Integrable (fun z ↦ ‖f z‖ ^ 2) (μ.prod ν) := hf.norm.integrable_sq
  have hrhs : Integrable (fun x ↦ ν.real Set.univ * ∫ y, ‖f (x, y)‖ ^ 2 ∂ν) μ :=
    hsq.integral_prod_left.const_mul (ν.real Set.univ)
  have hle : ∀ᵐ x ∂μ, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ y, ‖f (x, y)‖ ^ 2 ∂ν :=
    (MemLp.ae_memLp_snd hf).mono fun _ hx ↦
      MemLp.sq_integral_norm_le_measureReal_univ_mul_integral_norm_sq hx
  calc
    ∫ x, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ∂μ
        ≤ ∫ x, ν.real Set.univ * ∫ y, ‖f (x, y)‖ ^ 2 ∂ν ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hrhs hle
    _ = ν.real Set.univ * ∫ x, ∫ y, ‖f (x, y)‖ ^ 2 ∂ν ∂μ :=
          integral_const_mul (ν.real Set.univ) _
    _ = ν.real Set.univ * ∫ z, ‖f z‖ ^ 2 ∂(μ.prod ν) := by
          rw [integral_prod _ hsq]

variable [NormedSpace ℝ E]

/-- For `1 ≤ p ≤ ∞`, a finite measure `ν`, and an almost-everywhere strongly measurable function
`f : α × β → E` on `μ.prod ν`, integrating over the fiber `ν` satisfies
`eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm f p (μ.prod ν)`
without any finiteness or s-finiteness hypothesis on `μ`. -/
theorem eLpNorm_integral_fiber_le [IsFiniteMeasure ν] {p : ℝ≥0∞} {f : α × β → E}
    (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤
      ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm f p (μ.prod ν) := by
  have hptw : ∀ x : α,
      ‖∫ y, f (x, y) ∂ν‖ₑ ≤
        ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm (fun y ↦ f (x, y)) p ν := fun x ↦ calc
    ‖∫ y, f (x, y) ∂ν‖ₑ
        ≤ eLpNorm (fun y ↦ f (x, y)) 1 ν :=
          (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm (fun y ↦ f (x, y)) p ν *
          ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp one_pos
    _ = ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm (fun y ↦ f (x, y)) p ν := by
          rw [ENNReal.toReal_one, div_one, mul_comm]
  calc
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ
        ≤ eLpNorm (fun x ↦ ν Set.univ ^ (1 - 1 / p.toReal) *
            eLpNorm (fun y ↦ f (x, y)) p ν) p μ := by
          refine eLpNorm_mono_eNorm hf.integral_prod_right' fun x ↦ ?_
          simpa only [eNorm_eq_self] using hptw x
    _ = ν Set.univ ^ (1 - 1 / p.toReal) *
          eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) p μ :=
          eLpNorm_const_mul_ennreal hf.eLpNorm_prod_right
    _ = ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm f p (μ.prod ν) := by
          rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf]

/-- Fiber integration preserves `Lᵖ` membership for `1 ≤ p ≤ ∞` when the fiber measure `ν` is
finite, with no finiteness or s-finiteness hypothesis on `μ`. -/
theorem MemLp.integral_fiber [IsFiniteMeasure ν] {p : ℝ≥0∞} {f : α × β → E}
    (hp : 1 ≤ p) (hf : MemLp f p (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, f (x, y) ∂ν) p μ := by
  have hexp : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
      linarith [div_le_one_of_le₀ hp1 (by positivity)]
  exact (eLpNorm_integral_fiber_le hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hexp (measure_ne_top ν Set.univ))
      hf.eLpNorm_lt_top)

/-- First step of the iterated `L²` fiber-integration bound: for `f ∈ L²(μ ⊗ ν; E)` with `ν`
finite, `∫ x, ‖∫ y, f (x, y) ∂ν‖ ^ 2 ∂μ ≤ ∫ x, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ∂μ`. -/
theorem MemLp.integral_norm_integral_fiber_sq_le [IsFiniteMeasure ν] {f : α × β → E}
    (hf : MemLp f 2 (μ.prod ν)) :
    ∫ x, ‖∫ y, f (x, y) ∂ν‖ ^ 2 ∂μ ≤ ∫ x, (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ∂μ := by
  have hint : Integrable (fun x ↦ (∫ y, ‖f (x, y)‖ ∂ν) ^ 2) μ :=
    (MemLp.integral_fiber one_le_two hf.norm).integrable_sq
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint
    (Eventually.of_forall fun x ↦ norm_integral_sq_le_sq_integral_norm (fun y ↦ f (x, y)))

/-- Combined iterated `L²` Cauchy–Schwarz bound for fiber integration when `μ` is s-finite and `ν`
is finite. -/
theorem MemLp.integral_norm_integral_fiber_sq_le_measureReal_univ_mul
    [SFinite μ] [IsFiniteMeasure ν] {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∫ x, ‖∫ y, f (x, y) ∂ν‖ ^ 2 ∂μ ≤ ν.real Set.univ * ∫ z, ‖f z‖ ^ 2 ∂(μ.prod ν) :=
  (MemLp.integral_norm_integral_fiber_sq_le hf).trans
    (MemLp.integral_sq_integral_norm_fiber_le hf)

end FiberLp

/-! ### Bounded fiber-integration and first-coordinate pullback operators on `L²` -/

namespace Lp

section Operators

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma norm_toLp_integral_fiber_le (μ : Measure α) (ν : Measure β) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure ν] (u : Lp E 2 (μ.prod ν)) :
    ‖(MemLp.integral_fiber one_le_two (Lp.memLp u)).toLp (fun x ↦ ∫ y, u (x, y) ∂ν)‖ ≤
      Real.sqrt (ν.real Set.univ) * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hbound := eLpNorm_integral_fiber_le (μ := μ) (ν := ν) (p := 2)
    one_le_two (Lp.aestronglyMeasurable u)
  have hexp : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hexp] at hbound
  have hfin : ν Set.univ ^ (1 / 2 : ℝ) * eLpNorm u 2 (μ.prod ν) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ν Set.univ))
      (Lp.eLpNorm_ne_top u)
  have hreal := ENNReal.toReal_mono hfin hbound
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def, ← Real.sqrt_eq_rpow] at hreal

/-- Continuous `ℝ`-linear fiber-integration operator `A_{μ, ν} : L²(μ ⊗ ν; E) →L[ℝ] L²(μ; E)`
sending an `L²` class `u` to the `μ`-almost-everywhere class of `x ↦ ∫ y, u (x, y) ∂ν`, when `ν`
is a finite measure. -/
def fiberIntegralCLM (μ : Measure α) (ν : Measure β) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure ν] :
    Lp E 2 (μ.prod ν) →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun u := (MemLp.integral_fiber one_le_two (Lp.memLp u)).toLp (fun x ↦ ∫ y, u (x, y) ∂ν)
      map_add' u₁ u₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add u₁ u₂),
          MemLp.ae_memLp_snd (Lp.memLp u₁), MemLp.ae_memLp_snd (Lp.memLp u₂)] with x hadd hu₁ hu₂
        have hadd' : (fun y ↦ (u₁ + u₂) (x, y)) =ᵐ[ν] fun y ↦ u₁ (x, y) + u₂ (x, y) :=
          hadd.mono fun _ hy ↦ hy
        rw [Pi.add_apply, integral_congr_ae hadd',
          integral_add (hu₁.integrable one_le_two) (hu₂.integrable one_le_two)]
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)] with x hsmul
        have hsmul' : (fun y ↦ (c • u) (x, y)) =ᵐ[ν] fun y ↦ c • u (x, y) :=
          hsmul.mono fun _ hy ↦ hy
        rw [Pi.smul_apply, integral_congr_ae hsmul', integral_smul] }
    (Real.sqrt (ν.real Set.univ))
    (norm_toLp_integral_fiber_le μ ν E)

section FiberIntegralAPI

variable {μ : Measure α} {ν : Measure β} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure ν]

/-- Definitional unfolding of `PaperLib.MeasureTheory.Lp.fiberIntegralCLM` in terms of
`MemLp.toLp`. -/
theorem fiberIntegralCLM_def (u : Lp E 2 (μ.prod ν)) :
    fiberIntegralCLM μ ν E u =
      (MemLp.integral_fiber one_le_two (Lp.memLp u)).toLp (fun x ↦ ∫ y, u (x, y) ∂ν) :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- Almost-everywhere representative of `PaperLib.MeasureTheory.Lp.fiberIntegralCLM`. -/
theorem coeFn_fiberIntegralCLM (u : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, fiberIntegralCLM μ ν E u x = ∫ y, u (x, y) ∂ν := by
  rw [fiberIntegralCLM_def]
  exact MemLp.coeFn_toLp (MemLp.integral_fiber one_le_two (Lp.memLp u))

/-- Equality criterion for `PaperLib.MeasureTheory.Lp.fiberIntegralCLM` via `μ`-almost-everywhere
agreement with the fiberwise Bochner integral. -/
theorem fiberIntegralCLM_eq_iff {u : Lp E 2 (μ.prod ν)} {v : Lp E 2 μ} :
    fiberIntegralCLM μ ν E u = v ↔ (fun x ↦ ∫ y, u (x, y) ∂ν) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_fiberIntegralCLM u).mono fun _ hx ↦ hx.symm,
    fun h ↦ Lp.ext (by
      filter_upwards [coeFn_fiberIntegralCLM u, h] with _ hx₁ hx₂
      exact hx₁.trans hx₂)⟩

/-- Norm bound `‖fiberIntegralCLM μ ν E u‖ ≤ √(ν.real Set.univ) * ‖u‖` for all
`u ∈ L²(μ ⊗ ν; E)`. -/
theorem norm_fiberIntegralCLM_apply_le (u : Lp E 2 (μ.prod ν)) :
    ‖fiberIntegralCLM μ ν E u‖ ≤ Real.sqrt (ν.real Set.univ) * ‖u‖ := by
  rw [fiberIntegralCLM_def]
  exact norm_toLp_integral_fiber_le μ ν E u

/-- Squared norm bound `‖fiberIntegralCLM μ ν E u‖ ^ 2 ≤ ν.real Set.univ * ‖u‖ ^ 2` for all
`u ∈ L²(μ ⊗ ν; E)`. -/
theorem norm_fiberIntegralCLM_apply_sq_le (u : Lp E 2 (μ.prod ν)) :
    ‖fiberIntegralCLM μ ν E u‖ ^ 2 ≤ ν.real Set.univ * ‖u‖ ^ 2 := by
  calc
    ‖fiberIntegralCLM μ ν E u‖ ^ 2
        ≤ (Real.sqrt (ν.real Set.univ) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_fiberIntegralCLM_apply_le u) 2
    _ = ν.real Set.univ * ‖u‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]

/-- Operator norm bound `‖fiberIntegralCLM μ ν E‖ ≤ √(ν.real Set.univ)`. -/
theorem norm_fiberIntegralCLM_le :
    ‖fiberIntegralCLM μ ν E‖ ≤ Real.sqrt (ν.real Set.univ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end FiberIntegralAPI

private lemma eLpNorm_comp_fst_two {μ : Measure α} {ν : Measure β} {E : Type*}
    [NormedAddCommGroup E] [IsFiniteMeasure ν] (v : Lp E 2 μ) :
    eLpNorm (fun z : α × β ↦ v z.1) 2 (μ.prod ν) =
      ν Set.univ ^ (1 / 2 : ℝ) * eLpNorm v 2 μ := by
  have hv : AEStronglyMeasurable v ((ν Set.univ) • μ) :=
    (Lp.aestronglyMeasurable v).mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left (ν Set.univ))
  change eLpNorm (v ∘ Prod.fst) 2 (μ.prod ν) = _
  rw [← eLpNorm_map_measure (by simpa only [Measure.map_fst_prod] using hv)
      measurable_fst.aemeasurable,
    Measure.map_fst_prod,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top (ν Set.univ),
    smul_eq_mul]
  norm_num

private lemma norm_toLp_comp_fst (μ : Measure α) (ν : Measure β) (E : Type*)
    [NormedAddCommGroup E] [IsFiniteMeasure ν] (v : Lp E 2 μ) :
    ‖((Lp.memLp v).comp_fst ν).toLp (fun z : α × β ↦ v z.1)‖ =
      Real.sqrt (ν.real Set.univ) * ‖v‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_comp_fst_two v, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← measureReal_def, ← Real.sqrt_eq_rpow]

/-- Continuous `ℝ`-linear first-coordinate pullback operator
`B_{μ, ν} : L²(μ; E) →L[ℝ] L²(μ ⊗ ν; E)` sending `v` to `(x, y) ↦ v x` almost everywhere when `ν`
is a finite measure (no finiteness or s-finiteness hypothesis on `μ` is required). -/
def fstPullbackCLM (μ : Measure α) (ν : Measure β) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure ν] :
    Lp E 2 μ →L[ℝ] Lp E 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun v := ((Lp.memLp v).comp_fst ν).toLp (fun z ↦ v z.1)
      map_add' v₁ v₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
          (Lp.coeFn_add v₁ v₂)] with z hz
        exact hz
      map_smul' c v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
          (Lp.coeFn_smul c v)] with z hz
        exact hz }
    (Real.sqrt (ν.real Set.univ))
    (fun v ↦ (norm_toLp_comp_fst μ ν E v).le)

section FstPullbackAPI

variable {μ : Measure α} {ν : Measure β} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure ν]

/-- Definitional unfolding of `PaperLib.MeasureTheory.Lp.fstPullbackCLM` in terms of
`MemLp.toLp`. -/
theorem fstPullbackCLM_def (v : Lp E 2 μ) :
    fstPullbackCLM μ ν E v = ((Lp.memLp v).comp_fst ν).toLp (fun z ↦ v z.1) :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- Almost-everywhere representative of `PaperLib.MeasureTheory.Lp.fstPullbackCLM`. -/
theorem coeFn_fstPullbackCLM (v : Lp E 2 μ) :
    ∀ᵐ z ∂(μ.prod ν), fstPullbackCLM μ ν E v z = v z.1 := by
  rw [fstPullbackCLM_def]
  exact MemLp.coeFn_toLp ((Lp.memLp v).comp_fst ν)

/-- Equality criterion for `PaperLib.MeasureTheory.Lp.fstPullbackCLM` via
`(μ ⊗ ν)`-almost-everywhere agreement with `z ↦ v z.1`. -/
theorem fstPullbackCLM_eq_iff {v : Lp E 2 μ} {u : Lp E 2 (μ.prod ν)} :
    fstPullbackCLM μ ν E v = u ↔ (fun z : α × β ↦ v z.1) =ᵐ[μ.prod ν] u :=
  ⟨fun h ↦ h ▸ (coeFn_fstPullbackCLM (ν := ν) v).mono fun _ hz ↦ hz.symm,
    fun h ↦ Lp.ext (by
      filter_upwards [coeFn_fstPullbackCLM (ν := ν) v, h] with _ hz₁ hz₂
      exact hz₁.trans hz₂)⟩

/-- Exact `L²` norm scaling `‖fstPullbackCLM μ ν E v‖ = √(ν.real Set.univ) * ‖v‖`. -/
@[simp, grind =]
theorem norm_fstPullbackCLM_apply (v : Lp E 2 μ) :
    ‖fstPullbackCLM μ ν E v‖ = Real.sqrt (ν.real Set.univ) * ‖v‖ := by
  rw [fstPullbackCLM_def]
  exact norm_toLp_comp_fst μ ν E v

/-- Exact squared `L²` norm scaling `‖fstPullbackCLM μ ν E v‖ ^ 2 = ν.real Set.univ * ‖v‖ ^ 2`. -/
theorem norm_fstPullbackCLM_apply_sq (v : Lp E 2 μ) :
    ‖fstPullbackCLM μ ν E v‖ ^ 2 = ν.real Set.univ * ‖v‖ ^ 2 := by
  rw [norm_fstPullbackCLM_apply, mul_pow, Real.sq_sqrt measureReal_nonneg]

/-- Operator norm bound `‖fstPullbackCLM μ ν E‖ ≤ √(ν.real Set.univ)`. -/
theorem norm_fstPullbackCLM_le :
    ‖fstPullbackCLM μ ν E‖ ≤ Real.sqrt (ν.real Set.univ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Pulling back a constant `L²(μ; E)` class along `Prod.fst` yields the corresponding constant
class in `L²(μ ⊗ ν; E)`. -/
@[simp, grind =]
theorem fstPullbackCLM_const [IsFiniteMeasure μ] (c : E) :
    fstPullbackCLM μ ν E (Lp.const 2 μ c) = Lp.const 2 (μ.prod ν) c := by
  rw [fstPullbackCLM_eq_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (Lp.coeFn_const 2 μ c),
    Lp.coeFn_const 2 (μ.prod ν) c] with z hz₁ hz₂
  exact hz₁.trans hz₂.symm

/-- Section identity `fiberIntegralCLM μ ν E (fstPullbackCLM μ ν E v) = ν.real Set.univ • v` when
`E` is a real Banach space (`[CompleteSpace E]`). -/
@[simp, grind =]
theorem fiberIntegralCLM_fstPullbackCLM [CompleteSpace E] (v : Lp E 2 μ) :
    fiberIntegralCLM μ ν E (fstPullbackCLM μ ν E v) = ν.real Set.univ • v := by
  rw [fiberIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_fstPullbackCLM (ν := ν) v),
    Lp.coeFn_smul (ν.real Set.univ) v] with x hx hsmul
  rw [integral_congr_ae hx, integral_const, hsmul, Pi.smul_apply]

/-- Operator-level section identity `(fiberIntegralCLM μ ν E).comp (fstPullbackCLM μ ν E) =
ν.real Set.univ • id` on a real Banach space `E`. -/
@[simp, grind =]
theorem fiberIntegralCLM_comp_fstPullbackCLM [CompleteSpace E] :
    (fiberIntegralCLM μ ν E).comp (fstPullbackCLM μ ν E) =
      ν.real Set.univ • ContinuousLinearMap.id ℝ (Lp E 2 μ) := by
  ext1 v
  simp

/-- Fiber integration of a constant `L²(μ ⊗ ν; E)` class on a product of finite measure spaces
scales it by `ν.real Set.univ`. -/
@[simp, grind =]
theorem fiberIntegralCLM_const [IsFiniteMeasure μ] [CompleteSpace E] (c : E) :
    fiberIntegralCLM μ ν E (Lp.const 2 (μ.prod ν) c) = ν.real Set.univ • Lp.const 2 μ c := by
  rw [← fstPullbackCLM_const, fiberIntegralCLM_fstPullbackCLM]

/-- On a nonzero finite base measure `μ` and nontrivial Banach space `E`, the operator norm of
`fiberIntegralCLM μ ν E` equals `√(ν.real Set.univ)`. -/
theorem norm_fiberIntegralCLM [IsFiniteMeasure μ] [NeZero μ] [CompleteSpace E] [Nontrivial E] :
    ‖fiberIntegralCLM μ ν E‖ = Real.sqrt (ν.real Set.univ) := by
  refine le_antisymm norm_fiberIntegralCLM_le ?_
  rcases eq_or_ne (ν Set.univ) 0 with hν0 | hν0
  · simp [measureReal_def, hν0]
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  set v := Lp.const 2 μ c
  set u := fstPullbackCLM μ ν E v
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)
  have hv_pos : 0 < ‖v‖ := by
    rw [Lp.norm_const' 2 μ c two_ne_zero ENNReal.ofNat_ne_top]
    exact mul_pos (norm_pos_iff.2 hc) (Real.rpow_pos_of_pos hμ_pos _)
  have hν_pos : 0 < Real.sqrt (ν.real Set.univ) :=
    Real.sqrt_pos.2 (ENNReal.toReal_pos hν0 (measure_ne_top ν Set.univ))
  have hu_pos : 0 < ‖u‖ := by
    rw [norm_fstPullbackCLM_apply]
    exact mul_pos hν_pos hv_pos
  have happly : ‖fiberIntegralCLM μ ν E u‖ = Real.sqrt (ν.real Set.univ) * ‖u‖ := by
    dsimp only [u]
    rw [fiberIntegralCLM_fstPullbackCLM, norm_smul, Real.norm_of_nonneg measureReal_nonneg,
      norm_fstPullbackCLM_apply]
    calc
      ν.real Set.univ * ‖v‖
          = (Real.sqrt (ν.real Set.univ) ^ 2) * ‖v‖ := by rw [Real.sq_sqrt measureReal_nonneg]
      _ = Real.sqrt (ν.real Set.univ) * (Real.sqrt (ν.real Set.univ) * ‖v‖) := by ring
  have hop := (fiberIntegralCLM μ ν E).le_opNorm u
  rw [happly] at hop
  exact le_of_mul_le_mul_right hop hu_pos

end FstPullbackAPI

end Operators

/-! ### Fubini inner-product duality and Hilbert-space adjointness -/

section Adjoint

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [IsFiniteMeasure ν]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fubini inner-product duality on `L²`: for an s-finite base measure `μ` (in particular, any
`σ`-finite `μ`), a finite fiber measure `ν`, and a real Hilbert space `E`,
`inner ℝ f (fstPullbackCLM μ ν E v) = inner ℝ (fiberIntegralCLM μ ν E f) v`. -/
theorem inner_fstPullbackCLM_right (f : Lp E 2 (μ.prod ν)) (v : Lp E 2 μ) :
    inner ℝ f (fstPullbackCLM μ ν E v) = inner ℝ (fiberIntegralCLM μ ν E f) v := by
  have hint_prod : Integrable (fun z : α × β ↦ inner ℝ (f z) (v z.1)) (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℝ) f (fstPullbackCLM μ ν E v)).congr ?_
    filter_upwards [coeFn_fstPullbackCLM v] with z hz
    rw [hz]
  calc
    inner ℝ f (fstPullbackCLM μ ν E v)
        = ∫ z, inner ℝ (f z) (fstPullbackCLM μ ν E v z) ∂(μ.prod ν) := L2.inner_def _ _
    _ = ∫ z, inner ℝ (f z) (v z.1) ∂(μ.prod ν) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_fstPullbackCLM v] with z hz
          rw [hz]
    _ = ∫ x, ∫ y, inner ℝ (f (x, y)) (v x) ∂ν ∂μ := integral_prod _ hint_prod
    _ = ∫ x, inner ℝ (fiberIntegralCLM μ ν E f x) (v x) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.ae_memLp_snd (Lp.memLp f), coeFn_fiberIntegralCLM f] with x hfx hcoe
          rw [integral_inner_left (hfx.integrable one_le_two) (v x), hcoe]
    _ = inner ℝ (fiberIntegralCLM μ ν E f) v := (L2.inner_def _ _).symm

/-- Symmetric Fubini inner-product duality on `L²`:
`inner ℝ (fstPullbackCLM μ ν E v) f = inner ℝ v (fiberIntegralCLM μ ν E f)`. -/
theorem inner_fstPullbackCLM_left (v : Lp E 2 μ) (f : Lp E 2 (μ.prod ν)) :
    inner ℝ (fstPullbackCLM μ ν E v) f = inner ℝ v (fiberIntegralCLM μ ν E f) := by
  rw [real_inner_comm, inner_fstPullbackCLM_right, real_inner_comm]

/-- The Hilbert-space adjoint of `fstPullbackCLM μ ν E` is `fiberIntegralCLM μ ν E`. -/
@[simp, grind =]
theorem adjoint_fstPullbackCLM :
    (fstPullbackCLM μ ν E).adjoint = fiberIntegralCLM μ ν E :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f v ↦
    (inner_fstPullbackCLM_right f v).symm).symm

/-- The Hilbert-space adjoint of `fiberIntegralCLM μ ν E` is `fstPullbackCLM μ ν E`. -/
@[simp, grind =]
theorem adjoint_fiberIntegralCLM :
    (fiberIntegralCLM μ ν E).adjoint = fstPullbackCLM μ ν E := by
  rw [← adjoint_fstPullbackCLM, ContinuousLinearMap.adjoint_adjoint]

end Adjoint

end Lp

/-! ### Base-direction algebraic and topological support containment -/

section Support

variable {α β E : Type*} [MeasurableSpace β] {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating `f : α × β → E` over an arbitrary subset `s ⊆ β` vanishes outside the set of base
points `x` for which `f (x, y) ≠ 0` at some `y ∈ s`. -/
theorem support_setIntegral_fiber_subset (f : α × β → E) (s : Set β) :
    Function.support (fun x ↦ ∫ y in s, f (x, y) ∂ν) ⊆ {x | ∃ y ∈ s, f (x, y) ≠ 0} := by
  intro x hx
  rw [Function.mem_support] at hx
  rw [Set.mem_ofPred_eq]
  by_contra! h
  exact hx (setIntegral_eq_zero_of_forall_eq_zero h)

/-- Fiber integration does not expand algebraic support in the base variable:
`Function.support (fun x ↦ ∫ y, f (x, y) ∂ν) ⊆ Prod.fst '' Function.support f`. -/
theorem support_integral_fiber_subset (f : α × β → E) :
    Function.support (fun x ↦ ∫ y, f (x, y) ∂ν) ⊆ Prod.fst '' Function.support f := by
  intro x hx
  rw [Function.mem_support, ← setIntegral_univ] at hx
  obtain ⟨y, -, hy⟩ := support_setIntegral_fiber_subset f Set.univ hx
  exact ⟨(x, y), hy, rfl⟩

/-- Topological support of a fiber integral is contained in the closure of the projected
topological support `closure (Prod.fst '' tsupport f)`. -/
theorem tsupport_integral_fiber_subset_closure [TopologicalSpace α] [TopologicalSpace β]
    (f : α × β → E) :
    tsupport (fun x ↦ ∫ y, f (x, y) ∂ν) ⊆ closure (Prod.fst '' tsupport f) :=
  (closure_mono (support_integral_fiber_subset f)).trans
    (closure_mono (image_mono (subset_tsupport f)))

/-- When the fiber `β` is compact, `Prod.fst : α × β → α` is a closed map, so
`tsupport (fun x ↦ ∫ y, f (x, y) ∂ν) ⊆ Prod.fst '' tsupport f`. -/
theorem tsupport_integral_fiber_subset [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace β] (f : α × β → E) :
    tsupport (fun x ↦ ∫ y, f (x, y) ∂ν) ⊆ Prod.fst '' tsupport f :=
  (tsupport_integral_fiber_subset_closure f).trans
    (isClosedMap_fst_of_compactSpace _ (isClosed_tsupport f)).closure_subset

/-- When `s ⊆ β` is compact, integrating `f : α × β → E` over `s` satisfies
`tsupport (fun x ↦ ∫ y in s, f (x, y) ∂ν) ⊆ Prod.fst '' (tsupport f ∩ (Set.univ ×ˢ s))`. -/
theorem IsCompact.tsupport_setIntegral_fiber_subset [TopologicalSpace α]
    [TopologicalSpace β] {s : Set β} (hs : IsCompact s) (f : α × β → E) :
    tsupport (fun x ↦ ∫ y in s, f (x, y) ∂ν) ⊆ Prod.fst '' (tsupport f ∩ (Set.univ ×ˢ s)) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let ι : α × s → α × β := Prod.map id Subtype.val
  have hι : Continuous ι := continuous_id.prodMap continuous_subtype_val
  have hclosed_sub : IsClosed ((Prod.fst : α × s → α) '' (ι ⁻¹' tsupport f)) :=
    isClosedMap_fst_of_compactSpace _ ((isClosed_tsupport f).preimage hι)
  have himg_eq :
      (Prod.fst : α × s → α) '' (ι ⁻¹' tsupport f) =
        Prod.fst '' (tsupport f ∩ (Set.univ ×ˢ s)) := by
    ext x
    constructor
    · rintro ⟨⟨x', y, hy⟩, hmem, rfl⟩
      exact ⟨(x', y), ⟨hmem, trivial, hy⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨hmem, -, hy⟩, rfl⟩
      exact ⟨(x', ⟨y, hy⟩), hmem, rfl⟩
  have hclosed : IsClosed (Prod.fst '' (tsupport f ∩ (Set.univ ×ˢ s))) :=
    himg_eq ▸ hclosed_sub
  refine closure_minimal ?_ hclosed
  intro x hx
  obtain ⟨y, hys, hxy⟩ := support_setIntegral_fiber_subset f s hx
  exact ⟨(x, y), ⟨subset_tsupport f hxy, trivial, hys⟩, rfl⟩

end Support

/-! ### Attainment, strictness, and infinite-measure sharpness witnesses -/

namespace Lp

private lemma measureReal_restrict_Icc_zero_one :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero]

private lemma measureReal_restrict_Icc_zero_two :
    (volume.restrict (Set.Icc (0 : ℝ) 2)).real Set.univ = 2 := by
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
    Real.volume_real_Icc_of_le zero_le_two, sub_zero]

/-- On `μ = volume.restrict [0, 1]` and `ν = volume.restrict [0, 2]`, the constant function `1` in
`L²(μ ⊗ ν; ℝ)` attains equality `‖fiberIntegralCLM μ ν ℝ u‖ ^ 2 = 4 = ν.real Set.univ * ‖u‖ ^ 2`. -/
theorem norm_fiberIntegralCLM_const_one_Icc_sq :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let ν := volume.restrict (Set.Icc (0 : ℝ) 2)
    let u := Lp.const 2 (μ.prod ν) (1 : ℝ)
    ‖fiberIntegralCLM μ ν ℝ u‖ ^ 2 = 4 ∧ ν.real Set.univ * ‖u‖ ^ 2 = 4 := by
  intro μ ν u
  have hμ : μ.real Set.univ = 1 := measureReal_restrict_Icc_zero_one
  have hν : ν.real Set.univ = 2 := measureReal_restrict_Icc_zero_two
  have hv_sq : ‖Lp.const 2 μ (1 : ℝ)‖ ^ 2 = 1 := by
    rw [Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, hμ]
    norm_num
  have hu : u = fstPullbackCLM μ ν ℝ (Lp.const 2 μ (1 : ℝ)) := (fstPullbackCLM_const (1 : ℝ)).symm
  constructor
  · rw [hu, fiberIntegralCLM_fstPullbackCLM, norm_smul, mul_pow, hv_sq, mul_one, hν]
    norm_num
  · rw [hu, norm_fstPullbackCLM_apply_sq, hv_sq, mul_one, hν]
    norm_num

/-- Membership of the zero-mean fiber profile `(x, y) ↦ y - 1` in `L²([0, 1] × [0, 2]; ℝ)`. -/
theorem memLp_snd_sub_one_Icc :
    MemLp (fun z : ℝ × ℝ ↦ z.2 - 1) 2
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 2))) := by
  have hsub : MemLp (fun y : ℝ ↦ y - 1) 2 (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
    memLp_of_bounded (a := -1) (b := 1)
      ((ae_restrict_mem measurableSet_Icc).mono fun _ ⟨hy0, hy2⟩ ↦ ⟨by linarith, by linarith⟩)
      (measurable_id'.sub_const 1).aestronglyMeasurable 2
  exact hsub.comp_snd (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- On `μ = volume.restrict [0, 1]` and `ν = volume.restrict [0, 2]`, the zero-mean fiber profile
`w(x, y) = y - 1` satisfies `fiberIntegralCLM μ ν ℝ w = 0` while `‖w‖ ^ 2 = 2 / 3` and
`0 < ν.real Set.univ * ‖w‖ ^ 2`, witnessing strictness in the fiber Cauchy–Schwarz inequality. -/
theorem fiberIntegralCLM_snd_sub_one_Icc :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let ν := volume.restrict (Set.Icc (0 : ℝ) 2)
    let w := memLp_snd_sub_one_Icc.toLp (fun z : ℝ × ℝ ↦ z.2 - 1)
    fiberIntegralCLM μ ν ℝ w = 0 ∧ ‖w‖ ^ 2 = 2 / 3 ∧ 0 < ν.real Set.univ * ‖w‖ ^ 2 := by
  intro μ ν w
  have hν : ν.real Set.univ = 2 := measureReal_restrict_Icc_zero_two
  have hint_zero : ∫ y, y - 1 ∂ν = 0 := by
    change ∫ y in Set.Icc (0 : ℝ) 2, (y - 1) = 0
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_two,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hint_sq : ∫ y, (y - 1) ^ 2 ∂ν = 2 / 3 := by
    change ∫ y in Set.Icc (0 : ℝ) 2, (y - 1) ^ 2 = 2 / 3
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_two]
    have hexp : (fun y : ℝ ↦ (y - 1) ^ 2) = fun y ↦ y ^ 2 - 2 * y + 1 := by ext y; ring
    rw [hexp, intervalIntegral.integral_add
        ((intervalIntegral.intervalIntegrable_pow 2).sub
          (intervalIntegral.intervalIntegrable_id.const_mul 2))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2)
        (intervalIntegral.intervalIntegrable_id.const_mul 2),
      integral_pow, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    norm_num
  have hw_zero : fiberIntegralCLM μ ν ℝ w = 0 := by
    rw [fiberIntegralCLM_eq_iff]
    filter_upwards [Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp memLp_snd_sub_one_Icc),
      Lp.coeFn_zero ℝ 2 μ] with x hx hz
    rw [integral_congr_ae hx, hint_zero, hz, Pi.zero_apply]
  have hw_norm_sq : ‖w‖ ^ 2 = 2 / 3 := by
    rw [← real_inner_self_eq_norm_sq w, L2.inner_def]
    have hcongr : (fun z : ℝ × ℝ ↦ inner ℝ (w z) (w z)) =ᵐ[μ.prod ν]
        fun z : ℝ × ℝ ↦ (1 : ℝ → ℝ) z.1 * (z.2 - 1) ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp memLp_snd_sub_one_Icc] with z hz
      rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.one_apply, one_mul]
    rw [integral_congr_ae hcongr,
      integral_prod_mul (1 : ℝ → ℝ) (fun y : ℝ ↦ (y - 1) ^ 2),
      Pi.one_def, integral_const, measureReal_restrict_Icc_zero_one,
      smul_eq_mul, mul_one, one_mul, hint_sq]
  exact ⟨hw_zero, hw_norm_sq, by rw [hν, hw_norm_sq]; norm_num⟩

end Lp

section InfiniteFiberWitness

private lemma integrableOn_inv_one_add_sq_Ici :
    IntegrableOn (fun y : ℝ ↦ ((1 + y)⁻¹) ^ 2) (Set.Ici 0) volume ∧
      ∫ y in Set.Ici (0 : ℝ), ((1 + y)⁻¹) ^ 2 = 1 := by
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) (((1 + y)⁻¹) ^ 2) y := by
    intro y hy
    have hpos : (1 : ℝ) + y ≠ 0 := by linarith [Set.mem_Ici.mp hy]
    have hd := (((hasDerivAt_id' y).const_add (1 : ℝ)).inv hpos).neg
    exact hd.congr_deriv (by field_simp)
  have htend : Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa only [neg_zero] using h1.neg
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ ((1 + y)⁻¹) ^ 2) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ sq_nonneg _) htend
  have hint_Ici : IntegrableOn (fun y : ℝ ↦ ((1 + y)⁻¹) ^ 2) (Set.Ici 0) volume :=
    hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hint_Ici, ?_⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend]
  norm_num

private lemma not_integrable_indicator_Ici_inv_one_add :
    ¬ Integrable (Set.Ici (0 : ℝ) |>.indicator fun y ↦ (1 + y)⁻¹) volume := by
  rw [integrable_indicator_iff measurableSet_Ici]
  intro hint
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ (1 + y)⁻¹) (Set.Ioi 1) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one |>.trans Set.Ioi_subset_Ici_self)
  have hdom : IntegrableOn (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y⁻¹) (Set.Ioi 1) volume := by
    refine hint_Ioi.mono' (measurable_inv.const_mul (2 : ℝ)⁻¹).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
    rw [Real.norm_of_nonneg (by positivity), ← mul_inv_rev]
    exact inv_anti₀ (by positivity) (by linarith)
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioi 1) volume :=
    (hdom.const_mul (2 : ℝ)).congr (Eventually.of_forall fun y ↦ by ring)
  exact not_integrableOn_Ioi_inv hinv

/-- Infinite-measure sharpness witness on `(ℝ × ℝ, volume.prod volume)`: the separated product
`f(x, y) = 𝟏_{[0, 1]}(x) * 𝟏_{[0, ∞)}(y) * (1 + y)⁻¹` belongs to `L²(ℝ × ℝ)` with
`∫ z, ‖f z‖ ^ 2 ∂(volume.prod volume) = 1`, yet for every `x ∈ [0, 1]` the fiber slice
`y ↦ f (x, y)` fails to be Lebesgue integrable on `ℝ`. -/
theorem memLp_two_indicator_Icc_mul_inv_Ici_not_integrable_fiber :
    let f : ℝ × ℝ → ℝ := fun z ↦
      (Set.Icc (0 : ℝ) 1).indicator 1 z.1 *
        (Set.Ici (0 : ℝ)).indicator (fun y ↦ (1 + y)⁻¹) z.2
    MemLp f 2 (volume.prod volume) ∧
      ∫ z, ‖f z‖ ^ 2 ∂(volume.prod volume) = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ Integrable (fun y ↦ f (x, y)) volume := by
  intro f
  set φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
  set ψ : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun y ↦ (1 + y)⁻¹)
  have hφ_meas : AEStronglyMeasurable φ volume :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    ((measurable_id.const_add (1 : ℝ)).inv.indicator measurableSet_Ici).aestronglyMeasurable
  have hφ_sq_eq : (fun x ↦ φ x ^ 2) = (Set.Icc (0 : ℝ) 1).indicator 1 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [φ, hx]
  have hψ_sq_eq : (fun y ↦ ψ y ^ 2) = (Set.Ici (0 : ℝ)).indicator (fun y ↦ ((1 + y)⁻¹) ^ 2) := by
    ext y
    by_cases hy : y ∈ Set.Ici (0 : ℝ) <;> simp [ψ, hy]
  obtain ⟨hψ_on, hψ_int_val⟩ := integrableOn_inv_one_add_sq_Ici
  have hφ_mem : MemLp φ 2 volume := by
    rw [memLp_two_iff_integrable_sq hφ_meas, hφ_sq_eq, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hψ_mem : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq hψ_meas, hψ_sq_eq, integrable_indicator_iff measurableSet_Ici]
    exact hψ_on
  have hf_mem : MemLp f 2 (volume.prod volume) := hφ_mem.mul_prod hψ_mem
  refine ⟨hf_mem, ?_, ?_⟩
  · have hnorm_eq : (fun z : ℝ × ℝ ↦ ‖f z‖ ^ 2) =
        fun z ↦ (fun x ↦ φ x ^ 2) z.1 * (fun y ↦ ψ y ^ 2) z.2 := by
      ext z
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [f]
      ring
    rw [hnorm_eq, integral_prod_mul (fun x ↦ φ x ^ 2) (fun y ↦ ψ y ^ 2), hφ_sq_eq, hψ_sq_eq,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ici,
      Pi.one_def, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero,
      smul_eq_mul, mul_one, one_mul, hψ_int_val]
  · intro x hx
    have hslice : (fun y ↦ f (x, y)) = ψ := by
      ext y
      simp [f, ψ, Set.indicator_of_mem hx]
    rw [hslice]
    exact not_integrable_indicator_Ici_inv_one_add

end InfiniteFiberWitness

end PaperLib.MeasureTheory
