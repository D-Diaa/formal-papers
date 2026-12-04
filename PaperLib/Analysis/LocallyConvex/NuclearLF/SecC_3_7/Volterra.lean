module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

/-!
# Volterra Integral Operator: Hilbert–Schmidt Non-Nuclear Counterexample

This module formalizes Brislawn's Volterra counterexample on `L²([0, 1], λ)` showing that a
non-positive Hilbert–Schmidt integral operator can have a constant integrable diagonal smoothening
(`1 / 2`) while failing to be nuclear:

1. **Volterra kernel and operator (`volterraKernelFun`, `volterraKernelLp`, `volterraOp`)**:
   on `Set.Icc (0 : ℝ) 1` equipped with `volterraMeasure := Measure.comap Subtype.val volume`,
   the lower-triangular kernel `k_V(x, y) = 1` for `y ≤ x` and `0` otherwise defines a
   Hilbert–Schmidt operator `volterraOp 𝕜` over any `[RCLike 𝕜]` with exact Hilbert–Schmidt norm
   `1 / Real.sqrt 2`.
2. **Universal diagonal-square average**: because `volterraMeasure` is atomless, the diagonal
   has product measure zero, and symmetry yields
   `(volterraMeasure.real A)⁻¹ ^ 2 • ∫ p in A ×ˢ A, volterraKernelLp 𝕜 p = 1 / 2` for every
   measurable `A ⊆ [0, 1]` of positive measure.
3. **Failure of nuclearity**: the orthonormal trigonometric families
   `u_n(x) = √2 cos((n + 1/2) π x)` and `w_n(x) = √2 sin((n + 1/2) π x)` satisfy
   `volterraOp 𝕜 (u_n) = ((n + 1/2) π)⁻¹ • w_n`. Any Hilbert–Schmidt factorization
   `volterraOp 𝕜 = S₂† ∘L S₁` would force `∑_n ((n + 1/2) π)⁻¹ < ∞`, contradicting divergence of
   the harmonic series.

## Main declarations

- `MeasureTheory.volterraMeasure`, `MeasureTheory.instNullSingletonClassVolterraMeasure`,
  `MeasureTheory.volterraMeasure_prod_diag_eq_zero`.
- `MeasureTheory.volterraKernelFun`, `MeasureTheory.memLp_volterraKernelFun`,
  `MeasureTheory.volterraKernelLp`, `MeasureTheory.coeFn_volterraKernelLp`,
  `MeasureTheory.volterraOp`.
- `MeasureTheory.isHilbertSchmidt_volterraOp`, `MeasureTheory.norm_volterraKernelLp`,
  `MeasureTheory.hilbertSchmidtNorm_volterraOp`.
- `MeasureTheory.setIntegral_volterraKernelLp_prod_self`,
  `MeasureTheory.diagAvg_volterraKernelLp_of_measure_ne_zero`.
- `MeasureTheory.not_mem_nuclearOperators_volterraOp`,
  `MeasureTheory.nuclearENorm_volterraOp_eq_top`.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped ENNReal NNReal InnerProductSpace Real

namespace MeasureTheory

/-! ### Canonical unit-interval measure and Volterra kernel -/

/-- Canonical Lebesgue subtype measure on `Set.Icc (0 : ℝ) 1`. -/
abbrev volterraMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume

instance instNullSingletonClassVolterraMeasure : NullSingletonClass volterraMeasure where
  measure_singleton x := by
    rw [volterraMeasure, comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton,
      Real.volume_singleton]

/-- The diagonal of `[0, 1] × [0, 1]` has zero `(volterraMeasure.prod volterraMeasure)`-measure. -/
theorem volterraMeasure_prod_diag_eq_zero :
    (volterraMeasure.prod volterraMeasure)
      {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have hslice : ∀ x : Set.Icc (0 : ℝ) 1,
      volterraMeasure (Prod.mk x ⁻¹' {p | p.1 = p.2}) = 0 := fun x ↦ by
    have hset : Prod.mk x ⁻¹' {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [hset, measure_singleton]
  simp only [hslice, lintegral_zero]

/-- Pointwise Volterra kernel `k_V(x, y) = 1` if `y ≤ x` and `0` otherwise. -/
def volterraKernelFun (𝕜 : Type*) [RCLike 𝕜]
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : 𝕜 :=
  if p.2 ≤ p.1 then 1 else 0

@[simp]
theorem volterraKernelFun_of_le (𝕜 : Type*) [RCLike 𝕜]
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} (h : p.2 ≤ p.1) :
    volterraKernelFun 𝕜 p = 1 := by
  simp [volterraKernelFun, h]

@[simp]
theorem volterraKernelFun_of_lt (𝕜 : Type*) [RCLike 𝕜]
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} (h : p.1 < p.2) :
    volterraKernelFun 𝕜 p = 0 := by
  simp [volterraKernelFun, not_le.2 h]

theorem memLp_volterraKernelFun (𝕜 : Type*) [RCLike 𝕜] :
    MemLp (volterraKernelFun 𝕜) 2 (volterraMeasure.prod volterraMeasure) := by
  have hmeas : StronglyMeasurable (volterraKernelFun 𝕜) :=
    StronglyMeasurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
      stronglyMeasurable_const stronglyMeasurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  unfold volterraKernelFun
  split_ifs <;> simp

/-- The Volterra kernel as an element of `Lp 𝕜 2 (volterraMeasure.prod volterraMeasure)`. -/
def volterraKernelLp (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (volterraMeasure.prod volterraMeasure) :=
  (memLp_volterraKernelFun 𝕜).toLp (volterraKernelFun 𝕜)

theorem coeFn_volterraKernelLp (𝕜 : Type*) [RCLike 𝕜] :
    volterraKernelLp 𝕜 =ᵐ[volterraMeasure.prod volterraMeasure] volterraKernelFun 𝕜 :=
  MemLp.coeFn_toLp (memLp_volterraKernelFun 𝕜)

/-- The Volterra integral operator on `Lp 𝕜 2 volterraMeasure`. -/
def volterraOp (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 volterraMeasure →L[𝕜] Lp 𝕜 2 volterraMeasure :=
  hilbertSchmidtIntegralCLM (volterraKernelLp 𝕜)

theorem volterraOp_def (𝕜 : Type*) [RCLike 𝕜] :
    volterraOp 𝕜 = hilbertSchmidtIntegralCLM (volterraKernelLp 𝕜) := by rfl

theorem isHilbertSchmidt_volterraOp (𝕜 : Type*) [RCLike 𝕜] :
    (volterraOp 𝕜).IsHilbertSchmidt :=
  PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM (volterraKernelLp 𝕜)

/-! ### Universal diagonal-square average and exact Hilbert–Schmidt norm -/

/-- For every measurable `A ⊆ [0, 1]`, the integral of the Volterra kernel over `A ×ˢ A` equals
`(volterraMeasure.real A) ^ 2 / 2 • 1`. -/
theorem setIntegral_volterraKernelLp_prod_self (𝕜 : Type*) [RCLike 𝕜]
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ p in A ×ˢ A, volterraKernelLp 𝕜 p ∂(volterraMeasure.prod volterraMeasure) =
      ((volterraMeasure.real A) ^ 2 / 2 : ℝ) • (1 : 𝕜) := by
  have hcongr : ∫ p in A ×ˢ A, volterraKernelLp 𝕜 p ∂(volterraMeasure.prod volterraMeasure) =
      ∫ p in A ×ˢ A, volterraKernelFun 𝕜 p ∂(volterraMeasure.prod volterraMeasure) :=
    setIntegral_congr_ae (hA.prod hA) ((coeFn_volterraKernelLp 𝕜).mono fun _ hp _ ↦ hp)
  rw [hcongr]
  set μA := volterraMeasure.restrict A
  have hres : (volterraMeasure.prod volterraMeasure).restrict (A ×ˢ A) = μA.prod μA :=
    (Measure.prod_restrict A A).symm
  rw [hres]
  set I : 𝕜 := ∫ p, volterraKernelFun 𝕜 p ∂(μA.prod μA)
  have hswap : I = ∫ p, (if p.1 ≤ p.2 then (1 : 𝕜) else 0) ∂(μA.prod μA) := by
    have h1 := integral_prod_swap (μ := μA) (ν := μA)
      (f := fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0)
    simpa [I, volterraKernelFun] using h1.symm
  have hint₁ : Integrable (volterraKernelFun 𝕜) (μA.prod μA) := by
    rw [← hres]
    exact ((memLp_volterraKernelFun 𝕜).integrable one_le_two).integrableOn
  have hint₂ : Integrable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      if p.1 ≤ p.2 then (1 : 𝕜) else 0) (μA.prod μA) := by
    have hmp : MeasurePreserving Prod.swap (μA.prod μA) (μA.prod μA) :=
      Measure.measurePreserving_swap
    exact hmp.integrable_comp_of_integrable hint₁
  have hae_sum : (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      volterraKernelFun 𝕜 p + if p.1 ≤ p.2 then 1 else 0) =ᵐ[μA.prod μA] fun _ ↦ (1 : 𝕜) := by
    have hnull : (μA.prod μA) {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.1 = p.2} = 0 := by
      rw [← hres, Measure.restrict_apply' (hA.prod hA)]
      exact measure_mono_null Set.inter_subset_left volterraMeasure_prod_diag_eq_zero
    have hae_ne : ∀ᵐ p ∂(μA.prod μA), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hnull
    filter_upwards [hae_ne] with p hp
    unfold volterraKernelFun
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rw [ite_eq_right (not_le.2 hlt), ite_eq_left hlt.le, zero_add]
    · rw [ite_eq_left hgt.le, ite_eq_right (not_le.2 hgt), add_zero]
  have h2I : I + I = ((volterraMeasure.real A) ^ 2 : ℝ) • (1 : 𝕜) := by
    calc I + I
        = (∫ p, volterraKernelFun 𝕜 p ∂(μA.prod μA)) +
            ∫ p, (if p.1 ≤ p.2 then (1 : 𝕜) else 0) ∂(μA.prod μA) := by rw [← hswap]
      _ = ∫ p, (volterraKernelFun 𝕜 p + if p.1 ≤ p.2 then 1 else 0) ∂(μA.prod μA) :=
            (integral_add hint₁ hint₂).symm
      _ = ∫ _ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, (1 : 𝕜) ∂(μA.prod μA) :=
            integral_congr_ae hae_sum
      _ = ((μA.prod μA).real Set.univ) • (1 : 𝕜) := by rw [integral_const]
      _ = ((volterraMeasure.real A) ^ 2 : ℝ) • (1 : 𝕜) := by
            rw [← hres, measureReal_restrict_apply_univ, measureReal_def, Measure.prod_prod,
              ENNReal.toReal_mul, ← measureReal_def, sq]
  have h2smul : (2 : ℝ) • I = ((volterraMeasure.real A) ^ 2 : ℝ) • (1 : 𝕜) := by
    rw [two_smul]; exact h2I
  calc I = (2 : ℝ)⁻¹ • ((2 : ℝ) • I) := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = (2 : ℝ)⁻¹ • (((volterraMeasure.real A) ^ 2 : ℝ) • (1 : 𝕜)) := by rw [h2smul]
    _ = ((volterraMeasure.real A) ^ 2 / 2 : ℝ) • (1 : 𝕜) := by
          rw [smul_smul, div_eq_inv_mul]

/-- On every measurable set `A ⊆ [0, 1]` of positive Lebesgue measure, the square-cell average of
the Volterra kernel equals `1 / 2`. -/
theorem diagAvg_volterraKernelLp_of_measure_ne_zero (𝕜 : Type*) [RCLike 𝕜]
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) (hA0 : volterraMeasure A ≠ 0) :
    ((volterraMeasure.real A)⁻¹ ^ 2) •
      ∫ p in A ×ˢ A, volterraKernelLp 𝕜 p ∂(volterraMeasure.prod volterraMeasure) =
      (1 / 2 : 𝕜) := by
  have hpos : 0 < volterraMeasure.real A :=
    ENNReal.toReal_pos hA0 (measure_ne_top volterraMeasure A)
  rw [setIntegral_volterraKernelLp_prod_self 𝕜 hA, smul_smul]
  have hcoef :
      (volterraMeasure.real A)⁻¹ ^ 2 * ((volterraMeasure.real A) ^ 2 / 2) = (1 / 2 : ℝ) := by
    field_simp [hpos.ne']
  rw [hcoef, RCLike.real_smul_eq_coe_mul, mul_one]
  push_cast
  rfl

/-- Exact `L²` norm of the Volterra kernel: `‖volterraKernelLp 𝕜‖ = 1 / √2`. -/
theorem norm_volterraKernelLp (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraKernelLp 𝕜‖ = 1 / Real.sqrt 2 := by
  have hsq : ‖volterraKernelLp 𝕜‖ ^ 2 = 1 / 2 := by
    have hinner : ⟪volterraKernelLp 𝕜, volterraKernelLp 𝕜⟫_𝕜 =
        ∫ p, ⟪volterraKernelLp 𝕜 p, volterraKernelLp 𝕜 p⟫_𝕜
          ∂(volterraMeasure.prod volterraMeasure) :=
      L2.inner_def _ _
    have hint : Integrable (fun p ↦ ⟪volterraKernelLp 𝕜 p, volterraKernelLp 𝕜 p⟫_𝕜)
        (volterraMeasure.prod volterraMeasure) :=
      L2.integrable_inner (volterraKernelLp 𝕜) (volterraKernelLp 𝕜)
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply, ← RCLike.reCLM.integral_comp_comm hint] at hre
    have hcongr : (∫ p, RCLike.reCLM ⟪volterraKernelLp 𝕜 p, volterraKernelLp 𝕜 p⟫_𝕜
          ∂(volterraMeasure.prod volterraMeasure)) =
        ∫ p in Set.univ ×ˢ Set.univ, volterraKernelLp ℝ p
          ∂(volterraMeasure.prod volterraMeasure) := by
      rw [Set.univ_prod_univ, setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_volterraKernelLp 𝕜, coeFn_volterraKernelLp ℝ] with p hp hpR
      rw [RCLike.reCLM_apply, inner_self_eq_norm_sq, hp, hpR]
      unfold volterraKernelFun
      split_ifs <;> simp
    rw [hre, hcongr, setIntegral_volterraKernelLp_prod_self ℝ MeasurableSet.univ,
      measureReal_comap_subtype_Icc_univ zero_le_one]
    norm_num
  have hnn : 0 ≤ ‖volterraKernelLp 𝕜‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Exact Hilbert–Schmidt norm of the Volterra operator:
`(volterraOp 𝕜).hilbertSchmidtNorm = 1 / √2`. -/
theorem hilbertSchmidtNorm_volterraOp (𝕜 : Type*) [RCLike 𝕜] :
    (volterraOp 𝕜).hilbertSchmidtNorm = 1 / Real.sqrt 2 := by
  rw [volterraOp, PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM,
    norm_volterraKernelLp]

/-! ### Non-nuclearity of the Volterra operator -/

section NonNuclear

private def volterraFreq (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) * Real.pi

private theorem volterraFreq_pos (n : ℕ) : 0 < volterraFreq n := by
  unfold volterraFreq; positivity

private theorem intervalIntegral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  have hk_ne : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * x)).comp x h1
    simpa [mul_div_cancel_right₀ _ hk_ne] using h2.div_const ((k : ℝ) * Real.pi)
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_int_mul_pi]

private theorem intervalIntegral_two_cos_mul_cos (n m : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.cos (volterraFreq m * x)) =
      if n = m then 1 else 0 := by
  have hrew : (fun x : ℝ ↦ (Real.sqrt 2 * Real.cos (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.cos (volterraFreq m * x))) =
      fun x : ℝ ↦ Real.cos ((volterraFreq n - volterraFreq m) * x) +
        Real.cos ((volterraFreq n + volterraFreq m) * x) := by
    ext x
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have htrig : 2 * Real.cos (volterraFreq n * x) * Real.cos (volterraFreq m * x) =
        Real.cos (volterraFreq n * x - volterraFreq m * x) +
          Real.cos (volterraFreq n * x + volterraFreq m * x) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    calc (Real.sqrt 2 * Real.cos (volterraFreq n * x)) *
          (Real.sqrt 2 * Real.cos (volterraFreq m * x))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (volterraFreq n * x) *
            Real.cos (volterraFreq m * x) := by ring
      _ = 2 * Real.cos (volterraFreq n * x) * Real.cos (volterraFreq m * x) := by rw [hsq]
      _ = Real.cos (volterraFreq n * x - volterraFreq m * x) +
            Real.cos (volterraFreq n * x + volterraFreq m * x) := htrig
      _ = Real.cos ((volterraFreq n - volterraFreq m) * x) +
            Real.cos ((volterraFreq n + volterraFreq m) * x) := by ring_nf
  have hint_sub : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((volterraFreq n - volterraFreq m) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_add : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((volterraFreq n + volterraFreq m) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hrew, intervalIntegral.integral_add hint_sub hint_add]
  have hsum_freq : volterraFreq n + volterraFreq m = (((n : ℤ) + m + 1 : ℤ) : ℝ) * Real.pi := by
    unfold volterraFreq; push_cast; ring
  have hsum_ne : ((n : ℤ) + m + 1 : ℤ) ≠ 0 := by omega
  have h2 : ∫ x in (0 : ℝ)..1, Real.cos ((volterraFreq n + volterraFreq m) * x) = 0 := by
    rw [hsum_freq]; exact intervalIntegral_cos_int_mul_pi hsum_ne
  rw [h2, add_zero]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hdiff_freq : volterraFreq n - volterraFreq m = (((n : ℤ) - m : ℤ) : ℝ) * Real.pi := by
      unfold volterraFreq; push_cast; ring
    have hdiff_ne : ((n : ℤ) - m : ℤ) ≠ 0 := by omega
    rw [ite_eq_right hnm, hdiff_freq]
    exact intervalIntegral_cos_int_mul_pi hdiff_ne

private theorem intervalIntegral_two_sin_mul_sin (n m : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.sin (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.sin (volterraFreq m * x)) =
      if n = m then 1 else 0 := by
  have hrew : (fun x : ℝ ↦ (Real.sqrt 2 * Real.sin (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.sin (volterraFreq m * x))) =
      fun x : ℝ ↦ Real.cos ((volterraFreq n - volterraFreq m) * x) -
        Real.cos ((volterraFreq n + volterraFreq m) * x) := by
    ext x
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have htrig : 2 * Real.sin (volterraFreq n * x) * Real.sin (volterraFreq m * x) =
        Real.cos (volterraFreq n * x - volterraFreq m * x) -
          Real.cos (volterraFreq n * x + volterraFreq m * x) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    calc (Real.sqrt 2 * Real.sin (volterraFreq n * x)) *
          (Real.sqrt 2 * Real.sin (volterraFreq m * x))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (volterraFreq n * x) *
            Real.sin (volterraFreq m * x) := by ring
      _ = 2 * Real.sin (volterraFreq n * x) * Real.sin (volterraFreq m * x) := by rw [hsq]
      _ = Real.cos (volterraFreq n * x - volterraFreq m * x) -
            Real.cos (volterraFreq n * x + volterraFreq m * x) := htrig
      _ = Real.cos ((volterraFreq n - volterraFreq m) * x) -
            Real.cos ((volterraFreq n + volterraFreq m) * x) := by ring_nf
  have hint_sub : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((volterraFreq n - volterraFreq m) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_add : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((volterraFreq n + volterraFreq m) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hrew, intervalIntegral.integral_sub hint_sub hint_add]
  have hsum_freq : volterraFreq n + volterraFreq m = (((n : ℤ) + m + 1 : ℤ) : ℝ) * Real.pi := by
    unfold volterraFreq; push_cast; ring
  have hsum_ne : ((n : ℤ) + m + 1 : ℤ) ≠ 0 := by omega
  have h2 : ∫ x in (0 : ℝ)..1, Real.cos ((volterraFreq n + volterraFreq m) * x) = 0 := by
    rw [hsum_freq]; exact intervalIntegral_cos_int_mul_pi hsum_ne
  rw [h2, sub_zero]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hdiff_freq : volterraFreq n - volterraFreq m = (((n : ℤ) - m : ℤ) : ℝ) * Real.pi := by
      unfold volterraFreq; push_cast; ring
    have hdiff_ne : ((n : ℤ) - m : ℤ) ≠ 0 := by omega
    rw [ite_eq_right hnm, hdiff_freq]
    exact intervalIntegral_cos_int_mul_pi hdiff_ne

private def volterraCosC (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : C(Set.Icc (0 : ℝ) 1, 𝕜) :=
  ⟨fun x ↦ ((Real.sqrt 2 * Real.cos (volterraFreq n * (x : ℝ)) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))⟩

private def volterraSinC (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : C(Set.Icc (0 : ℝ) 1, 𝕜) :=
  ⟨fun x ↦ ((Real.sqrt 2 * Real.sin (volterraFreq n * (x : ℝ)) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))⟩

private def volterraCosLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Lp 𝕜 2 volterraMeasure :=
  (volterraCosC 𝕜 n).toLp 2 volterraMeasure 𝕜

private def volterraSinLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Lp 𝕜 2 volterraMeasure :=
  (volterraSinC 𝕜 n).toLp 2 volterraMeasure 𝕜

private theorem orthonormal_volterraCosLp (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (volterraCosLp 𝕜) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [L2.inner_def]
  have hcongr : (∫ x, ⟪volterraCosLp 𝕜 n x, volterraCosLp 𝕜 m x⟫_𝕜 ∂volterraMeasure) =
      ∫ x, (((Real.sqrt 2 * Real.cos (volterraFreq n * (x : ℝ))) *
          (Real.sqrt 2 * Real.cos (volterraFreq m * (x : ℝ))) : ℝ) : 𝕜) ∂volterraMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [(volterraCosC 𝕜 n).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜),
      (volterraCosC 𝕜 m).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜)] with x hn hm
    change ⟪((volterraCosC 𝕜 n).toLp 2 volterraMeasure 𝕜) x,
        ((volterraCosC 𝕜 m).toLp 2 volterraMeasure 𝕜) x⟫_𝕜 = _
    rw [hn, hm, volterraCosC, ContinuousMap.coe_mk, volterraCosC, ContinuousMap.coe_mk,
      RCLike.inner_apply, RCLike.conj_ofReal]
    push_cast; ring
  rw [hcongr, integral_ofReal]
  have hint_eq := integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g := fun x : Set.Icc (0 : ℝ) 1 ↦
      (Real.sqrt 2 * Real.cos (volterraFreq n * (x : ℝ))) *
        (Real.sqrt 2 * Real.cos (volterraFreq m * (x : ℝ))))
    (g' := fun x : ℝ ↦
      (Real.sqrt 2 * Real.cos (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.cos (volterraFreq m * x)))
    (fun _ ↦ rfl)
  rw [hint_eq, intervalIntegral_two_cos_mul_cos n m]
  split_ifs <;> simp

private theorem orthonormal_volterraSinLp (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (volterraSinLp 𝕜) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [L2.inner_def]
  have hcongr : (∫ x, ⟪volterraSinLp 𝕜 n x, volterraSinLp 𝕜 m x⟫_𝕜 ∂volterraMeasure) =
      ∫ x, (((Real.sqrt 2 * Real.sin (volterraFreq n * (x : ℝ))) *
          (Real.sqrt 2 * Real.sin (volterraFreq m * (x : ℝ))) : ℝ) : 𝕜) ∂volterraMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [(volterraSinC 𝕜 n).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜),
      (volterraSinC 𝕜 m).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜)] with x hn hm
    change ⟪((volterraSinC 𝕜 n).toLp 2 volterraMeasure 𝕜) x,
        ((volterraSinC 𝕜 m).toLp 2 volterraMeasure 𝕜) x⟫_𝕜 = _
    rw [hn, hm, volterraSinC, ContinuousMap.coe_mk, volterraSinC, ContinuousMap.coe_mk,
      RCLike.inner_apply, RCLike.conj_ofReal]
    push_cast; ring
  rw [hcongr, integral_ofReal]
  have hint_eq := integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g := fun x : Set.Icc (0 : ℝ) 1 ↦
      (Real.sqrt 2 * Real.sin (volterraFreq n * (x : ℝ))) *
        (Real.sqrt 2 * Real.sin (volterraFreq m * (x : ℝ))))
    (g' := fun x : ℝ ↦
      (Real.sqrt 2 * Real.sin (volterraFreq n * x)) *
        (Real.sqrt 2 * Real.sin (volterraFreq m * x)))
    (fun _ ↦ rfl)
  rw [hint_eq, intervalIntegral_two_sin_mul_sin n m]
  split_ifs <;> simp

private theorem volterraOp_apply_cosLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    volterraOp 𝕜 (volterraCosLp 𝕜 n) =
      (((volterraFreq n)⁻¹ : ℝ) : 𝕜) • volterraSinLp 𝕜 n := by
  rw [volterraOp, hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_volterraKernelLp 𝕜),
    Lp.coeFn_smul (((volterraFreq n)⁻¹ : ℝ) : 𝕜) (volterraSinLp 𝕜 n),
    (volterraSinC 𝕜 n).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜)] with x hkx hsmul hsin
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  change _ = _ * ((volterraSinC 𝕜 n).toLp 2 volterraMeasure 𝕜) x
  rw [hsin, volterraSinC, ContinuousMap.coe_mk]
  have h1 : (∫ y, volterraKernelLp 𝕜 (x, y) * volterraCosLp 𝕜 n y ∂volterraMeasure) =
      ∫ y, (((if (y : ℝ) ≤ (x : ℝ) then
          Real.sqrt 2 * Real.cos (volterraFreq n * (y : ℝ)) else 0 : ℝ)) : 𝕜)
        ∂volterraMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hkx,
      (volterraCosC 𝕜 n).coeFn_toLp (p := 2) (μ := volterraMeasure) (𝕜 := 𝕜)] with y hyk hyc
    change volterraKernelLp 𝕜 (x, y) * ((volterraCosC 𝕜 n).toLp 2 volterraMeasure 𝕜) y = _
    rw [hyk, hyc, volterraKernelFun, volterraCosC, ContinuousMap.coe_mk]
    change (if (y : ℝ) ≤ (x : ℝ) then (1 : 𝕜) else 0) * _ = _
    split_ifs <;> simp
  rw [h1, integral_ofReal]
  have h2 : (∫ y : Set.Icc (0 : ℝ) 1,
        (if (y : ℝ) ≤ (x : ℝ) then Real.sqrt 2 * Real.cos (volterraFreq n * (y : ℝ)) else 0)
        ∂volterraMeasure) =
      ∫ y in (0 : ℝ)..(x : ℝ), Real.sqrt 2 * Real.cos (volterraFreq n * y) := by
    have hset := integral_comap_subtype_Icc_eq_setIntegral
      (g := fun y : Set.Icc (0 : ℝ) 1 ↦
        if (y : ℝ) ≤ (x : ℝ) then Real.sqrt 2 * Real.cos (volterraFreq n * (y : ℝ)) else 0)
      (g' := fun y : ℝ ↦
        if y ≤ (x : ℝ) then Real.sqrt 2 * Real.cos (volterraFreq n * y) else 0)
      (fun _ ↦ rfl)
    rw [hset]
    have hsplit : ∫ y in Set.Icc (0 : ℝ) 1,
          (if y ≤ (x : ℝ) then Real.sqrt 2 * Real.cos (volterraFreq n * y) else 0) =
        ∫ y in Set.Icc (0 : ℝ) (x : ℝ), Real.sqrt 2 * Real.cos (volterraFreq n * y) := by
      have hind : (fun y : ℝ ↦
            if y ≤ (x : ℝ) then Real.sqrt 2 * Real.cos (volterraFreq n * y) else 0) =
          (Set.Iic (x : ℝ)).indicator (fun y ↦ Real.sqrt 2 * Real.cos (volterraFreq n * y)) := by
        ext y; simp [Set.indicator]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (x : ℝ) = Set.Icc (0 : ℝ) (x : ℝ) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hyx⟩ ↦ ⟨h0, hyx⟩, fun ⟨h0, hyx⟩ ↦ ⟨⟨h0, hyx.trans x.2.2⟩, hyx⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iic, hinter]
    rw [hsplit, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le x.2.1]
  rw [h2]
  have hfreq_ne : volterraFreq n ≠ 0 := (volterraFreq_pos n).ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (x : ℝ),
      HasDerivAt (fun y : ℝ ↦ (volterraFreq n)⁻¹ * (Real.sqrt 2 * Real.sin (volterraFreq n * y)))
        (Real.sqrt 2 * Real.cos (volterraFreq n * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ volterraFreq n * y) (volterraFreq n) t := by
      simpa using (hasDerivAt_id t).const_mul (volterraFreq n)
    have hsin' := ((Real.hasDerivAt_sin (volterraFreq n * t)).comp t hlin).const_mul (Real.sqrt 2)
    have hall := hsin'.const_mul (volterraFreq n)⁻¹
    have hval : (volterraFreq n)⁻¹ * (Real.sqrt 2 * (Real.cos (volterraFreq n * t) *
        volterraFreq n)) = Real.sqrt 2 * Real.cos (volterraFreq n * t) := by
      field_simp [hfreq_ne]
    simpa only [Function.comp_def, hval] using hall
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.sqrt 2 * Real.cos (volterraFreq n * y))
      volume 0 (x : ℝ) :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, sub_zero]
  push_cast; rfl

private theorem hasSum_norm_sq_inner_of_hilbertBasis {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (b : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun j : ι ↦ ‖⟪b j, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).map RCLike.reCLM.toAddMonoidHom RCLike.reCLM.continuous
  have h1 : HasSum (fun j : ι ↦ ‖⟪b j, x⟫_𝕜‖ ^ 2) (RCLike.re ⟪x, x⟫_𝕜) :=
    h.congr_fun fun j ↦ by
      change ‖⟪b j, x⟫_𝕜‖ ^ 2 = RCLike.re (⟪x, b j⟫_𝕜 * ⟪b j, x⟫_𝕜)
      rw [← inner_conj_symm (b j) x, RCLike.mul_conj]
      simp [norm_inner_symm]
  rwa [inner_self_eq_norm_sq] at h1

private theorem sum_norm_sq_apply_le_hilbertSchmidtNorm_sq {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {S : H →L[𝕜] H} (hS : S.IsHilbertSchmidt) {v : ℕ → H} (hv : Orthonormal 𝕜 v)
    (F : Finset ℕ) :
    ∑ n ∈ F, ‖S (v n)‖ ^ 2 ≤ S.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hSadj : (ContinuousLinearMap.adjoint S).IsHilbertSchmidt := hS.adjoint
  have hparseval : ∀ n, ‖S (v n)‖ ^ 2 =
      ∑' j : ι, ‖⟪ContinuousLinearMap.adjoint S (b j), v n⟫_𝕜‖ ^ 2 := fun n ↦ by
    have h1 := (hasSum_norm_sq_inner_of_hilbertBasis b (S (v n))).tsum_eq
    rw [← h1]
    refine tsum_congr fun j ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hsumm : ∀ n ∈ F, Summable fun j : ι ↦ ‖⟪ContinuousLinearMap.adjoint S (b j), v n⟫_𝕜‖ ^ 2 :=
    fun n _ ↦ (hasSum_norm_sq_inner_of_hilbertBasis b (S (v n))).summable.congr fun j ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
  have htsum_adj : Summable fun j : ι ↦ ‖ContinuousLinearMap.adjoint S (b j)‖ ^ 2 :=
    hSadj.summable_norm_sq_apply b
  calc ∑ n ∈ F, ‖S (v n)‖ ^ 2
      = ∑ n ∈ F, ∑' j : ι, ‖⟪ContinuousLinearMap.adjoint S (b j), v n⟫_𝕜‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ ↦ hparseval n
    _ = ∑' j : ι, ∑ n ∈ F, ‖⟪ContinuousLinearMap.adjoint S (b j), v n⟫_𝕜‖ ^ 2 :=
          (Summable.tsum_finsetSum hsumm).symm
    _ ≤ ∑' j : ι, ‖ContinuousLinearMap.adjoint S (b j)‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_sum hsumm) htsum_adj
          have hbessel := hv.sum_inner_products_le (s := F) (ContinuousLinearMap.adjoint S (b j))
          refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le hbessel
          rw [norm_inner_symm]
    _ = (ContinuousLinearMap.adjoint S).hilbertSchmidtNorm ^ 2 := hSadj.tsum_norm_sq_apply b
    _ = S.hilbertSchmidtNorm ^ 2 := by rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- **Non-nuclearity of the Volterra operator** (`[Bris-b, Ex. 3.2]`): `volterraOp 𝕜` is not
nuclear on `Lp 𝕜 2 volterraMeasure`. -/
theorem not_mem_nuclearOperators_volterraOp (𝕜 : Type*) [RCLike 𝕜] :
    volterraOp 𝕜 ∉
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 volterraMeasure) (Lp 𝕜 2 volterraMeasure) := by
  intro hmem
  have htc := TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 hmem
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass htc
  have hbound : ∀ F : Finset ℕ,
      ∑ n ∈ F, (volterraFreq n)⁻¹ ≤
        (S₂.hilbertSchmidtNorm ^ 2 + S₁.hilbertSchmidtNorm ^ 2) / 2 := by
    intro F
    have hterm : ∀ n, (volterraFreq n)⁻¹ ≤
        (‖S₂ (volterraSinLp 𝕜 n)‖ ^ 2 + ‖S₁ (volterraCosLp 𝕜 n)‖ ^ 2) / 2 := fun n ↦ by
      have hinner : ‖⟪volterraSinLp 𝕜 n, volterraOp 𝕜 (volterraCosLp 𝕜 n)⟫_𝕜‖ =
          (volterraFreq n)⁻¹ := by
        rw [volterraOp_apply_cosLp, inner_smul_right, inner_self_eq_norm_sq_to_K,
          (orthonormal_volterraSinLp 𝕜).1 n]
        simp [(volterraFreq_pos n).le]
      have hcs : (volterraFreq n)⁻¹ ≤ ‖S₂ (volterraSinLp 𝕜 n)‖ * ‖S₁ (volterraCosLp 𝕜 n)‖ := by
        rw [← hinner, hfac, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right]
        exact norm_inner_le_norm _ _
      have hamgm : ‖S₂ (volterraSinLp 𝕜 n)‖ * ‖S₁ (volterraCosLp 𝕜 n)‖ ≤
          (‖S₂ (volterraSinLp 𝕜 n)‖ ^ 2 + ‖S₁ (volterraCosLp 𝕜 n)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖S₂ (volterraSinLp 𝕜 n)‖ - ‖S₁ (volterraCosLp 𝕜 n)‖)]
      exact hcs.trans hamgm
    calc ∑ n ∈ F, (volterraFreq n)⁻¹
        ≤ ∑ n ∈ F, (‖S₂ (volterraSinLp 𝕜 n)‖ ^ 2 + ‖S₁ (volterraCosLp 𝕜 n)‖ ^ 2) / 2 :=
            Finset.sum_le_sum fun n _ ↦ hterm n
      _ = ((∑ n ∈ F, ‖S₂ (volterraSinLp 𝕜 n)‖ ^ 2) +
            ∑ n ∈ F, ‖S₁ (volterraCosLp 𝕜 n)‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (S₂.hilbertSchmidtNorm ^ 2 + S₁.hilbertSchmidtNorm ^ 2) / 2 := by
            gcongr
            · exact sum_norm_sq_apply_le_hilbertSchmidtNorm_sq hS₂ (orthonormal_volterraSinLp 𝕜) F
            · exact sum_norm_sq_apply_le_hilbertSchmidtNorm_sq hS₁ (orthonormal_volterraCosLp 𝕜) F
  have hsumm : Summable fun n : ℕ ↦ (volterraFreq n)⁻¹ :=
    summable_of_sum_le (fun n ↦ (inv_pos.2 (volterraFreq_pos n)).le) hbound
  have hharm : Summable fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ := by
    have hcomp : Summable fun n : ℕ ↦ (((n : ℝ) + 1) * Real.pi)⁻¹ :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ by
        refine inv_anti₀ (volterraFreq_pos n) ?_
        unfold volterraFreq
        nlinarith [Real.pi_pos]) hsumm
    have hmul : Summable fun n : ℕ ↦ Real.pi * (((n : ℝ) + 1) * Real.pi)⁻¹ :=
      hcomp.mul_left Real.pi
    refine hmul.congr fun n ↦ ?_
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hne]
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm
  exact Real.not_summable_natCast_inv hnat

/-- The singular-value nuclear gauge of `volterraOp 𝕜` is `⊤`. -/
theorem nuclearENorm_volterraOp_eq_top (𝕜 : Type*) [RCLike 𝕜] :
    (volterraOp 𝕜).nuclearENorm = ⊤ := by
  by_contra hne
  exact not_mem_nuclearOperators_volterraOp 𝕜
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.2 (lt_top_iff_ne_top.2 hne))

end NonNuclear

end MeasureTheory
