/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Strong Convergence for Trace-Class Operators, Multipliers, and $L^2$-Kernel Expansions

This module develops strong-operator continuity of the Hilbert–Schmidt norm, the nuclear
trace-class gauge, and the canonical operator trace on complete Hilbert spaces, together with
multiplier strong convergence, left/right $L^\infty$ kernel multiplication, rank-one $L^2$
kernels, and Schmidt kernel expansions for trace-class integral operators on $L^2(\mu)$.

## Main declarations

- `ContinuousLinearMap.IsHilbertSchmidt.of_nuclearENorm_ne_top`: every trace-class operator
  between complete Hilbert spaces is Hilbert–Schmidt.
- `ContinuousLinearMap.tendsto_hilbertSchmidtEnergy_sub_comp_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtNorm_sub_comp_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_nuclearENorm_sub_comp_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_toReal_nuclearENorm_sub_comp_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_of_tendsto_apply`: strong-operator convergence
  of left-composed Hilbert–Schmidt norms, trace-class norms, and canonical traces.
- `MeasureTheory.tendsto_mulOp_apply_of_ae_tendsto`,
  `MeasureTheory.tendsto_operatorTrace_mulOp_comp_of_ae_tendsto`: dominated-convergence strong
  continuity of $L^\infty$ multipliers on $L^p(\mu)$ ($1 \le p < \infty$) and trace continuity
  for multiplier-composed trace-class operators on $L^2(\mu)$.
- `MeasureTheory.mulLeftKernel`, `MeasureTheory.coeFn_mulLeftKernel`,
  `MeasureTheory.norm_mulLeftKernel_le`, `MeasureTheory.mulOp_comp_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.mulRightKernel`, `MeasureTheory.coeFn_mulRightKernel`,
  `MeasureTheory.norm_mulRightKernel_le`, `MeasureTheory.hilbertSchmidtIntegralCLM_comp_mulOp`:
  left and right $L^\infty$ multiplication of $L^2$ integral kernels and intertwining with
  `MeasureTheory.hilbertSchmidtIntegralCLM`.
- `MeasureTheory.rankOneKernelL2`, `MeasureTheory.coeFn_rankOneKernelL2`,
  `MeasureTheory.norm_rankOneKernelL2`, `MeasureTheory.hilbertSchmidtIntegralCLM_rankOneKernelL2`:
  rank-one $L^2$ product kernels, exact norm formula, and realization of
  `InnerProductSpace.rankOne`.
- `MeasureTheory.existsUnique_kernel_of_nuclearENorm_ne_top`,
  `MeasureTheory.exists_schmidt_kernel_expansion`: unique $L^2(\mu \otimes \mu)$ kernel
  representation and $L^2$-convergent Schmidt kernel expansion with trace formulas for
  trace-class endomorphisms on $L^2(\mu)$.

## Source correspondence

- Reusable Hilbert–Schmidt, trace-class strong-convergence, multiplier, and $L^2$-kernel Schmidt
  expansion infrastructure supporting traceable-kernel operator analysis.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### Strong convergence for Hilbert–Schmidt, nuclear, and trace-class operators -/

namespace ContinuousLinearMap

section StrongConvergenceTraceClass

variable {𝕜 E F G H ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma mem_traceClass_of_nuclearENorm_ne_top {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top]

/-- Every trace-class operator between complete Hilbert spaces is Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.of_nuclearENorm_ne_top {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    T.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, -, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass
      (mem_traceClass_of_nuclearENorm_ne_top hT)
  exact hS₁.comp_left (adjoint S₂)

omit [CompleteSpace G] in
/-- Strong operator convergence on `F →L[𝕜] G` implies convergence of the Hilbert–Schmidt energy
of `((A n - B) ∘L T)` to `0` for every Hilbert–Schmidt operator `T : E →L[𝕜] F`. -/
theorem tendsto_hilbertSchmidtEnergy_sub_comp_of_tendsto_apply
    {A : ℕ → F →L[𝕜] G} {B : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hA : ∀ v : F, Tendsto (fun n ↦ A n v) atTop (𝓝 (B v)))
    (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    Tendsto (fun n ↦ ((A n - B) ∘L T).hilbertSchmidtEnergy b) atTop (𝓝 0) := by
  have hbdd_pt : ∀ v : F, ∃ C : ℝ, ∀ n : ℕ, ‖A n v‖ ≤ C := fun v ↦ by
    obtain ⟨C, hC⟩ := (hA v).norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hbdd_pt
  have hnorm_sub (n : ℕ) : ‖A n - B‖ ≤ M + ‖B‖ :=
    (norm_sub_le (A n) B).trans (add_le_add (hM n) le_rfl)
  have hdom : Summable fun i : ι ↦ (M + ‖B‖) ^ 2 * ‖T (b i)‖ ^ 2 :=
    (hT.summable_norm_sq_apply b).mul_left ((M + ‖B‖) ^ 2)
  have hpt (i : ι) : Tendsto (fun n : ℕ ↦ ‖(A n - B) (T (b i))‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖A n (T (b i)) - B (T (b i))‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((hA (T (b i))).sub (tendsto_const_nhds (x := B (T (b i))))).norm
    simpa only [sub_apply, zero_pow two_ne_zero] using h0.pow 2
  have hbound : ∀ᶠ n in atTop, ∀ i : ι,
      ‖‖(A n - B) (T (b i))‖ ^ 2‖ ≤ (M + ‖B‖) ^ 2 * ‖T (b i)‖ ^ 2 :=
    Eventually.of_forall fun n i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((A n - B).le_opNorm (T (b i))).trans
          (mul_le_mul_of_nonneg_right (hnorm_sub n) (norm_nonneg _))) 2
  have htsum_tendsto : Tendsto (fun n : ℕ ↦ ∑' i : ι, ‖(A n - B) (T (b i))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hdom hpt hbound
  have henergy (n : ℕ) :
      ((A n - B) ∘L T).hilbertSchmidtEnergy b =
        ENNReal.ofReal (∑' i : ι, ‖(A n - B) (T (b i))‖ ^ 2) := by
    have hsum_n : Summable fun i : ι ↦ ‖(A n - B) (T (b i))‖ ^ 2 :=
      (hT.comp_left (A n - B)).summable_norm_sq_apply b
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_n, hilbertSchmidtEnergy_def]
    refine tsum_congr fun i ↦ ?_
    rw [comp_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [henergy]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp htsum_tendsto

omit [CompleteSpace G] in
/-- Strong operator convergence on `F →L[𝕜] G` implies Hilbert–Schmidt norm convergence
`((A n - B) ∘L T).hilbertSchmidtNorm → 0` for every Hilbert–Schmidt operator `T : E →L[𝕜] F`. -/
theorem tendsto_hilbertSchmidtNorm_sub_comp_of_tendsto_apply
    {A : ℕ → F →L[𝕜] G} {B : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hA : ∀ v : F, Tendsto (fun n ↦ A n v) atTop (𝓝 (B v)))
    (hT : T.IsHilbertSchmidt) :
    Tendsto (fun n ↦ ((A n - B) ∘L T).hilbertSchmidtNorm) atTop (𝓝 0) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hE := tendsto_hilbertSchmidtEnergy_sub_comp_of_tendsto_apply hA hT b
  have htoReal : Tendsto (fun n ↦ (((A n - B) ∘L T).hilbertSchmidtEnergy b).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hE
  have hsqrt : Tendsto (fun n ↦ √(((A n - B) ∘L T).hilbertSchmidtEnergy b).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp htoReal
  exact hsqrt.congr fun n ↦ (hilbertSchmidtNorm_eq_sqrt ((A n - B) ∘L T) b).symm

/-- Strong operator convergence on `F →L[𝕜] G` implies nuclear-gauge convergence
`((A n - B) ∘L T).nuclearENorm → 0` for every trace-class operator `T : E →L[𝕜] F`. -/
theorem tendsto_nuclearENorm_sub_comp_of_tendsto_apply
    {A : ℕ → F →L[𝕜] G} {B : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hA : ∀ v : F, Tendsto (fun n ↦ A n v) atTop (𝓝 (B v)))
    (hT : T.nuclearENorm ≠ ∞) :
    Tendsto (fun n ↦ ((A n - B) ∘L T).nuclearENorm) atTop (𝓝 0) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass
      (mem_traceClass_of_nuclearENorm_ne_top hT)
  have hhs : Tendsto (fun n ↦ ((A n - B) ∘L adjoint S₂).hilbertSchmidtNorm) atTop (𝓝 0) :=
    tendsto_hilbertSchmidtNorm_sub_comp_of_tendsto_apply hA hS₂.adjoint
  have hupper : Tendsto (fun n ↦
      ENNReal.ofReal (((A n - B) ∘L adjoint S₂).hilbertSchmidtNorm * S₁.hilbertSchmidtNorm))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦
        ((A n - B) ∘L adjoint S₂).hilbertSchmidtNorm * S₁.hilbertSchmidtNorm) atTop (𝓝 0) := by
      simpa only [zero_mul] using hhs.mul_const S₁.hilbertSchmidtNorm
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    fun n ↦ ?_
  rw [← comp_assoc]
  exact (hS₂.adjoint.comp_left (A n - B)).nuclearENorm_comp_le_ofReal hS₁

/-- Strong operator convergence on `F →L[𝕜] G` implies real trace-norm convergence
`((A n - B) ∘L T).nuclearENorm.toReal → 0` for every trace-class operator `T : E →L[𝕜] F`. -/
theorem tendsto_toReal_nuclearENorm_sub_comp_of_tendsto_apply
    {A : ℕ → F →L[𝕜] G} {B : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hA : ∀ v : F, Tendsto (fun n ↦ A n v) atTop (𝓝 (B v)))
    (hT : T.nuclearENorm ≠ ∞) :
    Tendsto (fun n ↦ ((A n - B) ∘L T).nuclearENorm.toReal) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_nuclearENorm_sub_comp_of_tendsto_apply hA hT)

/-- Strong operator convergence on `H →L[𝕜] H` preserves the canonical operator trace under left
composition with any trace-class operator `T : H →L[𝕜] H`. -/
theorem tendsto_operatorTrace_comp_of_tendsto_apply
    {A : ℕ → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hA : ∀ v : H, Tendsto (fun n ↦ A n v) atTop (𝓝 (B v)))
    {T : H →L[𝕜] H} (hT : T.nuclearENorm ≠ ∞) :
    Tendsto (fun n ↦ (A n ∘L T).operatorTrace) atTop (𝓝 (B ∘L T).operatorTrace) := by
  have hT_lt : T.nuclearENorm < ∞ := lt_top_iff_ne_top.2 hT
  have hBT_mem :
      B ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt B
  have hsub_tendsto := tendsto_toReal_nuclearENorm_sub_comp_of_tendsto_apply hA hT
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsub_tendsto
  have hdiff_mem : (A n - B) ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt (A n - B)
  have htr_sub : (A n ∘L T).operatorTrace - (B ∘L T).operatorTrace =
      ((A n - B) ∘L T).operatorTrace := by
    have hsum : A n ∘L T = (A n - B) ∘L T + B ∘L T := by
      ext x; simp
    have hadd := operatorTrace_add_of_mem_traceClass hdiff_mem hBT_mem
    rw [← hsum] at hadd
    exact sub_eq_of_eq_add hadd
  rw [htr_sub]
  exact norm_operatorTrace_le_nuclearENorm hdiff_mem

end StrongConvergenceTraceClass

end ContinuousLinearMap

/-! ### Strong convergence of $L^\infty$ multipliers and $L^2$-kernel operations -/

namespace MeasureTheory

section MultiplierStrongConvergence

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Dominated-convergence strong continuity of `MeasureTheory.Lp.mulOp`: if `ρ : ℕ → Lp 𝕜 ∞ μ`
is uniformly bounded in `L∞` norm and converges almost everywhere to `ρ₀ : Lp 𝕜 ∞ μ`, then
`Lp.mulOp (ρ n) u → Lp.mulOp ρ₀ u` in `Lp E p μ` for every `1 ≤ p < ∞`. -/
theorem tendsto_mulOp_apply_of_ae_tendsto [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ρ : ℕ → Lp 𝕜 ∞ μ} {ρ₀ : Lp 𝕜 ∞ μ} {C : ℝ} (hC : ∀ n, ‖ρ n‖ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) atTop (𝓝 (ρ₀ x))) (u : Lp E p μ) :
    Tendsto (fun n ↦ Lp.mulOp (ρ n) u) atTop (𝓝 (Lp.mulOp ρ₀ u)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let F : ℕ → α → ℝ≥0∞ := fun n x ↦ ‖(Lp.mulOp (ρ n) u : α → E) x - (Lp.mulOp ρ₀ u : α → E) x‖ₑ ^
    p.toReal
  let K : ℝ := max C 0 + ‖ρ₀‖
  let bound : α → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal K * ‖u x‖ₑ) ^ p.toReal
  have hF_meas (n : ℕ) : AEMeasurable (F n) μ :=
    (((Lp.aestronglyMeasurable (Lp.mulOp (ρ n) u)).sub
      (Lp.aestronglyMeasurable (Lp.mulOp ρ₀ u))).eNorm).pow_const p.toReal
  have hF_bound (n : ℕ) : F n ≤ᵐ[μ] bound := by
    filter_upwards [Lp.coeFn_mulOp (ρ n) u, Lp.coeFn_mulOp ρ₀ u,
      Lp.ae_norm_le_norm_top (ρ n), Lp.ae_norm_le_norm_top ρ₀] with x h1 h0 hb1 hb0
    change ‖(Lp.mulOp (ρ n) u : α → E) x - (Lp.mulOp ρ₀ u : α → E) x‖ₑ ^ p.toReal ≤
      (ENNReal.ofReal K * ‖u x‖ₑ) ^ p.toReal
    gcongr
    rw [h1, h0, ← sub_smul, eNorm_smul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖ρ n x - ρ₀ x‖
        ≤ ‖ρ n x‖ + ‖ρ₀ x‖ := norm_sub_le _ _
      _ ≤ ‖ρ n‖ + ‖ρ₀‖ := add_le_add hb1 hb0
      _ ≤ max C 0 + ‖ρ₀‖ := add_le_add ((hC n).trans (le_max_left C 0)) le_rfl
  have hbound_fin : ∫⁻ x, bound x ∂μ ≠ ∞ := by
    have hmul : (fun x ↦ bound x) = fun x ↦ ENNReal.ofReal K ^ p.toReal * ‖u x‖ₑ ^ p.toReal := by
      ext x; exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    rw [hmul, lintegral_const_mul'' _ ((Lp.aestronglyMeasurable u).eNorm.pow_const p.toReal)]
    have hu_fin : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
      have hu_lt := Lp.eLpNorm_lt_top u
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable u)] at hu_lt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp_pos)] at hu_lt
      exact lt_irrefl ∞ hu_lt
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top) hu_fin
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    have hcoe_all : ∀ᵐ x ∂μ, ∀ n : ℕ, (Lp.mulOp (ρ n) u : α → E) x = ρ n x • u x :=
      ae_all_iff.2 fun n ↦ Lp.coeFn_mulOp (ρ n) u
    filter_upwards [hae, hcoe_all, Lp.coeFn_mulOp ρ₀ u] with x hx h1 h0
    have hsub : Tendsto (fun n ↦ (Lp.mulOp (ρ n) u : α → E) x - (Lp.mulOp ρ₀ u : α → E) x)
        atTop (𝓝 0) := by
      have hsmul : Tendsto (fun n ↦ ρ n x • u x - ρ₀ x • u x) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (hx.smul_const (u x)).sub (tendsto_const_nhds (x := ρ₀ x • u x))
      exact hsmul.congr fun n ↦ by rw [h1 n, h0]
    have hen : Tendsto (fun n ↦
        ‖(Lp.mulOp (ρ n) u : α → E) x - (Lp.mulOp ρ₀ u : α → E) x‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto 0).comp hsub
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp hen
  have hlint : Tendsto (fun n ↦ ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' bound hF_meas hF_bound hbound_fin hF_lim
  have hrpow : Tendsto (fun n ↦ (∫⁻ x, F n x ∂μ) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)] using
      ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlint
  refine hrpow.congr fun n ↦ ?_
  have hmeas_sub : AEStronglyMeasurable
      (⇑(Lp.mulOp (ρ n) u) - ⇑(Lp.mulOp ρ₀ u)) μ :=
    (Lp.aestronglyMeasurable (Lp.mulOp (ρ n) u)).sub (Lp.aestronglyMeasurable (Lp.mulOp ρ₀ u))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_sub, one_div]
  rfl

end MultiplierStrongConvergence

section MultiplierTraceConvergence

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}

/-- Dominated-convergence continuity of the canonical operator trace under left composition with
`Lp.mulOp (ρ n)` on `Lp 𝕜 2 μ`. -/
theorem tendsto_operatorTrace_mulOp_comp_of_ae_tendsto
    {ρ : ℕ → Lp 𝕜 ∞ μ} {ρ₀ : Lp 𝕜 ∞ μ} {C : ℝ} (hC : ∀ n, ‖ρ n‖ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) atTop (𝓝 (ρ₀ x)))
    {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} (hT : T.nuclearENorm ≠ ∞) :
    Tendsto (fun n ↦ (Lp.mulOp (E := 𝕜) (p := 2) (ρ n) ∘L T).operatorTrace)
      atTop (𝓝 (Lp.mulOp (E := 𝕜) (p := 2) ρ₀ ∘L T).operatorTrace) := by
  let A : ℕ → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := fun n ↦ Lp.mulOp (E := 𝕜) (p := 2) (ρ n)
  let B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := Lp.mulOp (E := 𝕜) (p := 2) ρ₀
  have hA : ∀ u : Lp 𝕜 2 μ, Tendsto (fun n ↦ A n u) atTop (𝓝 (B u)) := fun u ↦
    tendsto_mulOp_apply_of_ae_tendsto (𝕜 := 𝕜) (E := 𝕜) (p := 2) ENNReal.ofNat_ne_top hC hae u
  exact ContinuousLinearMap.tendsto_operatorTrace_comp_of_tendsto_apply hA hT

end MultiplierTraceConvergence

/-! ### Left and right $L^\infty$ multiplication of $L^2$ kernels -/

section KernelMultiplier

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private lemma memLp_mulLeftKernel (ρ : Lp 𝕜 ∞ μ) (K : Lp 𝕜 2 (μ.prod ν)) :
    MemLp (fun p : α × β ↦ ρ p.1 * K p) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : α × β ↦ ρ p.1 * K p) (μ.prod ν) :=
    (Lp.aestronglyMeasurable ρ).comp_fst.mul (Lp.aestronglyMeasurable K)
  have hbound : ∀ᵐ p : α × β ∂(μ.prod ν), ‖ρ p.1 * K p‖ ≤ ‖ρ‖ * ‖K p‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).ae
      (Lp.ae_norm_le_norm_top ρ)] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  exact ((Lp.memLp K).norm.const_mul ‖ρ‖).mono' hmeas hbound

private lemma memLp_mulRightKernel (K : Lp 𝕜 2 (μ.prod ν)) (ρ : Lp 𝕜 ∞ ν) :
    MemLp (fun p : α × β ↦ K p * ρ p.2) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : α × β ↦ K p * ρ p.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable K).mul (Lp.aestronglyMeasurable ρ).comp_snd
  have hbound : ∀ᵐ p : α × β ∂(μ.prod ν), ‖K p * ρ p.2‖ ≤ ‖ρ‖ * ‖K p‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).ae
      (Lp.ae_norm_le_norm_top ρ)] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  exact ((Lp.memLp K).norm.const_mul ‖ρ‖).mono' hmeas hbound

/-- Left multiplication of an $L^2(\mu \otimes \nu)$ kernel `K` by an $L^\infty(\mu)$ symbol `ρ`,
representing the class of `(x, y) ↦ ρ x * K (x, y)`. -/
def mulLeftKernel (ρ : Lp 𝕜 ∞ μ) (K : Lp 𝕜 2 (μ.prod ν)) :
    Lp 𝕜 2 (μ.prod ν) :=
  (memLp_mulLeftKernel ρ K).toLp (fun p : α × β ↦ ρ p.1 * K p)

/-- Almost-everywhere pointwise evaluation of `MeasureTheory.mulLeftKernel`. -/
theorem coeFn_mulLeftKernel (ρ : Lp 𝕜 ∞ μ) (K : Lp 𝕜 2 (μ.prod ν)) :
    (mulLeftKernel ρ K : α × β → 𝕜) =ᵐ[μ.prod ν] fun p ↦ ρ p.1 * K p :=
  (memLp_mulLeftKernel ρ K).coeFn_toLp

/-- Norm bound `‖mulLeftKernel ρ K‖ ≤ ‖ρ‖ * ‖K‖`. -/
theorem norm_mulLeftKernel_le (ρ : Lp 𝕜 ∞ μ) (K : Lp 𝕜 2 (μ.prod ν)) :
    ‖mulLeftKernel ρ K‖ ≤ ‖ρ‖ * ‖K‖ := by
  have hae : ∀ᵐ p : α × β ∂(μ.prod ν),
      ‖mulLeftKernel ρ K p‖ ≤ ‖(‖ρ‖ • K : Lp 𝕜 2 (μ.prod ν)) p‖ := by
    filter_upwards [coeFn_mulLeftKernel ρ K, Lp.coeFn_smul ‖ρ‖ K,
      (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).ae
        (Lp.ae_norm_le_norm_top ρ)] with p hp hsmul hρ
    rw [hp, hsmul, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  calc ‖mulLeftKernel ρ K‖
      ≤ ‖‖ρ‖ • K‖ := Lp.norm_le_norm_of_ae_le hae
    _ = ‖ρ‖ * ‖K‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ρ)]

/-- Left composition of a Hilbert–Schmidt integral operator with `Lp.mulOp ρ` corresponds to
`MeasureTheory.mulLeftKernel`. -/
theorem mulOp_comp_hilbertSchmidtIntegralCLM [SFinite ν]
    (ρ : Lp 𝕜 ∞ μ) (K : Lp 𝕜 2 (μ.prod ν)) :
    Lp.mulOp ρ ∘L hilbertSchmidtIntegralCLM K = hilbertSchmidtIntegralCLM (mulLeftKernel ρ K) := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_mulOp ρ (hilbertSchmidtIntegralCLM K u),
    coeFn_hilbertSchmidtIntegralCLM K u, coeFn_hilbertSchmidtIntegralCLM (mulLeftKernel ρ K) u,
    Measure.ae_ae_of_ae_prod (coeFn_mulLeftKernel ρ K)] with x hmul hK hMK hprod
  rw [hmul, smul_eq_mul, hK, hMK, ← integral_const_mul]
  refine integral_congr_ae (hprod.mono fun y hy ↦ ?_)
  dsimp only at hy ⊢
  rw [hy, mul_assoc]

/-- Right multiplication of an $L^2(\mu \otimes \nu)$ kernel `K` by an $L^\infty(\nu)$ symbol `ρ`,
representing the class of `(x, y) ↦ K (x, y) * ρ y`. -/
def mulRightKernel (K : Lp 𝕜 2 (μ.prod ν)) (ρ : Lp 𝕜 ∞ ν) :
    Lp 𝕜 2 (μ.prod ν) :=
  (memLp_mulRightKernel K ρ).toLp (fun p : α × β ↦ K p * ρ p.2)

/-- Almost-everywhere pointwise evaluation of `MeasureTheory.mulRightKernel`. -/
theorem coeFn_mulRightKernel (K : Lp 𝕜 2 (μ.prod ν)) (ρ : Lp 𝕜 ∞ ν) :
    (mulRightKernel K ρ : α × β → 𝕜) =ᵐ[μ.prod ν] fun p ↦ K p * ρ p.2 :=
  (memLp_mulRightKernel K ρ).coeFn_toLp

/-- Norm bound `‖mulRightKernel K ρ‖ ≤ ‖K‖ * ‖ρ‖`. -/
theorem norm_mulRightKernel_le (K : Lp 𝕜 2 (μ.prod ν)) (ρ : Lp 𝕜 ∞ ν) :
    ‖mulRightKernel K ρ‖ ≤ ‖K‖ * ‖ρ‖ := by
  have hae : ∀ᵐ p : α × β ∂(μ.prod ν),
      ‖mulRightKernel K ρ p‖ ≤ ‖(‖ρ‖ • K : Lp 𝕜 2 (μ.prod ν)) p‖ := by
    filter_upwards [coeFn_mulRightKernel K ρ, Lp.coeFn_smul ‖ρ‖ K,
      (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).ae
        (Lp.ae_norm_le_norm_top ρ)] with p hp hsmul hρ
    rw [hp, hsmul, Pi.smul_apply, norm_mul, mul_comm ‖K p‖, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  calc ‖mulRightKernel K ρ‖
      ≤ ‖‖ρ‖ • K‖ := Lp.norm_le_norm_of_ae_le hae
    _ = ‖K‖ * ‖ρ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ρ), mul_comm]

/-- Right composition of a Hilbert–Schmidt integral operator with `Lp.mulOp ρ` corresponds to
`MeasureTheory.mulRightKernel`. -/
theorem hilbertSchmidtIntegralCLM_comp_mulOp [SFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) (ρ : Lp 𝕜 ∞ ν) :
    hilbertSchmidtIntegralCLM K ∘L Lp.mulOp ρ = hilbertSchmidtIntegralCLM (mulRightKernel K ρ) := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (Lp.mulOp ρ u),
    coeFn_hilbertSchmidtIntegralCLM (mulRightKernel K ρ) u,
    Measure.ae_ae_of_ae_prod (coeFn_mulRightKernel K ρ)] with x hK hMK hprod
  rw [hK, hMK]
  refine integral_congr_ae ((hprod.and (Lp.coeFn_mulOp ρ u)).mono fun y ⟨hy, hmul⟩ ↦ ?_)
  dsimp only at hy hmul ⊢
  rw [hy, hmul, smul_eq_mul, mul_assoc]

end KernelMultiplier

/-! ### Rank-one $L^2$ kernels and Schmidt kernel expansions -/

section RankOneKernel

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private lemma memLp_rankOneKernelL2 (u : Lp 𝕜 2 μ) (v : Lp 𝕜 2 ν) :
    MemLp (fun p : α × β ↦ u p.1 * starRingEnd 𝕜 (v p.2)) 2 (μ.prod ν) := by
  have hv_star : MemLp (fun y : β ↦ starRingEnd 𝕜 (v y)) 2 ν :=
    (Lp.memLp v).star
  exact (Lp.memLp u).mul_prod hv_star

/-- Rank-one $L^2(\mu \otimes \nu)$ product kernel `(x, y) ↦ u x * starRingEnd 𝕜 (v y)` associated
to `u : Lp 𝕜 2 μ` and `v : Lp 𝕜 2 ν`. -/
def rankOneKernelL2 (u : Lp 𝕜 2 μ) (v : Lp 𝕜 2 ν) : Lp 𝕜 2 (μ.prod ν) :=
  (memLp_rankOneKernelL2 u v).toLp (fun p : α × β ↦ u p.1 * starRingEnd 𝕜 (v p.2))

/-- Almost-everywhere pointwise evaluation of `MeasureTheory.rankOneKernelL2`. -/
theorem coeFn_rankOneKernelL2 (u : Lp 𝕜 2 μ) (v : Lp 𝕜 2 ν) :
    (rankOneKernelL2 u v : α × β → 𝕜) =ᵐ[μ.prod ν] fun p ↦ u p.1 * starRingEnd 𝕜 (v p.2) :=
  (memLp_rankOneKernelL2 u v).coeFn_toLp

/-- Exact $L^2(\mu \otimes \nu)$ norm of a rank-one kernel: `‖rankOneKernelL2 u v‖ = ‖u‖ * ‖v‖`. -/
@[simp]
theorem norm_rankOneKernelL2 [SFinite ν] (u : Lp 𝕜 2 μ) (v : Lp 𝕜 2 ν) :
    ‖rankOneKernelL2 u v‖ = ‖u‖ * ‖v‖ := by
  have hv_meas : AEStronglyMeasurable (fun y : β ↦ starRingEnd 𝕜 (v y)) ν :=
    (Lp.memLp v).star.aestronglyMeasurable
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul,
    eLpNorm_congr_ae (coeFn_rankOneKernelL2 u v)]
  congr 1
  have hprod := TauCeti.eLpNorm_prod_smul (p := 2) (Lp.aestronglyMeasurable u) hv_meas
  have hstar : eLpNorm (fun y : β ↦ starRingEnd 𝕜 (v y)) 2 ν = eLpNorm (⇑v) 2 ν := by
    have hfun : (fun y : β ↦ starRingEnd 𝕜 (v y)) = star (⇑v) :=
      funext fun y ↦ (congrFun (RCLike.star_def (K := 𝕜)) (v y)).symm
    rw [hfun, eLpNorm_star]
  simpa only [smul_eq_mul, hstar] using hprod

/-- The Hilbert–Schmidt integral operator of `rankOneKernelL2 u v` equals
`InnerProductSpace.rankOne 𝕜 u v`. -/
@[simp]
theorem hilbertSchmidtIntegralCLM_rankOneKernelL2 [SFinite ν] (u : Lp 𝕜 2 μ) (v : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralCLM (rankOneKernelL2 u v) = InnerProductSpace.rankOne 𝕜 u v := by
  ext w
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (rankOneKernelL2 u v) w,
    Lp.coeFn_smul ⟪v, w⟫_𝕜 u, Measure.ae_ae_of_ae_prod (coeFn_rankOneKernelL2 u v)]
    with x hK hsmul hprod
  rw [hK, InnerProductSpace.rankOne_apply, hsmul, Pi.smul_apply, smul_eq_mul, L2.inner_def]
  have hcongr : ∫ y, rankOneKernelL2 u v (x, y) * w y ∂ν =
      ∫ y, u x * (starRingEnd 𝕜 (v y) * w y) ∂ν :=
    integral_congr_ae (hprod.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, mul_assoc])
  rw [hcongr, integral_const_mul, mul_comm]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

end RankOneKernel

section TraceClassKernelExpansion

universe u v

variable {α : Type u} {𝕜 : Type v} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- Every trace-class operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` on a $\sigma$-finite measure space is
represented by a unique $L^2(\mu \otimes \mu)$ integral kernel. -/
theorem existsUnique_kernel_of_nuclearENorm_ne_top {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (hT : T.nuclearENorm ≠ ∞) :
    ∃! K : Lp 𝕜 2 (μ.prod μ), hilbertSchmidtIntegralCLM K = T := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  have hhs : T.IsHilbertSchmidt := ContinuousLinearMap.IsHilbertSchmidt.of_nuclearENorm_ne_top hT
  exact PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq
    b T (hhs.hilbertSchmidtEnergy_ne_top b)

/-- **Schmidt kernel expansion and trace formulas for trace-class operators on $L^2(\mu)$**:
for any trace-class operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` with $L^2(\mu \otimes \mu)$ kernel `K`,
there exist a countable index type `ι`, orthonormal families `e, u : ι → Lp 𝕜 2 μ`, and positive
summable singular values `σ : ι → ℝ` with `∑' i, σ i = T.nuclearENorm.toReal` such that
`∑ᵢ σᵢ (uᵢ ⊗ ēᵢ) = K` unconditionally in `L²(μ ⊗ μ)`, `T.operatorTrace = ∑' i, σᵢ ⟪eᵢ, uᵢ⟫`,
and `(Lp.mulOp ρ ∘L T).operatorTrace = ∑' i, σᵢ ⟪eᵢ, Lp.mulOp ρ (uᵢ)⟫` for every
`ρ : Lp 𝕜 ∞ μ`. -/
theorem exists_schmidt_kernel_expansion {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (hT : T.nuclearENorm ≠ ∞) {K : Lp 𝕜 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    ∃ (ι : Type (max u v)) (_ : Countable ι) (e u : ι → Lp 𝕜 2 μ) (σ : ι → ℝ),
      Orthonormal 𝕜 e ∧ Orthonormal 𝕜 u ∧ (∀ i, 0 < σ i) ∧ Summable σ ∧
      (∑' i, σ i) = T.nuclearENorm.toReal ∧
      HasSum (fun i ↦ (σ i : 𝕜) • rankOneKernelL2 (u i) (e i)) K ∧
      T.operatorTrace = ∑' i, (σ i : 𝕜) * ⟪e i, u i⟫_𝕜 ∧
      ∀ ρ : Lp 𝕜 ∞ μ, (Lp.mulOp ρ ∘L T).operatorTrace =
        ∑' i, (σ i : 𝕜) * ⟪e i, Lp.mulOp ρ (u i)⟫_𝕜 := by
  obtain ⟨ι, e, u, σ, hcount, he, hu, hσ_pos, hσ_null, hsum_T, hsing⟩ :=
    (T.isCompactOperator_of_nuclearENorm_ne_top hT).exists_orthonormal_hasSum_rankOne
  have hσ0 (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ0 hσ_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hT)
  have htsum_σ : (∑' i, σ i) = T.nuclearENorm.toReal := by
    rw [← TauCeti.tsum_decreasingRearrangement hσ0 hσ_null]
    simp_rw [← hsing]
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  have hnorm_term (i : ι) : ‖(σ i : 𝕜) • rankOneKernelL2 (u i) (e i)‖ = σ i := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hσ0 i), norm_rankOneKernelL2,
      hu.1 i, he.1 i, mul_one, mul_one]
  have hsum_ker_summable : Summable fun i : ι ↦ (σ i : 𝕜) • rankOneKernelL2 (u i) (e i) :=
    .of_norm (by simpa only [hnorm_term] using hσ_sum)
  have hsum_ker : HasSum (fun i : ι ↦ (σ i : 𝕜) • rankOneKernelL2 (u i) (e i)) K := by
    have hmap : HasSum (fun i : ι ↦
        hilbertSchmidtIntegralCLM ((σ i : 𝕜) • rankOneKernelL2 (u i) (e i)))
        (hilbertSchmidtIntegralCLM (∑' i : ι, (σ i : 𝕜) • rankOneKernelL2 (u i) (e i))) :=
      hsum_ker_summable.hasSum.mapL hilbertSchmidtIntegralCLM
    have hmap' : HasSum (fun i : ι ↦ (σ i : 𝕜) • rankOne 𝕜 (u i) (e i))
        (hilbertSchmidtIntegralCLM (∑' i : ι, (σ i : 𝕜) • rankOneKernelL2 (u i) (e i))) :=
      hmap.congr_fun fun i ↦ by
        rw [map_smul, hilbertSchmidtIntegralCLM_rankOneKernelL2]
    have hEq_op : hilbertSchmidtIntegralCLM
        (∑' i : ι, (σ i : 𝕜) • rankOneKernelL2 (u i) (e i)) = hilbertSchmidtIntegralCLM K :=
      (hmap'.unique hsum_T).trans hK.symm
    exact (PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective hEq_op) ▸
      hsum_ker_summable.hasSum
  let tcCarrier :=
    ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).Carrier
  have htrace_mul (A : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
      (A ∘L T).operatorTrace = ∑' i, (σ i : 𝕜) * ⟪e i, A (u i)⟫_𝕜 := by
    have hterm_mem (i : ι) : (σ i : 𝕜) • rankOne 𝕜 (A (u i)) (e i) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
          (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule :=
      Submodule.smul_mem _ (σ i : 𝕜) (ContinuousLinearMap.rankOne_mem_traceClass (A (u i)) (e i))
    let f : ι → tcCarrier := fun i ↦ ⟨(σ i : 𝕜) • rankOne 𝕜 (A (u i)) (e i), hterm_mem i⟩
    have hf_norm_le (i : ι) : ‖f i‖ ≤ ‖A‖ * σ i := by
      rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      change ((σ i : 𝕜) • rankOne 𝕜 (A (u i)) (e i)).nuclearENorm.toReal ≤ ‖A‖ * σ i
      rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
        ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (hσ0 i),
        he.1 i, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (hσ0 i),
        ENNReal.toReal_ofReal (mul_nonneg (hσ0 i) (norm_nonneg _)), mul_comm]
      have hAu : ‖A (u i)‖ ≤ ‖A‖ := by simpa [hu.1 i] using A.le_opNorm (u i)
      exact mul_le_mul_of_nonneg_right hAu (hσ0 i)
    have hf_summable : Summable f :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_norm_le (hσ_sum.mul_left ‖A‖))
    have hAT_mem : A ∘L T ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
          (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule :=
      ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top (lt_top_iff_ne_top.2 hT) A
    let ATc : tcCarrier := ⟨A ∘L T, hAT_mem⟩
    have hAT_eq : (∑' i : ι, f i) = ATc := by
      refine TauCeti.OperatorGauge.Carrier.ext ?_
      let g := (TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)
      have hincl_sum : HasSum (fun i : ι ↦ (f i).toContinuousLinearMap)
          (∑' i : ι, f i).toContinuousLinearMap := by
        have h := hf_summable.hasSum.mapL (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h
        exact h.congr_fun fun i ↦
          (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)).symm
      have hcomp_sum : HasSum (fun i : ι ↦ A ∘L ((σ i : 𝕜) • rankOne 𝕜 (u i) (e i))) (A ∘L T) :=
        hsum_T.mapL (ContinuousLinearMap.compL 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) A)
      refine hincl_sum.unique (hcomp_sum.congr_fun fun i ↦ ?_)
      ext x
      simp [f, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
    have htr_hasSum : HasSum (fun i : ι ↦ (TauCeti.traceClassTraceCLM 𝕜 (Lp 𝕜 2 μ)) (f i))
        (TauCeti.traceClassTraceCLM 𝕜 (Lp 𝕜 2 μ) ATc) :=
      hAT_eq ▸ hf_summable.hasSum.mapL (TauCeti.traceClassTraceCLM 𝕜 (Lp 𝕜 2 μ))
    have htr_eq := htr_hasSum.tsum_eq.symm
    rw [TauCeti.traceClassTraceCLM_apply] at htr_eq
    refine htr_eq.trans (tsum_congr fun i ↦ ?_)
    rw [TauCeti.traceClassTraceCLM_apply]
    change ((σ i : 𝕜) • rankOne 𝕜 (A (u i)) (e i)).operatorTrace = (σ i : 𝕜) * ⟪e i, A (u i)⟫_𝕜
    rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne]
  refine ⟨ι, hcount, e, u, σ, he, hu, hσ_pos, hσ_sum, htsum_σ, hsum_ker, ?_, fun ρ ↦
    htrace_mul (Lp.mulOp ρ)⟩
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] using
    htrace_mul (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ))

end TraceClassKernelExpansion

end MeasureTheory
