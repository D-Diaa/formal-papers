/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Unbiased
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Worker Unbiased Compression and Conditional Variance Reduction

Reusable theory of conditional unbiased $\alpha$-compressors, pairwise conditionally orthogonal
multi-worker averaging, and heterogeneous product-space variance reduction on real normed and
Hilbert spaces, proved from standard Lean axioms.

## Main declarations

- `Optimization.IsCondUnbiasedCompressor`, `Optimization.isCondUnbiasedCompressor_def`,
  `Optimization.isCondUnbiasedCompressor_iff`: conditional unbiased $\alpha$-compression with
  respect to a sub-$\sigma$-algebra $\mathcal{G}$, together with $L^2$ stability, conditional
  expectation identities, nonnegativity, monotonicity, conditional second-moment identity, and the
  conditional contractive bridge
  `Optimization.IsCondUnbiasedCompressor.isCondContractiveCompressor_smul`.
- `Optimization.condExp_norm_sum_sq_ae_eq_of_condOrthogonal`,
  `Optimization.condExp_norm_avg_sq_ae_eq_of_condOrthogonal`,
  `Optimization.integral_norm_avg_eq_of_condOrthogonal`: conditional Pythagorean and averaged
  variance reduction identities for pairwise conditionally orthogonal $L^2$ vectors.
- `Optimization.IsCondUnbiasedCompressor.condExp_norm_avg_sub_sq_ae_le`,
  `Optimization.IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le`,
  `Optimization.IsCondUnbiasedCompressor.integral_norm_add_avg_sub_sq_le` (and uniform-$\alpha$
  corollaries): conditional, unconditional, and signal-plus-error multi-worker variance bounds.
- `Optimization.IsUnbiasedCompressor.integral_pi_heteroInner_worker_error_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_eq`,
  `Optimization.IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le`,
  `Optimization.IsUnbiasedCompressor.integral_prod_pi_heteroNorm_add_avg_sub_sq_le`:
  heterogeneous multi-worker variance reduction on product probability spaces.
- `Optimization.isCondUnbiasedCompressor_prod_pi`,
  `Optimization.condExp_inner_prod_pi_worker_error_eq_zero`: product-space conditional unbiasedness
  and cross-worker conditional orthogonality bridge.
- `Optimization.exists_nontrivial_heteroMultiWorker_unbiasedCompressor`,
  `Optimization.exists_correlated_workers_violating_variance_reduction`: positive heterogeneous
  multi-worker witness and correlated sharpness counterexample.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace MeasureTheory

namespace Optimization

section ConditionalUnbiasedDef

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}

/-- A random operator $C : \Omega \to H \to H$ is a conditional unbiased $\alpha$-compressor with
respect to a sub-$\sigma$-algebra $\mathcal{G}$ on $(\Omega, \mathbb{P})$ if for every
$\mathcal{G}$-strongly measurable $v \in L^2(\mathbb{P}; H)$, $\omega \mapsto C(\omega, v(\omega))$
belongs to $L^2(\mathbb{P}; H)$, $\mathbb{E}[C(\omega, v(\omega)) \mid \mathcal{G}] = v$
$\mathbb{P}$-almost surely, and
$\mathbb{E}[\|C(\omega, v(\omega)) - v(\omega)\|^2 \mid \mathcal{G}] \le \alpha \|v(\omega)\|^2$
$\mathbb{P}$-almost surely. -/
def IsCondUnbiasedCompressor (𝒢 : MeasurableSpace Ω) (ℙ : Measure[mΩ] Ω)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (C : Ω → H → H) (α : ℝ) : Prop :=
  ∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
    MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
      ℙ[fun ω ↦ C ω (v ω) | 𝒢] =ᵐ[ℙ] v ∧
      ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ α * ‖v ω‖ ^ 2

/-- Definitional unfolding of `Optimization.IsCondUnbiasedCompressor`. -/
theorem isCondUnbiasedCompressor_def (𝒢 : MeasurableSpace Ω) (ℙ : Measure[mΩ] Ω)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (C : Ω → H → H) (α : ℝ) :
    IsCondUnbiasedCompressor 𝒢 ℙ C α =
      (∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
        MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
          ℙ[fun ω ↦ C ω (v ω) | 𝒢] =ᵐ[ℙ] v ∧
          ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ α * ‖v ω‖ ^ 2) := by
  rfl

/-- Characterization of `Optimization.IsCondUnbiasedCompressor` by conditional $L^2$ stability,
conditional unbiasedness, and conditional squared-error bound. -/
theorem isCondUnbiasedCompressor_iff {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Ω → H → H} {α : ℝ} :
    IsCondUnbiasedCompressor 𝒢 ℙ C α ↔
      ∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
        MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
          ℙ[fun ω ↦ C ω (v ω) | 𝒢] =ᵐ[ℙ] v ∧
          ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ α * ‖v ω‖ ^ 2 := by
  exact Iff.rfl

variable [NormedAddCommGroup H] [NormedSpace ℝ H]
  {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {C : Ω → H → H} {α : ℝ}

/-- Applying a conditional unbiased compressor to a $\mathcal{G}$-strongly measurable
$L^2(\mathbb{P})$ vector yields an $L^2(\mathbb{P})$ random vector. -/
theorem IsCondUnbiasedCompressor.memLp_comp
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    MemLp (fun ω ↦ C ω (v ω)) 2 ℙ :=
  (hC v hv_sm hv_mem).1

/-- Applying a conditional unbiased compressor to a $\mathcal{G}$-strongly measurable
$L^2(\mathbb{P})$ vector yields an $L^2(\mathbb{P})$ compression error. -/
theorem IsCondUnbiasedCompressor.memLp_comp_sub
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    MemLp (fun ω ↦ C ω (v ω) - v ω) 2 ℙ :=
  (hC.memLp_comp hv_sm hv_mem).sub hv_mem

/-- Conditional unbiasedness for $\mathcal{G}$-strongly measurable $L^2(\mathbb{P})$ inputs:
$\mathbb{E}[C(\omega, v(\omega)) \mid \mathcal{G}] = v$ $\mathbb{P}$-almost surely. -/
theorem IsCondUnbiasedCompressor.condExp_eq
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ℙ[fun ω ↦ C ω (v ω) | 𝒢] =ᵐ[ℙ] v :=
  (hC v hv_sm hv_mem).2.1

/-- On a finite measure space with $\mathcal{G} \le m_\Omega$, the compression error of a
conditional unbiased compressor has zero conditional expectation:
$\mathbb{E}[C(\omega, v(\omega)) - v(\omega) \mid \mathcal{G}] = 0$ $\mathbb{P}$-almost
surely. -/
theorem IsCondUnbiasedCompressor.condExp_sub_eq_zero [CompleteSpace H]
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ℙ[fun ω ↦ C ω (v ω) - v ω | 𝒢] =ᵐ[ℙ] 0 := by
  have hcomp_int : Integrable (fun ω ↦ C ω (v ω)) ℙ :=
    (hC.memLp_comp hv_sm hv_mem).integrable one_le_two
  have hv_int : Integrable v ℙ := hv_mem.integrable one_le_two
  have hsub : ℙ[fun ω ↦ C ω (v ω) - v ω | 𝒢] =ᵐ[ℙ] ℙ[fun ω ↦ C ω (v ω) | 𝒢] - ℙ[v | 𝒢] :=
    condExp_sub hcomp_int hv_int 𝒢
  have hv_ce : ℙ[v | 𝒢] = v := condExp_of_stronglyMeasurable h𝒢 hv_sm hv_int
  filter_upwards [hsub, hC.condExp_eq hv_sm hv_mem] with ω h1 h2
  change (ℙ[fun ω ↦ C ω (v ω) - v ω | 𝒢]) ω = 0
  rw [h1, Pi.sub_apply, h2, hv_ce, sub_self]

/-- Conditional squared-error bound for $\mathcal{G}$-strongly measurable $L^2(\mathbb{P})$ inputs:
$\mathbb{E}[\|C(\omega, v(\omega)) - v(\omega)\|^2 \mid \mathcal{G}] \le \alpha \|v(\omega)\|^2$
$\mathbb{P}$-almost surely. -/
theorem IsCondUnbiasedCompressor.condExp_norm_sub_sq_ae_le
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ α * ‖v ω‖ ^ 2 :=
  (hC v hv_sm hv_mem).2.2

/-- Monotonicity of `IsCondUnbiasedCompressor` in the variance parameter $\alpha$. -/
theorem IsCondUnbiasedCompressor.mono {β : ℝ}
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (hαβ : α ≤ β) :
    IsCondUnbiasedCompressor 𝒢 ℙ C β := by
  rw [isCondUnbiasedCompressor_iff]
  intro v hv_sm hv_mem
  refine ⟨hC.memLp_comp hv_sm hv_mem, hC.condExp_eq hv_sm hv_mem, ?_⟩
  refine (hC.condExp_norm_sub_sq_ae_le hv_sm hv_mem).trans (ae_of_all _ fun ω ↦ ?_)
  exact mul_le_mul_of_nonneg_right hαβ (sq_nonneg ‖v ω‖)

/-- On a probability space over a nontrivial real normed space with $\mathcal{G} \le m_\Omega$, the
variance parameter $\alpha$ of a conditional unbiased compressor is nonnegative. -/
theorem IsCondUnbiasedCompressor.nonneg [Nontrivial H] [IsProbabilityMeasure ℙ]
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) :
    0 ≤ α := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hsm : StronglyMeasurable[𝒢] (fun _ : Ω ↦ u) := @stronglyMeasurable_const Ω H 𝒢 _ u
  have hmem : MemLp (fun _ : Ω ↦ u) 2 ℙ := memLp_const u
  have hint_ce : Integrable (ℙ[fun ω ↦ ‖C ω u - u‖ ^ 2 | 𝒢]) ℙ := integrable_condExp
  have hle : ∫ ω, ‖C ω u - u‖ ^ 2 ∂ℙ ≤ ∫ _, α * ‖u‖ ^ 2 ∂ℙ := by
    rw [← integral_condExp h𝒢]
    exact integral_mono_ae hint_ce (integrable_const _) (hC.condExp_norm_sub_sq_ae_le hsm hmem)
  have h0 : 0 ≤ α * ‖u‖ ^ 2 := by
    have hnn : 0 ≤ ∫ ω, ‖C ω u - u‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrhs : ∫ _ : Ω, α * ‖u‖ ^ 2 ∂ℙ = α * ‖u‖ ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    linarith
  exact nonneg_of_mul_nonneg_left h0 hnorm_pos

/-- Unconditional expected squared-error bound implied by conditioning on $\mathcal{G}$:
$\int \|C(\omega, v(\omega)) - v(\omega)\|^2\,d\mathbb{P}(\omega) \le
\alpha \int \|v(\omega)\|^2\,d\mathbb{P}(\omega)$. -/
theorem IsCondUnbiasedCompressor.integral_norm_sub_sq_le
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ∫ ω, ‖C ω (v ω) - v ω‖ ^ 2 ∂ℙ ≤ α * ∫ ω, ‖v ω‖ ^ 2 ∂ℙ := by
  have hint_ce : Integrable (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢]) ℙ := integrable_condExp
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  rw [← integral_condExp h𝒢, ← integral_const_mul]
  exact integral_mono_ae hint_ce (hv_sq.const_mul α) (hC.condExp_norm_sub_sq_ae_le hv_sm hv_mem)

end ConditionalUnbiasedDef

private lemma integrable_inner_of_memLp_two {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℙ : Measure[mΩ] Ω} {f g : Ω → H}
    (hf : MemLp f 2 ℙ) (hg : MemLp g 2 ℙ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ℙ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).memLp_of_bilin 1 hf hg)

private lemma condExp_inner_left_eq_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X Y : Ω → H} (hX_sm : StronglyMeasurable[𝒢] X) (hX_mem : MemLp X 2 ℙ)
    (hY_mem : MemLp Y 2 ℙ) (hY_zero : ℙ[Y | 𝒢] =ᵐ[ℙ] 0) :
    ℙ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0 := by
  have hadd := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := Filtration.const ℕ 𝒢 h𝒢) (k := 0) hX_sm hX_mem hY_mem hY_zero Filter.EventuallyEq.rfl
  change ℙ[fun ω ↦ ‖X ω + Y ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
    (fun ω ↦ ‖X ω‖ ^ 2) + ℙ[fun ω ↦ ‖Y ω‖ ^ 2 | 𝒢] at hadd
  have hf1_sm : StronglyMeasurable[𝒢] (fun ω ↦ ‖X ω‖ ^ 2) := hX_sm.norm.pow 2
  have hf1_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hX_mem.aestronglyMeasurable).mp hX_mem
  have hf2_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) ℙ :=
    integrable_inner_of_memLp_two hX_mem hY_mem
  have hf3_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hY_mem.aestronglyMeasurable).mp hY_mem
  have hf1_ce : ℙ[fun ω ↦ ‖X ω‖ ^ 2 | 𝒢] = fun ω ↦ ‖X ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable h𝒢 hf1_sm hf1_int
  have hlin1 : ℙ[(fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ) + fun ω ↦ ‖Y ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      ℙ[fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ | 𝒢] + ℙ[fun ω ↦ ‖Y ω‖ ^ 2 | 𝒢] :=
    condExp_add (hf1_int.add (hf2_int.const_mul 2)) hf3_int 𝒢
  have hlin2 : ℙ[fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
      ℙ[fun ω ↦ ‖X ω‖ ^ 2 | 𝒢] + ℙ[(2 : ℝ) • fun ω ↦ ⟪X ω, Y ω⟫_ℝ | 𝒢] := by
    change ℙ[(fun ω ↦ ‖X ω‖ ^ 2) + ((2 : ℝ) • fun ω ↦ ⟪X ω, Y ω⟫_ℝ) | 𝒢] =ᵐ[ℙ] _
    exact condExp_add hf1_int (hf2_int.const_mul 2) 𝒢
  have hsmul : ℙ[(2 : ℝ) • fun ω ↦ ⟪X ω, Y ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
      (2 : ℝ) • ℙ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | 𝒢] :=
    condExp_smul (2 : ℝ) (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) 𝒢
  have hexp : (fun ω ↦ ‖X ω + Y ω‖ ^ 2) =
      (fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ) + fun ω ↦ ‖Y ω‖ ^ 2 := by
    funext ω
    exact norm_add_sq_real (X ω) (Y ω)
  rw [hexp] at hadd
  filter_upwards [hadd, hlin1, hlin2, hsmul] with ω ha hl1 hl2 hs
  have h1 := ha.symm.trans hl1
  simp only [Pi.add_apply] at h1 hl2 hs
  rw [hl2, hf1_ce, hs] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  change (ℙ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | 𝒢]) ω = 0
  linarith

section ConditionalHilbert

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {C : Ω → H → H} {α : ℝ}

/-- Conditional second-moment identity on a real Hilbert space:
$\mathbb{E}[\|C(\omega, v(\omega))\|^2 \mid \mathcal{G}] =
\|v(\omega)\|^2 + \mathbb{E}[\|C(\omega, v(\omega)) - v(\omega)\|^2 \mid \mathcal{G}]$
$\mathbb{P}$-almost surely. -/
theorem IsCondUnbiasedCompressor.condExp_norm_sq_ae_eq
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ℙ[fun ω ↦ ‖C ω (v ω)‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      fun ω ↦ ‖v ω‖ ^ 2 + (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢]) ω := by
  have hsub_mem := hC.memLp_comp_sub hv_sm hv_mem
  have hsub_ce := hC.condExp_sub_eq_zero h𝒢 hv_sm hv_mem
  have hsplit : (fun ω ↦ C ω (v ω)) =ᵐ[ℙ] v + fun ω ↦ C ω (v ω) - v ω :=
    ae_of_all _ fun ω ↦ by simp [Pi.add_apply, add_sub_cancel]
  exact ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := Filtration.const ℕ 𝒢 h𝒢) (k := 0) hv_sm hv_mem hsub_mem hsub_ce hsplit

/-- Conditional second-moment upper bound:
$\int \|C(\omega, v(\omega))\|^2\,d\mathbb{P}(\omega) \le
(1 + \alpha)\int \|v(\omega)\|^2\,d\mathbb{P}(\omega)$. -/
theorem IsCondUnbiasedCompressor.integral_norm_sq_le
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ∫ ω, ‖C ω (v ω)‖ ^ 2 ∂ℙ ≤ (1 + α) * ∫ ω, ‖v ω‖ ^ 2 ∂ℙ := by
  have hce := hC.condExp_norm_sq_ae_eq h𝒢 hv_sm hv_mem
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hsub_ce_int : Integrable (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢]) ℙ := integrable_condExp
  have hid : ∫ ω, ‖C ω (v ω)‖ ^ 2 ∂ℙ =
      ∫ ω, ‖v ω‖ ^ 2 ∂ℙ + ∫ ω, ‖C ω (v ω) - v ω‖ ^ 2 ∂ℙ := by
    rw [← integral_condExp h𝒢, integral_congr_ae hce,
      integral_add hv_sq hsub_ce_int, integral_condExp h𝒢]
  have hbound := hC.integral_norm_sub_sq_le h𝒢 hv_sm hv_mem
  linarith

/-- Conditional unbiased-to-contractive bridge: scaling a conditional unbiased $\alpha$-compressor
($\alpha \ge 0$) by $(1 + \alpha)^{-1}$ yields a conditional $(1 + \alpha)^{-1}$-contractive
compressor. -/
theorem IsCondUnbiasedCompressor.isCondContractiveCompressor_smul
    (hC : IsCondUnbiasedCompressor 𝒢 ℙ C α) (hα : 0 ≤ α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ] :
    IsCondContractiveCompressor 𝒢 ℙ (fun ω u ↦ (1 + α)⁻¹ • C ω u) (1 + α)⁻¹ := by
  rw [isCondContractiveCompressor_iff]
  intro v hv_sm hv_mem
  set c : ℝ := (1 + α)⁻¹
  refine ⟨(hC.memLp_comp hv_sm hv_mem).const_smul c, ?_⟩
  have hα1_pos : 0 < 1 + α := by linarith
  have hα1_ne : 1 + α ≠ 0 := hα1_pos.ne'
  have hsub_mem := hC.memLp_comp_sub hv_sm hv_mem
  have hsub_ce := hC.condExp_sub_eq_zero h𝒢 hv_sm hv_mem
  have hinner_ce := condExp_inner_left_eq_zero h𝒢 hv_sm hv_mem hsub_mem hsub_ce
  have herr_int : Integrable (fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hinner_int : Integrable (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) ℙ :=
    integrable_inner_of_memLp_two hv_mem hsub_mem
  have hv_sq_sm : StronglyMeasurable[𝒢] (fun ω ↦ ‖v ω‖ ^ 2) := hv_sm.norm.pow 2
  have hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hv_sq_ce : ℙ[fun ω ↦ ‖v ω‖ ^ 2 | 𝒢] = fun ω ↦ ‖v ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable h𝒢 hv_sq_sm hv_sq_int
  have hexp : (fun ω ↦ ‖c • C ω (v ω) - v ω‖ ^ 2) =
      (c ^ 2 • fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2) +
        ((-(2 * c * (1 - c))) • (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) +
          ((1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2)) := by
    funext ω
    have hvec : c • C ω (v ω) - v ω = c • (C ω (v ω) - v ω) + (-(1 - c)) • v ω := by
      rw [smul_sub, neg_smul, sub_smul, one_smul]
      abel
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, neg_sq, real_inner_smul_left, real_inner_smul_right,
      ← real_inner_comm (C ω (v ω) - v ω) (v ω)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin1 :
      ℙ[(c ^ 2 • fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2) +
          ((-(2 * c * (1 - c))) • (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) +
            ((1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2)) | 𝒢] =ᵐ[ℙ]
        ℙ[c ^ 2 • fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] +
          ℙ[(-(2 * c * (1 - c))) • (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) +
            ((1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2) | 𝒢] :=
    condExp_add (herr_int.smul _) ((hinner_int.smul _).add (hv_sq_int.smul _)) 𝒢
  have hlin2 :
      ℙ[(-(2 * c * (1 - c))) • (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) +
          ((1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2) | 𝒢] =ᵐ[ℙ]
        ℙ[(-(2 * c * (1 - c))) • (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) | 𝒢] +
          ℙ[(1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2 | 𝒢] :=
    condExp_add (hinner_int.smul _) (hv_sq_int.smul _) 𝒢
  have hs1 : ℙ[c ^ 2 • fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      c ^ 2 • ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] :=
    condExp_smul (c ^ 2) (fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2) 𝒢
  have hs2 : ℙ[(-(2 * c * (1 - c))) • fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
      (-(2 * c * (1 - c))) • ℙ[fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ | 𝒢] :=
    condExp_smul (-(2 * c * (1 - c))) (fun ω ↦ ⟪v ω, C ω (v ω) - v ω⟫_ℝ) 𝒢
  have hs3 : ℙ[(1 - c) ^ 2 • fun ω ↦ ‖v ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      (1 - c) ^ 2 • ℙ[fun ω ↦ ‖v ω‖ ^ 2 | 𝒢] :=
    condExp_smul ((1 - c) ^ 2) (fun ω ↦ ‖v ω‖ ^ 2) 𝒢
  have hvar := hC.condExp_norm_sub_sq_ae_le hv_sm hv_mem
  have hcoeff : c ^ 2 * α + (1 - c) ^ 2 = 1 - c := by
    have hc : c * (1 + α) = 1 := inv_mul_cancel₀ hα1_ne
    calc
      c ^ 2 * α + (1 - c) ^ 2 = c ^ 2 * (1 + α) - 2 * c + 1 := by ring
      _ = c * (c * (1 + α)) - 2 * c + 1 := by ring
      _ = c * 1 - 2 * c + 1 := by rw [hc]
      _ = 1 - c := by ring
  rw [hexp]
  filter_upwards [hlin1, hlin2, hs1, hs2, hs3, hinner_ce, hvar] with ω hl1 hl2 h1 h2 h3 hin hv_le
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl1 hl2 h1 h2 h3
  simp only [Pi.zero_apply] at hin
  rw [hl1, hl2, h1, h2, h3, hin, hv_sq_ce, mul_zero, zero_add]
  have hsq_le : c ^ 2 * (ℙ[fun x ↦ ‖C x (v x) - v x‖ ^ 2 | 𝒢]) ω ≤
      c ^ 2 * (α * ‖v ω‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hv_le (sq_nonneg c)
  calc
    c ^ 2 * (ℙ[fun x ↦ ‖C x (v x) - v x‖ ^ 2 | 𝒢]) ω + (1 - c) ^ 2 * ‖v ω‖ ^ 2
      ≤ c ^ 2 * (α * ‖v ω‖ ^ 2) + (1 - c) ^ 2 * ‖v ω‖ ^ 2 := by linarith
    _ = (c ^ 2 * α + (1 - c) ^ 2) * ‖v ω‖ ^ 2 := by ring
    _ = (1 - c) * ‖v ω‖ ^ 2 := by rw [hcoeff]

end ConditionalHilbert

/-! ### Pairwise conditionally orthogonal sums and multi-worker averages -/

section ConditionalOrthogonal

section OrthogonalIdentities

variable {ι Ω H : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}

/-- Conditional Pythagorean identity for pairwise conditionally orthogonal $L^2(\mathbb{P})$
vectors: if $\mathbb{E}[\langle E_i, E_j\rangle \mid \mathcal{G}] = 0$ almost surely for all
$i \ne j$, then
$\mathbb{E}[\|\sum_i E_i\|^2 \mid \mathcal{G}] = \sum_i \mathbb{E}[\|E_i\|^2 \mid \mathcal{G}]$
almost surely. -/
theorem condExp_norm_sum_sq_ae_eq_of_condOrthogonal
    {E : ι → Ω → H} (hE_mem : ∀ i, MemLp (E i) 2 ℙ)
    (hE_orth : ∀ i j, i ≠ j → ℙ[fun ω ↦ ⟪E i ω, E j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ℙ[fun ω ↦ ‖∑ i, E i ω‖ ^ 2 | 𝒢] =ᵐ[ℙ] ∑ i, ℙ[fun ω ↦ ‖E i ω‖ ^ 2 | 𝒢] := by
  have hint : ∀ i j : ι, Integrable (fun ω ↦ ⟪E i ω, E j ω⟫_ℝ) ℙ :=
    fun i j ↦ integrable_inner_of_memLp_two (hE_mem i) (hE_mem j)
  have hexp : (fun ω ↦ ‖∑ i, E i ω‖ ^ 2) =
      ∑ i : ι, fun ω ↦ ∑ j : ι, ⟪E i ω, E j ω⟫_ℝ := by
    funext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, Finset.sum_apply]
  have hsum1 :
      ℙ[∑ i : ι, fun ω ↦ ∑ j : ι, ⟪E i ω, E j ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
        ∑ i : ι, ℙ[fun ω ↦ ∑ j : ι, ⟪E i ω, E j ω⟫_ℝ | 𝒢] :=
    condExp_finsetSum (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j) 𝒢
  have hsum2 : ∀ i : ι,
      ℙ[fun ω ↦ ∑ j : ι, ⟪E i ω, E j ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
        ∑ j : ι, ℙ[fun ω ↦ ⟪E i ω, E j ω⟫_ℝ | 𝒢] := by
    intro i
    have hfn : (fun ω ↦ ∑ j : ι, ⟪E i ω, E j ω⟫_ℝ) = ∑ j : ι, fun ω ↦ ⟪E i ω, E j ω⟫_ℝ := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hfn]
    exact condExp_finsetSum (fun j _ ↦ hint i j) 𝒢
  have hall_orth : ∀ᵐ ω ∂ℙ, ∀ i j : ι, i ≠ j →
      (ℙ[fun ω' ↦ ⟪E i ω', E j ω'⟫_ℝ | 𝒢]) ω = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · filter_upwards [hE_orth i j hij] with ω hω _
      exact hω
  have hall_sum2 : ∀ᵐ ω ∂ℙ, ∀ i : ι,
      (ℙ[fun ω' ↦ ∑ j : ι, ⟪E i ω', E j ω'⟫_ℝ | 𝒢]) ω =
        (∑ j : ι, ℙ[fun ω' ↦ ⟪E i ω', E j ω'⟫_ℝ | 𝒢]) ω :=
    ae_all_iff.mpr hsum2
  rw [hexp]
  filter_upwards [hsum1, hall_sum2, hall_orth] with ω h1 h2 ho
  rw [h1]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ho i j hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Conditional variance reduction for pairwise conditionally orthogonal $L^2(\mathbb{P})$
vectors:
$\mathbb{E}[\| |\iota|^{-1} \sum_i E_i \|^2 \mid \mathcal{G}] =
|\iota|^{-2} \sum_i \mathbb{E}[\|E_i\|^2 \mid \mathcal{G}]$ almost surely. -/
theorem condExp_norm_avg_sq_ae_eq_of_condOrthogonal
    {E : ι → Ω → H} (hE_mem : ∀ i, MemLp (E i) 2 ℙ)
    (hE_orth : ∀ i j, i ≠ j → ℙ[fun ω ↦ ⟪E i ω, E j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ℙ[fun ω ↦ ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, E i ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ • ∑ i, ℙ[fun ω ↦ ‖E i ω‖ ^ 2 | 𝒢] := by
  have hscale : (fun ω ↦ ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, E i ω‖ ^ 2) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ • fun ω ↦ ‖∑ i, E i ω‖ ^ 2 := by
    funext ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Pi.smul_apply, smul_eq_mul]
  have hsmul : ℙ[((Fintype.card ι : ℝ) ^ 2)⁻¹ • fun ω ↦ ‖∑ i, E i ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ • ℙ[fun ω ↦ ‖∑ i, E i ω‖ ^ 2 | 𝒢] :=
    condExp_smul (((Fintype.card ι : ℝ) ^ 2)⁻¹) (fun ω ↦ ‖∑ i, E i ω‖ ^ 2) 𝒢
  have hsum := condExp_norm_sum_sq_ae_eq_of_condOrthogonal (𝒢 := 𝒢) hE_mem hE_orth
  rw [hscale]
  filter_upwards [hsmul, hsum] with ω hs1 hs2
  simp only [Pi.smul_apply, smul_eq_mul] at hs1 ⊢
  rw [hs1, hs2]

/-- Unconditional averaged second-moment identity for pairwise conditionally orthogonal
$L^2(\mathbb{P})$ vectors when $\mathcal{G} \le m_\Omega$ and $\mathbb{P}$ is a finite measure:
$\int \||\iota|^{-1} \sum_i E_i\|^2\,d\mathbb{P} =
|\iota|^{-2} \sum_i \int \|E_i\|^2\,d\mathbb{P}$. -/
theorem integral_norm_avg_eq_of_condOrthogonal
    (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {E : ι → Ω → H} (hE_mem : ∀ i, MemLp (E i) 2 ℙ)
    (hE_orth : ∀ i j, i ≠ j → ℙ[fun ω ↦ ⟪E i ω, E j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ∫ ω, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, E i ω‖ ^ 2 ∂ℙ =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∫ ω, ‖E i ω‖ ^ 2 ∂ℙ := by
  have hce := condExp_norm_avg_sq_ae_eq_of_condOrthogonal (𝒢 := 𝒢) hE_mem hE_orth
  have hint_ce : ∀ i : ι, Integrable (ℙ[fun ω ↦ ‖E i ω‖ ^ 2 | 𝒢]) ℙ :=
    fun _ ↦ integrable_condExp
  rw [← integral_condExp h𝒢, integral_congr_ae hce]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_ce i]
  simp_rw [integral_condExp h𝒢]

end OrthogonalIdentities

variable {ι Ω H : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}

/-- Conditional variance reduction for heterogeneous conditionally orthogonal conditional unbiased
compressors:
$\mathbb{E}[\||\iota|^{-1} \sum_i (C_i(\omega, v_i(\omega)) - v_i(\omega))\|^2 \mid \mathcal{G}]
\le |\iota|^{-2} \sum_i \alpha_i \|v_i(\omega)\|^2$ $\mathbb{P}$-almost surely. -/
theorem IsCondUnbiasedCompressor.condExp_norm_avg_sub_sq_ae_le
    {C : ι → Ω → H → H} {α : ι → ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) (α i))
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ℙ[fun ω ↦ ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 | 𝒢] ≤ᵐ[ℙ]
      fun ω ↦ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, α i * ‖v i ω‖ ^ 2 := by
  have hE_mem : ∀ i, MemLp (fun ω ↦ C i ω (v i ω) - v i ω) 2 ℙ :=
    fun i ↦ (hC i).memLp_comp_sub (hv_sm i) (hv_mem i)
  have havg := condExp_norm_avg_sq_ae_eq_of_condOrthogonal hE_mem horth
  have hbd : ∀ᵐ ω ∂ℙ, ∀ i : ι,
      (ℙ[fun ω' ↦ ‖C i ω' (v i ω') - v i ω'‖ ^ 2 | 𝒢]) ω ≤ α i * ‖v i ω‖ ^ 2 :=
    ae_all_iff.mpr fun i ↦ (hC i).condExp_norm_sub_sq_ae_le (hv_sm i) (hv_mem i)
  filter_upwards [havg, hbd] with ω ha hb
  rw [ha]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hb i) (inv_nonneg.mpr (sq_nonneg _))

/-- Uniform-$\alpha$ corollary of `IsCondUnbiasedCompressor.condExp_norm_avg_sub_sq_ae_le`. -/
theorem IsCondUnbiasedCompressor.condExp_norm_avg_sub_sq_ae_le_uniform
    {C : ι → Ω → H → H} {α : ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) α)
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ℙ[fun ω ↦ ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 | 𝒢] ≤ᵐ[ℙ]
      fun ω ↦ (α / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ‖v i ω‖ ^ 2 := by
  refine (IsCondUnbiasedCompressor.condExp_norm_avg_sub_sq_ae_le hC hv_sm hv_mem horth).trans
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum]
  ring_nf
  rfl

/-- Unconditional variance reduction for heterogeneous conditionally orthogonal conditional
unbiased compressors:
$\int \||\iota|^{-1} \sum_i (C_i(\omega, v_i(\omega)) - v_i(\omega))\|^2\,d\mathbb{P} \le
|\iota|^{-2} \sum_i \alpha_i \int \|v_i(\omega)\|^2\,d\mathbb{P}$. -/
theorem IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le
    (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {C : ι → Ω → H → H} {α : ι → ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) (α i))
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ∫ ω, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 ∂ℙ ≤
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, α i * ∫ ω, ‖v i ω‖ ^ 2 ∂ℙ := by
  have hE_mem : ∀ i, MemLp (fun ω ↦ C i ω (v i ω) - v i ω) 2 ℙ :=
    fun i ↦ (hC i).memLp_comp_sub (hv_sm i) (hv_mem i)
  rw [integral_norm_avg_eq_of_condOrthogonal h𝒢 hE_mem horth]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  exact Finset.sum_le_sum fun i _ ↦ (hC i).integral_norm_sub_sq_le h𝒢 (hv_sm i) (hv_mem i)

/-- Uniform-$\alpha$ corollary of `IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le`. -/
theorem IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le_uniform
    (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {C : ι → Ω → H → H} {α : ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) α)
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ∫ ω, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 ∂ℙ ≤
      (α / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∫ ω, ‖v i ω‖ ^ 2 ∂ℙ := by
  refine (IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le h𝒢 hC hv_sm hv_mem horth).trans_eq
    ?_
  rw [← Finset.mul_sum]
  ring

/-- Signal-plus-compressed-error variance splitting for heterogeneous conditionally orthogonal
conditional unbiased compressors:
$\int \|u + |\iota|^{-1} \sum_i (C_i(\omega, v_i) - v_i)\|^2\,d\mathbb{P} \le
\int \|u\|^2\,d\mathbb{P} + |\iota|^{-2} \sum_i \alpha_i \int \|v_i\|^2\,d\mathbb{P}$. -/
theorem IsCondUnbiasedCompressor.integral_norm_add_avg_sub_sq_le [CompleteSpace H]
    (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {C : ι → Ω → H → H} {α : ι → ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) (α i))
    {u : Ω → H} (hu_sm : StronglyMeasurable[𝒢] u) (hu_mem : MemLp u 2 ℙ)
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ∫ ω, ‖u ω + (Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 ∂ℙ ≤
      ∫ ω, ‖u ω‖ ^ 2 ∂ℙ + ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, α i * ∫ ω, ‖v i ω‖ ^ 2 ∂ℙ := by
  let Δ : Ω → H := fun ω ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)
  have hE_mem : ∀ i, MemLp (fun ω ↦ C i ω (v i ω) - v i ω) 2 ℙ :=
    fun i ↦ (hC i).memLp_comp_sub (hv_sm i) (hv_mem i)
  have hE_int : ∀ i, Integrable (fun ω ↦ C i ω (v i ω) - v i ω) ℙ :=
    fun i ↦ (hE_mem i).integrable one_le_two
  have hΔ_mem : MemLp Δ 2 ℙ := (memLp_finsetSum Finset.univ fun i _ ↦ hE_mem i).const_smul _
  have hΔ_zero : ℙ[Δ | 𝒢] =ᵐ[ℙ] 0 := by
    have h1 : ℙ[(Fintype.card ι : ℝ)⁻¹ • fun ω ↦ ∑ i, (C i ω (v i ω) - v i ω) | 𝒢] =ᵐ[ℙ]
        (Fintype.card ι : ℝ)⁻¹ • ℙ[fun ω ↦ ∑ i, (C i ω (v i ω) - v i ω) | 𝒢] :=
      condExp_smul ((Fintype.card ι : ℝ)⁻¹) (fun ω ↦ ∑ i, (C i ω (v i ω) - v i ω)) 𝒢
    have hsum_fn : (fun ω ↦ ∑ i : ι, (C i ω (v i ω) - v i ω)) =
        ∑ i : ι, fun ω ↦ C i ω (v i ω) - v i ω := by
      funext ω
      simp only [Finset.sum_apply]
    have h2 : ℙ[∑ i : ι, fun ω ↦ C i ω (v i ω) - v i ω | 𝒢] =ᵐ[ℙ]
        ∑ i : ι, ℙ[fun ω ↦ C i ω (v i ω) - v i ω | 𝒢] :=
      condExp_finsetSum (fun i _ ↦ hE_int i) 𝒢
    have h3 : ∀ᵐ ω ∂ℙ, ∀ i : ι,
        (ℙ[fun ω' ↦ C i ω' (v i ω') - v i ω' | 𝒢]) ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hC i).condExp_sub_eq_zero h𝒢 (hv_sm i) (hv_mem i)
    filter_upwards [h1, h2, h3] with ω hs1 hs2 hs3
    change (ℙ[Δ | 𝒢]) ω = 0
    have hΔ_eq : Δ = (Fintype.card ι : ℝ)⁻¹ • fun ω ↦ ∑ i, (C i ω (v i ω) - v i ω) := rfl
    rw [hΔ_eq, hs1, Pi.smul_apply, hsum_fn, hs2]
    simp only [Finset.sum_apply, hs3, Finset.sum_const_zero, smul_zero]
  have hce := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := Filtration.const ℕ 𝒢 h𝒢) (k := 0) hu_sm hu_mem hΔ_mem hΔ_zero Filter.EventuallyEq.rfl
  change ℙ[fun ω ↦ ‖u ω + Δ ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
    (fun ω ↦ ‖u ω‖ ^ 2) + ℙ[fun ω ↦ ‖Δ ω‖ ^ 2 | 𝒢] at hce
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem
  have hΔ_ce_int : Integrable (ℙ[fun ω ↦ ‖Δ ω‖ ^ 2 | 𝒢]) ℙ := integrable_condExp
  have hsplit : ∫ ω, ‖u ω + Δ ω‖ ^ 2 ∂ℙ = ∫ ω, ‖u ω‖ ^ 2 ∂ℙ + ∫ ω, ‖Δ ω‖ ^ 2 ∂ℙ := by
    rw [← integral_condExp h𝒢, integral_congr_ae hce]
    simp only [Pi.add_apply]
    rw [integral_add hu_sq hΔ_ce_int, integral_condExp h𝒢]
  have hbd := IsCondUnbiasedCompressor.integral_norm_avg_sub_sq_le h𝒢 hC hv_sm hv_mem horth
  change ∫ ω, ‖u ω + Δ ω‖ ^ 2 ∂ℙ ≤ _
  rw [hsplit]
  linarith

/-- Uniform-$\alpha$ corollary of `IsCondUnbiasedCompressor.integral_norm_add_avg_sub_sq_le`. -/
theorem IsCondUnbiasedCompressor.integral_norm_add_avg_sub_sq_le_uniform [CompleteSpace H]
    (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {C : ι → Ω → H → H} {α : ℝ}
    (hC : ∀ i, IsCondUnbiasedCompressor 𝒢 ℙ (C i) α)
    {u : Ω → H} (hu_sm : StronglyMeasurable[𝒢] u) (hu_mem : MemLp u 2 ℙ)
    {v : ι → Ω → H} (hv_sm : ∀ i, StronglyMeasurable[𝒢] (v i))
    (hv_mem : ∀ i, MemLp (v i) 2 ℙ)
    (horth : ∀ i j, i ≠ j →
      ℙ[fun ω ↦ ⟪C i ω (v i ω) - v i ω, C j ω (v j ω) - v j ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0) :
    ∫ ω, ‖u ω + (Fintype.card ι : ℝ)⁻¹ • ∑ i, (C i ω (v i ω) - v i ω)‖ ^ 2 ∂ℙ ≤
      ∫ ω, ‖u ω‖ ^ 2 ∂ℙ + (α / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∫ ω, ‖v i ω‖ ^ 2 ∂ℙ := by
  refine (IsCondUnbiasedCompressor.integral_norm_add_avg_sub_sq_le
    h𝒢 hC hu_sm hu_mem hv_sm hv_mem horth).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end ConditionalOrthogonal

/-! ### Heterogeneous product-space multi-worker unbiased compression -/

section HeterogeneousProductWorkers

section DeterministicHeteroWorkers

variable {ι : Type*} [Fintype ι] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the heterogeneous product space $\prod_j \mu_j$, worker $i$'s compression error
$\xi \mapsto C_i(\xi_i, u) - u$ lies in $L^2(\prod_j \mu_j)$. -/
theorem IsUnbiasedCompressor.memLp_pi_heteroWorker_error
    {i : ι} {Cᵢ : Ξ i → H → H} {αᵢ : ℝ}
    (hC : IsUnbiasedCompressor Cᵢ (μ i) αᵢ) (u : H) :
    MemLp (fun ξ : ∀ j, Ξ j ↦ Cᵢ (ξ i) u - u) 2 (Measure.pi μ) :=
  (hC.memLp_sub u).comp_measurePreserving (measurePreserving_eval μ i)

/-- On the heterogeneous product space $\prod_j \mu_j$, each worker's compression error has
zero mean. -/
theorem IsUnbiasedCompressor.integral_pi_heteroWorker_error_eq_zero
    {i : ι} {Cᵢ : Ξ i → H → H} {αᵢ : ℝ}
    (hC : IsUnbiasedCompressor Cᵢ (μ i) αᵢ) (u : H) :
    ∫ ξ : ∀ j, Ξ j, (Cᵢ (ξ i) u - u) ∂(Measure.pi μ) = 0 :=
  (integral_comp_eval (X := Ξ) (f := fun x ↦ Cᵢ x u - u)
    (hC.memLp_sub u).aestronglyMeasurable).trans (hC.integral_sub_eq_zero u)

/-- Cross-worker orthogonality under the heterogeneous product measure $\prod_k \mu_k$: for
distinct workers $i \ne j$,
$\int \langle C_i(\xi_i, u_1) - u_1, C_j(\xi_j, u_2) - u_2\rangle\,d(\prod_k \mu_k)(\xi) = 0$. -/
theorem IsUnbiasedCompressor.integral_pi_heteroInner_worker_error_eq_zero [CompleteSpace H]
    {i j : ι} {Cᵢ : Ξ i → H → H} {Cⱼ : Ξ j → H → H} {αᵢ αⱼ : ℝ}
    (hCi : IsUnbiasedCompressor Cᵢ (μ i) αᵢ) (hCj : IsUnbiasedCompressor Cⱼ (μ j) αⱼ)
    (hij : i ≠ j) (u₁ u₂ : H) :
    ∫ ξ : ∀ k, Ξ k, ⟪Cᵢ (ξ i) u₁ - u₁, Cⱼ (ξ j) u₂ - u₂⟫_ℝ ∂(Measure.pi μ) = 0 := by
  let P_workers : Measure (∀ k, Ξ k) := Measure.pi μ
  have hind : ProbabilityTheory.IndepFun (fun ξ : ∀ k, Ξ k ↦ ξ i) (fun ξ ↦ ξ j) P_workers :=
    (ProbabilityTheory.iIndepFun_pi (μ := μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have hint_i : Integrable (fun x ↦ Cᵢ x u₁ - u₁) (P_workers.map (Function.eval i)) := by
    rw [(measurePreserving_eval μ i).map_eq]
    exact hCi.integrable_sub u₁
  have hint_j : Integrable (fun x ↦ Cⱼ x u₂ - u₂) (P_workers.map (Function.eval j)) := by
    rw [(measurePreserving_eval μ j).map_eq]
    exact hCj.integrable_sub u₂
  have hbilin := hind.integral_bilin_comp_comp
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    hint_i hint_j (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
  dsimp only [P_workers] at hbilin
  simp only [innerSL_apply_apply ℝ] at hbilin
  rw [hbilin, hCi.integral_pi_heteroWorker_error_eq_zero u₁,
    hCj.integral_pi_heteroWorker_error_eq_zero u₂, inner_zero_left]

/-- Exact heterogeneous multi-worker variance decomposition on $\prod_j \mu_j$:
$\int \||\iota|^{-1} \sum_i (C_i(\xi_i, v_i) - v_i)\|^2\,d(\prod_j \mu_j)(\xi) =
|\iota|^{-2} \sum_i \int \|C_i(x, v_i) - v_i\|^2\,d\mu_i(x)$. -/
theorem IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_eq [CompleteSpace H]
    {C : ∀ i, Ξ i → H → H} {ω : ι → ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) (ω i)) (v : ι → H) :
    ∫ ξ : ∀ j, Ξ j, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi μ) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∫ x, ‖C i x (v i) - v i‖ ^ 2 ∂(μ i) := by
  let P_workers : Measure (∀ j, Ξ j) := Measure.pi μ
  have herr_mem : ∀ i : ι, MemLp (fun ξ : ∀ j, Ξ j ↦ C i (ξ i) (v i) - v i) 2 P_workers :=
    fun i ↦ (hC i).memLp_pi_heteroWorker_error (v i)
  have hinner_int : ∀ i j : ι,
      Integrable (fun ξ : ∀ k, Ξ k ↦ ⟪C i (ξ i) (v i) - v i, C j (ξ j) (v j) - v j⟫_ℝ)
        P_workers :=
    fun i j ↦ integrable_inner_of_memLp_two (herr_mem i) (herr_mem j)
  have hnorm_smul : ∀ ξ : ∀ j, Ξ j,
      ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i) - v i)‖ ^ 2 =
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι,
          ⟪C i (ξ i) (v i) - v i, C j (ξ j) (v j) - v j⟫_ℝ := by
    intro ξ
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  have hsum_inner :
      ∫ ξ, (∑ i : ι, ∑ j : ι, ⟪C i (ξ i) (v i) - v i, C j (ξ j) (v j) - v j⟫_ℝ) ∂P_workers =
        ∑ i : ι, ∫ x, ‖C i x (v i) - v i‖ ^ 2 ∂(μ i) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hinner_int i j,
      Finset.sum_eq_single i (fun j _ hji ↦
        (hC i).integral_pi_heteroInner_worker_error_eq_zero (hC j) hji.symm (v i) (v j))
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [real_inner_self_eq_norm_sq]
    exact integral_comp_eval (X := Ξ) (f := fun x ↦ ‖C i x (v i) - v i‖ ^ 2)
      (((hC i).memLp_sub (v i)).aestronglyMeasurable.norm.pow 2)
  simp_rw [hnorm_smul]
  rw [integral_const_mul, hsum_inner]

/-- Heterogeneous multi-worker variance reduction bound on $\prod_j \mu_j$:
$\int \||\iota|^{-1} \sum_i (C_i(\xi_i, v_i) - v_i)\|^2\,d(\prod_j \mu_j)(\xi) \le
|\iota|^{-2} \sum_i \omega_i \|v_i\|^2$. -/
theorem IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le [CompleteSpace H]
    {C : ∀ i, Ξ i → H → H} {ω : ι → ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) (ω i)) (v : ι → H) :
    ∫ ξ : ∀ j, Ξ j, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi μ) ≤
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ‖v i‖ ^ 2 := by
  rw [(IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_eq hC v)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  exact Finset.sum_le_sum fun i _ ↦ (hC i).integral_norm_sub_sq_le (v i)

/-- Uniform-$\alpha$ corollary of `IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le`. -/
theorem IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le_uniform [CompleteSpace H]
    {C : ∀ i, Ξ i → H → H} {α : ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) α) (v : ι → H) :
    ∫ ξ : ∀ j, Ξ j, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi μ) ≤
      (α / (Fintype.card ι : ℝ) ^ 2) * ∑ i : ι, ‖v i‖ ^ 2 := by
  refine (IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le hC v).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end DeterministicHeteroWorkers

section RandomHeteroWorkers

variable {ι : Type*} [Fintype ι] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω₀ H : Type*} [MeasurableSpace Ω₀] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] {P₀ : Measure Ω₀}

/-- Product-$L^2$ membership of the heterogeneous multi-worker average compression error on
$P_0 \otimes \prod_j \mu_j$. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_heteroAvg_sub [SFinite P₀]
    {C : ∀ i, Ξ i → H → H} {ω : ι → ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) (ω i))
    (hC_meas : ∀ i, StronglyMeasurable (Function.uncurry (C i)))
    {v : ι → Ω₀ → H} (hv : ∀ i, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (∀ j, Ξ j) ↦
        (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1))
      2 (P₀.prod (Measure.pi μ)) := by
  let P_workers : Measure (∀ j, Ξ j) := Measure.pi μ
  have hterm : ∀ i : ι,
      MemLp (fun p : Ω₀ × (∀ j, Ξ j) ↦ C i (p.2 i) (v i p.1) - v i p.1) 2
        (P₀.prod P_workers) := by
    intro i
    have hmp : MeasurePreserving (Prod.map id (Function.eval i))
        (P₀.prod P_workers) (P₀.prod (μ i)) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval μ i)
    exact ((hC i).memLp_prod_comp_sub (hC_meas i) (hv i)).comp_measurePreserving hmp
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hterm i).const_smul (Fintype.card ι : ℝ)⁻¹

/-- Orthogonality of any $L^2(P_0)$ vector $w$ against the heterogeneous multi-worker average
compression error on $P_0 \otimes \prod_j \mu_j$. -/
theorem IsUnbiasedCompressor.integral_prod_pi_heteroInner_avg_sub_eq_zero [SFinite P₀]
    {C : ∀ i, Ξ i → H → H} {ω : ι → ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) (ω i))
    (hC_meas : ∀ i, StronglyMeasurable (Function.uncurry (C i)))
    {w : Ω₀ → H} {v : ι → Ω₀ → H} (hw : MemLp w 2 P₀) (hv : ∀ i, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (∀ j, Ξ j),
        ⟪w p.1, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1)⟫_ℝ
      ∂(P₀.prod (Measure.pi μ)) = 0 := by
  let P_workers : Measure (∀ j, Ξ j) := Measure.pi μ
  have havg_mem := IsUnbiasedCompressor.memLp_prod_pi_heteroAvg_sub hC hC_meas hv
  have hint : Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦
      ⟪w p.1, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1)⟫_ℝ)
      (P₀.prod P_workers) :=
    integrable_inner_of_memLp_two (hw.comp_fst P_workers) havg_mem
  rw [integral_prod _ hint]
  have hinner_zero : ∀ a : Ω₀,
      ∫ ξ : ∀ j, Ξ j,
          ⟪w a, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i a) - v i a)⟫_ℝ
        ∂P_workers = 0 := by
    intro a
    have hξ_int : Integrable
        (fun ξ : ∀ j, Ξ j ↦
          (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) (v i a) - v i a)) P_workers :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        ((hC i).memLp_pi_heteroWorker_error (v i a)).integrable one_le_two).smul _
    rw [integral_inner hξ_int (w a), integral_smul,
      integral_finsetSum Finset.univ fun i _ ↦
        ((hC i).memLp_pi_heteroWorker_error (v i a)).integrable one_le_two]
    simp only [(hC _).integral_pi_heteroWorker_error_eq_zero, Finset.sum_const_zero, smul_zero,
      inner_zero_right]
  simp_rw [hinner_zero, integral_zero]

/-- Heterogeneous random-vector multi-worker variance reduction bound on
$P_0 \otimes \prod_j \mu_j$:
$\int \|u + |\iota|^{-1} \sum_i (C_i(\xi_i, v_i) - v_i)\|^2\,d(P_0 \otimes \prod_j \mu_j) \le
\int \|u\|^2\,dP_0 + |\iota|^{-2} \sum_i \omega_i \int \|v_i\|^2\,dP_0$. -/
theorem IsUnbiasedCompressor.integral_prod_pi_heteroNorm_add_avg_sub_sq_le [SFinite P₀]
    {C : ∀ i, Ξ i → H → H} {ω : ι → ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) (ω i))
    (hC_meas : ∀ i, StronglyMeasurable (Function.uncurry (C i)))
    {u : Ω₀ → H} {v : ι → Ω₀ → H} (hu : MemLp u 2 P₀) (hv : ∀ i, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (∀ j, Ξ j),
        ‖u p.1 + (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1)‖ ^ 2
      ∂(P₀.prod (Measure.pi μ)) ≤
      ∫ a, ‖u a‖ ^ 2 ∂P₀ +
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ∫ a, ‖v i a‖ ^ 2 ∂P₀ := by
  let P_workers : Measure (∀ j, Ξ j) := Measure.pi μ
  let Δ : Ω₀ × (∀ j, Ξ j) → H :=
    fun p ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1)
  have hu_fst_mem : MemLp (fun p : Ω₀ × (∀ j, Ξ j) ↦ u p.1) 2 (P₀.prod P_workers) :=
    hu.comp_fst P_workers
  have hΔ_mem : MemLp Δ 2 (P₀.prod P_workers) :=
    IsUnbiasedCompressor.memLp_prod_pi_heteroAvg_sub hC hC_meas hv
  have hint1 : Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ ‖u p.1‖ ^ 2) (P₀.prod P_workers) :=
    (memLp_two_iff_integrable_sq_norm hu_fst_mem.aestronglyMeasurable).mp hu_fst_mem
  have hint2 : Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ 2 * ⟪u p.1, Δ p⟫_ℝ) (P₀.prod P_workers) :=
    (integrable_inner_of_memLp_two hu_fst_mem hΔ_mem).const_mul 2
  have hint3 : Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ ‖Δ p‖ ^ 2) (P₀.prod P_workers) :=
    (memLp_two_iff_integrable_sq_norm hΔ_mem.aestronglyMeasurable).mp hΔ_mem
  have hexpand : ∀ p : Ω₀ × (∀ j, Ξ j),
      ‖u p.1 + Δ p‖ ^ 2 = ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ + ‖Δ p‖ ^ 2 :=
    fun p ↦ norm_add_sq_real (u p.1) (Δ p)
  have hu_eq : ∫ p : Ω₀ × (∀ j, Ξ j), ‖u p.1‖ ^ 2 ∂(P₀.prod P_workers) = ∫ a, ‖u a‖ ^ 2 ∂P₀ := by
    rw [integral_fun_fst (fun a ↦ ‖u a‖ ^ 2), probReal_univ, one_smul]
  have hcross_eq : ∫ p : Ω₀ × (∀ j, Ξ j), 2 * ⟪u p.1, Δ p⟫_ℝ ∂(P₀.prod P_workers) = 0 := by
    rw [integral_const_mul,
      IsUnbiasedCompressor.integral_prod_pi_heteroInner_avg_sub_eq_zero hC hC_meas hu hv, mul_zero]
  have hv_sq : ∀ i : ι, Integrable (fun a ↦ ‖v i a‖ ^ 2) P₀ := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hv i).aestronglyMeasurable).mp (hv i)
  have hbound_int :
      Integrable (fun a ↦ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ‖v i a‖ ^ 2) P₀ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hv_sq i).const_mul (ω i)).const_mul _
  have hvar_le :
      ∫ p : Ω₀ × (∀ j, Ξ j), ‖Δ p‖ ^ 2 ∂(P₀.prod P_workers) ≤
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ∫ a, ‖v i a‖ ^ 2 ∂P₀ := by
    rw [integral_prod _ hint3]
    calc
      ∫ a, (∫ ξ : ∀ j, Ξ j, ‖Δ (a, ξ)‖ ^ 2 ∂P_workers) ∂P₀
        ≤ ∫ a, (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ‖v i a‖ ^ 2) ∂P₀ :=
          integral_mono hint3.integral_prod_left hbound_int fun a ↦
            IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_le hC (fun i ↦ v i a)
      _ = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ω i * ∫ a, ‖v i a‖ ^ 2 ∂P₀ := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ (hv_sq i).const_mul (ω i)]
          simp_rw [integral_const_mul]
  change ∫ p, ‖u p.1 + Δ p‖ ^ 2 ∂(P₀.prod P_workers) ≤ _
  simp_rw [hexpand]
  rw [integral_add (f := fun p ↦ ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ)
      (g := fun p ↦ ‖Δ p‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, hu_eq, hcross_eq, add_zero]
  linarith

/-- Uniform-$\alpha$ corollary of
`IsUnbiasedCompressor.integral_prod_pi_heteroNorm_add_avg_sub_sq_le`. -/
theorem IsUnbiasedCompressor.integral_prod_pi_heteroNorm_add_avg_sub_sq_le_uniform [SFinite P₀]
    {C : ∀ i, Ξ i → H → H} {α : ℝ}
    (hC : ∀ i, IsUnbiasedCompressor (C i) (μ i) α)
    (hC_meas : ∀ i, StronglyMeasurable (Function.uncurry (C i)))
    {u : Ω₀ → H} {v : ι → Ω₀ → H} (hu : MemLp u 2 P₀) (hv : ∀ i, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (∀ j, Ξ j),
        ‖u p.1 + (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (p.2 i) (v i p.1) - v i p.1)‖ ^ 2
      ∂(P₀.prod (Measure.pi μ)) ≤
      ∫ a, ‖u a‖ ^ 2 ∂P₀ +
        (α / (Fintype.card ι : ℝ) ^ 2) * ∑ i : ι, ∫ a, ‖v i a‖ ^ 2 ∂P₀ := by
  refine (IsUnbiasedCompressor.integral_prod_pi_heteroNorm_add_avg_sub_sq_le
    hC hC_meas hu hv).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end RandomHeteroWorkers

end HeterogeneousProductWorkers

/-! ### Product-space conditional unbiased compression bridge -/

private lemma condExp_ae_le_of_forall_setIntegral_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {f g : Ω → ℝ} (hf : Integrable f ℙ) (hg_sm : StronglyMeasurable[𝒢] g) (hg : Integrable g ℙ)
    (hset : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∫ ω in A, f ω ∂ℙ ≤ ∫ ω in A, g ω ∂ℙ) :
    ℙ[f | 𝒢] ≤ᵐ[ℙ] g := by
  let h : Ω → ℝ := ℙ[f | 𝒢]
  have hh_sm : StronglyMeasurable[𝒢] h := stronglyMeasurable_condExp
  have hh_int : Integrable h ℙ := integrable_condExp
  have hdiff_sm : StronglyMeasurable[𝒢] (g - h) := hg_sm.sub hh_sm
  have hdiff_int : Integrable (g - h) (ℙ.trim h𝒢) :=
    Integrable.trim h𝒢 (hg.sub hh_int) hdiff_sm
  have hnonneg_trim : 0 ≤ᵐ[ℙ.trim h𝒢] g - h := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hdiff_int fun A hA _ ↦ ?_
    rw [restrict_trim h𝒢 ℙ hA, ← integral_trim h𝒢 hdiff_sm]
    rw [Pi.sub_def, integral_sub hg.integrableOn hh_int.integrableOn, sub_nonneg]
    exact (setIntegral_condExp h𝒢 hf hA).trans_le (hset A hA)
  have hzero_sm : StronglyMeasurable[𝒢] (fun _ : Ω ↦ (0 : ℝ)) :=
    @stronglyMeasurable_const Ω ℝ 𝒢 _ 0
  have hS : MeasurableSet[𝒢] {ω | ¬ (0 ≤ (g - h) ω)} :=
    (hzero_sm.measurableSet_le hdiff_sm).compl
  have hnull : ℙ {ω | ¬ (0 ≤ (g - h) ω)} = 0 := by
    rw [← trim_measurableSet_eq h𝒢 hS]
    exact hnonneg_trim
  change ℙ {ω | ¬ (h ω ≤ g ω)} = 0
  have heq : {ω | ¬ (h ω ≤ g ω)} = {ω | ¬ (0 ≤ (g - h) ω)} := by
    ext ω
    simp [sub_nonneg]
  rwa [heq]

private lemma memLp_of_comp_measurePreserving {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → E} {p : ℝ≥0∞}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) (hgf : MemLp (g ∘ f) p μ) :
    MemLp g p ν := by
  have hmap := hf.map_eq
  rw [← hmap] at hg ⊢
  exact (memLp_map_measure_iff hg hf.aemeasurable).mpr hgf

private lemma measurePreserving_integral_comp_aestronglyMeasurable {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hmap := hf.map_eq
  rw [← hmap] at hg ⊢
  exact (integral_map hf.aemeasurable hg).symm

section ProductBridge

variable {ι Ω₀ H : Type*} {Ξ : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (Ξ i)]
  {𝒢₀ mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure[mΩ₀] Ω₀} {μ : ∀ i, Measure (Ξ i)}
  [IsFiniteMeasure P₀] [∀ i, IsProbabilityMeasure (μ i)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H]

/-- Product-space conditional unbiased compressor bridge: on $P_0 \otimes \prod_j \mu_j$ with
$\mathcal{G}_0 \le m_{\Omega_0}$, applying a jointly strongly measurable unbiased
$\omega_i$-compressor $C_i$ at coordinate $i$ yields a conditional unbiased $\omega_i$-compressor
with respect to $\mathcal{G}_0 \circ \mathrm{fst}^{-1}$. -/
theorem isCondUnbiasedCompressor_prod_pi
    (h𝒢₀ : 𝒢₀ ≤ mΩ₀)
    {i : ι} {Cᵢ : Ξ i → H → H} {ωᵢ : ℝ}
    (hC : IsUnbiasedCompressor Cᵢ (μ i) ωᵢ)
    (hC_meas : StronglyMeasurable (Function.uncurry Cᵢ)) :
    IsCondUnbiasedCompressor (𝒢₀.comap Prod.fst) (P₀.prod (Measure.pi μ))
      (fun p u ↦ Cᵢ (p.2 i) u) ωᵢ := by
  rw [isCondUnbiasedCompressor_iff]
  intro v hv_sm hv_mem
  obtain ⟨v₀, hv₀_sm, rfl⟩ := hv_sm.exists_eq_measurable_comp (mY := 𝒢₀)
  have hv₀_sm_amb : StronglyMeasurable v₀ := hv₀_sm.mono (m' := 𝒢₀) (m := mΩ₀) h𝒢₀
  have hv₀_mem : MemLp v₀ 2 P₀ :=
    memLp_of_comp_measurePreserving measurePreserving_fst hv₀_sm_amb.aestronglyMeasurable hv_mem
  have hmp : MeasurePreserving (Prod.map id (Function.eval i))
      (P₀.prod (Measure.pi μ)) (P₀.prod (μ i)) :=
    (MeasurePreserving.id P₀).prod (measurePreserving_eval μ i)
  have hcomp_mem :
      MemLp (fun p : Ω₀ × (∀ j, Ξ j) ↦ Cᵢ (p.2 i) (v₀ p.1)) 2 (P₀.prod (Measure.pi μ)) :=
    (hC.memLp_prod_comp hC_meas hv₀_mem).comp_measurePreserving hmp
  have h𝒢 : 𝒢₀.comap Prod.fst ≤ mΩ₀.prod inferInstance :=
    (MeasurableSpace.comap_mono h𝒢₀).trans (@measurable_fst Ω₀ (∀ j, Ξ j) mΩ₀ _).comap_le
  refine ⟨hcomp_mem, ?_, ?_⟩
  · have hcomp_int :
        Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ Cᵢ (p.2 i) (v₀ p.1)) (P₀.prod (Measure.pi μ)) :=
      hcomp_mem.integrable one_le_two
    have hv_fst_sm :
        StronglyMeasurable[𝒢₀.comap Prod.fst] (fun p : Ω₀ × (∀ j, Ξ j) ↦ v₀ p.1) :=
      hv₀_sm.comp_measurable (@comap_measurable (Ω₀ × (∀ j, Ξ j)) Ω₀ 𝒢₀ Prod.fst)
    have hv_fst_int :
        Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ v₀ p.1) (P₀.prod (Measure.pi μ)) :=
      hv_mem.integrable one_le_two
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hcomp_int
      (fun A _ _ ↦ hv_fst_int.integrableOn) (fun A hA _ ↦ ?_)
      hv_fst_sm.aestronglyMeasurable).symm
    rcases (id hA : ∃ B : Set Ω₀, MeasurableSet[𝒢₀] B ∧ Prod.fst ⁻¹' B = A) with ⟨B, -, rfl⟩
    have hpre : (Prod.fst ⁻¹' B : Set (Ω₀ × (∀ j, Ξ j))) = B ×ˢ Set.univ := by
      ext p
      simp
    have hmpB : MeasurePreserving (Prod.map id (Function.eval i))
        ((P₀.restrict B).prod (Measure.pi μ)) ((P₀.restrict B).prod (μ i)) :=
      (MeasurePreserving.id (P₀.restrict B)).prod (measurePreserving_eval μ i)
    have hv₀_res : MemLp v₀ 2 (P₀.restrict B) := hv₀_mem.mono_measure Measure.restrict_le_self
    have hprod_ae : AEStronglyMeasurable (fun q : Ω₀ × Ξ i ↦ Cᵢ q.2 (v₀ q.1))
        ((P₀.restrict B).prod (μ i)) :=
      (hC.memLp_prod_comp hC_meas hv₀_res).aestronglyMeasurable
    have hcomp_eq :
        ∫ p : Ω₀ × (∀ j, Ξ j), Cᵢ (p.2 i) (v₀ p.1) ∂((P₀.restrict B).prod (Measure.pi μ)) =
          ∫ q : Ω₀ × Ξ i, Cᵢ q.2 (v₀ q.1) ∂((P₀.restrict B).prod (μ i)) :=
      measurePreserving_integral_comp_aestronglyMeasurable hmpB hprod_ae
    rw [hpre, ← Measure.restrict_prod_eq_prod_univ B, hcomp_eq,
      hC.integral_prod_comp_eq hC_meas hv₀_res,
      integral_fun_fst (fun a ↦ v₀ a), probReal_univ, one_smul]
  · have hsub_mem :
        MemLp (fun p : Ω₀ × (∀ j, Ξ j) ↦ Cᵢ (p.2 i) (v₀ p.1) - v₀ p.1) 2
          (P₀.prod (Measure.pi μ)) :=
      hcomp_mem.sub hv_mem
    have hf_int :
        Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ ‖Cᵢ (p.2 i) (v₀ p.1) - v₀ p.1‖ ^ 2)
          (P₀.prod (Measure.pi μ)) :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
    have hg_sm :
        StronglyMeasurable[𝒢₀.comap Prod.fst]
          (fun p : Ω₀ × (∀ j, Ξ j) ↦ ωᵢ * ‖v₀ p.1‖ ^ 2) :=
      ((hv₀_sm.norm.pow 2).const_mul ωᵢ).comp_measurable
        (@comap_measurable (Ω₀ × (∀ j, Ξ j)) Ω₀ 𝒢₀ Prod.fst)
    have hg_int :
        Integrable (fun p : Ω₀ × (∀ j, Ξ j) ↦ ωᵢ * ‖v₀ p.1‖ ^ 2) (P₀.prod (Measure.pi μ)) :=
      ((memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem).const_mul ωᵢ
    refine condExp_ae_le_of_forall_setIntegral_le h𝒢 hf_int hg_sm hg_int fun A hA ↦ ?_
    rcases (id hA : ∃ B : Set Ω₀, MeasurableSet[𝒢₀] B ∧ Prod.fst ⁻¹' B = A) with ⟨B, -, rfl⟩
    have hpre : (Prod.fst ⁻¹' B : Set (Ω₀ × (∀ j, Ξ j))) = B ×ˢ Set.univ := by
      ext p
      simp
    have hmpB : MeasurePreserving (Prod.map id (Function.eval i))
        ((P₀.restrict B).prod (Measure.pi μ)) ((P₀.restrict B).prod (μ i)) :=
      (MeasurePreserving.id (P₀.restrict B)).prod (measurePreserving_eval μ i)
    have hv₀_res : MemLp v₀ 2 (P₀.restrict B) := hv₀_mem.mono_measure Measure.restrict_le_self
    have hprod_sub_ae :
        AEStronglyMeasurable (fun q : Ω₀ × Ξ i ↦ ‖Cᵢ q.2 (v₀ q.1) - v₀ q.1‖ ^ 2)
          ((P₀.restrict B).prod (μ i)) :=
      (hC.memLp_prod_comp_sub hC_meas hv₀_res).aestronglyMeasurable.norm.pow 2
    have hcomp_eq :
        ∫ p : Ω₀ × (∀ j, Ξ j), ‖Cᵢ (p.2 i) ((v₀ ∘ Prod.fst) p) - (v₀ ∘ Prod.fst) p‖ ^ 2
            ∂((P₀.restrict B).prod (Measure.pi μ)) =
          ∫ q : Ω₀ × Ξ i, ‖Cᵢ q.2 (v₀ q.1) - v₀ q.1‖ ^ 2 ∂((P₀.restrict B).prod (μ i)) :=
      measurePreserving_integral_comp_aestronglyMeasurable hmpB hprod_sub_ae
    rw [hpre, ← Measure.restrict_prod_eq_prod_univ B, hcomp_eq]
    have hbd := hC.integral_prod_norm_comp_sub_sq_le hC_meas hv₀_res
    have hrhs :
        ∫ p : Ω₀ × (∀ j, Ξ j), ωᵢ * ‖(v₀ ∘ Prod.fst) p‖ ^ 2
            ∂((P₀.restrict B).prod (Measure.pi μ)) =
          ωᵢ * ∫ a, ‖v₀ a‖ ^ 2 ∂(P₀.restrict B) := by
      change ∫ p : Ω₀ × (∀ j, Ξ j), ωᵢ * ‖v₀ p.1‖ ^ 2
          ∂((P₀.restrict B).prod (Measure.pi μ)) = _
      rw [integral_const_mul, integral_fun_fst (fun a ↦ ‖v₀ a‖ ^ 2), probReal_univ, one_smul]
    exact hbd.trans_eq hrhs.symm

/-- Conditional cross-worker orthogonality on $P_0 \otimes \prod_k \mu_k$: distinct coordinates
$i \ne j$ have zero conditional inner product given $\mathcal{G}_0 \circ \mathrm{fst}^{-1}$. -/
theorem condExp_inner_prod_pi_worker_error_eq_zero
    (h𝒢₀ : 𝒢₀ ≤ mΩ₀)
    {i j : ι} {Cᵢ : Ξ i → H → H} {Cⱼ : Ξ j → H → H} {ωᵢ ωⱼ : ℝ}
    (hCi : IsUnbiasedCompressor Cᵢ (μ i) ωᵢ)
    (hCj : IsUnbiasedCompressor Cⱼ (μ j) ωⱼ)
    (hCi_meas : StronglyMeasurable (Function.uncurry Cᵢ))
    (hCj_meas : StronglyMeasurable (Function.uncurry Cⱼ))
    (hij : i ≠ j)
    {vᵢ vⱼ : Ω₀ × (∀ k, Ξ k) → H}
    (hvᵢ_sm : StronglyMeasurable[𝒢₀.comap Prod.fst] vᵢ)
    (hvᵢ_mem : MemLp vᵢ 2 (P₀.prod (Measure.pi μ)))
    (hvⱼ_sm : StronglyMeasurable[𝒢₀.comap Prod.fst] vⱼ)
    (hvⱼ_mem : MemLp vⱼ 2 (P₀.prod (Measure.pi μ))) :
    (P₀.prod (Measure.pi μ))[fun p ↦
        ⟪Cᵢ (p.2 i) (vᵢ p) - vᵢ p, Cⱼ (p.2 j) (vⱼ p) - vⱼ p⟫_ℝ | 𝒢₀.comap Prod.fst] =ᵐ[
      P₀.prod (Measure.pi μ)] 0 := by
  obtain ⟨wᵢ, hwᵢ_sm, rfl⟩ := hvᵢ_sm.exists_eq_measurable_comp (mY := 𝒢₀)
  obtain ⟨wⱼ, hwⱼ_sm, rfl⟩ := hvⱼ_sm.exists_eq_measurable_comp (mY := 𝒢₀)
  have hwᵢ_amb : StronglyMeasurable wᵢ := hwᵢ_sm.mono (m' := 𝒢₀) (m := mΩ₀) h𝒢₀
  have hwⱼ_amb : StronglyMeasurable wⱼ := hwⱼ_sm.mono (m' := 𝒢₀) (m := mΩ₀) h𝒢₀
  have hwᵢ_mem : MemLp wᵢ 2 P₀ :=
    memLp_of_comp_measurePreserving measurePreserving_fst hwᵢ_amb.aestronglyMeasurable hvᵢ_mem
  have hwⱼ_mem : MemLp wⱼ 2 P₀ :=
    memLp_of_comp_measurePreserving measurePreserving_fst hwⱼ_amb.aestronglyMeasurable hvⱼ_mem
  have hmp_i : MeasurePreserving (Prod.map id (Function.eval i))
      (P₀.prod (Measure.pi μ)) (P₀.prod (μ i)) :=
    (MeasurePreserving.id P₀).prod (measurePreserving_eval μ i)
  have hmp_j : MeasurePreserving (Prod.map id (Function.eval j))
      (P₀.prod (Measure.pi μ)) (P₀.prod (μ j)) :=
    (MeasurePreserving.id P₀).prod (measurePreserving_eval μ j)
  have herr_i : MemLp (fun p : Ω₀ × (∀ k, Ξ k) ↦ Cᵢ (p.2 i) (wᵢ p.1) - wᵢ p.1) 2
      (P₀.prod (Measure.pi μ)) :=
    (hCi.memLp_prod_comp_sub hCi_meas hwᵢ_mem).comp_measurePreserving hmp_i
  have herr_j : MemLp (fun p : Ω₀ × (∀ k, Ξ k) ↦ Cⱼ (p.2 j) (wⱼ p.1) - wⱼ p.1) 2
      (P₀.prod (Measure.pi μ)) :=
    (hCj.memLp_prod_comp_sub hCj_meas hwⱼ_mem).comp_measurePreserving hmp_j
  have hf_int : Integrable (fun p : Ω₀ × (∀ k, Ξ k) ↦
      ⟪Cᵢ (p.2 i) (wᵢ p.1) - wᵢ p.1, Cⱼ (p.2 j) (wⱼ p.1) - wⱼ p.1⟫_ℝ)
      (P₀.prod (Measure.pi μ)) :=
    integrable_inner_of_memLp_two herr_i herr_j
  have h𝒢 : 𝒢₀.comap Prod.fst ≤ mΩ₀.prod inferInstance :=
    (MeasurableSpace.comap_mono h𝒢₀).trans (@measurable_fst Ω₀ (∀ k, Ξ k) mΩ₀ _).comap_le
  have h0_sm : StronglyMeasurable[𝒢₀.comap Prod.fst] (fun _ : Ω₀ × (∀ k, Ξ k) ↦ (0 : ℝ)) :=
    @stronglyMeasurable_const _ ℝ (𝒢₀.comap Prod.fst) _ 0
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hf_int
    (fun A _ _ ↦ (integrable_zero _ _ _).integrableOn) (fun A hA _ ↦ ?_)
    h0_sm.aestronglyMeasurable).symm
  rcases (id hA : ∃ B : Set Ω₀, MeasurableSet[𝒢₀] B ∧ Prod.fst ⁻¹' B = A) with ⟨B, -, rfl⟩
  have hpre : (Prod.fst ⁻¹' B : Set (Ω₀ × (∀ k, Ξ k))) = B ×ˢ Set.univ := by
    ext p
    simp
  rw [hpre, ← Measure.restrict_prod_eq_prod_univ B]
  simp only [Pi.zero_apply]
  rw [integral_zero]
  have hf_intB : Integrable (fun p : Ω₀ × (∀ k, Ξ k) ↦
      ⟪Cᵢ (p.2 i) (wᵢ p.1) - wᵢ p.1, Cⱼ (p.2 j) (wⱼ p.1) - wⱼ p.1⟫_ℝ)
      ((P₀.restrict B).prod (Measure.pi μ)) :=
    hf_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod _ hf_intB]
  have hinner : ∀ a : Ω₀,
      ∫ ξ : ∀ k, Ξ k, ⟪Cᵢ (ξ i) (wᵢ a) - wᵢ a, Cⱼ (ξ j) (wⱼ a) - wⱼ a⟫_ℝ ∂(Measure.pi μ) = 0 :=
    fun a ↦ hCi.integral_pi_heteroInner_worker_error_eq_zero hCj hij (wᵢ a) (wⱼ a)
  simp_rw [hinner, integral_zero]

end ProductBridge

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness for heterogeneous multi-worker unbiased compression and conditional
variance reduction: on $H = \mathbb{R}^2$ with two workers using `Optimization.rademacherCompressor`
($\omega_0 = 1$) and the identity compressor ($\omega_1 = 0$) over `Optimization.fairCoinMeasure`,
both lift to conditional unbiased compressors on $\mathrm{Bool} \times \mathrm{Bool}^2$, and
averaging over the independent product measure strictly reduces the compression variance on a
nonzero vector to $\frac{1}{4}\|v_0\|^2 < \|v_0\|^2$. -/
theorem exists_nontrivial_heteroMultiWorker_unbiasedCompressor :
    ∃ (C : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ω : Fin 2 → ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ω 0 ≠ ω 1 ∧
      v 0 ≠ 0 ∧
      (∀ i, IsUnbiasedCompressor (C i) fairCoinMeasure (ω i)) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (C i))) ∧
      (∀ i, IsCondUnbiasedCompressor
        (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool))
        (fairCoinMeasure.prod (Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure))
        (fun p u ↦ C i (p.2 i) u) (ω i)) ∧
      (∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) = (4⁻¹ : ℝ) * ‖v 0‖ ^ 2) ∧
      (∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) < ‖v 0‖ ^ 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
    linarith [hu_norm, hnorm0]
  let C : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then rademacherCompressor else fun _ x ↦ x
  let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u
  have hω_ne : ω 0 ≠ ω 1 := by simp [ω]
  have hC : ∀ i, IsUnbiasedCompressor (C i) fairCoinMeasure (ω i) := by
    intro i
    fin_cases i
    · exact isUnbiasedCompressor_rademacherCompressor
    · exact isUnbiasedCompressor_id fairCoinMeasure
  have hC_meas : ∀ i, StronglyMeasurable (Function.uncurry (C i)) := by
    intro i
    fin_cases i
    · exact stronglyMeasurable_uncurry_rademacherCompressor
    · exact continuous_snd.stronglyMeasurable
  have hCond : ∀ i, IsCondUnbiasedCompressor
      (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool))
      (fairCoinMeasure.prod (Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure))
      (fun p u ↦ C i (p.2 i) u) (ω i) :=
    fun i ↦ isCondUnbiasedCompressor_prod_pi le_rfl (hC i) (hC_meas i)
  have hvar :
      ∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) = (4⁻¹ : ℝ) * ‖v 0‖ ^ 2 := by
    have heq := IsUnbiasedCompressor.integral_pi_heteroNorm_avg_sub_sq_eq
      (μ := fun _ : Fin 2 ↦ fairCoinMeasure) hC v
    simp only [Fintype.card_fin] at heq
    rw [heq, Fin.sum_univ_two]
    have h0 : ∫ x, ‖C 0 x (v 0) - v 0‖ ^ 2 ∂fairCoinMeasure = ‖v 0‖ ^ 2 :=
      integral_norm_rademacherCompressor_sub_sq u
    have h1 : ∫ x, ‖C 1 x (v 1) - v 1‖ ^ 2 ∂fairCoinMeasure = 0 := by
      simp [C, v]
    rw [h0, h1, add_zero]
    norm_num
  have hlt :
      ∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (C i (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) < ‖v 0‖ ^ 2 := by
    rw [hvar]
    have hpos : 0 < ‖v 0‖ ^ 2 := by
      change 0 < ‖u‖ ^ 2
      rw [hu_norm]
      norm_num
    linarith
  exact ⟨C, ω, v, hω_ne, hu_ne, hC, hC_meas, hCond, hvar, hlt⟩

/-- Sharpness witness showing independence / conditional orthogonality is essential: two correlated
`Optimization.rademacherCompressor` workers sharing a single `Optimization.fairCoinMeasure` coin
flip achieve no variance reduction, giving error variance $\|u\|^2 > \frac{1}{2}\|u\|^2$ on a
nonzero vector $u \in \mathbb{R}^2$. -/
theorem exists_correlated_workers_violating_variance_reduction :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧
      IsUnbiasedCompressor (rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))
        fairCoinMeasure 1 ∧
      (∫ b, ‖(2 : ℝ)⁻¹ •
          ((rademacherCompressor b u - u) + (rademacherCompressor b u - u))‖ ^ 2
        ∂fairCoinMeasure = ‖u‖ ^ 2) ∧
      ((2⁻¹ : ℝ) * ‖u‖ ^ 2 <
        ∫ b, ‖(2 : ℝ)⁻¹ •
            ((rademacherCompressor b u - u) + (rademacherCompressor b u - u))‖ ^ 2
          ∂fairCoinMeasure) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
    linarith [hu_norm, hnorm0]
  have havg : ∀ b : Bool,
      (2 : ℝ)⁻¹ • ((rademacherCompressor b u - u) + (rademacherCompressor b u - u)) =
        rademacherCompressor b u - u := by
    intro b
    rw [← two_smul ℝ (rademacherCompressor b u - u), smul_smul]
    norm_num
  have hvar :
      ∫ b, ‖(2 : ℝ)⁻¹ •
          ((rademacherCompressor b u - u) + (rademacherCompressor b u - u))‖ ^ 2
        ∂fairCoinMeasure = ‖u‖ ^ 2 := by
    simp_rw [havg]
    exact integral_norm_rademacherCompressor_sub_sq u
  have hlt :
      (2⁻¹ : ℝ) * ‖u‖ ^ 2 <
        ∫ b, ‖(2 : ℝ)⁻¹ •
            ((rademacherCompressor b u - u) + (rademacherCompressor b u - u))‖ ^ 2
          ∂fairCoinMeasure := by
    rw [hvar, hu_norm]
    norm_num
  exact ⟨u, hu_ne, isUnbiasedCompressor_rademacherCompressor, hvar, hlt⟩

end Witnesses

end Optimization
