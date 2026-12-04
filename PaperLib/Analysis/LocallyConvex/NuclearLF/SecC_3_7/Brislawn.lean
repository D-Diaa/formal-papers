module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.SliceAvg
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Brislawn's Trace Formula, Factorization Convolution, and Positive Nuclearity

Given a generating refining partition `P : GeneratingPartition μ` on a σ-finite measure space
`(X, μ)` and a square-integrable kernel `K ∈ Lp 𝕜 2 (μ.prod μ)` over `[RCLike 𝕜]`, this module
builds on `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.SliceAvg` to prove Brislawn's
main theorems on nuclear integral operators:

1. **Factorization diagonal convolution (`[Bris-a, Thm. 3.3]`)**: for any
   `K₁, K₂ ∈ Lp 𝕜 2 (μ.prod μ)`, `P.diagAvg (compKernelL2 K₁ K₂) n x` converges both `μ`-almost
   everywhere and in `L¹(μ)` to `∫ z, K₁ (x, z) * K₂ (z, x) ∂μ`, which is integrable with integral
   equal to `(hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace`.
2. **Brislawn's trace formula (`[Bris-a, Thm. 3.1]`, `[Bris-a, Cor. 3.2]`)**: if
   `hilbertSchmidtIntegralCLM K` is nuclear, then `P.diagAvg K n` converges `μ`-a.e. and in `L¹(μ)`
   to `P.diagSmoothening K`, the smoothening is `μ`-a.e. independent of `P`, and
   `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, P.diagSmoothening K x ∂μ`. When `P` shrinks
   to points and `K =ᵐ[μ.prod μ] k` is continuous a.e. along the diagonal, `P.diagSmoothening K`
   agrees a.e. with `x ↦ k (x, x)`, yielding `Integrable (fun x ↦ k (x, x)) μ` and
   `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ`.
3. **Positive nuclear operator characterization (`[Bris-a, Thm. 4.2]`)**: if
   `hilbertSchmidtIntegralCLM K` is positive, then it is nuclear if and only if `P.diagAvg K n`
   converges a.e. to an integrable limit (equivalently, `P.diagSmoothening K` is an integrable
   a.e. limit of `P.diagAvg K n`). Under a.e. continuity along the diagonal, positivity implies
   nuclearity if and only if `Integrable (fun x ↦ k (x, x)) μ`.

## Main declarations (in `MeasureTheory.GeneratingPartition`)

- `ae_tendsto_diagAvg_compKernelL2`, `integrable_diagConv_and_integral_eq_operatorTrace`,
  `tendsto_L1_diagAvg_compKernelL2`, `diagSmoothening_compKernelL2_ae_eq`,
  `integrable_diagSmoothening_compKernelL2`, `operatorTrace_comp_eq_integral_diagSmoothening`.
- `exists_compKernelL2_eq_of_mem_nuclearOperators`, `ae_tendsto_diagAvg_of_mem_nuclearOperators`,
  `tendsto_L1_diagAvg_of_mem_nuclearOperators`,
  `integrable_diagSmoothening_of_mem_nuclearOperators`, `diagSmoothening_congr_partition`,
  `operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diagSmoothening`.
- `ae_tendsto_diagAvg_of_ae_continuousAt_diag`, `diagSmoothening_ae_eq_diag_of_ae_continuousAt`,
  `integrable_diag_of_mem_nuclearOperators_of_ae_continuousAt`,
  `operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag_of_ae_continuousAt`.
- `diagAvg_eq_inner_indicatorCellLp`,
  `mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable`,
  `mem_nuclearOperators_iff_ae_tendsto_and_integrable_diagSmoothening_of_isPositive`,
  `mem_nuclearOperators_iff_exists_ae_tendsto_integrable_diagAvg_of_isPositive`,
  `mem_nuclearOperators_iff_integrable_diag_of_isPositive_of_ae_continuousAt`.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace MeasureTheory

namespace GeneratingPartition

/-! ### Factorization diagonal convolution (`[Bris-a, Thm. 3.3]`) -/

section FactorizationConvolution

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  (P : GeneratingPartition μ)

private theorem diagAvg_compKernelL2_eq (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    P.diagAvg (compKernelL2 K₁ K₂) n x =
      ∫ z, P.sliceAvg₁ K₁ n x z * P.sliceAvg₂ K₂ n z x ∂μ := by
  set A := P.cellAt n x
  have hA_fin : IsFiniteMeasure (μ.restrict A) :=
    ⟨by simpa [Measure.restrict_apply_univ] using P.measure_cellAt_lt_top n x⟩
  rw [P.diagAvg_congr_ae (coeFn_compKernelL2 K₁ K₂)]
  have hres : (μ.prod μ).restrict (A ×ˢ A) = (μ.restrict A).prod (μ.restrict A) :=
    (Measure.prod_restrict A A).symm
  rw [hres]
  set μA := μ.restrict A
  have hK₁_res : MemLp K₁ 2 (μA.prod μ) :=
    (Lp.memLp K₁).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hK₂_res : MemLp K₂ 2 (μ.prod μA) :=
    (Lp.memLp K₂).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hmeas_triple : AEStronglyMeasurable
      (fun p : (X × X) × X ↦ K₁ (p.1.1, p.2) * K₂ (p.2, p.1.2)) ((μA.prod μA).prod μ) := by
    have hm2 : AEStronglyMeasurable (fun p : (X × X) × X ↦ K₂ (p.2, p.1.2))
        ((μA.prod μA).prod μ) :=
      ((hK₂_res.aestronglyMeasurable).prod_swap.comp_snd (μ := μA)).comp_measurePreserving
        (measurePreserving_prodAssoc μA μA μ)
    have hm1 : AEStronglyMeasurable (fun p : (X × X) × X ↦ K₁ (p.1.1, p.2))
        ((μA.prod μA).prod μ) :=
      (((hK₁_res.aestronglyMeasurable).comp_fst (ν := μA)).comp_measurePreserving
        (MeasurePreserving.symm _ (measurePreserving_prodAssoc μA μ μA))).comp_measurePreserving
        (((MeasurePreserving.id μA).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc μA μA μ))
    exact hm1.mul hm2
  have hint_triple : Integrable (fun p : (X × X) × X ↦ K₁ (p.1.1, p.2) * K₂ (p.2, p.1.2))
      ((μA.prod μA).prod μ) := by
    refine ⟨hmeas_triple, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas_triple.eNorm]
    have hinner : ∀ᵐ z ∂μ,
        (∫⁻ q : X × X, ‖K₁ (q.1, z) * K₂ (z, q.2)‖ₑ ∂(μA.prod μA)) =
          (∫⁻ s, ‖K₁ (s, z)‖ₑ ∂μA) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ∂μA) := by
      have hm1 := Measure.ae_ae_of_ae_prod
        ((hK₁_res.aestronglyMeasurable.prod_swap).ae_eq_mk)
      have hm2 := Measure.ae_ae_of_ae_prod (hK₂_res.aestronglyMeasurable.ae_eq_mk)
      have hmk1 := (hK₁_res.aestronglyMeasurable.prod_swap).stronglyMeasurable_mk
      have hmk2 := hK₂_res.aestronglyMeasurable.stronglyMeasurable_mk
      filter_upwards [hm1, hm2] with z hz1 hz2
      have h1 : ∀ᵐ s ∂μA, ‖K₁ (s, z)‖ₑ = ‖(hK₁_res.aestronglyMeasurable.prod_swap).mk _ (z, s)‖ₑ :=
        hz1.mono fun s hs ↦ congrArg (‖·‖ₑ) hs
      have h2 : ∀ᵐ t ∂μA, ‖K₂ (z, t)‖ₑ = ‖hK₂_res.aestronglyMeasurable.mk _ (z, t)‖ₑ :=
        hz2.mono fun t ht ↦ congrArg (‖·‖ₑ) ht
      have hprod_ae : (fun q : X × X ↦ ‖K₁ (q.1, z) * K₂ (z, q.2)‖ₑ) =ᵐ[μA.prod μA]
          fun q : X × X ↦
            ‖(hK₁_res.aestronglyMeasurable.prod_swap).mk _ (z, q.1)‖ₑ *
              ‖hK₂_res.aestronglyMeasurable.mk _ (z, q.2)‖ₑ := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h1,
          Measure.quasiMeasurePreserving_snd.ae_eq_comp h2] with q hq1 hq2
        rw [eNorm_mul]; exact congrArg₂ (· * ·) hq1 hq2
      rw [lintegral_congr_ae hprod_ae, lintegral_congr_ae h1, lintegral_congr_ae h2]
      exact lintegral_prod_mul
        ((hmk1.measurable.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable)
        ((hmk2.measurable.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable)
    rw [lintegral_congr_ae hinner]
    have hcs1 : ∀ᵐ z ∂μ, ∫⁻ s, ‖K₁ (s, z)‖ₑ ∂μA ≤
        (μA Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) := by
      filter_upwards [(hK₁_res.comp_measurePreserving
        (Measure.measurePreserving_swap (μ := μ) (ν := μA))).ae_memLp_prod_right] with z hz
      have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μA Real.HolderConjugate.two_two
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hz.aestronglyMeasurable.eNorm
      simpa only [Pi.mul_apply, Function.comp_apply, Prod.swap_prod_mk, one_mul, ENNReal.rpow_two,
        lintegral_const, one_pow] using hle
    have hcs2 : ∀ᵐ z ∂μ, ∫⁻ t, ‖K₂ (z, t)‖ₑ ∂μA ≤
        (μA Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) := by
      filter_upwards [hK₂_res.ae_memLp_prod_right] with z hz
      have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μA Real.HolderConjugate.two_two
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hz.aestronglyMeasurable.eNorm
      simpa only [Pi.mul_apply, one_mul, ENNReal.rpow_two, lintegral_const, one_pow] using hle
    have hprod_le : (fun z ↦ (∫⁻ s, ‖K₁ (s, z)‖ₑ ∂μA) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ∂μA)) ≤ᵐ[μ]
        fun z ↦ μA Set.univ *
          ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) *
            (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) := by
      filter_upwards [hcs1, hcs2] with z h1 h2
      calc (∫⁻ s, ‖K₁ (s, z)‖ₑ ∂μA) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ∂μA)
          ≤ ((μA Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) *
              ((μA Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) :=
              mul_le_mul' h1 h2
        _ = ((μA Set.univ) ^ (1 / 2 : ℝ) * (μA Set.univ) ^ (1 / 2 : ℝ)) *
              ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) *
                (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) := by ring
        _ = μA Set.univ *
              ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) *
                (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
              norm_num
    have hf1_meas : AEMeasurable (fun z ↦ (∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) μ :=
      ((hK₁_res.aestronglyMeasurable.prod_swap.eNorm.pow_const
        2).lintegral_prod_right').pow_const (1 / 2 : ℝ)
    have hf2_meas : AEMeasurable (fun z ↦ (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) μ :=
      ((hK₂_res.aestronglyMeasurable.eNorm.pow_const
        2).lintegral_prod_right').pow_const (1 / 2 : ℝ)
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf1_meas hf2_meas
    have hsq1 : (∫⁻ z, ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) =
        ∫⁻ p, ‖K₁ p‖ₑ ^ 2 ∂(μA.prod μ) := by
      have hrp : ∀ z, ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
          ∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA := fun z ↦ by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hrp]
      exact (lintegral_prod_symm _ (hK₁_res.aestronglyMeasurable.eNorm.pow_const 2)).symm
    have hsq2 : (∫⁻ z, ((∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) =
        ∫⁻ p, ‖K₂ p‖ₑ ^ 2 ∂(μ.prod μA) := by
      have hrp : ∀ z, ((∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
          ∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA := fun z ↦ by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hrp]
      exact (lintegral_prod _ (hK₂_res.aestronglyMeasurable.eNorm.pow_const 2)).symm
    have hfin1 : ∫⁻ p, ‖K₁ p‖ₑ ^ 2 ∂(μA.prod μ) < ⊤ := by
      have h := hK₁_res.norm.integrable_sq.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at h
      simpa [eNorm_pow] using h
    have hfin2 : ∫⁻ p, ‖K₂ p‖ₑ ^ 2 ∂(μ.prod μA) < ⊤ := by
      have h := hK₂_res.norm.integrable_sq.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at h
      simpa [eNorm_pow] using h
    calc ∫⁻ z, (∫⁻ s, ‖K₁ (s, z)‖ₑ ∂μA) * (∫⁻ t, ‖K₂ (z, t)‖ₑ ∂μA) ∂μ
        ≤ ∫⁻ z, μA Set.univ *
            ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) *
              (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ∂μ := lintegral_mono_ae hprod_le
      _ = μA Set.univ * ∫⁻ z,
            (∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) *
              (∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ) ∂μ :=
            lintegral_const_mul'' _ (hf1_meas.mul hf2_meas)
      _ ≤ μA Set.univ *
            ((∫⁻ z, ((∫⁻ s, ‖K₁ (s, z)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
             (∫⁻ z, ((∫⁻ t, ‖K₂ (z, t)‖ₑ ^ 2 ∂μA) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
            gcongr
            simpa only [Pi.mul_apply] using hhol
      _ = μA Set.univ *
            ((∫⁻ p, ‖K₁ p‖ₑ ^ 2 ∂(μA.prod μ)) ^ (1 / 2 : ℝ) *
             (∫⁻ p, ‖K₂ p‖ₑ ^ 2 ∂(μ.prod μA)) ^ (1 / 2 : ℝ)) := by rw [hsq1, hsq2]
      _ < ⊤ := ENNReal.mul_lt_top (measure_lt_top μA Set.univ)
            (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin1.ne)
              (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin2.ne))
  have hswap := integral_integral_swap
    (f := fun (q : X × X) (z : X) ↦ K₁ (q.1, z) * K₂ (z, q.2)) hint_triple
  have hfactor : ∀ z : X,
      (∫ q : X × X, K₁ (q.1, z) * K₂ (z, q.2) ∂(μA.prod μA)) =
        (∫ s, K₁ (s, z) ∂μA) * (∫ t, K₂ (z, t) ∂μA) := fun z ↦
    integral_prod_mul (μ := μA) (ν := μA) (fun s ↦ K₁ (s, z)) (fun t ↦ K₂ (z, t))
  calc ((μ.real A)⁻¹ ^ 2) • ∫ q : X × X, (∫ z, K₁ (q.1, z) * K₂ (z, q.2) ∂μ) ∂(μA.prod μA)
      = ((μ.real A)⁻¹ ^ 2) • ∫ z, (∫ q : X × X, K₁ (q.1, z) * K₂ (z, q.2) ∂(μA.prod μA)) ∂μ := by
          rw [hswap]
    _ = ((μ.real A)⁻¹ ^ 2) • ∫ z, (∫ s, K₁ (s, z) ∂μA) * (∫ t, K₂ (z, t) ∂μA) ∂μ := by
          simp_rw [hfactor]
    _ = ∫ z, ((μ.real A)⁻¹ ^ 2) • ((∫ s, K₁ (s, z) ∂μA) * (∫ t, K₂ (z, t) ∂μA)) ∂μ :=
          (integral_smul _ _).symm
    _ = ∫ z, P.sliceAvg₁ K₁ n x z * P.sliceAvg₂ K₂ n z x ∂μ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [P.sliceAvg₁_def, P.sliceAvg₂_def, P.cellAvg_def, A, μA,
            RCLike.real_smul_eq_coe_mul]
          push_cast; ring

omit [SigmaFinite μ] in
private theorem norm_integral_mul_sub_le (f₁ g₁ f₂ g₂ : X → 𝕜)
    (hf₁ : MemLp f₁ 2 μ) (hg₁ : MemLp g₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    ‖(∫ z, f₁ z * f₂ z ∂μ) - ∫ z, g₁ z * g₂ z ∂μ‖ ≤
      Real.sqrt (∫ z, ‖f₁ z - g₁ z‖ ^ 2 ∂μ) * Real.sqrt (∫ z, ‖f₂ z‖ ^ 2 ∂μ) +
      Real.sqrt (∫ z, ‖g₁ z‖ ^ 2 ∂μ) * Real.sqrt (∫ z, ‖f₂ z - g₂ z‖ ^ 2 ∂μ) := by
  have hint_mul : ∀ {a b : X → 𝕜}, MemLp a 2 μ → MemLp b 2 μ →
      ‖∫ z, a z * b z ∂μ‖ ≤ Real.sqrt (∫ z, ‖a z‖ ^ 2 ∂μ) * Real.sqrt (∫ z, ‖b z‖ ^ 2 ∂μ) := by
    intro a b ha hb
    have hnorm_a : Real.sqrt (∫ z, ‖a z‖ ^ 2 ∂μ) = ‖ha.toLp a‖ := by
      have h := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def (ha.toLp a) (ha.toLp a))
      rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply (K := 𝕜),
        ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner _ _)] at h
      have hcongr : (∫ z, RCLike.reCLM ⟪ha.toLp a z, ha.toLp a z⟫_𝕜 ∂μ) = ∫ z, ‖a z‖ ^ 2 ∂μ :=
        integral_congr_ae (ha.coeFn_toLp.mono fun z hz ↦ by
          dsimp only
          rw [RCLike.reCLM_apply, inner_self_eq_norm_sq, hz])
      rw [hcongr] at h
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_b : Real.sqrt (∫ z, ‖b z‖ ^ 2 ∂μ) = ‖hb.toLp b‖ := by
      have h := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def (hb.toLp b) (hb.toLp b))
      rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply (K := 𝕜),
        ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner _ _)] at h
      have hcongr : (∫ z, RCLike.reCLM ⟪hb.toLp b z, hb.toLp b z⟫_𝕜 ∂μ) = ∫ z, ‖b z‖ ^ 2 ∂μ :=
        integral_congr_ae (hb.coeFn_toLp.mono fun z hz ↦ by
          dsimp only
          rw [RCLike.reCLM_apply, inner_self_eq_norm_sq, hz])
      rw [hcongr] at h
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    have hinner : ∫ z, a z * b z ∂μ = ⟪ha.star.toLp (star a), hb.toLp b⟫_𝕜 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha.star.coeFn_toLp, hb.coeFn_toLp] with z hza hzb
      rw [hza, hzb, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hnorm_star : ‖ha.star.toLp (star a)‖ = ‖ha.toLp a‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact congrArg ENNReal.toReal <| eLpNorm_congr_norm_ae ha.star.aestronglyMeasurable
        ha.aestronglyMeasurable (.of_forall fun z ↦ by simp [Pi.star_apply, RCLike.star_def])
    rw [hnorm_a, hnorm_b, hinner, ← hnorm_star]
    exact norm_inner_le_norm _ _
  have hsplit : (∫ z, f₁ z * f₂ z ∂μ) - ∫ z, g₁ z * g₂ z ∂μ =
      (∫ z, (f₁ z - g₁ z) * f₂ z ∂μ) + ∫ z, g₁ z * (f₂ z - g₂ z) ∂μ := by
    have h1 : Integrable (fun z ↦ f₁ z * f₂ z) μ := memLp_one_iff_integrable.1 (hf₁.mul hf₂)
    have h2 : Integrable (fun z ↦ g₁ z * g₂ z) μ := memLp_one_iff_integrable.1 (hg₁.mul hg₂)
    have h3 : Integrable (fun z ↦ (f₁ z - g₁ z) * f₂ z) μ :=
      memLp_one_iff_integrable.1 ((hf₁.sub hg₁).mul hf₂)
    have h4 : Integrable (fun z ↦ g₁ z * (f₂ z - g₂ z)) μ :=
      memLp_one_iff_integrable.1 (hg₁.mul (hf₂.sub hg₂))
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (hint_mul (hf₁.sub hg₁) hf₂) (hint_mul hg₁ (hf₂.sub hg₂)))

/-- **Factorization diagonal convolution (a.e. convergence, `[Bris-a, Thm. 3.3]`)**: for any
`K₁, K₂ ∈ Lp 𝕜 2 (μ.prod μ)`, `P.diagAvg (compKernelL2 K₁ K₂) n x` converges for `μ`-almost every
`x` to `∫ z, K₁ (x, z) * K₂ (z, x) ∂μ`. -/
theorem ae_tendsto_diagAvg_compKernelL2 (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg (compKernelL2 K₁ K₂) n x) atTop
      (𝓝 (∫ z, K₁ (x, z) * K₂ (z, x) ∂μ)) := by
  have hK₁_row : ∀ᵐ x ∂μ, MemLp (fun z ↦ K₁ (x, z)) 2 μ := (Lp.memLp K₁).ae_memLp_prod_right
  have hK₂_col : ∀ᵐ x ∂μ, MemLp (fun z ↦ K₂ (z, x)) 2 μ := ae_memLp_kernel_snd K₂
  have hG₂ := P.ae_tendsto_cellAvg_real (g := fun t ↦ ∫ z, ‖K₂ (z, t)‖ ^ 2 ∂μ)
    fun _ ↦ (integrable_norm_sq_col K₂).1.integrableOn
  filter_upwards [P.ae_tendsto_integral_norm_sq_sliceAvg₁_sub K₁,
    P.ae_tendsto_integral_norm_sq_sliceAvg₂_sub K₂, hK₁_row, hK₂_col, hG₂]
    with x ht1 ht2 hx1 hx2 hG2x
  have hbound : ∀ n, ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ≤
      Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
        Real.sqrt (P.cellAvg (fun t ↦ ∫ z, ‖K₂ (z, t)‖ ^ 2 ∂μ) n x) +
      Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
        Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) := fun n ↦ by
    rw [P.diagAvg_compKernelL2_eq K₁ K₂ n x]
    have h1 := norm_integral_mul_sub_le (fun z ↦ P.sliceAvg₁ K₁ n x z) (fun z ↦ K₁ (x, z))
      (fun z ↦ P.sliceAvg₂ K₂ n z x) (fun z ↦ K₂ (z, x))
      (P.ae_memLp_sliceAvg₁ K₁ n x).1 hx1 (P.ae_memLp_sliceAvg₂ K₂ n x).1 hx2
    refine h1.trans ?_
    gcongr
    exact (P.ae_memLp_sliceAvg₂ K₂ n x).2
  have hlim_rhs : Tendsto (fun n ↦
      Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
        Real.sqrt (P.cellAvg (fun t ↦ ∫ z, ‖K₂ (z, t)‖ ^ 2 ∂μ) n x) +
      Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
        Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦
        Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
          Real.sqrt (P.cellAvg (fun t ↦ ∫ z, ‖K₂ (z, t)‖ ^ 2 ∂μ) n x)) atTop
        (𝓝 (Real.sqrt 0 * Real.sqrt (∫ z, ‖K₂ (z, x)‖ ^ 2 ∂μ))) :=
      (Real.continuous_sqrt.tendsto 0 |>.comp ht1).mul
        (Real.continuous_sqrt.tendsto _ |>.comp hG2x)
    have h2 : Tendsto (fun n ↦
        Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
          Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ)) atTop
        (𝓝 (Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) * Real.sqrt 0)) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp ht2)
    simpa [Real.sqrt_zero] using h1.add h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_rhs

/-- The diagonal convolution `x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ` is `μ`-integrable and its
integral equals `(hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace`. -/
theorem integrable_diagConv_and_integral_eq_operatorTrace (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    Integrable (fun x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) μ ∧
      ∫ x, (∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) ∂μ =
        (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace := by
  have hprod_int : Integrable (fun p : X × X ↦ K₁ p * K₂ p.swap) (μ.prod μ) := by
    have hK₂_swap : MemLp (fun p : X × X ↦ K₂ p.swap) 2 (μ.prod μ) :=
      (Lp.memLp K₂).comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))
    exact memLp_one_iff_integrable.1 ((Lp.memLp K₁).mul hK₂_swap)
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  have hprod : ∫ x, (∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) ∂μ =
      ∫ p : X × X, K₁ p * K₂ p.swap ∂(μ.prod μ) :=
    (integral_prod (fun p : X × X ↦ K₁ p * K₂ p.swap) hprod_int).symm
  rw [hprod, PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM,
    ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp [Prod.swap]

/-- **Factorization diagonal convolution ($L^1$ convergence, `[Bris-a, Thm. 3.3]`)**:
`∫ x, ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ∂μ → 0` as `n → ∞`. -/
theorem tendsto_L1_diagAvg_compKernelL2 (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    Tendsto (fun n ↦ ∫ x, ‖P.diagAvg (compKernelL2 K₁ K₂) n x -
        ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ∂μ) atTop (𝓝 0) := by
  have hK₁_row : ∀ᵐ x ∂μ, MemLp (fun z ↦ K₁ (x, z)) 2 μ := (Lp.memLp K₁).ae_memLp_prod_right
  have hK₂_col : ∀ᵐ x ∂μ, MemLp (fun z ↦ K₂ (z, x)) 2 μ := ae_memLp_kernel_snd K₂
  have hconv_int := (integrable_diagConv_and_integral_eq_operatorTrace K₁ K₂).1
  have hcs_real : ∀ {a b : X → ℝ}, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      Integrable a μ → Integrable b μ →
      Integrable (fun x ↦ Real.sqrt (a x) * Real.sqrt (b x)) μ ∧
      ∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ ≤
        Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) := by
    intro a b ha0 hb0 ha hb
    have hma : MemLp (fun x ↦ Real.sqrt (a x)) 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)).2 ?_
      refine ha.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha0 x)]
    have hmb : MemLp (fun x ↦ Real.sqrt (b x)) 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable)).2 ?_
      refine hb.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hb0 x)]
    have hmul := memLp_one_iff_integrable.1 (hma.mul hmb)
    refine ⟨hmul, ?_⟩
    have hle := norm_integral_mul_sub_le (𝕜 := ℝ) (fun x ↦ Real.sqrt (a x)) (fun _ ↦ 0)
      (fun x ↦ Real.sqrt (b x)) (fun _ ↦ 0) hma MemLp.zero hmb MemLp.zero
    have hnn : 0 ≤ ∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have ha_eq : ∫ x, ‖Real.sqrt (a x) - 0‖ ^ 2 ∂μ = ∫ x, a x ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [sub_zero, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha0 x)])
    have hb_eq : ∫ x, ‖Real.sqrt (b x)‖ ^ 2 ∂μ = ∫ x, b x ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hb0 x)])
    rw [ha_eq, hb_eq] at hle
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle
  have hbound : ∀ n,
      (∫ x, ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ∂μ) ≤
        Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) ∂μ) * ‖K₂‖ +
        ‖K₁‖ * Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) ∂μ) := by
    intro n
    have ha1_int := P.integrable_integral_norm_sq_sliceAvg₁_sub K₁ n
    have ha2_int := P.integrable_integral_norm_sq_sliceAvg₂_sub K₂ n
    have hterm1 := hcs_real
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ha1_int (P.integral_norm_sq_sliceAvg₂_le K₂ n).1
    have hterm2 := hcs_real
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_row K₁).1 ha2_int
    have hpt : ∀ᵐ x ∂μ,
        ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ≤
          Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
            Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x‖ ^ 2 ∂μ) +
          Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
            Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) := by
      filter_upwards [hK₁_row, hK₂_col] with x hx1 hx2
      rw [P.diagAvg_compKernelL2_eq K₁ K₂ n x]
      exact norm_integral_mul_sub_le (fun z ↦ P.sliceAvg₁ K₁ n x z) (fun z ↦ K₁ (x, z))
        (fun z ↦ P.sliceAvg₂ K₂ n z x) (fun z ↦ K₂ (z, x))
        (P.ae_memLp_sliceAvg₁ K₁ n x).1 hx1 (P.ae_memLp_sliceAvg₂ K₂ n x).1 hx2
    have hmeas_diff : AEStronglyMeasurable
        (fun x ↦ ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖) μ :=
      ((((P.stronglyMeasurable_diagAvg (compKernelL2 K₁ K₂) n).mono
        (P.filtration.le n)).aestronglyMeasurable).sub hconv_int.aestronglyMeasurable).norm
    have hint_diff : Integrable
        (fun x ↦ ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖) μ :=
      (hterm1.1.add hterm2.1).mono' hmeas_diff
        (hpt.mono fun _ hx ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hx)
    calc (∫ x, ‖P.diagAvg (compKernelL2 K₁ K₂) n x - ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ‖ ∂μ)
        ≤ ∫ x, (Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
              Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x‖ ^ 2 ∂μ) +
            Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
              Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ)) ∂μ :=
            integral_mono_ae hint_diff (hterm1.1.add hterm2.1) hpt
      _ = (∫ x, Real.sqrt (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) *
              Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x‖ ^ 2 ∂μ) ∂μ) +
            ∫ x, Real.sqrt (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) *
              Real.sqrt (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) ∂μ :=
            integral_add hterm1.1 hterm2.1
      _ ≤ Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) ∂μ) *
            Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₂ K₂ n z x‖ ^ 2 ∂μ) ∂μ) +
          Real.sqrt (∫ x, (∫ z, ‖K₁ (x, z)‖ ^ 2 ∂μ) ∂μ) *
            Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) ∂μ) :=
            add_le_add hterm1.2 hterm2.2
      _ ≤ Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) ∂μ) * ‖K₂‖ +
          ‖K₁‖ * Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) ∂μ) := by
            gcongr
            · exact (Real.sqrt_le_sqrt (P.integral_norm_sq_sliceAvg₂_le K₂ n).2).trans_eq
                (Real.sqrt_sq (norm_nonneg K₂))
            · rw [(integrable_norm_sq_row K₁).2, Real.sqrt_sq (norm_nonneg K₁)]
  have hlim_rhs : Tendsto (fun n ↦
      Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₁ K₁ n x z - K₁ (x, z)‖ ^ 2 ∂μ) ∂μ) * ‖K₂‖ +
      ‖K₁‖ * Real.sqrt (∫ x, (∫ z, ‖P.sliceAvg₂ K₂ n z x - K₂ (z, x)‖ ^ 2 ∂μ) ∂μ))
      atTop (𝓝 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp
      (P.tendsto_integral_norm_sq_sliceAvg₁_sub K₁)).mul_const ‖K₂‖
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp
      (P.tendsto_integral_norm_sq_sliceAvg₂_sub K₂)).const_mul ‖K₁‖
    simpa [Real.sqrt_zero] using h1.add h2
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound hlim_rhs

/-- **Factorization diagonal convolution identity (`[Bris-a, Thm. 3.3]`)**:
`P.diagSmoothening (compKernelL2 K₁ K₂) =ᵐ[μ] fun x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ`. -/
theorem diagSmoothening_compKernelL2_ae_eq (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    P.diagSmoothening (compKernelL2 K₁ K₂) =ᵐ[μ] fun x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ :=
  (P.ae_tendsto_diagAvg_compKernelL2 K₁ K₂).mono fun _ hx ↦ P.diagSmoothening_eq_of_tendsto hx

/-- The diagonal smoothening of a composed Hilbert–Schmidt kernel is `μ`-integrable. -/
theorem integrable_diagSmoothening_compKernelL2 (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    Integrable (P.diagSmoothening (compKernelL2 K₁ K₂)) μ :=
  (integrable_diagConv_and_integral_eq_operatorTrace K₁ K₂).1.congr
    (P.diagSmoothening_compKernelL2_ae_eq K₁ K₂).symm

/-- **Trace formula for composed Hilbert–Schmidt integral operators**:
`(hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
∫ x, P.diagSmoothening (compKernelL2 K₁ K₂) x ∂μ`. -/
theorem operatorTrace_comp_eq_integral_diagSmoothening (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ x, P.diagSmoothening (compKernelL2 K₁ K₂) x ∂μ := by
  rw [← (integrable_diagConv_and_integral_eq_operatorTrace K₁ K₂).2]
  exact integral_congr_ae (P.diagSmoothening_compKernelL2_ae_eq K₁ K₂).symm

end FactorizationConvolution

/-! ### Brislawn's trace formula (`[Bris-a, Thm. 3.1]` and `[Bris-a, Cor. 3.2]`) -/

section BrislawnTraceFormula

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  (P : GeneratingPartition μ)

/-- Every nuclear $L^2$-kernel factors as `K = compKernelL2 K₁ K₂`. -/
theorem exists_compKernelL2_eq_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    ∃ K₁ K₂ : Lp 𝕜 2 (μ.prod μ), K = compKernelL2 K₁ K₂ := by
  have htc := TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 hK
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass htc
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  obtain ⟨K₁, hK₁, -⟩ := PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b
    (ContinuousLinearMap.adjoint S₂)
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1 hS₂.adjoint)
  obtain ⟨K₂, hK₂, -⟩ := PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b S₁
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1 hS₁)
  refine ⟨K₁, K₂, PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective ?_⟩
  rw [hilbertSchmidtIntegralCLM_compKernelL2, hK₁, hK₂, ← hfac]

/-- **Brislawn's theorem (a.e. convergence, `[Bris-a, Thm. 3.1]`)**: if
`hilbertSchmidtIntegralCLM K` is nuclear, then `P.diagAvg K n x → P.diagSmoothening K x` for
`μ`-almost every `x`. -/
theorem ae_tendsto_diagAvg_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 (P.diagSmoothening K x)) := by
  obtain ⟨K₁, K₂, rfl⟩ := exists_compKernelL2_eq_of_mem_nuclearOperators hK
  filter_upwards [P.ae_tendsto_diagAvg_compKernelL2 K₁ K₂,
    P.diagSmoothening_compKernelL2_ae_eq K₁ K₂] with x hxt hxeq
  rwa [hxeq]

/-- **Brislawn's theorem ($L^1$ convergence, `[Bris-a, Thm. 3.1]`)**: if
`hilbertSchmidtIntegralCLM K` is nuclear, then `P.diagAvg K n` converges to `P.diagSmoothening K`
in `L¹(μ)`. -/
theorem tendsto_L1_diagAvg_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    Tendsto (fun n ↦ ∫ x, ‖P.diagAvg K n x - P.diagSmoothening K x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨K₁, K₂, rfl⟩ := exists_compKernelL2_eq_of_mem_nuclearOperators hK
  refine (P.tendsto_L1_diagAvg_compKernelL2 K₁ K₂).congr fun n ↦ integral_congr_ae ?_
  filter_upwards [P.diagSmoothening_compKernelL2_ae_eq K₁ K₂] with x hxeq
  rw [hxeq]

/-- **Integrability of the diagonal smoothening (`[Bris-a, Thm. 3.1]`)**: if
`hilbertSchmidtIntegralCLM K` is nuclear, then `P.diagSmoothening K` is `μ`-integrable. -/
theorem integrable_diagSmoothening_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    Integrable (P.diagSmoothening K) μ := by
  obtain ⟨K₁, K₂, rfl⟩ := exists_compKernelL2_eq_of_mem_nuclearOperators hK
  exact P.integrable_diagSmoothening_compKernelL2 K₁ K₂

/-- **Partition independence of the diagonal smoothening**: for any nuclear integral kernel `K`
and any two generating partitions `P, Q` of `(X, μ)`,
`P.diagSmoothening K =ᵐ[μ] Q.diagSmoothening K`. -/
theorem diagSmoothening_congr_partition (Q : GeneratingPartition μ) {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    P.diagSmoothening K =ᵐ[μ] Q.diagSmoothening K := by
  obtain ⟨K₁, K₂, rfl⟩ := exists_compKernelL2_eq_of_mem_nuclearOperators hK
  exact (P.diagSmoothening_compKernelL2_ae_eq K₁ K₂).trans
    (Q.diagSmoothening_compKernelL2_ae_eq K₁ K₂).symm

/-- **Brislawn's trace formula (`[Bris-a, Thm. 3.1]`)**: for any nuclear $L^2$-kernel operator
`hilbertSchmidtIntegralCLM K`, its operator trace equals `∫ x, P.diagSmoothening K x ∂μ`. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diagSmoothening
    {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, P.diagSmoothening K x ∂μ := by
  obtain ⟨K₁, K₂, rfl⟩ := exists_compKernelL2_eq_of_mem_nuclearOperators hK
  rw [hilbertSchmidtIntegralCLM_compKernelL2]
  exact P.operatorTrace_comp_eq_integral_diagSmoothening K₁ K₂

/-- **Pointwise differentiation of kernels continuous a.e. along the diagonal**: if `P` shrinks to
points, `K =ᵐ[μ.prod μ] k`, and `k` is continuous at `(x, x)` for `μ`-almost every `x`, then
`P.diagAvg K n x → k (x, x)` for `μ`-almost every `x` (without assuming nuclearity). -/
theorem ae_tendsto_diagAvg_of_ae_continuousAt_diag [TopologicalSpace X]
    (hP : P.ShrinksToPoints) {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 (k (x, x))) := by
  filter_upwards [P.ae_notMem_nullUnion, hcont] with x hx hcx
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpre : k ⁻¹' Metric.ball (k (x, x)) (ε / 2) ∈ 𝓝 (x, x) :=
    hcx.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := hpre
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem hU hV)
  obtain ⟨N, hN⟩ := hP.eventually_subset hW_open hxW
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, P.diagAvg_congr_ae hk n x]
  set A := P.cellAt n x
  have hA_pos : 0 < μ.real A := P.measureReal_cellAt_pos_of_notMem_nullUnion hx n
  have hA_sub : A ⊆ W := hN n hn
  have hprod_real : (μ.prod μ).real (A ×ˢ A) = μ.real A * μ.real A := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
  have hprod_ne_top : (μ.prod μ) (A ×ˢ A) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (P.measure_cellAt_lt_top n x).ne (P.measure_cellAt_lt_top n x).ne
  have hk_int : IntegrableOn k (A ×ˢ A) (μ.prod μ) := by
    have : IsFiniteMeasure ((μ.prod μ).restrict (A ×ˢ A)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.2 hprod_ne_top⟩
    exact (((Lp.memLp K).restrict (A ×ˢ A)).integrable one_le_two).congr (hk.restrict)
  have hdiff : ((μ.real A)⁻¹ ^ 2) • (∫ p in A ×ˢ A, k p ∂(μ.prod μ)) - k (x, x) =
      ((μ.real A)⁻¹ ^ 2) • ∫ p in A ×ˢ A, (k p - k (x, x)) ∂(μ.prod μ) := by
    rw [integral_sub hk_int (integrableOn_const hprod_ne_top), setIntegral_const, smul_sub,
      hprod_real, smul_smul]
    have h1 : (μ.real A)⁻¹ ^ 2 * (μ.real A * μ.real A) = 1 := by field_simp [hA_pos.ne']
    rw [h1, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hpt_le : ∀ p ∈ A ×ˢ A, ‖k p - k (x, x)‖ ≤ ε / 2 := fun p hp ↦ by
    have hpW : p ∈ U ×ˢ V := ⟨(hW_sub (hA_sub hp.1)).1, (hW_sub (hA_sub hp.2)).2⟩
    have hball : k p ∈ Metric.ball (k (x, x)) (ε / 2) := hUV hpW
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact hball.le
  have hnorm_le : ‖∫ p in A ×ˢ A, (k p - k (x, x)) ∂(μ.prod μ)‖ ≤
      (μ.real A) ^ 2 * (ε / 2) := by
    calc ‖∫ p in A ×ˢ A, (k p - k (x, x)) ∂(μ.prod μ)‖
        ≤ ∫ p in A ×ˢ A, ‖k p - k (x, x)‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in A ×ˢ A, (ε / 2) ∂(μ.prod μ) :=
          setIntegral_mono_on (hk_int.sub (integrableOn_const hprod_ne_top)).norm
            (integrableOn_const hprod_ne_top)
            ((P.measurableSet_cellAt n x).prod (P.measurableSet_cellAt n x)) hpt_le
      _ = (μ.real A) ^ 2 * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, hprod_real, sq]
  calc (μ.real A)⁻¹ ^ 2 * ‖∫ p in A ×ˢ A, (k p - k (x, x)) ∂(μ.prod μ)‖
      ≤ (μ.real A)⁻¹ ^ 2 * ((μ.real A) ^ 2 * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
    _ = ε / 2 := by field_simp [hA_pos.ne']
    _ < ε := half_lt_self hε

/-- When `P` shrinks to points and `K =ᵐ[μ.prod μ] k` is continuous a.e. along the diagonal,
`P.diagSmoothening K` agrees `μ`-a.e. with the diagonal `x ↦ k (x, x)`. -/
theorem diagSmoothening_ae_eq_diag_of_ae_continuousAt [TopologicalSpace X]
    (hP : P.ShrinksToPoints) {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    P.diagSmoothening K =ᵐ[μ] fun x ↦ k (x, x) :=
  (P.ae_tendsto_diagAvg_of_ae_continuousAt_diag hP hk hcont).mono fun _ hx ↦
    P.diagSmoothening_eq_of_tendsto hx

/-- **Integrability along the diagonal (`[Bris-a, Cor. 3.2]`)**: if `P` shrinks to points,
`hilbertSchmidtIntegralCLM K` is nuclear, and `K =ᵐ[μ.prod μ] k` is continuous a.e. along the
diagonal, then `x ↦ k (x, x)` is `μ`-integrable. -/
theorem integrable_diag_of_mem_nuclearOperators_of_ae_continuousAt [TopologicalSpace X]
    (hP : P.ShrinksToPoints) {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ))
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    Integrable (fun x ↦ k (x, x)) μ :=
  (P.integrable_diagSmoothening_of_mem_nuclearOperators hK).congr
    (P.diagSmoothening_ae_eq_diag_of_ae_continuousAt hP hk hcont)

/-- **Trace formula for kernels continuous a.e. along the diagonal (`[Bris-a, Cor. 3.2]`)**: if
`P` shrinks to points, `hilbertSchmidtIntegralCLM K` is nuclear, and `K =ᵐ[μ.prod μ] k` is
continuous a.e. along the diagonal, then `(hilbertSchmidtIntegralCLM K).operatorTrace =
∫ x, k (x, x) ∂μ`. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag_of_ae_continuousAt
    [TopologicalSpace X] (hP : P.ShrinksToPoints) {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hK : hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ))
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ := by
  rw [P.operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diagSmoothening hK]
  exact integral_congr_ae (P.diagSmoothening_ae_eq_diag_of_ae_continuousAt hP hk hcont)

end BrislawnTraceFormula

/-! ### Positive nuclear operator characterization (`[Bris-a, Thm. 4.2]`) -/

section PositiveNuclear

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  (P : GeneratingPartition μ)

private theorem inner_indicatorCellLp_hilbertSchmidtIntegralCLM
    (K : Lp 𝕜 2 (μ.prod μ)) (n j : ℕ) :
    ⟪P.indicatorCellLp 𝕜 n j, hilbertSchmidtIntegralCLM K (P.indicatorCellLp 𝕜 n j)⟫_𝕜 =
      ∫ p in P.cell n j ×ˢ P.cell n j, K p ∂(μ.prod μ) := by
  rw [inner_hilbertSchmidtIntegralCLM_right,
    ← integral_indicator ((P.measurableSet_cell n j).prod (P.measurableSet_cell n j))]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (P.indicatorCellLp_coeFn_ae 𝕜 n j),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (P.indicatorCellLp_coeFn_ae 𝕜 n j)]
    with p hp1 hp2
  dsimp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]
  by_cases h1 : p.1 ∈ P.cell n j <;> by_cases h2 : p.2 ∈ P.cell n j <;>
    simp [Set.mem_prod, h1, h2]

/-- The level-`n` diagonal square average equals the quadratic form of `hilbertSchmidtIntegralCLM K`
evaluated on the normalized cell indicator `((μ.real (P.cellAt n x))⁻¹ : 𝕜) • 1_{P.cellAt n x}`. -/
theorem diagAvg_eq_inner_indicatorCellLp (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    P.diagAvg K n x =
      ⟪((μ.real (P.cellAt n x))⁻¹ : 𝕜) • P.indicatorCellLp 𝕜 n (P.cellIdx n x),
        hilbertSchmidtIntegralCLM K
          (((μ.real (P.cellAt n x))⁻¹ : 𝕜) • P.indicatorCellLp 𝕜 n (P.cellIdx n x))⟫_𝕜 := by
  rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal,
    P.inner_indicatorCellLp_hilbertSchmidtIntegralCLM, P.diagAvg_def, P.cellAt_eq,
    RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

private theorem isPositive_eigenvalue_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : H →L[𝕜] H} (hT : T.IsPositive)
    {v : H} {lam : 𝕜} (hv : Module.End.HasEigenvector (T : Module.End 𝕜 H) lam v) :
    lam = (RCLike.re lam : 𝕜) ∧ 0 ≤ RCLike.re lam := by
  have hlam : lam = (RCLike.re lam : 𝕜) :=
    (RCLike.conj_eq_iff_re.1
      (hT.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector hv))).symm
  have hTv : T v = lam • v := hv.apply_eq_smul
  have hpos := hT.re_inner_nonneg_right v
  rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K, hlam, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re] at hpos
  exact ⟨hlam, nonneg_of_mul_nonneg_left hpos (sq_pos_of_pos (norm_pos_iff.2 hv.2))⟩

private theorem sum_eigval_mul_norm_inner_sq_le_re_inner {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : H →L[𝕜] H} (hT : T.IsPositive)
    (e : HilbertBasis ι 𝕜 H) (lam : ι → ℝ)
    (heig : ∀ i, T (e i) = (lam i : 𝕜) • e i) (F : Finset ι) (v : H) :
    ∑ i ∈ F, lam i * ‖⟪e i, v⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪v, T v⟫_𝕜 := by
  let u : H := ∑ i ∈ F, ⟪e i, v⟫_𝕜 • e i
  let w : H := v - u
  have hv_eq : v = u + w := (add_sub_cancel u v).symm
  have hTu : T u = ∑ i ∈ F, ((lam i : 𝕜) * ⟪e i, v⟫_𝕜) • e i := by
    simp only [u, map_sum, map_smul, heig, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  have hw_orth : ∀ i ∈ F, ⟪e i, w⟫_𝕜 = 0 := fun i hi ↦ by
    simp only [w, u, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
    · intro j _ hji
      rw [e.orthonormal.inner_eq_zero hji.symm, mul_zero]
    · intro hnot; exact (hnot hi).elim
  have hinner_w_Tu : ⟪w, T u⟫_𝕜 = 0 := by
    rw [hTu, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm w (e i), hw_orth i hi, map_zero, mul_zero]
  have hinner_u_Tw : ⟪u, T w⟫_𝕜 = 0 := by
    have hsym := hT.isSymmetric u w
    change ⟪T u, w⟫_𝕜 = ⟪u, T w⟫_𝕜 at hsym
    rw [← hsym, ← inner_conj_symm, hinner_w_Tu, map_zero]
  have hinner_u_Tu : ⟪u, T u⟫_𝕜 = ∑ i ∈ F, ((lam i * ‖⟪e i, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [u, hTu, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      simp only [RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_mul, RCLike.ofReal_pow,
        ← RCLike.conj_mul]
      ring
    · intro j _ hji
      rw [e.orthonormal.inner_eq_zero hji, mul_zero]
    · intro hnot; exact (hnot hi).elim
  have hdecomp : ⟪v, T v⟫_𝕜 = ⟪u, T u⟫_𝕜 + ⟪w, T w⟫_𝕜 := by
    conv_lhs => rw [hv_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hinner_u_Tw, hinner_w_Tu,
      add_zero, zero_add]
  have hre : RCLike.re ⟪v, T v⟫_𝕜 = (∑ i ∈ F, lam i * ‖⟪e i, v⟫_𝕜‖ ^ 2) + RCLike.re ⟪w, T w⟫_𝕜 := by
    rw [hdecomp, map_add, hinner_u_Tu, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
  linarith [hT.re_inner_nonneg_right w]

/-- **Converse of Brislawn's positive nuclearity criterion (`[Bris-a, Thm. 4.2]`)**: if
`T = hilbertSchmidtIntegralCLM K` is positive and `P.diagAvg K n` converges `μ`-almost everywhere
to a `μ`-integrable function `g`, then `T` is nuclear. -/
theorem mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable
    {K : Lp 𝕜 2 (μ.prod μ)} (hpos : (hilbertSchmidtIntegralCLM K).IsPositive)
    {g : X → 𝕜} (htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 (g x)))
    (hg : Integrable g μ) :
    hilbertSchmidtIntegralCLM K ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) := by
  set T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := hilbertSchmidtIntegralCLM K
  have hTc : IsCompactOperator T := isCompactOperator_hilbertSchmidtIntegralCLM K
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTc hpos.isSymmetric
  have hTe (i : s) : T (e i) = (RCLike.re (nu i) : 𝕜) • e i := by
    have hv := (isPositive_eigenvalue_nonneg hpos (hev i)).1
    have happly : T (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
    rwa [hv] at happly
  have horth : Pairwise fun i j ↦ ⟪T (e i), T (e j)⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only
    rw [hTe i, hTe j, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hij,
      mul_zero, mul_zero]
  have hnorm_eq (i : s) : ‖T (e i)‖ = RCLike.re (nu i) := by
    rw [hTe i, norm_smul, RCLike.norm_ofReal, e.orthonormal.1 i, mul_one,
      abs_of_nonneg (isPositive_eigenvalue_nonneg hpos (hev i)).2]
  have hnull : Tendsto (fun i : s ↦ RCLike.re (nu i)) cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using e.orthonormal.tendsto_norm_apply_cofinite hTc
  have hsing_fun : (fun n : ℕ ↦ (T.singularValue n : ℝ)) =
      TauCeti.decreasingRearrangement (fun i : s ↦ RCLike.re (nu i)) :=
    funext fun n ↦ by simpa only [hnorm_eq] using e.singularValue_eq_decreasingRearrangement horth n
  rw [TauCeti.mem_nuclearOperators_iff_summable_singularValue, ← NNReal.summable_coe, hsing_fun,
    TauCeti.summable_decreasingRearrangement_iff
      (fun i ↦ (isPositive_eigenvalue_nonneg hpos (hev i)).2) hnull]
  refine summable_of_sum_le (fun i ↦ (isPositive_eigenvalue_nonneg hpos (hev i)).2)
    (c := ∫ x, ‖g x‖ ∂μ) fun F ↦ ?_
  have hcell_all : ∀ᵐ x ∂μ, ∀ i ∈ F,
      Tendsto (fun n ↦ P.cellAvg (e i) n x) atTop (𝓝 ((e i : X → 𝕜) x)) :=
    (ae_ball_iff F.countable_toSet).2 fun i _ ↦ P.ae_tendsto_cellAvg_of_memLp (e i)
  have hpt_le : ∀ᵐ x ∂μ, ∑ i ∈ F, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2 ≤ ‖g x‖ := by
    filter_upwards [htend, hcell_all] with x htx hcx
    have hstep : ∀ n, ∑ i ∈ F, RCLike.re (nu i) * ‖P.cellAvg (e i) n x‖ ^ 2 ≤
        RCLike.re (P.diagAvg K n x) := fun n ↦ by
      let v : Lp 𝕜 2 μ :=
        ((μ.real (P.cellAt n x))⁻¹ : 𝕜) • P.indicatorCellLp 𝕜 n (P.cellIdx n x)
      have h1 := sum_eigval_mul_norm_inner_sq_le_re_inner hpos e (fun i ↦ RCLike.re (nu i))
        hTe F v
      rw [← P.diagAvg_eq_inner_indicatorCellLp K n x] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
      congr 2
      rw [norm_inner_symm]
      dsimp only [v]
      rw [inner_smul_left, map_inv₀, RCLike.conj_ofReal, P.inner_indicatorCellLp, P.cellAvg_def,
        P.cellAt_eq, RCLike.real_smul_eq_coe_mul]
      push_cast; rfl
    have hlim_lhs : Tendsto (fun n ↦ ∑ i ∈ F, RCLike.re (nu i) * ‖P.cellAvg (e i) n x‖ ^ 2)
        atTop (𝓝 (∑ i ∈ F, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2)) := by
      have hall : ∀ G : Finset s,
          (∀ i ∈ G, Tendsto (fun n ↦ P.cellAvg (e i) n x) atTop (𝓝 ((e i : X → 𝕜) x))) →
          Tendsto (fun n ↦ ∑ i ∈ G, RCLike.re (nu i) * ‖P.cellAvg (e i) n x‖ ^ 2)
            atTop (𝓝 (∑ i ∈ G, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2)) := fun G ↦ by
        classical
        induction G using Finset.induction_on with
        | empty => intro _; simp
        | insert a G ha ih =>
          intro hG
          simp only [Finset.sum_insert ha]
          have h1 := ((hG a (Finset.mem_insert_self a G)).norm.pow 2).const_mul (RCLike.re (nu a))
          have h2 := ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
          exact h1.add h2
      exact hall F hcx
    have hlim_rhs : Tendsto (fun n ↦ RCLike.re (P.diagAvg K n x)) atTop (𝓝 (RCLike.re (g x))) :=
      RCLike.continuous_re.continuousAt.tendsto.comp htx
    exact (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hstep)).trans
      (RCLike.re_le_norm _)
  have hint_ei : ∀ i : s,
      Integrable (fun x ↦ RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) μ ∧
        ∫ x, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2 ∂μ = RCLike.re (nu i) := fun i ↦ by
    have hsq : Integrable (fun x ↦ ‖(e i : X → 𝕜) x‖ ^ 2) μ := (Lp.memLp (e i)).norm.integrable_sq
    have hnorm1 : ∫ x, ‖(e i : X → 𝕜) x‖ ^ 2 ∂μ = 1 := by
      have h := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def (e i) (e i))
      rw [inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, ← RCLike.reCLM_apply (K := 𝕜),
        ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner _ _)] at h
      rw [h]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.reCLM_apply, inner_self_eq_norm_sq]
    refine ⟨hsq.const_mul _, ?_⟩
    rw [integral_const_mul, hnorm1, mul_one]
  have hsum_int : Integrable (fun x ↦ ∑ i ∈ F, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) μ ∧
      ∫ x, (∑ i ∈ F, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) ∂μ = ∑ i ∈ F, RCLike.re (nu i) := by
    have hall : ∀ G : Finset s,
        Integrable (fun x ↦ ∑ i ∈ G, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) μ ∧
          ∫ x, (∑ i ∈ G, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) ∂μ =
            ∑ i ∈ G, RCLike.re (nu i) := fun G ↦ by
      classical
      induction G using Finset.induction_on with
      | empty => simp
      | insert a G ha ih =>
        have hfn : (fun x ↦ ∑ i ∈ insert a G, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2) =
            fun x ↦ RCLike.re (nu a) * ‖(e a : X → 𝕜) x‖ ^ 2 +
              ∑ i ∈ G, RCLike.re (nu i) * ‖(e i : X → 𝕜) x‖ ^ 2 := by
          ext x; exact Finset.sum_insert ha
        rw [hfn, Finset.sum_insert ha]
        refine ⟨(hint_ei a).1.add ih.1, ?_⟩
        rw [integral_add (hint_ei a).1 ih.1, (hint_ei a).2, ih.2]
    exact hall F
  rw [← hsum_int.2]
  exact integral_mono_ae hsum_int.1 hg.norm hpt_le

/-- **Characterization of positive nuclear integral operators (`[Bris-a, Thm. 4.2]`)**: for a
positive Hilbert–Schmidt integral operator `T = hilbertSchmidtIntegralCLM K`, `T` is nuclear if
and only if `P.diagAvg K n` converges `μ`-almost everywhere to `P.diagSmoothening K` and
`P.diagSmoothening K` is `μ`-integrable. -/
theorem mem_nuclearOperators_iff_ae_tendsto_and_integrable_diagSmoothening_of_isPositive
    {K : Lp 𝕜 2 (μ.prod μ)} (hpos : (hilbertSchmidtIntegralCLM K).IsPositive) :
    hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ↔
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 (P.diagSmoothening K x))) ∧
        Integrable (P.diagSmoothening K) μ :=
  ⟨fun hK ↦ ⟨P.ae_tendsto_diagAvg_of_mem_nuclearOperators hK,
      P.integrable_diagSmoothening_of_mem_nuclearOperators hK⟩,
   fun ⟨htend, hint⟩ ↦
      P.mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable hpos htend hint⟩

/-- **Existential form of Brislawn's positive nuclearity criterion (`[Bris-a, Thm. 4.2]`)**: a
positive Hilbert–Schmidt integral operator `hilbertSchmidtIntegralCLM K` is nuclear if and only if
`P.diagAvg K n` converges `μ`-almost everywhere to some `μ`-integrable function. -/
theorem mem_nuclearOperators_iff_exists_ae_tendsto_integrable_diagAvg_of_isPositive
    {K : Lp 𝕜 2 (μ.prod μ)} (hpos : (hilbertSchmidtIntegralCLM K).IsPositive) :
    hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ↔
      ∃ g : X → 𝕜,
        (∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 (g x))) ∧ Integrable g μ :=
  ⟨fun hK ↦ ⟨P.diagSmoothening K, P.ae_tendsto_diagAvg_of_mem_nuclearOperators hK,
      P.integrable_diagSmoothening_of_mem_nuclearOperators hK⟩,
   fun ⟨_, htend, hint⟩ ↦
      P.mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable hpos htend hint⟩

/-- **Positive nuclearity criterion for kernels continuous a.e. along the diagonal**: if `P`
shrinks to points, `hilbertSchmidtIntegralCLM K` is positive, and `K =ᵐ[μ.prod μ] k` is continuous
a.e. along the diagonal, then `hilbertSchmidtIntegralCLM K` is nuclear if and only if
`x ↦ k (x, x)` is `μ`-integrable. -/
theorem mem_nuclearOperators_iff_integrable_diag_of_isPositive_of_ae_continuousAt
    [TopologicalSpace X] (hP : P.ShrinksToPoints) {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hpos : (hilbertSchmidtIntegralCLM K).IsPositive)
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ↔
      Integrable (fun x ↦ k (x, x)) μ :=
  ⟨fun hK ↦ P.integrable_diag_of_mem_nuclearOperators_of_ae_continuousAt hP hK hk hcont,
   fun hint ↦ P.mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable hpos
      (P.ae_tendsto_diagAvg_of_ae_continuousAt_diag hP hk hcont) hint⟩

end PositiveNuclear

end GeneratingPartition

end MeasureTheory
