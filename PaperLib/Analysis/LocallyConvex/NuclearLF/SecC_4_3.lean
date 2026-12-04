module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.CompactHull
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.IntegrabilityCriteria
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.MeanValue
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.Specializations

/-!
# Integrability Criteria and Permanence Properties for Pettis Integration

This canonical module assembles the theory of Pettis integration of vector-valued functions
against finite complex Radon measures on locally compact Hausdorff spaces into Hausdorff locally
convex complex topological vector spaces (Section C.4.3).

## Contents

1. **Weak algebraic bidual, bipolar theorem, and Vector-Valued Mean-Value Theorem**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.MeanValue`):
   * `MeasureTheory.AlgebraicBidualWeak`, `MeasureTheory.evalAlgebraicDual`,
     `MeasureTheory.doubleTransposeWeak`, `MeasureTheory.algebraicBipolar`,
     `MeasureTheory.bipolar_algebraicBidualWeak_eq_closedAbsConvexHull`.
   * `MeasureTheory.IsWeaklyIntegrableComplex`, `MeasureTheory.algWeakIntegral`,
     `MeasureTheory.IsPettisIntegrableComplex`, `MeasureTheory.pettisIntegralComplex`.
   * `MeasureTheory.algWeakIntegral_mem_smul_closedAbsConvexHull` (Mean-Value Theorem,
     Lemma C.4.3.1), `MeasureTheory.algWeakIntegral_mem_smul_closedAbsConvexHull_of_nonempty`,
     and `MeasureTheory.algWeakIntegral_mem_closure_convexHull_of_isProbabilityMeasure`.

2. **Compact-space hull characterization via Radon measures and compact-hull criteria**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.CompactHull`):
   * `MeasureTheory.range_algWeakIntegral_isProbabilityMeasure_eq_closure_convexHull` and
     `MeasureTheory.isCompact_closure_convexHull_evalAlgebraicDual_range` (Theorem C.4.3.2(1)).
   * `MeasureTheory.range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull`,
     `MeasureTheory.range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull_of_nonempty`, and
     `MeasureTheory.isCompact_closedAbsConvexHull_evalAlgebraicDual_range` (Theorem C.4.3.2(2)).
   * `MeasureTheory.isCompact_closure_convexHull_of_isCompact_quasiComplete`,
     `MeasureTheory.isCompact_closedAbsConvexHull_complex_of_isCompact_quasiComplete`,
     `MeasureTheory.isPettisIntegrableComplex_of_isCompact_weakSpace_closedAbsConvexHull`,
     `MeasureTheory.isPettisIntegrableComplex_of_isCompact_closedAbsConvexHull`,
     `MeasureTheory.isPettisIntegrableComplex_of_isCompact_weakSpace_closure_convexHull`, and
     `MeasureTheory.isPettisIntegrableComplex_of_continuous_compact`.

3. **Seminorm bounds, Radon integrability criteria, permanence properties, and uniform convergence**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.IntegrabilityCriteria`):
   * `MeasureTheory.seminorm_pettisIntegralComplex_le` and
     `MeasureTheory.seminorm_pettisIntegralComplex_le_const` (Lemma C.4.3.9).
   * `MeasureTheory.isPettisIntegrableComplex_restrict_of_isCompact`,
     `MeasureTheory.isPettisIntegrableComplex_of_continuous_seminorm_integrable`
     (Theorem C.4.3.5), `MeasureTheory.isPettisIntegrableComplex_of_continuous_bdd`, and
     `MeasureTheory.isPettisIntegrableComplex_of_continuous_hasCompactSupport`.
   * Linearity in integrand and measure, commutation with continuous linear maps, finite
     additivity on disjoint measurable sets, pushforward / change of variables
     (`MeasureTheory.pettisIntegralComplex_map`), and density multiplication
     (`MeasureTheory.pettisIntegralComplex_smul_fun_eq_withDensity`).
   * `MeasureTheory.tendsto_pettisIntegralComplex_of_tendstoUniformly`,
     `MeasureTheory.tendsto_pettisIntegralComplex_atTop_of_tendstoUniformly`, and
     `MeasureTheory.tendsto_pettisIntegralComplex_of_tendstoUniformly_uniformSpace`
     (Lemma C.4.3.12).

4. **Quasi-completeness of `B_SOT(H)`, Bochner bridge, and Hilbert/operator specializations**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.Specializations`):
   * `PointwiseConvergenceCLM.instQuasiCompleteSpace` (Remark C.4.3.13 via Banach–Steinhaus).
   * `MeasureTheory.isPettisIntegrableComplex_of_integrable_banach`,
     `MeasureTheory.pettisIntegralComplex_eq_bochner_rnDeriv`, and
     `MeasureTheory.pettisIntegralComplex_eq_bochner_of_positiveMeasure`.
   * `MeasureTheory.isPettisIntegrableComplex_hilbert_of_continuous_norm_integrable`,
     `MeasureTheory.isPettisIntegrableComplex_opNorm_of_continuous_norm_integrable`,
     `MeasureTheory.isPettisIntegrableComplex_sot_of_continuous_pointwise_integrable`,
     `MeasureTheory.isPettisIntegrableComplex_sot_of_continuous_bdd`,
     `MeasureTheory.apply_pettisIntegralComplex_sot`,
     `MeasureTheory.norm_apply_pettisIntegralComplex_sot_le`,
     `MeasureTheory.tendsto_pettisIntegralComplex_sot_of_tendstoUniformly`, and
     `MeasureTheory.example_sot_pettisIntegral_euclidean`.
-/

@[expose] public section

namespace MeasureTheory

/-! ### Top-Level Combined Corollary for Compact Hausdorff Domains -/

/-- Combined compact-domain Pettis integrability and seminorm estimate on a quasi-complete
Hausdorff locally convex complex TVS (assembling Theorems C.4.3.5 and Lemma C.4.3.9). -/
theorem isPettisIntegrableComplex_and_seminorm_le_of_continuous_compact
    {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T1Space E] [QuasiCompleteSpace ℂ E]
    {f : X → E} (hf : Continuous f) (μ : ComplexMeasure X) :
    IsPettisIntegrableComplex f μ ∧
      ∀ (ν : Seminorm ℂ E), Continuous ν →
        ν (pettisIntegralComplex f μ) ≤ ∫ x, ν (f x) ∂μ.variation := by
  have hpettis := isPettisIntegrableComplex_of_continuous_compact hf μ
  refine ⟨hpettis, fun ν hν ↦ ?_⟩
  have hνf : Integrable (fun x ↦ ν (f x)) μ.variation :=
    (⟨fun x ↦ ν (f x), hν.comp hf⟩ : C(X, ℝ)).integrable μ.variation
  exact seminorm_pettisIntegralComplex_le hpettis ν hν hνf

end MeasureTheory
