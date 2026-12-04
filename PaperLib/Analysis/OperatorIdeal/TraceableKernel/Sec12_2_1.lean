module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.BruhatFunction
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.FundamentalDomain
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.OrbitQuotientMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Bruhat Indentation Functions, Orbit Quotient Radon Measures, and Topological Fundamental Domains

Canonical entry module for kernel-indentation instruments on locally compact groups and proper group
actions, re-exporting three cohesive submodules together with L2 isometric lifting, operator-ideal
conjugation invariance, quotient Haar measure bridges, and concrete non-vacuity witnesses:

- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.BruhatFunction`: Bourbaki's
  proper-orbit-support predicate `ProperSMul.HasProperOrbitSupport`, orbit integrals
  `ProperSMul.orbitIntegral` and their continuity and descent to `C_c(X / G, ℝ)`, Bruhat functions
  `ProperSMul.IsBruhatFunction` and general existence `ProperSMul.exists_isBruhatFunction`,
  product-kernel indentation `ProperSMul.liftKernel` and double orbit recovery
  `ProperSMul.IsBruhatFunction.integral_integral_liftKernel`, and closed-subgroup specializations
  `QuotientGroup.exists_bruhatFunction_real` and `QuotientGroup.exists_bruhatFunction_complex` on
  `G ⧸ H` for locally compact Hausdorff σ-compact abelian groups.
- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.OrbitQuotientMeasure`: second
  countability of open orbit quotients `ProperSMul.secondCountableTopology_quotient`,
  σ-compactness of proper acting groups `ProperSMul.sigmaCompactSpace_of_nonempty`, existence and
  uniqueness of the induced quotient Radon measure `ProperSMul.existsUnique_isQuotientRadonMeasure`
  (`ProperSMul.orbitQuotientRadonMeasure`, `ProperSMul.IsQuotientRadonMeasure`) with real and
  complex unfolding formulas, counting-measure Haar/inversion instances, and arithmetic
  specializations to principal ideles `Fˣ ↷ 𝕀_F` and `S`-units `𝒪_{F,S}ˣ ↷ 𝕀_{F,S}` of a number
  field `F`.
- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_1.FundamentalDomain`: topological
  fundamental domains `MeasureTheory.IsTopologicalFundamentalDomain` and
  `MeasureTheory.IsAddTopologicalFundamentalDomain`, the canonical interior homeomorphism
  `MeasureTheory.IsTopologicalFundamentalDomain.interiorHomeomorph` onto an open full-measure
  subset of `X / G`, countable discrete-group unfolding formulas against `((μX.restrict D).map π)`,
  and the concrete non-degenerate witness `[0, 1] ⊆ ℝ` under integer translations.

In addition, this module proves:
- `ProperSMul.IsBruhatFunction.integral_mul_comp_quotient` and its complex and diagonal-trace
  (`sqrt u₀`) variants, expressing quotient integrals and diagonal integrals of indented kernels
  directly against `ProperSMul.orbitQuotientRadonMeasure`.
- `ProperSMul.IsBruhatFunction.orbitQuotientRadonMeasure_eq_map_withDensity` and the resulting
  Lebesgue and Bochner unfolding identities `lintegral_ofReal_mul_comp_quotient`,
  `integrable_smul_comp_quotient`, `integral_smul_comp_quotient`, and
  `integral_mul_comp_quotient_of_integrable`.
- `ProperSMul.IsBruhatFunction.memLp_sqrt_mul_comp_quotient` and the canonical linear isometry
  `ProperSMul.IsBruhatFunction.liftL2 : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μX` (`f ↦ √u₀ · (f ∘ π)`),
  preserving Hilbert–Schmidt norms (`hilbertSchmidtNorm_conj_liftL2`) and nuclear gauges
  (`nuclearENorm_conj_liftL2`), as well as product L2 norms (`integral_norm_sq_sqrt_liftKernel`)
  and kernel intertwining (`integral_sqrt_liftKernel_mul_sqrt_comp`).
- `MeasureTheory.IsFundamentalDomain.isFiniteMeasureOnCompacts_map_restrict` and
  `MeasureTheory.IsFundamentalDomain.orbitQuotientRadonMeasure_eq_map_restrict`, together with
  the quotient Haar measure bridge `QuotientGroup.isHaarMeasure_map_orbitQuotientRadonMeasure`,
  the fundamental-domain preimage bridge
  `QuotientGroup.quotientMeasureEqMeasurePreimage_orbitQuotientRadonMeasure`, and the
  multiplicative witness `MeasureTheory.orbitQuotientRadonMeasure_Icc_zpowers_multiplicative_real`.

## Main declarations

- `ProperSMul.HasProperOrbitSupport`, `ProperSMul.orbitIntegral`,
  `ProperSMul.continuous_orbitIntegral`, `ProperSMul.IsBruhatFunction`,
  `ProperSMul.exists_isBruhatFunction`, `ProperSMul.liftKernel`,
  `ProperSMul.IsBruhatFunction.integral_integral_liftKernel`.
- `QuotientGroup.orbitQuotientHomeomorph`, `QuotientGroup.exists_bruhatFunction_real`,
  `QuotientGroup.exists_bruhatFunction_complex`,
  `QuotientGroup.isHaarMeasure_map_orbitQuotientRadonMeasure`,
  `QuotientGroup.quotientMeasureEqMeasurePreimage_orbitQuotientRadonMeasure`.
- `ProperSMul.secondCountableTopology_quotient`, `ProperSMul.sigmaCompactSpace_of_nonempty`,
  `ProperSMul.rightOrbitIntegral`, `ProperSMul.IsQuotientRadonMeasure`,
  `ProperSMul.orbitQuotientRadonMeasure`, `ProperSMul.existsUnique_isQuotientRadonMeasure`,
  `ProperSMul.integral_orbitQuotientRadonMeasure_out`,
  `ProperSMul.integral_orbitQuotientRadonMeasure_complex_out`.
- `ProperSMul.IsBruhatFunction.integral_mul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.integral_mul_comp_quotient_complex`,
  `ProperSMul.IsBruhatFunction.integral_sqrt_liftKernel_diag`,
  `ProperSMul.IsBruhatFunction.orbitQuotientRadonMeasure_eq_map_withDensity`,
  `ProperSMul.IsBruhatFunction.lintegral_ofReal_mul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.integrable_smul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.integral_smul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.integral_mul_comp_quotient_of_integrable`,
  `ProperSMul.IsBruhatFunction.memLp_sqrt_mul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.liftL2`, `ProperSMul.IsBruhatFunction.liftL2_apply`,
  `ProperSMul.IsBruhatFunction.coeFn_liftL2`,
  `ProperSMul.IsBruhatFunction.liftL2_adjoint_comp_liftL2`,
  `ProperSMul.IsBruhatFunction.hilbertSchmidtNorm_conj_liftL2`,
  `ProperSMul.IsBruhatFunction.nuclearENorm_conj_liftL2`,
  `ProperSMul.IsBruhatFunction.integral_norm_sq_sqrt_liftKernel`,
  `ProperSMul.IsBruhatFunction.integral_sqrt_liftKernel_mul_sqrt_comp`.
- `MeasureTheory.IsTopologicalFundamentalDomain`,
  `MeasureTheory.IsAddTopologicalFundamentalDomain`,
  `MeasureTheory.IsTopologicalFundamentalDomain.toIsFundamentalDomain`,
  `MeasureTheory.IsTopologicalFundamentalDomain.interiorHomeomorph`,
  `MeasureTheory.IsTopologicalFundamentalDomain.lintegral_eq_lintegral_count_orbit`,
  `MeasureTheory.IsFundamentalDomain.integral_eq_integral_count_orbit`,
  `MeasureTheory.isAddTopologicalFundamentalDomain_Icc_zmultiples_real`.
- `MeasureTheory.Measure.isHaarMeasure_count`, `MeasureTheory.Measure.isInvInvariant_count`,
  `MeasureTheory.IsFundamentalDomain.isFiniteMeasureOnCompacts_map_restrict`,
  `MeasureTheory.IsFundamentalDomain.orbitQuotientRadonMeasure_eq_map_restrict`,
  `MeasureTheory.discreteTopology_zpowers_multiplicative_real`,
  `MeasureTheory.properSMul_zpowers_multiplicative_real`,
  `MeasureTheory.isFiniteMeasureOnCompacts_map_ofAdd_volume`,
  `MeasureTheory.orbitQuotientRadonMeasure_Icc_zpowers_multiplicative_real`.
- `NumberField.IdeleGroup.sigmaCompactSpace`, `NumberField.secondCountableTopology_sIntegralUnits`,
  `NumberField.secondCountableTopology_finiteIdeles`,
  `NumberField.IdeleGroup.secondCountableTopology`,
  `NumberField.IdeleClassGroup.secondCountableTopology`,
  `NumberField.IdeleGroup.countable_principalSubgroup`,
  `NumberField.IdeleGroup.discreteTopology_principalSubgroup`,
  `NumberField.IdeleGroup.properSMul_principalSubgroup`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_principalSubgroup`,
  `NumberField.IdeleGroup.isOpen_sIdeles`, `NumberField.IdeleGroup.isClosed_sIdeles`,
  `NumberField.IdeleGroup.locallyCompactSpace_sIdeles`,
  `NumberField.IdeleGroup.sigmaCompactSpace_sIdeles`,
  `NumberField.IdeleGroup.secondCountableTopology_sIdeles`,
  `NumberField.IdeleGroup.sUnitsSubgroup`, `NumberField.IdeleGroup.countable_sUnitsSubgroup`,
  `NumberField.IdeleGroup.secondCountableTopology_sIdeles_quotient`,
  `NumberField.IdeleGroup.isClosed_sUnitsSubgroup`,
  `NumberField.IdeleGroup.discreteTopology_sUnitsSubgroup`,
  `NumberField.IdeleGroup.properSMul_sUnitsSubgroup`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_sUnitsSubgroup`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_rat`,
  `NumberField.IdeleGroup.existsUnique_isQuotientRadonMeasure_rat`,
  `NumberField.IdeleGroup.exists_isBruhatFunction_sIdeles_rat`,
  `NumberField.IdeleGroup.existsUnique_isQuotientRadonMeasure_sIdeles_rat`.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace ProperSMul

section BruhatQuotientBridge

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Integrating a real compactly supported function `φ ∈ C_c(X / G, ℝ)` pulled back to `X` and
indented by a Bruhat function `u₀` against `μX` recovers the quotient integral of `φ` against
`orbitQuotientRadonMeasure G μX μG` whenever `μG` is inversion-invariant. -/
theorem IsBruhatFunction.integral_mul_comp_quotient
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (φ : C_c(Quotient (MulAction.orbitRel G X), ℝ)) :
    ∫ x : X, u₀ x * φ (Quotient.mk (MulAction.orbitRel G X) x) ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), φ q ∂(orbitQuotientRadonMeasure G μX μG) := by
  have hbase := integral_orbitQuotientRadonMeasure_out μX μG (hu₀.liftCompactlySupported φ)
  change ∫ x : X, (hu₀.liftCompactlySupported φ) x ∂μX = _
  rw [hbase]
  congr 1 with q
  have hinv := rightOrbitIntegral_eq_orbitIntegral μG (hu₀.liftCompactlySupported φ : X → ℝ) q.out
  rw [rightOrbitIntegral_def, orbitIntegral_def] at hinv
  rw [hinv]
  have hrec := (hu₀.orbitIntegral_smul_comp_quotient (φ : Quotient (MulAction.orbitRel G X) → ℝ)
    q.out).2
  simpa only [IsBruhatFunction.liftCompactlySupported_apply, smul_eq_mul, Quotient.out_eq] using
    hrec

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Complex-valued Bruhat indentation integration identity against `orbitQuotientRadonMeasure`. -/
theorem IsBruhatFunction.integral_mul_comp_quotient_complex
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (φ : C_c(Quotient (MulAction.orbitRel G X), ℂ)) :
    ∫ x : X, (u₀ x : ℂ) * φ (Quotient.mk (MulAction.orbitRel G X) x) ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), φ q ∂(orbitQuotientRadonMeasure G μX μG) := by
  let ψ : C_c(X, ℂ) :=
    { toFun := fun x ↦ (u₀ x : ℂ) * φ (Quotient.mk (MulAction.orbitRel G X) x)
      continuous_toFun :=
        (Complex.continuous_ofReal.comp hu₀.continuous).mul (φ.continuous.comp continuous_quot_mk)
      hasCompactSupport' :=
        hu₀.hasProperOrbitSupport.comp_ofReal.hasCompactSupport_mul_comp_quotient
          φ.hasCompactSupport }
  have hbase := integral_orbitQuotientRadonMeasure_complex_out μX μG ψ
  change ∫ x : X, ψ x ∂μX = _
  rw [hbase]
  congr 1 with q
  have hinv := rightOrbitIntegral_eq_orbitIntegral μG (ψ : X → ℂ) q.out
  rw [rightOrbitIntegral_def, orbitIntegral_def] at hinv
  rw [hinv]
  have hrec := (hu₀.orbitIntegral_mul_comp_quotient_complex
    (φ : Quotient (MulAction.orbitRel G X) → ℂ) q.out).2
  simpa only [ψ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    Quotient.out_eq] using hrec

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Diagonal trace-preservation for square-root Bruhat indentation: if a kernel `k` on
`(X / G) × (X / G)` is lifted via `K(x, y) = √(u₀(x)) √(u₀(y)) k(π(x), π(y))` and its diagonal
`q ↦ k q q` is compactly supported and continuous, then `∫ x, K(x, x) ∂μX = ∫ q, k(q, q) ∂μ`. -/
theorem IsBruhatFunction.integral_sqrt_liftKernel_diag
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk_cont : Continuous (fun q ↦ k q q)) (hk_supp : HasCompactSupport (fun q ↦ k q q)) :
    ∫ x : X, liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k x x ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), k q q ∂(orbitQuotientRadonMeasure G μX μG) := by
  let diag : C_c(Quotient (MulAction.orbitRel G X), ℂ) := ⟨⟨fun q ↦ k q q, hk_cont⟩, hk_supp⟩
  have hdiag : (fun x : X ↦ liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k x x) =
      fun x : X ↦ (u₀ x : ℂ) * diag (Quotient.mk (MulAction.orbitRel G X) x) := by
    ext x
    simp only [liftKernel_apply, diag, CompactlySupportedContinuousMap.coe_mk,
      ContinuousMap.coe_mk, ← Complex.ofReal_mul, Real.mul_self_sqrt (hu₀.nonneg x)]
  rw [hdiag]
  exact hu₀.integral_mul_comp_quotient_complex μX diag

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The quotient Radon measure `orbitQuotientRadonMeasure G μX μG` coincides with the pushforward
along `π : X → X / G` of `μX` weighted by any Bruhat function `u₀`. -/
theorem IsBruhatFunction.orbitQuotientRadonMeasure_eq_map_withDensity
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀) :
    orbitQuotientRadonMeasure G μX μG =
      (μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map
        (Quotient.mk (MulAction.orbitRel G X)) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  let ν : Measure Q := (μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map π
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hQsc : SecondCountableTopology Q := ProperSMul.secondCountableTopology_quotient
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    let _ := hQlc
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨φ₀, hφ1, hφsupp, -, hφIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
    let φ : C_c(Q, ℝ) := ⟨φ₀, hφsupp⟩
    let ψ : C_c(X, ℝ) := hu₀.liftCompactlySupported φ
    have hψ_nonneg : ∀ x : X, 0 ≤ ψ x := fun x ↦ mul_nonneg (hu₀.nonneg x) (hφIcc (π x)).1
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    rw [Measure.map_apply hπ_meas hK_meas, withDensity_apply _ (hK_meas.preimage hπ_meas)]
    have hle : ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (u₀ x) ∂μX ≤
        ∫⁻ x : X, ENNReal.ofReal (ψ x) ∂μX := by
      calc
        ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (u₀ x) ∂μX
            = ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (ψ x) ∂μX := by
              refine setLIntegral_congr_fun (hK_meas.preimage hπ_meas) fun x hx ↦ ?_
              have h1 : φ ⟦x⟧ = 1 := hφ1 hx
              simp only [ψ, IsBruhatFunction.liftCompactlySupported_apply, h1, mul_one]
        _ ≤ ∫⁻ x : X, ENNReal.ofReal (ψ x) ∂μX := setLIntegral_le_lintegral _ _
    refine lt_of_le_of_lt hle ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ψ.integrable (Eventually.of_forall hψ_nonneg)]
    exact ENNReal.ofReal_lt_top
  let _ := hQlc; let _ := hQsc; let _ := hν_fin
  have hμ_reg : (orbitQuotientRadonMeasure G μX μG).Regular :=
    (isQuotientRadonMeasure_orbitQuotientRadonMeasure G μX μG).regular
  have hν_reg : ν.Regular := inferInstance
  let _ := hμ_reg; let _ := hν_reg
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  rw [← hu₀.integral_mul_comp_quotient μX φ]
  have hφ_cont : Continuous (φ : Q → ℝ) := φ.continuous
  change _ = ∫ q : Q, (φ : Q → ℝ) q ∂((μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map π)
  rw [integral_map hπ_meas.aemeasurable hφ_cont.aestronglyMeasurable]
  let u₀NN : X → ℝ≥0 := fun x ↦ Real.toNNReal (u₀ x)
  have hu₀NN_meas : Measurable u₀NN := continuous_real_toNNReal.comp hu₀.continuous |>.measurable
  have hdens : (fun x : X ↦ ENNReal.ofReal (u₀ x)) = fun x : X ↦ (u₀NN x : ℝ≥0∞) := rfl
  rw [hdens, integral_withDensity_eq_integral_smul hu₀NN_meas (fun x ↦ φ (π x))]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
  simp only [NNReal.smul_def, smul_eq_mul, u₀NN, Real.coe_toNNReal (u₀ x) (hu₀.nonneg x), π]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Lebesgue integral unfolding against `orbitQuotientRadonMeasure`: for any `AEMeasurable`
function `f : X / G → ℝ≥0∞`, integrating `ENNReal.ofReal (u₀ x) * f (π x)` against `μX`
recovers `∫⁻ q, f q ∂(orbitQuotientRadonMeasure G μX μG)`. -/
theorem IsBruhatFunction.lintegral_ofReal_mul_comp_quotient
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {f : Quotient (MulAction.orbitRel G X) → ℝ≥0∞}
    (hf : AEMeasurable f (orbitQuotientRadonMeasure G μX μG)) :
    ∫⁻ x : X, ENNReal.ofReal (u₀ x) * f (Quotient.mk (MulAction.orbitRel G X) x) ∂μX =
      ∫⁻ q : Quotient (MulAction.orbitRel G X), f q ∂(orbitQuotientRadonMeasure G μX μG) := by
  have hπ_cont : Continuous (Quotient.mk (MulAction.orbitRel G X)) := continuous_quot_mk
  have hπ_ae : ∀ {ν : Measure X}, AEMeasurable (Quotient.mk (MulAction.orbitRel G X)) ν :=
    fun {_} ↦ hπ_cont.measurable.aemeasurable
  have heq := hu₀.orbitQuotientRadonMeasure_eq_map_withDensity μX
  have hf' : AEMeasurable f ((μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map
      (Quotient.mk (MulAction.orbitRel G X))) := heq ▸ hf
  rw [heq, lintegral_map' hf' hπ_ae]
  exact (lintegral_withDensity_eq_lintegral_mul₀'
    (ENNReal.continuous_ofReal.comp hu₀.continuous).measurable.aemeasurable
    (hf'.comp_aemeasurable hπ_ae)).symm

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- If `f : X / G → E` is integrable against `orbitQuotientRadonMeasure G μX μG`, then its Bruhat
lift `x ↦ u₀ x • f (π x)` is `μX`-integrable. -/
theorem IsBruhatFunction.integrable_smul_comp_quotient
    {G X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {f : Quotient (MulAction.orbitRel G X) → E}
    (hf : Integrable f (orbitQuotientRadonMeasure G μX μG)) :
    Integrable (fun x : X ↦ u₀ x • f (Quotient.mk (MulAction.orbitRel G X) x)) μX := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  have heq := hu₀.orbitQuotientRadonMeasure_eq_map_withDensity μX
  have hf' : Integrable f ((μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map π) := heq ▸ hf
  have hcomp : Integrable (fun x : X ↦ f (π x))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))) :=
    (integrable_map_measure hf'.aestronglyMeasurable hπ_meas.aemeasurable).mp hf'
  let u₀NN : X → ℝ≥0 := fun x ↦ Real.toNNReal (u₀ x)
  have hu₀NN_meas : Measurable u₀NN := continuous_real_toNNReal.comp hu₀.continuous |>.measurable
  have hdens : (fun x : X ↦ ENNReal.ofReal (u₀ x)) = fun x : X ↦ (u₀NN x : ℝ≥0∞) := rfl
  rw [hdens] at hcomp
  have hsmul := (integrable_withDensity_iff_integrable_smul hu₀NN_meas).mp hcomp
  refine hsmul.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [NNReal.smul_def, u₀NN, Real.coe_toNNReal (u₀ x) (hu₀.nonneg x), π]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Bochner integral unfolding against `orbitQuotientRadonMeasure`: for any integrable function
`f : X / G → E` into a real normed space `E`, `∫ x, u₀ x • f (π x) ∂μX = ∫ q, f q ∂μ`. -/
theorem IsBruhatFunction.integral_smul_comp_quotient
    {G X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {f : Quotient (MulAction.orbitRel G X) → E}
    (hf : Integrable f (orbitQuotientRadonMeasure G μX μG)) :
    ∫ x : X, u₀ x • f (Quotient.mk (MulAction.orbitRel G X) x) ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), f q ∂(orbitQuotientRadonMeasure G μX μG) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  have heq := hu₀.orbitQuotientRadonMeasure_eq_map_withDensity μX
  have hf' : Integrable f ((μX.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))).map π) := heq ▸ hf
  rw [heq, integral_map hπ_meas.aemeasurable hf'.aestronglyMeasurable]
  let u₀NN : X → ℝ≥0 := fun x ↦ Real.toNNReal (u₀ x)
  have hu₀NN_meas : Measurable u₀NN := continuous_real_toNNReal.comp hu₀.continuous |>.measurable
  have hdens : (fun x : X ↦ ENNReal.ofReal (u₀ x)) = fun x : X ↦ (u₀NN x : ℝ≥0∞) := rfl
  rw [hdens, integral_withDensity_eq_integral_smul hu₀NN_meas]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [NNReal.smul_def, u₀NN, Real.coe_toNNReal (u₀ x) (hu₀.nonneg x), π]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Complex-valued Bochner unfolding against `orbitQuotientRadonMeasure` for arbitrary integrable
functions `f : X / G → ℂ`. -/
theorem IsBruhatFunction.integral_mul_comp_quotient_of_integrable
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {f : Quotient (MulAction.orbitRel G X) → ℂ}
    (hf : Integrable f (orbitQuotientRadonMeasure G μX μG)) :
    ∫ x : X, (u₀ x : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x) ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X), f q ∂(orbitQuotientRadonMeasure G μX μG) := by
  simpa only [Complex.real_smul] using hu₀.integral_smul_comp_quotient μX hf

end BruhatQuotientBridge

section L2IndentationIsometry

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
private theorem IsBruhatFunction.ae_sqrt_mul_comp_quotient_of_ae
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {f₁ f₂ : Quotient (MulAction.orbitRel G X) → ℂ}
    (hae : f₁ =ᵐ[orbitQuotientRadonMeasure G μX μG] f₂) :
    (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f₁ (Quotient.mk (MulAction.orbitRel G X) x)) =ᵐ[μX]
      fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f₂ (Quotient.mk (MulAction.orbitRel G X) x) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  let μ := orbitQuotientRadonMeasure G μX μG
  let N : Set (Quotient (MulAction.orbitRel G X)) :=
    toMeasurable μ {q : Quotient (MulAction.orbitRel G X) | f₁ q ≠ f₂ q}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hae
  have hlin : ∫⁻ x : X, ENNReal.ofReal (u₀ x) *
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Quotient.mk (MulAction.orbitRel G X) x) ∂μX = 0 := by
    rw [hu₀.lintegral_ofReal_mul_comp_quotient μX
      (measurable_const.indicator hN_meas).aemeasurable]
    simpa only [← Pi.one_def, lintegral_indicator_one hN_meas] using hN_zero
  have hmeas_ind : Measurable fun x : X ↦
      ENNReal.ofReal (u₀ x) *
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Quotient.mk (MulAction.orbitRel G X) x) :=
    (ENNReal.continuous_ofReal.comp hu₀.continuous).measurable.mul
      ((measurable_const.indicator hN_meas).comp hπ_meas)
  have hae_zero : ∀ᵐ x ∂μX,
      ENNReal.ofReal (u₀ x) *
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Quotient.mk (MulAction.orbitRel G X) x) = 0 :=
    (lintegral_eq_zero_iff hmeas_ind).mp hlin
  filter_upwards [hae_zero] with x hx
  rcases eq_or_lt_of_le (hu₀.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · have hu_ne : ENNReal.ofReal (u₀ x) ≠ 0 := (ENNReal.ofReal_pos.mpr hxpos).ne'
    have hind0 : N.indicator (fun _ : Quotient (MulAction.orbitRel G X) ↦ (1 : ℝ≥0∞)) (π x) = 0 :=
      (mul_eq_zero.mp hx).resolve_left hu_ne
    have hnotN : π x ∉ N := by
      intro hmem
      simp [indicator_of_mem hmem] at hind0
    have heq : f₁ (π x) = f₂ (π x) := by
      by_contra hne
      exact hnotN (subset_toMeasurable μ _ hne)
    exact congrArg ((Real.sqrt (u₀ x) : ℂ) * ·) heq

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Lifting `f ∈ L²(X / G, μ)` by `x ↦ √(u₀(x)) f(π(x))` yields a `MemLp` function in `L²(X, μX)`
with the exact same `eLpNorm`. -/
theorem IsBruhatFunction.memLp_sqrt_mul_comp_quotient
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (f : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) :
    MemLp (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x)) 2 μX ∧
      eLpNorm
          (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x)) 2 μX =
        eLpNorm (⇑f) 2 (orbitQuotientRadonMeasure G μX μG) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  let μ := orbitQuotientRadonMeasure G μX μG
  have hf_meas : AEStronglyMeasurable (⇑f) μ := Lp.aestronglyMeasurable f
  let f₀ : Quotient (MulAction.orbitRel G X) → ℂ := hf_meas.mk (⇑f)
  have hf₀_sm : StronglyMeasurable f₀ := hf_meas.stronglyMeasurable_mk
  have hae : ⇑f =ᵐ[μ] f₀ := hf_meas.ae_eq_mk
  have hae_lift : (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (π x)) =ᵐ[μX]
      fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f₀ (π x) :=
    hu₀.ae_sqrt_mul_comp_quotient_of_ae μX hae
  have hf₀_lift_sm : StronglyMeasurable fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f₀ (π x) :=
    (Complex.continuous_ofReal.comp hu₀.continuous_sqrt).stronglyMeasurable.mul
      (hf₀_sm.comp_measurable hπ_meas)
  have heLp : eLpNorm (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (π x)) 2 μX =
      eLpNorm (⇑f) 2 μ := by
    rw [eLpNorm_congr_ae hae_lift, eLpNorm_congr_ae hae]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf₀_lift_sm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf₀_sm.aestronglyMeasurable]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [htwo]
    congr 1
    have hintegrand : (fun x : X ↦ ‖(Real.sqrt (u₀ x) : ℂ) * f₀ (π x)‖ₑ ^ (2 : ℝ)) =
        fun x : X ↦ ENNReal.ofReal (u₀ x) *
          (‖f₀ (Quotient.mk (MulAction.orbitRel G X) x)‖ₑ ^ (2 : ℝ)) := by
      ext x
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hu₀.nonneg x)]
    rw [hintegrand]
    exact hu₀.lintegral_ofReal_mul_comp_quotient μX
      (hf₀_sm.measurable.eNorm.pow_const (2 : ℝ)).aemeasurable
  exact ⟨heLp.trans_lt (Lp.eLpNorm_lt_top f), heLp⟩

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The canonical `ℂ`-linear isometry `L²(X / G, μ) →ₗᵢ[ℂ] L²(X, μX)` sending `f` to
`x ↦ √(u₀(x)) · f(π(x))`. -/
def IsBruhatFunction.liftL2
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀) :
    Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG) →ₗᵢ[ℂ] Lp ℂ 2 μX where
  toFun f := (hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _
  map_add' f g := by
    ext1
    refine (hu₀.memLp_sqrt_mul_comp_quotient μX (f + g)).1.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_
      (Lp.coeFn_add ((hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _)
        ((hu₀.memLp_sqrt_mul_comp_quotient μX g).1.toLp _)).symm
    have hfg : (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * (f + g)
        (Quotient.mk (MulAction.orbitRel G X) x)) =ᵐ[μX]
        fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) *
          (f (Quotient.mk (MulAction.orbitRel G X) x) +
            g (Quotient.mk (MulAction.orbitRel G X) x)) :=
      hu₀.ae_sqrt_mul_comp_quotient_of_ae μX (Lp.coeFn_add f g)
    have hfx : ⇑((hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _) =ᵐ[μX]
        fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x) :=
      (hu₀.memLp_sqrt_mul_comp_quotient μX f).1.coeFn_toLp
    have hgx : ⇑((hu₀.memLp_sqrt_mul_comp_quotient μX g).1.toLp _) =ᵐ[μX]
        fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * g (Quotient.mk (MulAction.orbitRel G X) x) :=
      (hu₀.memLp_sqrt_mul_comp_quotient μX g).1.coeFn_toLp
    filter_upwards [hfg, hfx, hgx] with x hx hfx' hgx'
    simp only [Pi.add_apply, hfx', hgx']
    rw [hx, mul_add]
  map_smul' c f := by
    ext1
    refine (hu₀.memLp_sqrt_mul_comp_quotient μX (c • f)).1.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_
      (Lp.coeFn_smul c ((hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _)).symm
    have hcf : (fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * (c • f)
        (Quotient.mk (MulAction.orbitRel G X) x)) =ᵐ[μX]
        fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) *
          (c * f (Quotient.mk (MulAction.orbitRel G X) x)) :=
      hu₀.ae_sqrt_mul_comp_quotient_of_ae μX (Lp.coeFn_smul c f)
    have hfx : ⇑((hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _) =ᵐ[μX]
        fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x) :=
      (hu₀.memLp_sqrt_mul_comp_quotient μX f).1.coeFn_toLp
    filter_upwards [hcf, hfx] with x hx hfx'
    simp only [Pi.smul_apply, smul_eq_mul, hfx']
    rw [hx]
    ring
  norm_map' f := by
    change ‖(hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, (hu₀.memLp_sqrt_mul_comp_quotient μX f).2, Lp.norm_def]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Definitional evaluation formula for `IsBruhatFunction.liftL2`. -/
theorem IsBruhatFunction.liftL2_apply
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (f : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) :
    hu₀.liftL2 μX f = (hu₀.memLp_sqrt_mul_comp_quotient μX f).1.toLp _ := by
  rfl

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Almost-everywhere evaluation formula for `IsBruhatFunction.liftL2`. -/
theorem IsBruhatFunction.coeFn_liftL2
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (f : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) :
    ⇑(hu₀.liftL2 μX f) =ᵐ[μX]
      fun x : X ↦ (Real.sqrt (u₀ x) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) x) :=
  (hu₀.memLp_sqrt_mul_comp_quotient μX f).1.coeFn_toLp

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- The `L²` lifting isometry `U = (hu₀.liftL2 μX).toContinuousLinearMap` satisfies
`U† ∘L U = id`. -/
theorem IsBruhatFunction.liftL2_adjoint_comp_liftL2
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀) :
    (hu₀.liftL2 μX).toContinuousLinearMap.adjoint ∘L (hu₀.liftL2 μX).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) := by
  simpa only [ContinuousLinearMap.one_def] using (hu₀.liftL2 μX).adjoint_comp_self

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Conjugating a bounded operator `T` on `L²(X / G, μ)` by `U = (hu₀.liftL2 μX)` preserves its
Hilbert–Schmidt norm. -/
theorem IsBruhatFunction.hilbertSchmidtNorm_conj_liftL2
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (T : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG) →L[ℂ]
      Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) :
    ((hu₀.liftL2 μX).toContinuousLinearMap ∘L T ∘L
        (hu₀.liftL2 μX).toContinuousLinearMap.adjoint).hilbertSchmidtNorm =
      T.hilbertSchmidtNorm := by
  let U := (hu₀.liftL2 μX).toContinuousLinearMap
  refine ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry
    U (fun f ↦ (hu₀.liftL2 μX).norm_map f) T U.adjoint fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact (hu₀.liftL2 μX).norm_map f

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Conjugating a bounded operator `T` on `L²(X / G, μ)` by `U = (hu₀.liftL2 μX)` preserves its
nuclear (trace-class) extended norm. -/
theorem IsBruhatFunction.nuclearENorm_conj_liftL2
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (T : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG) →L[ℂ]
      Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) :
    ((hu₀.liftL2 μX).toContinuousLinearMap ∘L T ∘L
        (hu₀.liftL2 μX).toContinuousLinearMap.adjoint).nuclearENorm =
      T.nuclearENorm := by
  let U := (hu₀.liftL2 μX).toContinuousLinearMap
  have hU_le : ‖U‖ ≤ 1 := (hu₀.liftL2 μX).norm_toContinuousLinearMap_le
  have hU_enorm : ‖U‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hU_le
  have hUadj_enorm : ‖U.adjoint‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.adjoint.norm_map U]
    exact ENNReal.ofReal_le_one.mpr hU_le
  refine le_antisymm ?_ ?_
  · calc
      (U ∘L T ∘L U.adjoint).nuclearENorm
          ≤ ‖U‖ₑ * T.nuclearENorm * ‖U.adjoint‖ₑ :=
            ContinuousLinearMap.nuclearENorm_comp_comp_le U T U.adjoint
      _ ≤ 1 * T.nuclearENorm * 1 := by gcongr
      _ = T.nuclearENorm := by simp
  · have hcomp : U.adjoint ∘L (U ∘L T ∘L U.adjoint) ∘L U = T := by
      calc
        U.adjoint ∘L (U ∘L T ∘L U.adjoint) ∘L U
            = (U.adjoint ∘L U) ∘L T ∘L (U.adjoint ∘L U) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = ContinuousLinearMap.id ℂ _ ∘L T ∘L ContinuousLinearMap.id ℂ _ := by
              rw [hu₀.liftL2_adjoint_comp_liftL2 μX]
        _ = T := by simp
    calc
      T.nuclearENorm
          = (U.adjoint ∘L (U ∘L T ∘L U.adjoint) ∘L U).nuclearENorm := by rw [hcomp]
      _ ≤ ‖U.adjoint‖ₑ * (U ∘L T ∘L U.adjoint).nuclearENorm * ‖U‖ₑ :=
            ContinuousLinearMap.nuclearENorm_comp_comp_le U.adjoint (U ∘L T ∘L U.adjoint) U
      _ ≤ 1 * (U ∘L T ∘L U.adjoint).nuclearENorm * 1 := by gcongr
      _ = (U ∘L T ∘L U.adjoint).nuclearENorm := by simp

end L2IndentationIsometry

section KernelL2Preservation

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Product `L²`-norm preservation for square-root Bruhat kernel indentation: for any continuous
compactly supported kernel `k : (X / G) × (X / G) → ℂ`, the `L²`-norm squared of
`K(x, y) = √(u₀(x)) √(u₀(y)) k(π(x), π(y))` on `X × X` equals that of `k` on
`(X / G) × (X / G)`. -/
theorem IsBruhatFunction.integral_norm_sq_sqrt_liftKernel
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk_cont : Continuous (Function.uncurry k))
    (hk_supp : HasCompactSupport (Function.uncurry k)) :
    ∫ p : X × X, ‖liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k p.1 p.2‖ ^ 2 ∂(μX.prod μX) =
      ∫ q : Quotient (MulAction.orbitRel G X) × Quotient (MulAction.orbitRel G X),
        ‖k q.1 q.2‖ ^ 2 ∂((orbitQuotientRadonMeasure G μX μG).prod
          (orbitQuotientRadonMeasure G μX μG)) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  let μ := orbitQuotientRadonMeasure G μX μG
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hQsc : SecondCountableTopology Q := ProperSMul.secondCountableTopology_quotient
  have hμ_fin : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure G μX μG
  have hμ_sf : SigmaFinite μ := sigmaFinite_orbitQuotientRadonMeasure G μX μG
  have hμX_sf : SigmaFinite μX := μX.finiteSpanningSetsInCompact.sigmaFinite
  let _ := hQlc; let _ := hQsc; let _ := hμ_fin; let _ := hμ_sf; let _ := hμX_sf
  let FX : X × X → ℝ := fun p ↦ ‖liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k p.1 p.2‖ ^ 2
  let FQ : Q × Q → ℝ := fun q ↦ ‖k q.1 q.2‖ ^ 2
  have hFX_cont : Continuous FX := ((hu₀.continuous_sqrt_liftKernel hk_cont).norm).pow 2
  have hFX_supp : HasCompactSupport FX :=
    HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2)
      (hu₀.hasCompactSupport_sqrt_liftKernel hk_supp) (by simp)
  have hFX_int : Integrable FX (μX.prod μX) := hFX_cont.integrable_of_hasCompactSupport hFX_supp
  have hFQ_cont : Continuous FQ := (hk_cont.norm).pow 2
  have hFQ_supp : HasCompactSupport FQ :=
    HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hk_supp (by simp)
  have hFQ_int : Integrable FQ (μ.prod μ) := hFQ_cont.integrable_of_hasCompactSupport hFQ_supp
  have hFX_eq : ∀ x y : X, FX (x, y) = u₀ x * (u₀ y * ‖k (π x) (π y)‖ ^ 2) := by
    intro x y
    dsimp only [FX]
    rw [liftKernel_apply, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu₀.nonneg x),
      Real.sq_sqrt (hu₀.nonneg y), mul_assoc]
  rw [integral_prod FX hFX_int]
  have hinner : ∀ x : X, ∫ y : X, FX (x, y) ∂μX = u₀ x * ∫ q : Q, ‖k (π x) q‖ ^ 2 ∂μ := by
    intro x
    simp_rw [hFX_eq x]
    rw [integral_const_mul]
    congr 1
    let kx : C_c(Q, ℝ) :=
      { toFun := fun q ↦ ‖k (π x) q‖ ^ 2
        continuous_toFun := ((hk_cont.comp (continuous_const.prodMk continuous_id)).norm).pow 2
        hasCompactSupport' := by
          refine HasCompactSupport.of_support_subset_isCompact (hk_supp.image continuous_snd) ?_
          intro q hq
          rw [Function.mem_support] at hq
          have hkq : k (π x) q ≠ 0 := by
            intro h0
            simp [h0] at hq
          exact ⟨(π x, q), subset_tsupport (Function.uncurry k) hkq, rfl⟩ }
    exact hu₀.integral_mul_comp_quotient μX kx
  simp_rw [hinner]
  have houter_int : Integrable (fun q₁ : Q ↦ ∫ q₂ : Q, ‖k q₁ q₂‖ ^ 2 ∂μ) μ :=
    hFQ_int.integral_prod_left
  have hunfold := hu₀.integral_smul_comp_quotient μX houter_int
  simpa only [smul_eq_mul] using hunfold.trans (integral_prod FQ hFQ_int).symm

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Kernel-operator intertwining identity: applying the lifted integral operator with kernel
`liftKernel G (fun z ↦ Real.sqrt (u₀ z)) k` to the `L²`-lift `y ↦ √(u₀(y)) f(π(y))` recovers
`√(u₀(x))` times the quotient integral operator `(k f)(π(x))`. -/
theorem IsBruhatFunction.integral_sqrt_liftKernel_mul_sqrt_comp
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk_cont : Continuous (Function.uncurry k))
    (hk_supp : HasCompactSupport (Function.uncurry k))
    (f : Lp ℂ 2 (orbitQuotientRadonMeasure G μX μG)) (x : X) :
    ∫ y : X, liftKernel G (fun z ↦ Real.sqrt (u₀ z)) k x y *
        ((Real.sqrt (u₀ y) : ℂ) * f (Quotient.mk (MulAction.orbitRel G X) y)) ∂μX =
      (Real.sqrt (u₀ x) : ℂ) *
        ∫ q : Quotient (MulAction.orbitRel G X),
          k (Quotient.mk (MulAction.orbitRel G X) x) q * f q
            ∂(orbitQuotientRadonMeasure G μX μG) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  let μ := orbitQuotientRadonMeasure G μX μG
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hμ_fin : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure G μX μG
  let _ := hQlc
  let _ := hμ_fin
  have hkx_cont : Continuous (fun q : Q ↦ k (π x) q) :=
    hk_cont.comp (continuous_const.prodMk continuous_id)
  have hkx_supp : HasCompactSupport (fun q : Q ↦ k (π x) q) := by
    refine HasCompactSupport.of_support_subset_isCompact (hk_supp.image continuous_snd) ?_
    intro q hq
    exact ⟨(π x, q), subset_tsupport (Function.uncurry k) hq, rfl⟩
  have hkx_sq_int : Integrable (fun q : Q ↦ ‖k (π x) q‖ ^ 2) μ :=
    (show Continuous (fun q : Q ↦ ‖k (π x) q‖ ^ 2) from
      (hkx_cont.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hkx_supp (by simp))
  have hkx_mem : MemLp (fun q : Q ↦ k (π x) q) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hkx_cont.aestronglyMeasurable).mpr hkx_sq_int
  have hint : Integrable (fun q : Q ↦ k (π x) q * f q) μ :=
    hkx_mem.integrable_mul (Lp.memLp f)
  have hrew : (fun y : X ↦ liftKernel G (fun z ↦ Real.sqrt (u₀ z)) k x y *
        ((Real.sqrt (u₀ y) : ℂ) * f (π y))) =
      fun y : X ↦ (Real.sqrt (u₀ x) : ℂ) * ((u₀ y : ℂ) * (k (π x) (π y) * f (π y))) := by
    ext y
    have hsqrt : (Real.sqrt (u₀ y) : ℂ) * (Real.sqrt (u₀ y) : ℂ) = (u₀ y : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hu₀.nonneg y)]
    calc
      liftKernel G (fun z ↦ Real.sqrt (u₀ z)) k x y * ((Real.sqrt (u₀ y) : ℂ) * f (π y))
          = (Real.sqrt (u₀ x) : ℂ) * ((Real.sqrt (u₀ y) : ℂ) * (Real.sqrt (u₀ y) : ℂ)) *
              (k (π x) (π y) * f (π y)) := by
            simp only [liftKernel_apply]
            ring
      _ = (Real.sqrt (u₀ x) : ℂ) * ((u₀ y : ℂ) * (k (π x) (π y) * f (π y))) := by
            rw [hsqrt, mul_assoc]
  rw [hrew, integral_const_mul, hu₀.integral_mul_comp_quotient_of_integrable μX hint]

end KernelL2Preservation

end ProperSMul

namespace MeasureTheory

section DiscreteQuotientBridge

open scoped ProperSMul

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- For a measure-preserving proper action of a countable discrete group `G` on a locally compact
Hausdorff second-countable space `X`, the pushforward measure `((μX.restrict D).map π)` of any
fundamental domain `D` is automatically finite on compact subsets of `X / G`. -/
theorem IsFundamentalDomain.isFiniteMeasureOnCompacts_map_restrict
    {G X : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    {D : Set X} {μX : Measure X} [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (hD : IsFundamentalDomain G D μX) :
    IsFiniteMeasureOnCompacts ((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X))) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  let μD : Measure Q := (μX.restrict D).map π
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  let _ := hQlc
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨φ₀, hφ1, hφsupp, -, hφIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let φ : C_c(Q, ℝ) := ⟨φ₀, hφsupp⟩
  obtain ⟨s, hspos, hsr⟩ :=
    ProperSMul.exists_rightInverse_rightOrbitIntegralLinearMap G X (Measure.count : Measure G)
  let f : C_c(X, ℝ) := s φ
  have hf_nonneg : ∀ x : X, 0 ≤ f x := hspos φ (fun q ↦ (hφIcc q).1)
  have hφ_eq : ∀ q : Q,
      ENNReal.ofReal (φ q) = ∫⁻ g : G, ENNReal.ofReal (f (g • q.out)) ∂Measure.count := by
    intro q
    have hq : π q.out = q := Quotient.out_eq q
    have h1 : φ q = ∫ g : G, f (g • q.out) ∂Measure.count := by
      have h := congrArg (fun ψ : C_c(Q, ℝ) ↦ ψ q) (hsr φ).symm
      conv_rhs at h =>
        rw [← hq, ProperSMul.rightOrbitIntegralLinearMap_apply_mk,
          ProperSMul.rightOrbitIntegral_def]
      exact h
    have hint : Integrable (fun g : G ↦ f (g • q.out)) Measure.count :=
      ProperSMul.integrable_smul_of_hasProperOrbitSupport Measure.count f.continuous
        (ProperSMul.HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport) q.out
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun g ↦ hf_nonneg (g • q.out))]
  have hK_le : μD K ≤ ∫⁻ q : Q, ENNReal.ofReal (φ q) ∂μD := by
    calc
      μD K = ∫⁻ q : Q, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂μD :=
        (lintegral_indicator_one hK.isClosed.measurableSet).symm
      _ ≤ ∫⁻ q : Q, ENNReal.ofReal (φ q) ∂μD := by
        refine lintegral_mono fun q ↦ ?_
        by_cases hqK : q ∈ K
        · rw [indicator_of_mem hqK, show φ q = 1 from hφ1 hqK, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hqK]
          exact bot_le
  have hmeas_φ : AEMeasurable (fun q : Q ↦ ENNReal.ofReal (φ q)) μD :=
    (ENNReal.continuous_ofReal.comp φ.continuous).measurable.aemeasurable
  have hunfold : ∫⁻ x : X, ENNReal.ofReal (f x) ∂μX =
      ∫⁻ q : Q, (∫⁻ g : G, ENNReal.ofReal (f (g • q.out)) ∂Measure.count) ∂μD := by
    refine hD.lintegral_eq_lintegral_count_orbit_of_aemeasurable
      (ENNReal.continuous_ofReal.comp f.continuous).measurable.aemeasurable ?_
    simpa only [← hφ_eq] using hmeas_φ
  have hlt : (∫⁻ x : X, ENNReal.ofReal (f x) ∂μX) < ⊤ := by
    have hint : Integrable f μX := f.integrable
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nonneg)]
    exact ENNReal.ofReal_lt_top
  calc
    μD K ≤ ∫⁻ q : Q, ENNReal.ofReal (φ q) ∂μD := hK_le
    _ = ∫⁻ q : Q, (∫⁻ g : G, ENNReal.ofReal (f (g • q.out)) ∂Measure.count) ∂μD := by
      simp_rw [hφ_eq]
    _ = ∫⁻ x : X, ENNReal.ofReal (f x) ∂μX := hunfold.symm
    _ < ⊤ := hlt

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- For a proper continuous action of a countable discrete group `G` on a locally compact Hausdorff
second-countable space `X` preserving a Borel measure `μX` finite on compact sets, the pushforward
measure `((μX.restrict D).map π)` of any fundamental domain `D ⊆ X` coincides with
`ProperSMul.orbitQuotientRadonMeasure G μX Measure.count`. -/
theorem IsFundamentalDomain.orbitQuotientRadonMeasure_eq_map_restrict
    {G X : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    {D : Set X} {μX : Measure X} [IsFiniteMeasureOnCompacts μX] [SMulInvariantMeasure G X μX]
    (hD : IsFundamentalDomain G D μX) :
    ProperSMul.orbitQuotientRadonMeasure G μX (Measure.count : Measure G) =
      (μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X)) := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  let μD : Measure Q := (μX.restrict D).map π
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hQsc : SecondCountableTopology Q := ProperSMul.secondCountableTopology_quotient
  have hμD_fin : IsFiniteMeasureOnCompacts μD := hD.isFiniteMeasureOnCompacts_map_restrict
  let _ := hQlc; let _ := hQsc; let _ := hμD_fin
  have hμD_reg : μD.Regular := inferInstance
  refine (ProperSMul.existsUnique_isQuotientRadonMeasure G μX
    (Measure.count : Measure G)).unique
    (ProperSMul.isQuotientRadonMeasure_orbitQuotientRadonMeasure G μX
      (Measure.count : Measure G))
    ⟨hμD_reg, fun f ↦ ?_⟩
  have hcont : Continuous (ProperSMul.rightOrbitIntegralLinearMap G
      (Measure.count : Measure G) f) :=
    (ProperSMul.rightOrbitIntegralLinearMap G (Measure.count : Measure G) f).continuous
  have heq : (fun q : Q ↦ ∫ g : G, f (g • q.out) ∂(Measure.count : Measure G)) =
      fun q : Q ↦ ProperSMul.rightOrbitIntegralLinearMap G (Measure.count : Measure G) f q := by
    ext q
    have hq : π q.out = q := Quotient.out_eq q
    conv_rhs => rw [← hq, ProperSMul.rightOrbitIntegralLinearMap_apply_mk,
      ProperSMul.rightOrbitIntegral_def]
  rw [← heq]
  exact hD.integral_eq_integral_count_orbit f.integrable
    (heq ▸ hcont.aestronglyMeasurable)

/-- The cyclic subgroup `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))` is discrete in
`Multiplicative ℝ`. -/
theorem discreteTopology_zpowers_multiplicative_real :
    DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) := by
  let H := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  rw [discreteTopology_iff_isOpen_singleton_one]
  let V : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_toAdd
  have hpre : (Subtype.val : H → Multiplicative ℝ) ⁻¹' V = {(1 : H)} := by
    ext ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one, V,
      Set.mem_Ioo]
    have hto : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℝ) ^ n) = (n : ℝ) := by
      rw [← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    rw [hto]
    constructor
    · rintro ⟨hn1, hn2⟩
      have hn0 : n = 0 := by
        have h1 : (-1 : ℝ) < n := by linarith
        have h2 : (n : ℝ) < 1 := by linarith
        have h1z : (-1 : ℤ) < n := by exact_mod_cast h1
        have h2z : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      subst hn0
      rfl
    · intro h1
      have h0 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℝ) ^ n) = 0 := by
        rw [h1]
        rfl
      rw [hto] at h0
      have hn0 : n = 0 := by exact_mod_cast h0
      subst hn0
      norm_num
  rw [← hpre]
  exact hV_open.preimage continuous_subtype_val

/-- The left-multiplication action of `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))` on
`Multiplicative ℝ` is proper. -/
theorem properSMul_zpowers_multiplicative_real :
    ProperSMul (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) (Multiplicative ℝ) := by
  let _ : DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) :=
    discreteTopology_zpowers_multiplicative_real
  let _ : IsClosed
      ((Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) : Subgroup (Multiplicative ℝ)) :
        Set (Multiplicative ℝ)) :=
    Subgroup.isClosed_of_discreteTopology
  infer_instance

/-- The pushforward Lebesgue measure `Measure.map Multiplicative.ofAdd volume` on
`Multiplicative ℝ` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_map_ofAdd_volume :
    IsFiniteMeasureOnCompacts (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [Measure.map_apply continuous_ofAdd.measurable hK.isClosed.measurableSet]
  have hK' : IsCompact (Multiplicative.ofAdd ⁻¹' K) := by
    have heq : Multiplicative.ofAdd ⁻¹' K = Multiplicative.toAdd '' K := by
      ext r
      simp
    rw [heq]
    exact hK.image continuous_toAdd
  exact hK'.measure_lt_top

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Concrete multiplicative witness: on `Multiplicative ℝ` acted upon by the discrete cyclic
subgroup `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))`, the quotient Radon measure for
`Measure.map Multiplicative.ofAdd volume` and counting measure coincides with the pushforward of the
restriction to the fundamental domain `Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1`. -/
theorem orbitQuotientRadonMeasure_Icc_zpowers_multiplicative_real :
    let _ : DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) :=
      discreteTopology_zpowers_multiplicative_real
    let _ : ProperSMul (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) (Multiplicative ℝ) :=
      properSMul_zpowers_multiplicative_real
    let _ : IsFiniteMeasureOnCompacts (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) :=
      isFiniteMeasureOnCompacts_map_ofAdd_volume
    let _ : MeasurableSpace (Quotient (MulAction.orbitRel
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) (Multiplicative ℝ))) := borel _
    let _ : BorelSpace (Quotient (MulAction.orbitRel
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) (Multiplicative ℝ))) := ⟨rfl⟩
    ProperSMul.orbitQuotientRadonMeasure
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ))
      (Measure.count :
        Measure (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))) =
      ((Measure.map Multiplicative.ofAdd (volume : Measure ℝ)).restrict
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)).map
        (Quotient.mk (MulAction.orbitRel
          (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) (Multiplicative ℝ))) := by
  let H := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let μX : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  let _ : DiscreteTopology H := discreteTopology_zpowers_multiplicative_real
  let _ : ProperSMul H (Multiplicative ℝ) := properSMul_zpowers_multiplicative_real
  let _ : IsFiniteMeasureOnCompacts μX := isFiniteMeasureOnCompacts_map_ofAdd_volume
  let _ : MeasurableSpace (Quotient (MulAction.orbitRel H (Multiplicative ℝ))) := borel _
  let _ : BorelSpace (Quotient (MulAction.orbitRel H (Multiplicative ℝ))) := ⟨rfl⟩
  have hcount : Countable H := by
    let φ : ℤ → H := fun n ↦ ⟨Multiplicative.ofAdd (1 : ℝ) ^ n, Subgroup.zpow_mem_zpowers _ n⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨n, rfl⟩
    exact hsurj.countable
  have hmul : μX.IsMulLeftInvariant := isMulLeftInvariant_map_ofAdd_volume
  have hsmul : SMulInvariantMeasure H (Multiplicative ℝ) μX :=
    ProperSMul.smulInvariantMeasure_subgroup H μX
  have hD : IsFundamentalDomain H (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) μX :=
    isFundamentalDomain_Icc_zpowers_multiplicative_real
  let _ := hcount
  let _ := hmul
  let _ := hsmul
  exact hD.orbitQuotientRadonMeasure_eq_map_restrict

end DiscreteQuotientBridge

end MeasureTheory

namespace QuotientGroup

section QuotientHaarBridge

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- For a closed subgroup `H` of a locally compact Hausdorff second-countable abelian topological
group `G` equipped with Haar measures `μG` on `G` and `μH` on `H`, pushing forward
`ProperSMul.orbitQuotientRadonMeasure H μG μH` along `orbitQuotientHomeomorph H` yields a Haar
measure on `G ⧸ H`. -/
theorem isHaarMeasure_map_orbitQuotientRadonMeasure
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    (H : Subgroup G) [IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (Quotient (MulAction.orbitRel H G))]
    [BorelSpace (Quotient (MulAction.orbitRel H G))]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    ((ProperSMul.orbitQuotientRadonMeasure H μG μH).map
      (orbitQuotientHomeomorph H)).IsHaarMeasure := by
  let e : Quotient (MulAction.orbitRel H G) ≃ₜ G ⧸ H := orbitQuotientHomeomorph H
  let Q := Quotient (MulAction.orbitRel H G)
  let π : G → Q := Quotient.mk (MulAction.orbitRel H G)
  let ν : Measure Q := ProperSMul.orbitQuotientRadonMeasure H μG μH
  let μQ : Measure (G ⧸ H) := ν.map e
  have hQlc : LocallyCompactSpace Q :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hQsc : SecondCountableTopology Q := ProperSMul.secondCountableTopology_quotient
  have hT2Q : T2Space Q := inferInstance
  have hT2QH : T2Space (G ⧸ H) := e.symm.isClosedEmbedding.t2Space
  have hSMul : SMulInvariantMeasure H G μG := ProperSMul.smulInvariantMeasure_subgroup H μG
  let _ := hQlc; let _ := hQsc; let _ := hT2QH; let _ := hSMul
  refine { lt_top_of_isCompact := ?_, map_mul_left_eq_self := ?_, open_pos := ?_ }
  · intro K hK
    rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    have hfin : IsFiniteMeasureOnCompacts ν :=
      ProperSMul.isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure H μG μH
    have heK : IsCompact (e ⁻¹' K) := by
      have hpre : e ⁻¹' K = e.symm '' K := by
        ext q
        exact ⟨fun hq ↦ ⟨e q, hq, e.symm_apply_apply q⟩,
          fun ⟨y, hy, hyq⟩ ↦ by change e q ∈ K; rw [← hyq, e.apply_symm_apply]; exact hy⟩
      rw [hpre]
      exact hK.image e.symm.continuous
    exact heK.measure_lt_top
  · intro g'
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g'
    let qL : Q ≃ₜ Q :=
      { toFun := Quotient.lift (fun x : G ↦ π (g * x)) fun x y ⟨h, hh⟩ ↦ by
          dsimp only at hh
          rw [← hh]
          refine Quotient.sound ⟨h, ?_⟩
          change (h : G) * (g * y) = g * ((h : G) * y)
          rw [mul_left_comm]
        invFun := Quotient.lift (fun x : G ↦ π (g⁻¹ * x)) fun x y ⟨h, hh⟩ ↦ by
          dsimp only at hh
          rw [← hh]
          refine Quotient.sound ⟨h, ?_⟩
          change (h : G) * (g⁻¹ * y) = g⁻¹ * ((h : G) * y)
          rw [mul_left_comm]
        left_inv q := by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          dsimp only [π]
          simp only [Quotient.lift_mk, inv_mul_cancel_left]
        right_inv q := by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          dsimp only [π]
          simp only [Quotient.lift_mk, mul_inv_cancel_left]
        continuous_toFun := continuous_quot_lift _
          (continuous_quot_mk.comp (continuous_const_mul g))
        continuous_invFun := continuous_quot_lift _
          (continuous_quot_mk.comp (continuous_const_mul g⁻¹)) }
    have he_comm : ((QuotientGroup.mk g * ·) ∘ ⇑e) = ⇑e ∘ ⇑qL := by
      ext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rfl
    have hmap_eq : μQ.map (QuotientGroup.mk g * ·) = (ν.map qL).map e := by
      dsimp only [μQ]
      rw [Measure.map_map (continuous_const_mul (QuotientGroup.mk g)).measurable
        e.continuous.measurable, he_comm,
        ← Measure.map_map e.continuous.measurable qL.continuous.measurable]
    have hν_inv : ν.map qL = ν := by
      have hfin_qL : IsFiniteMeasureOnCompacts (ν.map qL) := by
        refine ⟨fun K hK ↦ ?_⟩
        rw [Measure.map_apply qL.continuous.measurable hK.isClosed.measurableSet]
        have hfin : IsFiniteMeasureOnCompacts ν :=
          ProperSMul.isFiniteMeasureOnCompacts_orbitQuotientRadonMeasure H μG μH
        have hqLK : IsCompact (qL ⁻¹' K) := by
          have hpre : qL ⁻¹' K = qL.symm '' K := by
            ext q
            exact ⟨fun hq ↦ ⟨qL q, hq, qL.symm_apply_apply q⟩,
              fun ⟨y, hy, hyq⟩ ↦ by change qL q ∈ K; rw [← hyq, qL.apply_symm_apply]; exact hy⟩
          rw [hpre]
          exact hK.image qL.symm.continuous
        exact hqLK.measure_lt_top
      have hreg_qL : (ν.map qL).Regular := inferInstance
      refine (ProperSMul.existsUnique_isQuotientRadonMeasure H μG μH).unique
        ⟨hreg_qL, fun f ↦ ?_⟩
        (ProperSMul.isQuotientRadonMeasure_orbitQuotientRadonMeasure H μG μH)
      let fg : C_c(G, ℝ) :=
        { toFun := fun x ↦ f (g * x)
          continuous_toFun := f.continuous.comp (continuous_const_mul g)
          hasCompactSupport' := by
            have hcomp : IsCompact ((fun y : G ↦ g⁻¹ * y) '' tsupport f) :=
              f.hasCompactSupport.image (continuous_const_mul g⁻¹)
            refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
            intro y hy
            rw [Function.mem_support] at hy
            exact ⟨g * y, subset_tsupport f hy, by simp⟩ }
      have havg : (fun q : Q ↦ ProperSMul.rightOrbitIntegralLinearMap H μH f (qL q)) =
          fun q : Q ↦ ProperSMul.rightOrbitIntegralLinearMap H μH fg q := by
        ext q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change ProperSMul.rightOrbitIntegralLinearMap H μH f
            (Quotient.mk (MulAction.orbitRel H G) (g * x)) =
          ProperSMul.rightOrbitIntegralLinearMap H μH fg
            (Quotient.mk (MulAction.orbitRel H G) x)
        rw [ProperSMul.rightOrbitIntegralLinearMap_apply_mk,
          ProperSMul.rightOrbitIntegralLinearMap_apply_mk,
          ProperSMul.rightOrbitIntegral_def, ProperSMul.rightOrbitIntegral_def]
        congr 1 with h
        simp only [Subgroup.smul_def, smul_eq_mul, fg,
          CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, mul_left_comm]
      have hbase :=
        (ProperSMul.isQuotientRadonMeasure_orbitQuotientRadonMeasure H μG μH).integral_eq fg
      have hleft : ∫ x : G, f x ∂μG = ∫ x : G, fg x ∂μG := by
        simpa [fg] using (integral_mul_left_eq_self (μ := μG) (f : G → ℝ) g).symm
      have hint_map : ∫ q : Q, ProperSMul.rightOrbitIntegralLinearMap H μH f q ∂(ν.map qL) =
          ∫ q : Q, ProperSMul.rightOrbitIntegralLinearMap H μH f (qL q) ∂ν :=
        integral_map (μ := ν) qL.continuous.aemeasurable
          ((ProperSMul.rightOrbitIntegralLinearMap H μH f).continuous.aestronglyMeasurable
            (μ := ν.map qL))
      rw [hint_map, havg, ← hbase, ← hleft]
    rw [hmap_eq, hν_inv]
  · intro U hU hUne hU0
    have hU_meas : MeasurableSet U := hU.measurableSet
    rw [Measure.map_apply e.continuous.measurable hU_meas] at hU0
    let V : Set Q := e ⁻¹' U
    have hV_open : IsOpen V := hU.preimage e.continuous
    have hV_ne : V.Nonempty := by
      obtain ⟨y, hy⟩ := hUne
      exact ⟨e.symm y, by simpa [V] using hy⟩
    let W : Set G := π ⁻¹' V
    have hW_open : IsOpen W := hV_open.preimage continuous_quot_mk
    obtain ⟨q₀, hq₀V⟩ := hV_ne
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
    obtain ⟨φ₀, hφ1, hφsupp, hφsub, hφIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x₀))
        hW_open (singleton_subset_iff.mpr hq₀V)
    let φ : C_c(G, ℝ) := ⟨φ₀, hφsupp⟩
    have hφx₀ : φ x₀ ≠ 0 := by
      change φ₀ x₀ ≠ 0
      rw [hφ1 rfl]
      exact one_ne_zero
    have hpos : 0 < ∫ x : G, φ x ∂μG :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.continuous φ.hasCompactSupport
        (fun x ↦ (hφIcc x).1) hφx₀
    have hae_zero :
        (fun q : Q ↦ ProperSMul.rightOrbitIntegralLinearMap H μH φ q) =ᵐ[ν] 0 := by
      have hae_notV : ∀ᵐ q ∂ν, q ∉ V := compl_mem_ae_iff.mpr (by simpa [compl_compl] using hU0)
      filter_upwards [hae_notV] with q hqV
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      simp only [ProperSMul.rightOrbitIntegralLinearMap_apply_mk,
        ProperSMul.rightOrbitIntegral_def, Pi.zero_apply]
      have hzero : ∀ h : H, φ (h • y) = 0 := by
        intro h
        by_contra hne
        have hmemW : h • y ∈ W := hφsub (subset_tsupport φ₀ hne)
        have horb : π (h • y) = π y := Quotient.sound ⟨h, rfl⟩
        exact hqV (by simpa [W, horb] using hmemW)
      simp [hzero]
    have hzero_int : ∫ q : Q, ProperSMul.rightOrbitIntegralLinearMap H μH φ q ∂ν = 0 := by
      rw [integral_congr_ae hae_zero]
      simp
    have hdis :=
      (ProperSMul.isQuotientRadonMeasure_orbitQuotientRadonMeasure H μG μH).integral_eq φ
    linarith

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
open scoped ProperSMul in
/-- When `H` is a discrete countable subgroup of a locally compact Hausdorff second-countable
abelian group `G` admitting a fundamental domain `D` for `μG`, pushing forward
`ProperSMul.orbitQuotientRadonMeasure H μG Measure.count` along `orbitQuotientHomeomorph H`
satisfies `MeasureTheory.QuotientMeasureEqMeasurePreimage μG`. -/
theorem quotientMeasureEqMeasurePreimage_orbitQuotientRadonMeasure
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    (H : Subgroup G) [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {D : Set G} (hD : MeasureTheory.IsFundamentalDomain H D μG)
    [MeasurableSpace (Quotient (MulAction.orbitRel H G))]
    [BorelSpace (Quotient (MulAction.orbitRel H G))] :
    MeasureTheory.QuotientMeasureEqMeasurePreimage μG
      (@Measure.map _ (G ⧸ H) _ Quotient.instMeasurableSpace (orbitQuotientHomeomorph H)
        (ProperSMul.orbitQuotientRadonMeasure H μG (Measure.count : Measure H))) := by
  let e : Quotient (MulAction.orbitRel H G) ≃ₜ G ⧸ H := orbitQuotientHomeomorph H
  let π : G → Quotient (MulAction.orbitRel H G) := Quotient.mk (MulAction.orbitRel H G)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  have hSMul : SMulInvariantMeasure H G μG := ProperSMul.smulInvariantMeasure_subgroup H μG
  have hQlc : LocallyCompactSpace (Quotient (MulAction.orbitRel H G)) :=
    (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).locallyCompactSpace
  have hQsc : SecondCountableTopology (Quotient (MulAction.orbitRel H G)) :=
    ProperSMul.secondCountableTopology_quotient
  have hclosedH : IsClosed (H : Set G) := Subgroup.isClosed_of_discreteTopology
  have hproperH : ProperSMul H G := inferInstance
  let _ := hSMul; let _ := hproperH
  have horb_eq : ProperSMul.orbitQuotientRadonMeasure H μG (Measure.count : Measure H) =
      (μG.restrict D).map π :=
    hD.orbitQuotientRadonMeasure_eq_map_restrict
  have he_meas : @Measurable (Quotient (MulAction.orbitRel H G)) (G ⧸ H) _
      Quotient.instMeasurableSpace e := by
    intro U hU
    have hU_pre : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U) :=
      measurableSet_quotient.mp hU
    let S : Set (Quotient (MulAction.orbitRel H G)) := e ⁻¹' U
    have hπS : MeasurableSet (π ⁻¹' S) := hU_pre
    have h1_open : IsOpen ({(1 : H)} : Set H) := isOpen_discrete _
    rw [isOpen_induced_iff] at h1_open
    obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := h1_open
    have h1V₀ : (1 : G) ∈ V₀ := by
      have : (1 : H) ∈ (Subtype.val : H → G) ⁻¹' V₀ := by
        rw [hV₀_eq]
        rfl
      exact this
    have hcont_div : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have hW_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' V₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
      hcont_div.continuousAt.preimage_mem_nhds (by simpa using hV₀_open.mem_nhds h1V₀)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
    obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := hW_nhds
    obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₁ hW₂)
    let xW : G → Set G := fun x ↦ (fun y : G ↦ x⁻¹ * y) ⁻¹' W
    have hxW_open : ∀ x : G, IsOpen (xW x) := fun x ↦
      hW_open.preimage (continuous_const_mul x⁻¹)
    have hxW_nhds : ∀ x : G, xW x ∈ 𝓝 x := fun x ↦
      (hxW_open x).mem_nhds (by simpa [xW] using h1W)
    obtain ⟨C, hC_count, hC_cov⟩ := TopologicalSpace.countable_cover_nhds hxW_nhds
    have h_injOn : ∀ x : G, Set.InjOn π (xW x) := by
      intro x y₁ hy₁ y₂ hy₂ heq
      obtain ⟨h, hh⟩ := Quotient.exact heq
      change (h : G) * y₂ = y₁ at hh
      have hw₁ : x⁻¹ * y₁ ∈ W := hy₁
      have hw₂ : x⁻¹ * y₂ ∈ W := hy₂
      have hprod : (x⁻¹ * y₁) * (x⁻¹ * y₂)⁻¹ ∈ V₀ :=
        hW₁₂ (Set.mk_mem_prod (hW_sub hw₁).1 (hW_sub hw₂).2)
      have h_eq : (h : G) = (x⁻¹ * y₁) * (x⁻¹ * y₂)⁻¹ := by
        calc
          (h : G) = y₁ * y₂⁻¹ := by rw [← hh, mul_inv_cancel_right]
          _ = x⁻¹ * x * (y₁ * y₂⁻¹) := by rw [inv_mul_cancel, one_mul]
          _ = (x⁻¹ * y₁) * (x⁻¹ * y₂)⁻¹ := by
            simp only [mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]
      have hhV₀ : h ∈ (Subtype.val : H → G) ⁻¹' V₀ := by
        simpa [h_eq] using hprod
      rw [hV₀_eq, Set.mem_singleton_iff] at hhV₀
      rw [← hh, hhV₀, Subgroup.coe_one, one_mul]
    have hS_loc : ∀ x : G, MeasurableSet (S ∩ π '' xW x) := by
      intro x
      let ιx : xW x → Quotient (MulAction.orbitRel H G) := fun z ↦ π z.1
      have hι_cont : Continuous ιx := hπ_cont.comp continuous_subtype_val
      have hι_inj : Function.Injective ιx := fun z₁ z₂ hz ↦
        Subtype.ext (h_injOn x z₁.2 z₂.2 hz)
      have hι_open : IsOpenMap ιx := by
        intro A hA
        rw [isOpen_induced_iff] at hA
        obtain ⟨A', hA'_open, rfl⟩ := hA
        have him : ιx '' ((Subtype.val : xW x → G) ⁻¹' A') = π '' (A' ∩ xW x) := by
          ext q
          constructor
          · rintro ⟨⟨z, hzW⟩, hzA, rfl⟩
            exact ⟨z, ⟨hzA, hzW⟩, rfl⟩
          · rintro ⟨z, ⟨hzA, hzW⟩, rfl⟩
            exact ⟨⟨z, hzW⟩, hzA, rfl⟩
        rw [him]
        exact (MulAction.isOpenQuotientMap_quotientMk : IsOpenQuotientMap π).isOpenMap _
          (hA'_open.inter (hxW_open x))
      have hι_emb : IsOpenEmbedding ιx :=
        IsOpenEmbedding.of_continuous_injective_isOpenMap hι_cont hι_inj hι_open
      have himS : ιx '' (Subtype.val ⁻¹' (π ⁻¹' S)) = S ∩ π '' xW x := by
        ext q
        constructor
        · rintro ⟨⟨z, hzW⟩, hzS, rfl⟩
          exact ⟨hzS, z, hzW, rfl⟩
        · rintro ⟨hqS, z, hzW, rfl⟩
          exact ⟨⟨z, hzW⟩, hqS, rfl⟩
      rw [← himS]
      exact hι_emb.measurableEmbedding.measurableSet_image.mpr
        (hπS.preimage continuous_subtype_val.measurable)
    have hS_eq : S = ⋃ x ∈ C, (S ∩ π '' xW x) := by
      ext q
      constructor
      · intro hqS
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        have hyC : y ∈ ⋃ x ∈ C, xW x := hC_cov ▸ Set.mem_univ y
        obtain ⟨x, hxC, hyx⟩ := Set.mem_iUnion₂.mp hyC
        exact Set.mem_iUnion₂.mpr ⟨x, hxC, hqS, y, hyx, rfl⟩
      · intro hq
        obtain ⟨_, _, hqS, -⟩ := Set.mem_iUnion₂.mp hq
        exact hqS
    change MeasurableSet S
    rw [hS_eq]
    exact MeasurableSet.biUnion hC_count fun x _ ↦ hS_loc x
  have hsmul_op_pt : ∀ (h : H.op) (x : G), h • x = (H.equivOp.symm h) • x := by
    intro h x
    change (h : Gᵐᵒᵖ) • x = ((H.equivOp.symm h : H) : G) * x
    rw [MulOpposite.smul_eq_mul_unop, mul_comm]
    rfl
  have hsmul_op_set : ∀ h : H.op, h • D = (H.equivOp.symm h) • D := by
    intro h
    ext x
    simp only [Set.mem_smul_set, hsmul_op_pt]
  have hD_op : MeasureTheory.IsFundamentalDomain H.op D μG := by
    refine ⟨hD.nullMeasurableSet, ?_, ?_⟩
    · filter_upwards [hD.ae_covers] with x ⟨h, hx⟩
      refine ⟨H.equivOp h, ?_⟩
      rw [hsmul_op_pt, Equiv.symm_apply_apply]
      exact hx
    · intro h₁ h₂ hne
      change AEDisjoint μG (h₁ • D) (h₂ • D)
      rw [hsmul_op_set h₁, hsmul_op_set h₂]
      exact hD.aedisjoint (H.equivOp.symm.injective.ne hne)
  have hSMul_op : SMulInvariantMeasure H.op G μG := by
    refine ⟨fun h s hs ↦ ?_⟩
    have heq : ((fun x : G ↦ h • x) ⁻¹' s) =
        (fun x : G ↦ ((H.equivOp.symm h : H) : G) * x) ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, hsmul_op_pt, Subgroup.smul_def, smul_eq_mul]
    rw [heq]
    exact measure_preimage_mul μG _ s
  have hCount_op : Countable H.op := H.equivOp.symm.injective.countable
  have hMeas_op : MeasurableConstSMul H.op G := by
    refine ⟨fun h ↦ ?_⟩
    have heq : (fun x : G ↦ h • x) = fun x : G ↦ ((H.equivOp.symm h : H) : G) * x := by
      ext x
      rw [hsmul_op_pt, Subgroup.smul_def, smul_eq_mul]
    rw [heq]
    exact (continuous_const_mul _).measurable
  let _ := hSMul_op; let _ := hCount_op; let _ := hMeas_op
  let _ : MeasurableSpace (G ⧸ H) := Quotient.instMeasurableSpace
  refine hD_op.quotientMeasureEqMeasurePreimage ?_
  ext U hU
  have hq_meas : Measurable (Quotient.mk (MulAction.orbitRel H.op G) : G → G ⧸ H) :=
    fun _ hV ↦ measurableSet_quotient.mp hV
  rw [horb_eq, Measure.map_apply he_meas hU, Measure.map_apply hπ_meas (he_meas hU),
    Measure.map_apply hq_meas hU]
  rfl

end QuotientHaarBridge

end QuotientGroup
