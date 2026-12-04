module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.InformationTheory.QuantumChannel.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Generalized Quantum Channels, Stinespring Dilations, and Trace Duality

This module develops the Stinespring–Naimark dilation theory, normal multiplication
representations, generalized dual channels, exact trace-class duality, and complementary-channel
operator graph theorems for operator-valued POVM densities
`P : QuantumInfo.OperatorDensityPOVM H ν` on an arbitrary complex Hilbert space `H` and arbitrary
measure space `(Ω, ν)`:

1. **Stinespring–Naimark dilation isometry (`OperatorDensityPOVM.stinespringIsometry`)**:
   continuity of `CFC.sqrt` on the positive operator cone yields `L²(ν; H)`-membership of
   `ω ↦ CFC.sqrt (P ω) ξ`, producing a linear isometry `V : H →L[ℂ] (Ω →₂[ν] H)` satisfying
   `V† ∘L V = 1`.
2. **Normal multiplication representation (`QuantumInfo.tensorFieldCLM`, `QuantumInfo.lpMulLeft`)**:
   pointwise action `(x, f) ↦ (ψ ↦ (ω ↦ f ω • x (ψ ω)))` on `Ω →₂[ν] H`, establishing
   bilinearity, adjoint compatibility `(tensorFieldCLM x f)† = tensorFieldCLM (x†) (star f)`,
   multiplicativity, and the unital `⋆`-representation `QuantumInfo.lpMulLeftStarAlgHom` of
   `L^∞(ν)`.
3. **Generalized quantum channel dual and trace duality (`OperatorDensityPOVM.dualChannelOp`,
   `OperatorDensityPOVM.dualChannelTensor`)**: unitality, complete positivity at every matrix order
   `k : ℕ`, ultraweak continuity, and exact trace-class duality
   `tr(ρ ∘L Φ*(x ⊗ f)) = ∫ ω, f ω * tr(P(ω)^{1/2} ρ P(ω)^{1/2} x) dν(ω)`
   with the sharp nuclear-norm variation bound `‖f‖_∞ ‖ρ‖₁ ‖x‖` and state normalization.
4. **Quantum-classical channel and complementary operator graph
   (`OperatorDensityPOVM.hatPsiStar`)**:
   identification `P.hatPsiStar f = P.weakIntegral f`, complete positivity, ultraweak continuity,
   and equality of the norm and ultraweak closures of `range P.hatPsiStar` with
   `P.normOperatorGraph` and `P.ultraweakOperatorGraph`, yielding the Knill–Laflamme quantum
   anticlique equivalence `IsQuantumAnticlique (range P.hatPsiStar) K ↔
   IsQuantumAnticlique P.ultraweakOperatorGraph K`.

## Main declarations

- `QuantumInfo.instStarOrderedRingLpTop`: canonical `StarOrderedRing` structure on `Lp ℂ ∞ ν`
  compatible with almost-everywhere order.
- `QuantumInfo.OperatorDensityPOVM.stinespringIsometry`,
  `QuantumInfo.OperatorDensityPOVM.inner_stinespringIsometry`,
  `QuantumInfo.OperatorDensityPOVM.isometry_stinespringIsometry`,
  `QuantumInfo.OperatorDensityPOVM.adjoint_comp_stinespringIsometry`: Stinespring–Naimark dilation
  isometry of a POVM density.
- `QuantumInfo.tensorFieldCLM`, `QuantumInfo.lpMulLeft`,
  `QuantumInfo.adjoint_tensorFieldCLM`, `QuantumInfo.tensorFieldCLM_comp`,
  `QuantumInfo.lpMulLeftStarAlgHom`: normal multiplication representation on `Ω →₂[ν] H`.
- `QuantumInfo.OperatorDensityPOVM.dualChannelOp`,
  `QuantumInfo.OperatorDensityPOVM.dualChannelTensor`,
  `QuantumInfo.OperatorDensityPOVM.inner_dualChannelTensor`,
  `QuantumInfo.OperatorDensityPOVM.dualChannelOp_map_nonneg`,
  `QuantumInfo.OperatorDensityPOVM.continuous_ultraweak_dualChannelOp`: generalized Heisenberg
  channel, complete positivity, and ultraweak continuity.
- `QuantumInfo.OperatorDensityPOVM.integrable_trace_dualChannelTensor`,
  `QuantumInfo.OperatorDensityPOVM.integral_norm_trace_dualChannelTensor_le`,
  `QuantumInfo.OperatorDensityPOVM.operatorTrace_comp_dualChannelTensor`,
  `QuantumInfo.OperatorDensityPOVM.integral_operatorTrace_sqrt_comp_sqrt`: exact trace-class
  duality, nuclear-norm variation estimate, and trace preservation.
- `QuantumInfo.OperatorDensityPOVM.hatPsiStar`,
  `QuantumInfo.OperatorDensityPOVM.hatPsiStar_apply_eq_weakIntegral`,
  `QuantumInfo.OperatorDensityPOVM.hatPsiStar_map_nonneg`,
  `QuantumInfo.OperatorDensityPOVM.continuous_ultraweak_hatPsiStar`,
  `QuantumInfo.OperatorDensityPOVM.topologicalClosure_range_hatPsiStar_eq_normOperatorGraph`,
  `QuantumInfo.OperatorDensityPOVM.ultraweakClosure_range_hatPsiStar_eq_ultraweakOperatorGraph`,
  `QuantumInfo.OperatorDensityPOVM.isQuantumAnticlique_range_hatPsiStar_iff`,
  `QuantumInfo.exists_stinespringIsometry_and_hatPsiStar_witness`: quantum-classical channel,
  complementary operator graph theorems, quantum anticlique equivalence, and concrete witness.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace Topology lp

namespace QuantumInfo

section LpStarOrder

/-- Canonical `StarOrderedRing` structure on `Lp ℂ ∞ ν` compatible with the almost-everywhere
partial order from `MeasureTheory.LpOrder`. -/
scoped instance instStarOrderedRingLpTop {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} :
    StarOrderedRing (Lp ℂ ∞ ν) := by
  refine StarOrderedRing.of_nonneg_iff' (fun {_ _} h z ↦ add_le_add le_rfl h) fun f ↦ ?_
  constructor
  · intro hf
    let g : Ω → ℂ := fun ω ↦ ((Real.sqrt (f ω).re : ℝ) : ℂ)
    have hg_meas : AEStronglyMeasurable g ν :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
    have hg_bound : ∀ᵐ ω ∂ν, ‖g ω‖ ≤ Real.sqrt ‖f‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top f] with ω hω
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((Complex.re_le_norm (f ω)).trans hω)
    have hg : MemLp g ∞ ν := memLp_top_of_bound hg_meas (Real.sqrt ‖f‖) hg_bound
    refine ⟨hg.toLp g, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_mul (star (hg.toLp g)) (hg.toLp g), Lp.coeFn_star (hg.toLp g),
      MemLp.coeFn_toLp hg, (Lp.coeFn_nonneg f).mpr hf] with ω hmul hstar hs hpos
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hs]
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hpos
    have hf_eq : f ω = ((f ω).re : ℂ) := Complex.ext rfl him.symm
    rw [hf_eq]
    simp only [g, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
  · rintro ⟨s, rfl⟩
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_mul (star s) s, Lp.coeFn_star s] with ω hmul hstar
    rw [Pi.zero_apply, hmul, Pi.mul_apply, hstar, Pi.star_apply]
    exact star_mul_self_nonneg (s ω)

end LpStarOrder

/-! ### Stinespring–Naimark Isometry of an Operator-Valued POVM Density -/

namespace OperatorDensityPOVM

section Stinespring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

private lemma continuousOn_cfc_sqrt :
    ContinuousOn (CFC.sqrt : (H →L[ℂ] H) → (H →L[ℂ] H)) { T : H →L[ℂ] H | 0 ≤ T } :=
  ContinuousOn.cfcₙ_nnreal_of_mem_nhdsSet NNReal.sqrt Filter.univ_mem continuousOn_id

/-- Pointwise application `ω ↦ CFC.sqrt (P ω) ξ` is almost-everywhere strongly measurable for
every vector `ξ : H`. -/
theorem aestronglyMeasurable_sqrt_apply (P : OperatorDensityPOVM H ν) (ξ : H) :
    AEStronglyMeasurable (fun ω ↦ CFC.sqrt (P ω) ξ) ν := by
  let s : Set (H →L[ℂ] H) := { T : H →L[ℂ] H | 0 ≤ T }
  let Psub : Ω → s := fun ω ↦ ⟨P ω, P.nonneg ω⟩
  have hPsub : AEStronglyMeasurable Psub ν :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp P.aestronglyMeasurable
  have hcont : Continuous (s.domRestrict (CFC.sqrt : (H →L[ℂ] H) → (H →L[ℂ] H))) :=
    continuousOn_iff_continuous_domRestrict.mp continuousOn_cfc_sqrt
  have hsqrt : AEStronglyMeasurable (fun ω ↦ CFC.sqrt (P ω)) ν :=
    hcont.comp_aestronglyMeasurable hPsub
  exact (ContinuousLinearMap.apply ℂ H ξ).continuous.comp_aestronglyMeasurable hsqrt

/-- For every `ξ : H`, the square-root orbit `ω ↦ CFC.sqrt (P ω) ξ` belongs to `L²(ν; H)`. -/
theorem memLp_sqrt_apply (P : OperatorDensityPOVM H ν) (ξ : H) :
    MemLp (fun ω ↦ CFC.sqrt (P ω) ξ) 2 ν := by
  rw [memLp_two_iff_integrable_sq_norm (P.aestronglyMeasurable_sqrt_apply ξ)]
  have hint : Integrable (fun ω ↦ (⟪ξ, P ω ξ⟫_ℂ).re) ν :=
    Complex.reCLM.integrable_comp (P.integrable_inner_self ξ)
  simpa only [Complex.reCLM_apply, ← P.norm_sq_sqrt_apply] using hint

/-- Integrability of `ω ↦ ‖CFC.sqrt (P ω) ξ‖ ^ 2` for every `ξ : H`. -/
theorem integrable_norm_sq_sqrt_apply (P : OperatorDensityPOVM H ν) (ξ : H) :
    Integrable (fun ω ↦ ‖CFC.sqrt (P ω) ξ‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (P.aestronglyMeasurable_sqrt_apply ξ)).mp
    (P.memLp_sqrt_apply ξ)

/-- Normalization `∫ ω, ‖CFC.sqrt (P ω) ξ‖ ^ 2 ∂ν = ‖ξ‖ ^ 2` for every `ξ : H`. -/
theorem integral_norm_sq_sqrt_apply (P : OperatorDensityPOVM H ν) (ξ : H) :
    ∫ ω, ‖CFC.sqrt (P ω) ξ‖ ^ 2 ∂ν = ‖ξ‖ ^ 2 := by
  have h1 := Complex.reCLM.integral_comp_comm (P.integrable_inner_self ξ)
  have h2 : ∫ ω, ⟪ξ, P ω ξ⟫_ℂ ∂ν = ⟪ξ, ξ⟫_ℂ := P.integral_inner_self ξ
  change ∫ ω, (⟪ξ, P ω ξ⟫_ℂ).re ∂ν = (∫ ω, ⟪ξ, P ω ξ⟫_ℂ ∂ν).re at h1
  rw [h2, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h1
  simpa only [P.norm_sq_sqrt_apply] using h1

/-- The Stinespring–Naimark dilation isometry `V : H →L[ℂ] (Ω →₂[ν] H)` of an operator-valued
POVM density `P`, sending `ξ ↦ (ω ↦ CFC.sqrt (P ω) ξ)`. -/
def stinespringIsometry (P : OperatorDensityPOVM H ν) : H →L[ℂ] (Ω →₂[ν] H) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ (P.memLp_sqrt_apply ξ).toLp (fun ω ↦ CFC.sqrt (P ω) ξ)
      map_add' := fun ξ η ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (P.memLp_sqrt_apply (ξ + η)),
          Lp.coeFn_add ((P.memLp_sqrt_apply ξ).toLp _) ((P.memLp_sqrt_apply η).toLp _),
          MemLp.coeFn_toLp (P.memLp_sqrt_apply ξ),
          MemLp.coeFn_toLp (P.memLp_sqrt_apply η)] with ω h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, map_add]
      map_smul' := fun c ξ ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (P.memLp_sqrt_apply (c • ξ)),
          Lp.coeFn_smul c ((P.memLp_sqrt_apply ξ).toLp _),
          MemLp.coeFn_toLp (P.memLp_sqrt_apply ξ)] with ω h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, map_smul] }
    1
    fun ξ ↦ by
      rw [one_mul]
      let v := (P.memLp_sqrt_apply ξ).toLp (fun ω ↦ CFC.sqrt (P ω) ξ)
      have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      have h2 : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      have heq : (fun ω ↦ ⟪v ω, v ω⟫_ℂ) =ᵐ[ν] fun ω ↦ ⟪ξ, P ω ξ⟫_ℂ := by
        filter_upwards [MemLp.coeFn_toLp (P.memLp_sqrt_apply ξ)] with ω hω
        rw [hω, ← P.inner_eq_inner_sqrt ω ξ ξ]
      have hinner : ⟪v, v⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
        rw [L2.inner_def, integral_congr_ae heq]
        exact P.integral_inner_self ξ
      have hsq : ‖v‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [← h1, ← h2, hinner]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

/-- Pointwise evaluation of `OperatorDensityPOVM.stinespringIsometry` in `L²(ν; H)`. -/
@[simp, grind =]
theorem stinespringIsometry_apply (P : OperatorDensityPOVM H ν) (ξ : H) :
    P.stinespringIsometry ξ = (P.memLp_sqrt_apply ξ).toLp (fun ω ↦ CFC.sqrt (P ω) ξ) :=
  LinearMap.mkContinuous_apply _ _ _ ξ

/-- Almost-everywhere evaluation of `P.stinespringIsometry ξ` as `ω ↦ CFC.sqrt (P ω) ξ`. -/
theorem stinespringIsometry_apply_ae (P : OperatorDensityPOVM H ν) (ξ : H) :
    (P.stinespringIsometry ξ) =ᵐ[ν] fun ω ↦ CFC.sqrt (P ω) ξ := by
  filter_upwards [MemLp.coeFn_toLp (P.memLp_sqrt_apply ξ)] with ω hω
  simpa only [stinespringIsometry_apply] using hω

/-- Inner-product preservation `⟪P.stinespringIsometry ξ, P.stinespringIsometry η⟫_ℂ = ⟪ξ, η⟫_ℂ`
for all `ξ, η : H`. -/
@[grind =]
theorem inner_stinespringIsometry (P : OperatorDensityPOVM H ν) (ξ η : H) :
    ⟪P.stinespringIsometry ξ, P.stinespringIsometry η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [L2.inner_def]
  have heq : (fun ω ↦ ⟪(P.stinespringIsometry ξ) ω, (P.stinespringIsometry η) ω⟫_ℂ) =ᵐ[ν]
      fun ω ↦ ⟪ξ, P ω η⟫_ℂ := by
    filter_upwards [P.stinespringIsometry_apply_ae ξ,
      P.stinespringIsometry_apply_ae η] with ω hξ hη
    rw [hξ, hη, ← P.inner_eq_inner_sqrt ω ξ η]
  rw [integral_congr_ae heq, P.integral_inner ξ η]

/-- Norm preservation `‖P.stinespringIsometry ξ‖ = ‖ξ‖` for all `ξ : H`. -/
theorem norm_stinespringIsometry (P : OperatorDensityPOVM H ν) (ξ : H) :
    ‖P.stinespringIsometry ξ‖ = ‖ξ‖ := by
  have h1 : (⟪P.stinespringIsometry ξ, P.stinespringIsometry ξ⟫_ℂ).re =
      ‖P.stinespringIsometry ξ‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have h2 : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hsq : ‖P.stinespringIsometry ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← h1, ← h2, P.inner_stinespringIsometry]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Contraction bound `‖P.stinespringIsometry ξ‖ ≤ ‖ξ‖` for all `ξ : H`. -/
theorem norm_stinespringIsometry_apply_le (P : OperatorDensityPOVM H ν) (ξ : H) :
    ‖P.stinespringIsometry ξ‖ ≤ ‖ξ‖ :=
  (P.norm_stinespringIsometry ξ).le

/-- `P.stinespringIsometry` is an isometry `H → (Ω →₂[ν] H)`. -/
theorem isometry_stinespringIsometry (P : OperatorDensityPOVM H ν) :
    Isometry P.stinespringIsometry :=
  AddMonoidHomClass.isometry_of_norm P.stinespringIsometry P.norm_stinespringIsometry

/-- Left-inverse adjoint identity `(P.stinespringIsometry)† ∘L P.stinespringIsometry = 1`. -/
@[simp]
theorem adjoint_comp_stinespringIsometry (P : OperatorDensityPOVM H ν) :
    (P.stinespringIsometry)† ∘L P.stinespringIsometry = 1 := by
  ext η
  refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    P.inner_stinespringIsometry, one_apply_eq_self]

/-- Operator-norm contraction bound `‖P.stinespringIsometry‖ ≤ 1`. -/
theorem norm_stinespringIsometry_le (P : OperatorDensityPOVM H ν) :
    ‖P.stinespringIsometry‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]
    exact P.norm_stinespringIsometry_apply_le ξ

end Stinespring

end OperatorDensityPOVM

/-! ### Normal Multiplication Representation on `Ω →₂[ν] H` -/

section TensorField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Pointwise multiplication and operator action `ω ↦ f ω • x (ψ ω)` preserves `L²(ν; H)`
membership whenever `x : H →L[ℂ] H`, `f : Lp ℂ ∞ ν`, and `ψ : Ω →₂[ν] H`. -/
theorem memLp_tensorField (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) (ψ : Ω →₂[ν] H) :
    MemLp (fun ω ↦ f ω • x (ψ ω)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f ω • x (ψ ω)) ν :=
    (Lp.aestronglyMeasurable f).smul
      (x.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ))
  refine (Lp.memLp ψ).of_le_mul (c := ‖x‖ * ‖f‖) hmeas ?_
  filter_upwards [Lp.ae_norm_le_norm_top f] with ω hf
  rw [norm_smul, mul_comm ‖x‖ ‖f‖, mul_assoc]
  exact mul_le_mul hf (x.le_opNorm (ψ ω)) (norm_nonneg _) (norm_nonneg f)

/-- Normal operator-multiplication action `tensorFieldCLM x f : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)`
sending `ψ ↦ (ω ↦ f ω • x (ψ ω))` for `x : H →L[ℂ] H` and `f : Lp ℂ ∞ ν`. -/
def tensorFieldCLM (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_tensorField x f ψ).toLp (fun ω ↦ f ω • x (ψ ω))
      map_add' := fun ψ₁ ψ₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_tensorField x f (ψ₁ + ψ₂)),
          Lp.coeFn_add ((memLp_tensorField x f ψ₁).toLp _) ((memLp_tensorField x f ψ₂).toLp _),
          MemLp.coeFn_toLp (memLp_tensorField x f ψ₁),
          MemLp.coeFn_toLp (memLp_tensorField x f ψ₂),
          Lp.coeFn_add ψ₁ ψ₂] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add, smul_add]
      map_smul' := fun c ψ ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (memLp_tensorField x f (c • ψ)),
          Lp.coeFn_smul c ((memLp_tensorField x f ψ).toLp _),
          MemLp.coeFn_toLp (memLp_tensorField x f ψ),
          Lp.coeFn_smul c ψ] with ω h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul, smul_comm] }
    (‖x‖ * ‖f‖)
    fun ψ ↦ by
      let c : ℂ := ((‖x‖ * ‖f‖ : ℝ) : ℂ)
      have hc_nonneg : 0 ≤ ‖x‖ * ‖f‖ := mul_nonneg (norm_nonneg x) (norm_nonneg f)
      have hc_norm : ‖c‖ = ‖x‖ * ‖f‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
      have hae : ∀ᵐ ω ∂ν,
          ‖((memLp_tensorField x f ψ).toLp (fun ω' ↦ f ω' • x (ψ ω'))) ω‖ ≤ ‖(c • ψ) ω‖ := by
        filter_upwards [MemLp.coeFn_toLp (memLp_tensorField x f ψ),
          Lp.coeFn_smul c ψ, Lp.ae_norm_le_norm_top f] with ω h1 h2 hf
        rw [h1, h2, Pi.smul_apply, norm_smul, norm_smul, hc_norm, mul_comm ‖x‖ ‖f‖, mul_assoc]
        exact mul_le_mul hf (x.le_opNorm (ψ ω)) (norm_nonneg _) (norm_nonneg f)
      calc
        ‖(memLp_tensorField x f ψ).toLp (fun ω ↦ f ω • x (ψ ω))‖
            ≤ ‖c • ψ‖ := Lp.norm_le_norm_of_ae_le hae
        _ = ‖c‖ * ‖ψ‖ := norm_smul c ψ
        _ = ‖x‖ * ‖f‖ * ‖ψ‖ := by rw [hc_norm]

/-- Pointwise evaluation of `QuantumInfo.tensorFieldCLM` in `L²(ν; H)`. -/
@[simp, grind =]
theorem tensorFieldCLM_apply (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) (ψ : Ω →₂[ν] H) :
    tensorFieldCLM x f ψ = (memLp_tensorField x f ψ).toLp (fun ω ↦ f ω • x (ψ ω)) :=
  LinearMap.mkContinuous_apply _ _ _ ψ

/-- Almost-everywhere evaluation of `tensorFieldCLM x f ψ` as `ω ↦ f ω • x (ψ ω)`. -/
theorem tensorFieldCLM_apply_ae (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) (ψ : Ω →₂[ν] H) :
    (tensorFieldCLM x f ψ) =ᵐ[ν] fun ω ↦ f ω • x (ψ ω) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_tensorField x f ψ)] with ω hω
  simpa only [tensorFieldCLM_apply] using hω

/-- Operator-norm bound `‖tensorFieldCLM x f‖ ≤ ‖x‖ * ‖f‖`. -/
theorem norm_tensorFieldCLM_le (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    ‖tensorFieldCLM x f‖ ≤ ‖x‖ * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg x) (norm_nonneg f)) _

/-- Inner-product evaluation `⟪φ, tensorFieldCLM x f ψ⟫_ℂ = ∫ ω, f ω * ⟪φ ω, x (ψ ω)⟫_ℂ ∂ν`. -/
@[grind =]
theorem inner_tensorFieldCLM (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) (φ ψ : Ω →₂[ν] H) :
    ⟪φ, tensorFieldCLM x f ψ⟫_ℂ = ∫ ω, f ω * ⟪φ ω, x (ψ ω)⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tensorFieldCLM_apply_ae x f ψ] with ω hω
  rw [hω, inner_smul_right]

/-- Left multiplication operator `lpMulLeft f = tensorFieldCLM 1 f` on `Ω →₂[ν] H` for
`f : Lp ℂ ∞ ν`. -/
def lpMulLeft (f : Lp ℂ ∞ ν) : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H) :=
  tensorFieldCLM 1 f

/-- Definitional characterization of `QuantumInfo.lpMulLeft`. -/
theorem lpMulLeft_def (f : Lp ℂ ∞ ν) : lpMulLeft (H := H) f = tensorFieldCLM 1 f :=
  rfl

/-- Almost-everywhere action of `lpMulLeft f` on `ψ : Ω →₂[ν] H`. -/
theorem lpMulLeft_apply_ae (f : Lp ℂ ∞ ν) (ψ : Ω →₂[ν] H) :
    (lpMulLeft f ψ) =ᵐ[ν] fun ω ↦ f ω • ψ ω := by
  filter_upwards [tensorFieldCLM_apply_ae (1 : H →L[ℂ] H) f ψ] with ω hω
  simpa only [lpMulLeft_def, one_apply_eq_self] using hω

/-- Unit law `tensorFieldCLM 1 1 = 1`. -/
@[simp]
theorem tensorFieldCLM_one_one :
    tensorFieldCLM (1 : H →L[ℂ] H) (1 : Lp ℂ ∞ ν) = 1 := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae (1 : H →L[ℂ] H) (1 : Lp ℂ ∞ ν) ψ,
    Lp.coeFn_one (E := ℂ) (μ := ν)] with ω h1 h2
  rw [h1, h2]
  simp

/-- Left zero law `tensorFieldCLM 0 f = 0`. -/
@[simp]
theorem tensorFieldCLM_zero_left (f : Lp ℂ ∞ ν) :
    tensorFieldCLM (0 : H →L[ℂ] H) f = 0 := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae (0 : H →L[ℂ] H) f ψ,
    Lp.coeFn_zero H 2 ν] with ω h1 h2
  rw [h1, zero_apply, smul_zero, zero_apply, h2]
  rfl

/-- Right zero law `tensorFieldCLM x 0 = 0`. -/
@[simp]
theorem tensorFieldCLM_zero_right (x : H →L[ℂ] H) :
    tensorFieldCLM x (0 : Lp ℂ ∞ ν) = 0 := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae x (0 : Lp ℂ ∞ ν) ψ,
    Lp.coeFn_zero ℂ ∞ ν, Lp.coeFn_zero H 2 ν] with ω h1 h2 h3
  rw [h1, h2, Pi.zero_apply, zero_smul, zero_apply, h3]
  rfl

/-- Left additivity `tensorFieldCLM (x₁ + x₂) f = tensorFieldCLM x₁ f + tensorFieldCLM x₂ f`. -/
theorem tensorFieldCLM_add_left (x₁ x₂ : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    tensorFieldCLM (x₁ + x₂) f = tensorFieldCLM x₁ f + tensorFieldCLM x₂ f := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae (x₁ + x₂) f ψ,
    Lp.coeFn_add (tensorFieldCLM x₁ f ψ) (tensorFieldCLM x₂ f ψ),
    tensorFieldCLM_apply_ae x₁ f ψ, tensorFieldCLM_apply_ae x₂ f ψ] with ω h1 h2 h3 h4
  rw [h1, add_apply, add_apply, h2, Pi.add_apply, h3, h4, smul_add]

/-- Right additivity `tensorFieldCLM x (f₁ + f₂) = tensorFieldCLM x f₁ + tensorFieldCLM x f₂`. -/
theorem tensorFieldCLM_add_right (x : H →L[ℂ] H) (f₁ f₂ : Lp ℂ ∞ ν) :
    tensorFieldCLM x (f₁ + f₂) = tensorFieldCLM x f₁ + tensorFieldCLM x f₂ := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae x (f₁ + f₂) ψ,
    Lp.coeFn_add (tensorFieldCLM x f₁ ψ) (tensorFieldCLM x f₂ ψ),
    tensorFieldCLM_apply_ae x f₁ ψ, tensorFieldCLM_apply_ae x f₂ ψ,
    Lp.coeFn_add f₁ f₂] with ω h1 h2 h3 h4 h5
  rw [h1, add_apply, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_smul]

/-- Left scalar homogeneity `tensorFieldCLM (c • x) f = c • tensorFieldCLM x f`. -/
theorem tensorFieldCLM_smul_left (c : ℂ) (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    tensorFieldCLM (c • x) f = c • tensorFieldCLM x f := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae (c • x) f ψ,
    Lp.coeFn_smul c (tensorFieldCLM x f ψ),
    tensorFieldCLM_apply_ae x f ψ] with ω h1 h2 h3
  rw [h1, smul_apply, smul_apply, h2, Pi.smul_apply, h3, smul_comm]

/-- Right scalar homogeneity `tensorFieldCLM x (c • f) = c • tensorFieldCLM x f`. -/
theorem tensorFieldCLM_smul_right (c : ℂ) (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    tensorFieldCLM x (c • f) = c • tensorFieldCLM x f := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae x (c • f) ψ,
    Lp.coeFn_smul c (tensorFieldCLM x f ψ),
    tensorFieldCLM_apply_ae x f ψ, Lp.coeFn_smul c f] with ω h1 h2 h3 h4
  rw [h1, smul_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_assoc]

/-- Multiplicative law
`tensorFieldCLM x₁ f₁ ∘L tensorFieldCLM x₂ f₂ = tensorFieldCLM (x₁ ∘L x₂) (f₁ * f₂)`. -/
theorem tensorFieldCLM_comp (x₁ x₂ : H →L[ℂ] H) (f₁ f₂ : Lp ℂ ∞ ν) :
    tensorFieldCLM x₁ f₁ ∘L tensorFieldCLM x₂ f₂ = tensorFieldCLM (x₁ ∘L x₂) (f₁ * f₂) := by
  ext1 ψ
  apply Lp.ext
  filter_upwards [tensorFieldCLM_apply_ae x₁ f₁ (tensorFieldCLM x₂ f₂ ψ),
    tensorFieldCLM_apply_ae x₂ f₂ ψ,
    tensorFieldCLM_apply_ae (x₁ ∘L x₂) (f₁ * f₂) ψ,
    Lp.coeFn_mul f₁ f₂] with ω h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, h4, Pi.mul_apply, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul]

section CompleteTensorField

variable [CompleteSpace H]

/-- Adjoint formula `(tensorFieldCLM x f)† = tensorFieldCLM (x†) (star f)`. -/
@[simp]
theorem adjoint_tensorFieldCLM (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    (tensorFieldCLM x f)† = tensorFieldCLM (x†) (star f) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tensorFieldCLM_apply_ae (x†) (star f) ψ,
    tensorFieldCLM_apply_ae x f φ, Lp.coeFn_star f] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.star_apply, inner_smul_left, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, starRingEnd_apply, star_star, mul_comm]

/-- Star compatibility `star (tensorFieldCLM x f) = tensorFieldCLM (star x) (star f)`. -/
@[simp]
theorem star_tensorFieldCLM (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    star (tensorFieldCLM x f) = tensorFieldCLM (star x) (star f) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_tensorFieldCLM]

variable (H ν) in
/-- Normal unital `⋆`-algebra representation `Lp ℂ ∞ ν →⋆ₐ[ℂ] ((Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H))`
given by `f ↦ tensorFieldCLM 1 f`. -/
def lpMulLeftStarAlgHom : Lp ℂ ∞ ν →⋆ₐ[ℂ] ((Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) where
  toFun := lpMulLeft
  map_one' := tensorFieldCLM_one_one
  map_mul' f₁ f₂ := by
    change tensorFieldCLM (1 : H →L[ℂ] H) (f₁ * f₂) =
      tensorFieldCLM (1 : H →L[ℂ] H) f₁ ∘L tensorFieldCLM (1 : H →L[ℂ] H) f₂
    rw [tensorFieldCLM_comp]
    rfl
  map_zero' := tensorFieldCLM_zero_right 1
  map_add' := tensorFieldCLM_add_right 1
  commutes' c := by
    change tensorFieldCLM (1 : H →L[ℂ] H) (algebraMap ℂ (Lp ℂ ∞ ν) c) =
      algebraMap ℂ ((Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) c
    rw [Algebra.algebraMap_eq_smul_one, tensorFieldCLM_smul_right, tensorFieldCLM_one_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    change tensorFieldCLM (1 : H →L[ℂ] H) (star f) = star (tensorFieldCLM (1 : H →L[ℂ] H) f)
    rw [star_tensorFieldCLM, star_one]

/-- Definitional characterization of `QuantumInfo.lpMulLeftStarAlgHom`. -/
theorem lpMulLeftStarAlgHom_def (f : Lp ℂ ∞ ν) :
    lpMulLeftStarAlgHom H ν f = lpMulLeft f :=
  rfl

/-- Pointwise evaluation of `QuantumInfo.lpMulLeftStarAlgHom`. -/
@[simp, grind =]
theorem lpMulLeftStarAlgHom_apply (f : Lp ℂ ∞ ν) :
    lpMulLeftStarAlgHom H ν f = tensorFieldCLM 1 f :=
  rfl

end CompleteTensorField

end TensorField

/-! ### Generalized Quantum Channel Dual `Φ*` and Trace Duality -/

namespace OperatorDensityPOVM

section DualChannel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Generalized Heisenberg dual channel `P.dualChannelOp T = V† ∘L T ∘L V` associated with the
Stinespring–Naimark isometry `V = P.stinespringIsometry`. -/
def dualChannelOp (P : OperatorDensityPOVM H ν)
    (T : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) : H →L[ℂ] H :=
  (P.stinespringIsometry)† ∘L T ∘L P.stinespringIsometry

/-- Definitional characterization of `OperatorDensityPOVM.dualChannelOp`. -/
theorem dualChannelOp_def (P : OperatorDensityPOVM H ν)
    (T : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) :
    P.dualChannelOp T = (P.stinespringIsometry)† ∘L T ∘L P.stinespringIsometry :=
  rfl

/-- Generalized tensor-product Heisenberg dual channel `P.dualChannelTensor x f =
P.dualChannelOp (tensorFieldCLM x f)` for `x : H →L[ℂ] H` and `f : Lp ℂ ∞ ν`. -/
def dualChannelTensor (P : OperatorDensityPOVM H ν) (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    H →L[ℂ] H :=
  P.dualChannelOp (tensorFieldCLM x f)

/-- Definitional characterization of `OperatorDensityPOVM.dualChannelTensor`. -/
theorem dualChannelTensor_def (P : OperatorDensityPOVM H ν) (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    P.dualChannelTensor x f = P.dualChannelOp (tensorFieldCLM x f) :=
  rfl

/-- Matrix-element formula for `P.dualChannelTensor`:
`⟪ξ, P.dualChannelTensor x f η⟫_ℂ = ∫ ω, f ω * ⟪CFC.sqrt (P ω) ξ, x (CFC.sqrt (P ω) η)⟫_ℂ ∂ν`. -/
@[simp, grind =]
theorem inner_dualChannelTensor (P : OperatorDensityPOVM H ν) (x : H →L[ℂ] H)
    (f : Lp ℂ ∞ ν) (ξ η : H) :
    ⟪ξ, P.dualChannelTensor x f η⟫_ℂ =
      ∫ ω, f ω * ⟪CFC.sqrt (P ω) ξ, x (CFC.sqrt (P ω) η)⟫_ℂ ∂ν := by
  rw [dualChannelTensor_def, dualChannelOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_tensorFieldCLM]
  refine integral_congr_ae ?_
  filter_upwards [P.stinespringIsometry_apply_ae ξ,
    P.stinespringIsometry_apply_ae η] with ω hξ hη
  rw [hξ, hη]

/-- Contraction bound `‖P.dualChannelOp T‖ ≤ ‖T‖`. -/
theorem norm_dualChannelOp_le (P : OperatorDensityPOVM H ν)
    (T : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) :
    ‖P.dualChannelOp T‖ ≤ ‖T‖ := by
  rw [dualChannelOp_def]
  have h1 : ‖(P.stinespringIsometry)†‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact P.norm_stinespringIsometry_le
  calc
    ‖(P.stinespringIsometry)† ∘L T ∘L P.stinespringIsometry‖
        ≤ ‖(P.stinespringIsometry)†‖ * ‖T ∘L P.stinespringIsometry‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * ‖P.stinespringIsometry‖) :=
          mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le T P.stinespringIsometry)
            (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖T‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left P.norm_stinespringIsometry_le (norm_nonneg T))
            zero_le_one
    _ = ‖T‖ := by ring

/-- Operator-norm bound `‖P.dualChannelTensor x f‖ ≤ ‖x‖ * ‖f‖`. -/
theorem norm_dualChannelTensor_le (P : OperatorDensityPOVM H ν) (x : H →L[ℂ] H)
    (f : Lp ℂ ∞ ν) :
    ‖P.dualChannelTensor x f‖ ≤ ‖x‖ * ‖f‖ :=
  (P.norm_dualChannelOp_le (tensorFieldCLM x f)).trans (norm_tensorFieldCLM_le x f)

/-- Unitality `P.dualChannelOp 1 = 1`. -/
@[simp]
theorem dualChannelOp_one (P : OperatorDensityPOVM H ν) : P.dualChannelOp 1 = 1 := by
  rw [dualChannelOp_def]
  change (P.stinespringIsometry)† ∘L P.stinespringIsometry = 1
  exact P.adjoint_comp_stinespringIsometry

/-- Unitality `P.dualChannelTensor 1 1 = 1`. -/
@[simp]
theorem dualChannelTensor_one_one (P : OperatorDensityPOVM H ν) :
    P.dualChannelTensor 1 1 = 1 := by
  rw [dualChannelTensor_def, tensorFieldCLM_one_one, P.dualChannelOp_one]

/-- Adjoint preservation `P.dualChannelOp (star T) = star (P.dualChannelOp T)`. -/
@[simp]
theorem dualChannelOp_star (P : OperatorDensityPOVM H ν)
    (T : (Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H)) :
    P.dualChannelOp (star T) = star (P.dualChannelOp T) := by
  rw [dualChannelOp_def, dualChannelOp_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Complete positivity of `P.dualChannelOp` at all matrix orders `k : ℕ`. -/
theorem dualChannelOp_map_nonneg (P : OperatorDensityPOVM H ν) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) ((Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H))) (hM : 0 ≤ M) :
    0 ≤ M.map P.dualChannelOp := by
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM] at hM ⊢
  intro ξ
  let η : PiLp 2 (fun _ : Fin k ↦ (Ω →₂[ν] H)) :=
    WithLp.toLp 2 (fun p ↦ P.stinespringIsometry (ξ p))
  have hsum : (∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, (M.map P.dualChannelOp) p q (ξ q)⟫_ℂ) =
      ∑ p : Fin k, ∑ q : Fin k, ⟪η p, M p q (η q)⟫_ℂ := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    change ⟪ξ p, ((P.stinespringIsometry)† ∘L M p q ∘L P.stinespringIsometry) (ξ q)⟫_ℂ =
      ⟪P.stinespringIsometry (ξ p), M p q (P.stinespringIsometry (ξ q))⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hsum]
  exact hM η

/-- Ultraweak continuity of `T ↦ P.dualChannelOp T`. -/
theorem continuous_ultraweak_dualChannelOp (P : OperatorDensityPOVM H ν) :
    Continuous fun T : ContinuousLinearMapUltraweak ℂ (Ω →₂[ν] H) (Ω →₂[ν] H) ↦
      ContinuousLinearMapUltraweak.ofCLM (P.dualChannelOp T.toCLM) := by
  refine ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
    fun ξ η ↦ ?_
  let V := P.stinespringIsometry
  refine (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    (lp.ampliation ℕ 2 V ξ) (lp.ampliation ℕ 2 V η)).congr fun T ↦ ?_
  change ⟪lp.ampliation ℕ 2 V η, lp.ampliation ℕ 2 T.toCLM (lp.ampliation ℕ 2 V ξ)⟫_ℂ =
    ⟪η, lp.ampliation ℕ 2 (V† ∘L T.toCLM ∘L V) ξ⟫_ℂ
  rw [lp.ampliation_comp, lp.ampliation_comp, ← lp.adjoint_ampliation,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-! #### Exact Trace-Class Duality and Nuclear Norm Bound -/

/-- For any trace-class operator `ρ` on `H`, bounded operator `x : H →L[ℂ] H`, and `ω : Ω`,
the operator `CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x` belongs to the trace-class ideal. -/
theorem sqrt_comp_mul_sqrt_comp_mem_traceClass (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (x : H →L[ℂ] H) (ω : Ω) :
    CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hρ
  have hrew : CFC.sqrt (P ω) ∘L ((S₂)† ∘L S₁) ∘L CFC.sqrt (P ω) ∘L x =
      (CFC.sqrt (P ω) ∘L (S₂)†) ∘L (S₁ ∘L CFC.sqrt (P ω) ∘L x) := by
    ext v
    rfl
  rw [hrew]
  exact (hS₂.adjoint.comp_left (CFC.sqrt (P ω))).comp_mem_traceClass
    (hS₁.comp_right (CFC.sqrt (P ω) ∘L x))

private lemma aestronglyMeasurable_tsum_countable {Ω' α E : Type*} [MeasurableSpace Ω']
    {ν' : Measure Ω'} [NormedAddCommGroup E] [SecondCountableTopology E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [Countable α]
    (F : α → Ω' → E) (hF_meas : ∀ a, AEStronglyMeasurable (F a) ν') :
    AEStronglyMeasurable (fun ω ↦ ∑' a, F a ω) ν' :=
  (AEMeasurable.tsum fun a ↦ (hF_meas a).aemeasurable).aestronglyMeasurable

private lemma lintegral_tsum_ofReal_countable {Ω' α : Type*} [MeasurableSpace Ω']
    {ν' : Measure Ω'} [Countable α] (F : α → Ω' → ℝ)
    (hF_int : ∀ a, Integrable (F a) ν') (hF_nonneg : ∀ a ω, 0 ≤ F a ω)
    (hF_sum : ∀ ω, Summable (fun a ↦ F a ω)) :
    ∫⁻ ω, ENNReal.ofReal (∑' a, F a ω) ∂ν' = ∑' a, ENNReal.ofReal (∫ ω, F a ω ∂ν') := by
  have hrew : (fun ω ↦ ENNReal.ofReal (∑' a, F a ω)) =
      fun ω ↦ ∑' a, ENNReal.ofReal (F a ω) := by
    ext ω
    exact ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hF_nonneg a ω) (hF_sum ω)
  rw [hrew, lintegral_tsum fun a ↦ (hF_int a).1.aemeasurable.ennreal_ofReal]
  refine tsum_congr fun a ↦ ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hF_int a) (ae_of_all _ (hF_nonneg a))).symm

private lemma tsum_subtype_eq_tsum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (J : Set ι) (g : ι → E) (hg : ∀ i, i ∉ J → g i = 0) :
    (∑' j : J, g j.1) = ∑' i : ι, g i :=
  tsum_subtype_eq_of_support_subset fun i hi ↦ by_contra fun hiJ ↦ hi (hg i hiJ)

private lemma trace_duality_aux (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    {ι : Type*} (b : HilbertBasis ι ℂ H) (S₁ S₂ : H →L[ℂ] H)
    (hS₁ : S₁.IsHilbertSchmidt) (hS₂ : S₂.IsHilbertSchmidt)
    (hρ_eq : ρ = (S₂)† ∘L S₁)
    (hS₁_sq : S₁.hilbertSchmidtNorm ^ 2 = ρ.nuclearENorm.toReal)
    (hS₂_sq : S₂.hilbertSchmidtNorm ^ 2 = ρ.nuclearENorm.toReal)
    (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    Integrable
        (fun ω ↦ f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace) ν ∧
      (∫ ω, ‖f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace‖ ∂ν ≤
        ‖f‖ * ρ.nuclearENorm.toReal * ‖x‖) ∧
      ((ρ ∘L P.dualChannelTensor x f).operatorTrace =
        ∫ ω, f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace ∂ν) := by
  let T₁ : H →L[ℂ] H := (S₁)†
  let T₂ : H →L[ℂ] H := (S₂)†
  have hT₁ : T₁.IsHilbertSchmidt := hS₁.adjoint
  have hT₂ : T₂.IsHilbertSchmidt := hS₂.adjoint
  have hT₁_sum : Summable fun i : ι ↦ ‖T₁ (b i)‖ ^ 2 := hT₁.summable_norm_sq_apply b
  have hT₂_sum : Summable fun i : ι ↦ ‖T₂ (b i)‖ ^ 2 := hT₂.summable_norm_sq_apply b
  have hT₁_tsum : (∑' i : ι, ‖T₁ (b i)‖ ^ 2) = ρ.nuclearENorm.toReal := by
    rw [hT₁.tsum_norm_sq_apply b, ContinuousLinearMap.hilbertSchmidtNorm_adjoint, hS₁_sq]
  have hT₂_tsum : (∑' i : ι, ‖T₂ (b i)‖ ^ 2) = ρ.nuclearENorm.toReal := by
    rw [hT₂.tsum_norm_sq_apply b, ContinuousLinearMap.hilbertSchmidtNorm_adjoint, hS₂_sq]
  let J : Set ι :=
    Function.support (fun i : ι ↦ ‖T₁ (b i)‖ ^ 2) ∪
      Function.support (fun i : ι ↦ ‖T₂ (b i)‖ ^ 2)
  have hJ_count : Countable J :=
    (hT₁_sum.countable_support.union hT₂_sum.countable_support).to_subtype
  have hJ_vanish : ∀ i : ι, i ∉ J → T₁ (b i) = 0 ∧ T₂ (b i) = 0 := by
    intro i hi
    have hi1 : ‖T₁ (b i)‖ ^ 2 = 0 := by
      by_contra hne
      exact hi (Or.inl hne)
    have hi2 : ‖T₂ (b i)‖ ^ 2 = 0 := by
      by_contra hne
      exact hi (Or.inr hne)
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hi1), norm_eq_zero.mp (sq_eq_zero_iff.mp hi2)⟩
  let G : Ω → ι → ℂ := fun ω i ↦
    ⟪CFC.sqrt (P ω) (T₁ (b i)), x (CFC.sqrt (P ω) (T₂ (b i)))⟫_ℂ
  let B : Ω → ι → ℝ := fun ω i ↦
    ‖x‖ * (1 / 2) * (‖CFC.sqrt (P ω) (T₁ (b i))‖ ^ 2 + ‖CFC.sqrt (P ω) (T₂ (b i))‖ ^ 2)
  let tr : Ω → ℂ := fun ω ↦
    (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace
  have hG_meas : ∀ i : ι, AEStronglyMeasurable (fun ω ↦ G ω i) ν := fun i ↦
    (P.aestronglyMeasurable_sqrt_apply (T₁ (b i))).inner
      (x.continuous.comp_aestronglyMeasurable (P.aestronglyMeasurable_sqrt_apply (T₂ (b i))))
  have hB_nonneg : ∀ ω i, 0 ≤ B ω i := fun ω i ↦ by positivity
  have hG_le_B : ∀ ω i, ‖G ω i‖ ≤ B ω i := fun ω i ↦ by
    have hab : ‖CFC.sqrt (P ω) (T₁ (b i))‖ * ‖CFC.sqrt (P ω) (T₂ (b i))‖ ≤
        (1 / 2) * (‖CFC.sqrt (P ω) (T₁ (b i))‖ ^ 2 + ‖CFC.sqrt (P ω) (T₂ (b i))‖ ^ 2) := by
      linarith [two_mul_le_add_sq ‖CFC.sqrt (P ω) (T₁ (b i))‖ ‖CFC.sqrt (P ω) (T₂ (b i))‖]
    calc
      ‖G ω i‖ ≤ ‖CFC.sqrt (P ω) (T₁ (b i))‖ * ‖x (CFC.sqrt (P ω) (T₂ (b i)))‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖CFC.sqrt (P ω) (T₁ (b i))‖ * (‖x‖ * ‖CFC.sqrt (P ω) (T₂ (b i))‖) :=
          mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _)
      _ = ‖x‖ * (‖CFC.sqrt (P ω) (T₁ (b i))‖ * ‖CFC.sqrt (P ω) (T₂ (b i))‖) := by ring
      _ ≤ ‖x‖ * ((1 / 2) * (‖CFC.sqrt (P ω) (T₁ (b i))‖ ^ 2 +
            ‖CFC.sqrt (P ω) (T₂ (b i))‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hab (norm_nonneg x)
      _ = B ω i := by ring
  have hB_int : ∀ i : ι, Integrable (fun ω ↦ B ω i) ν := fun i ↦
    ((P.integrable_norm_sq_sqrt_apply (T₁ (b i))).add
      (P.integrable_norm_sq_sqrt_apply (T₂ (b i)))).const_mul (‖x‖ * (1 / 2))
  have hB_integral : ∀ i : ι,
      ∫ ω, B ω i ∂ν = ‖x‖ * (1 / 2) * (‖T₁ (b i)‖ ^ 2 + ‖T₂ (b i)‖ ^ 2) := fun i ↦ by
    simp only [B]
    rw [integral_const_mul, integral_add (P.integrable_norm_sq_sqrt_apply _)
      (P.integrable_norm_sq_sqrt_apply _), P.integral_norm_sq_sqrt_apply,
      P.integral_norm_sq_sqrt_apply]
  have hB_sum_val : Summable (fun i : ι ↦ ∫ ω, B ω i ∂ν) ∧
      (∑' i : ι, ∫ ω, B ω i ∂ν) = ‖x‖ * ρ.nuclearENorm.toReal := by
    have hs : Summable fun i : ι ↦ ‖x‖ * (1 / 2) * (‖T₁ (b i)‖ ^ 2 + ‖T₂ (b i)‖ ^ 2) :=
      (hT₁_sum.add hT₂_sum).mul_left (‖x‖ * (1 / 2))
    refine ⟨hs.congr fun i ↦ (hB_integral i).symm, ?_⟩
    rw [tsum_congr hB_integral, tsum_mul_left, hT₁_sum.tsum_add hT₂_sum,
      hT₁_tsum, hT₂_tsum]
    ring
  have hB_summ_ι : ∀ ω : Ω, Summable (fun i : ι ↦ B ω i) := fun ω ↦
    (((hT₁.comp_left (CFC.sqrt (P ω))).summable_norm_sq_apply b).add
      ((hT₂.comp_left (CFC.sqrt (P ω))).summable_norm_sq_apply b)).mul_left
      (‖x‖ * (1 / 2))
  have hB_summ_J : ∀ ω : Ω, Summable (fun j : J ↦ B ω j.1) := fun ω ↦
    (hB_summ_ι ω).comp_injective Subtype.val_injective
  have hG_sum_tr : ∀ ω : Ω,
      Summable (fun i : ι ↦ ‖G ω i‖) ∧ (∑' i : ι, G ω i) = tr ω := by
    intro ω
    have hsa : IsSelfAdjoint (CFC.sqrt (P ω)) :=
      IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (P ω))
    have hadj_sqrt : (CFC.sqrt (P ω))† = CFC.sqrt (P ω) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    let Xω : H →L[ℂ] H := S₁ ∘L CFC.sqrt (P ω) ∘L x
    let Yω : H →L[ℂ] H := CFC.sqrt (P ω) ∘L T₂
    have hXω : Xω.IsHilbertSchmidt := hS₁.comp_right (CFC.sqrt (P ω) ∘L x)
    have hYω : Yω.IsHilbertSchmidt := hT₂.comp_left (CFC.sqrt (P ω))
    have hXY_mem := hXω.comp_mem_traceClass hYω
    have hG_eq : ∀ i : ι, G ω i = ⟪b i, (Xω ∘L Yω) (b i)⟫_ℂ := fun i ↦ by
      dsimp only [G, Xω, Yω, T₁, T₂]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt (P ω)), hadj_sqrt,
        ← ContinuousLinearMap.adjoint_inner_right (S₁†), ContinuousLinearMap.adjoint_adjoint]
    have hG_norm_eq : (fun i : ι ↦ ‖G ω i‖) = fun i : ι ↦ ‖⟪b i, (Xω ∘L Yω) (b i)⟫_ℂ‖ :=
      funext fun i ↦ congrArg norm (hG_eq i)
    have hsum_norm : Summable fun i : ι ↦ ‖G ω i‖ := by
      rw [hG_norm_eq]
      exact ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hXY_mem b
    have htsum_eq : (∑' i : ι, G ω i) = tr ω := by
      rw [tsum_congr hG_eq,
        ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hXY_mem b,
        hXω.operatorTrace_comp_comm hYω]
      congr 1
      ext v
      simp [Yω, Xω, T₂, hρ_eq]
    exact ⟨hsum_norm, htsum_eq⟩
  let Bsum : Ω → ℝ := fun ω ↦ ∑' j : J, B ω j.1
  have hBsum_meas : AEStronglyMeasurable Bsum ν :=
    aestronglyMeasurable_tsum_countable (fun (j : J) ω ↦ B ω j.1) fun j ↦ (hB_int j.1).1
  have hBsum_int : Integrable Bsum ν ∧ ∫ ω, Bsum ω ∂ν = ‖x‖ * ρ.nuclearENorm.toReal := by
    have hlint : ∫⁻ ω, ENNReal.ofReal (Bsum ω) ∂ν =
        ENNReal.ofReal (‖x‖ * ρ.nuclearENorm.toReal) := by
      rw [lintegral_tsum_ofReal_countable (fun (j : J) ω ↦ B ω j.1)
        (fun j ↦ hB_int j.1) (fun j ω ↦ hB_nonneg ω j.1) hB_summ_J]
      have hsumm_int_J : Summable (fun j : J ↦ ∫ ω, B ω j.1 ∂ν) :=
        hB_sum_val.1.comp_injective Subtype.val_injective
      have htsum_J : (∑' j : J, ∫ ω, B ω j.1 ∂ν) = ‖x‖ * ρ.nuclearENorm.toReal := by
        refine (tsum_subtype_eq_tsum J (fun i ↦ ∫ ω, B ω i ∂ν) fun i hiJ ↦ ?_).trans
          hB_sum_val.2
        obtain ⟨h1, h2⟩ := hJ_vanish i hiJ
        simp [hB_integral, h1, h2]
      have hof : (∑' j : J, ENNReal.ofReal (∫ ω, B ω j.1 ∂ν)) =
          ENNReal.ofReal (∑' j : J, ∫ ω, B ω j.1 ∂ν) :=
        (ENNReal.ofReal_tsum_of_nonneg (f := fun j : J ↦ ∫ ω, B ω j.1 ∂ν)
          (fun j ↦ integral_nonneg fun ω ↦ hB_nonneg ω j.1) hsumm_int_J).symm
      rw [hof, htsum_J]
    have hBsum_nonneg : ∀ ω, 0 ≤ Bsum ω := fun ω ↦ tsum_nonneg fun j ↦ hB_nonneg ω j.1
    have hfin : HasFiniteIntegral Bsum ν := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hBsum_nonneg), hlint]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨hBsum_meas, hfin⟩, ?_⟩
    have hofReal := ofReal_integral_eq_lintegral_ofReal ⟨hBsum_meas, hfin⟩
      (ae_of_all _ hBsum_nonneg)
    rw [hlint] at hofReal
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hBsum_nonneg)
      (mul_nonneg (norm_nonneg x) ENNReal.toReal_nonneg)).mp hofReal
  have htr_eq_J : ∀ ω : Ω, tr ω = ∑' j : J, G ω j.1 := fun ω ↦ by
    have hsub : (∑' j : J, G ω j.1) = ∑' i : ι, G ω i := by
      refine tsum_subtype_eq_tsum J (fun i ↦ G ω i) fun i hiJ ↦ ?_
      obtain ⟨h1, _⟩ := hJ_vanish i hiJ
      simp [G, h1]
    exact (hsub.trans (hG_sum_tr ω).2).symm
  have htr_meas : AEStronglyMeasurable tr ν := by
    have hm := aestronglyMeasurable_tsum_countable (fun (j : J) ω ↦ G ω j.1) fun j ↦ hG_meas j.1
    simpa only [← htr_eq_J] using hm
  have htr_norm_le : ∀ ω : Ω, ‖tr ω‖ ≤ Bsum ω := fun ω ↦ by
    rw [htr_eq_J ω]
    have hsumm_G : Summable (fun j : J ↦ ‖G ω j.1‖) :=
      (hG_sum_tr ω).1.comp_injective Subtype.val_injective
    exact (norm_tsum_le_tsum_norm hsumm_G).trans
      (hsumm_G.tsum_le_tsum (fun j ↦ hG_le_B ω j.1) (hB_summ_J ω))
  have htr_int : Integrable tr ν :=
    hBsum_int.1.mono' htr_meas (ae_of_all _ htr_norm_le)
  have hf_tr_int : Integrable (fun ω ↦ f ω * tr ω) ν :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 (Lp.memLp f)
        (memLp_one_iff_integrable.mpr htr_int))
  refine ⟨hf_tr_int, ?_, ?_⟩
  · have hae_norm : ∀ᵐ ω ∂ν, ‖f ω * tr ω‖ ≤ ‖f‖ * Bsum ω := by
      filter_upwards [Lp.ae_norm_le_norm_top f] with ω hf
      rw [norm_mul]
      exact mul_le_mul hf (htr_norm_le ω) (norm_nonneg _) (norm_nonneg f)
    calc
      ∫ ω, ‖f ω * tr ω‖ ∂ν ≤ ∫ ω, ‖f‖ * Bsum ω ∂ν :=
          integral_mono_ae hf_tr_int.norm (hBsum_int.1.const_mul ‖f‖) hae_norm
      _ = ‖f‖ * ∫ ω, Bsum ω ∂ν := integral_const_mul ‖f‖ Bsum
      _ = ‖f‖ * (‖x‖ * ρ.nuclearENorm.toReal) := by rw [hBsum_int.2]
      _ = ‖f‖ * ρ.nuclearENorm.toReal * ‖x‖ := by ring
  · have hfG_int : ∀ j : J, Integrable (fun ω ↦ f ω * G ω j.1) ν := fun j ↦
      memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 (Lp.memLp f)
          (memLp_one_iff_integrable.mpr ((hB_int j.1).mono' (hG_meas j.1)
            (ae_of_all _ fun ω ↦ hG_le_B ω j.1))))
    have hfG_sum : Summable (fun j : J ↦ ∫ ω, ‖f ω * G ω j.1‖ ∂ν) := by
      have hdom : Summable (fun j : J ↦ ‖f‖ * ∫ ω, B ω j.1 ∂ν) :=
        (hB_sum_val.1.comp_injective Subtype.val_injective).mul_left ‖f‖
      refine hdom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
      have hae_j : ∀ᵐ ω ∂ν, ‖f ω * G ω j.1‖ ≤ ‖f‖ * B ω j.1 := by
        filter_upwards [Lp.ae_norm_le_norm_top f] with ω hf
        rw [norm_mul]
        exact mul_le_mul hf (hG_le_B ω j.1) (norm_nonneg _) (norm_nonneg f)
      exact (integral_mono_ae (hfG_int j).norm ((hB_int j.1).const_mul ‖f‖) hae_j).trans_eq
        (integral_const_mul ‖f‖ _)
    have htsum_int : (∑' j : J, ∫ ω, f ω * G ω j.1 ∂ν) =
        ∫ ω, (∑' j : J, f ω * G ω j.1) ∂ν :=
      integral_tsum_of_summable_integral_norm hfG_int hfG_sum
    have hint_eq : (∫ ω, (∑' j : J, f ω * G ω j.1) ∂ν) = ∫ ω, f ω * tr ω ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [tsum_mul_left, ← htr_eq_J ω]
    have hterm_inner : ∀ i : ι,
        (∫ ω, f ω * G ω i ∂ν) = ⟪T₁ (b i), P.dualChannelTensor x f (T₂ (b i))⟫_ℂ := fun i ↦
      (P.inner_dualChannelTensor x f (T₁ (b i)) (T₂ (b i))).symm
    have htsum_inner_sub :
        (∑' j : J, ⟪T₁ (b j.1), P.dualChannelTensor x f (T₂ (b j.1))⟫_ℂ) =
          ∑' i : ι, ⟪T₁ (b i), P.dualChannelTensor x f (T₂ (b i))⟫_ℂ := by
      refine tsum_subtype_eq_tsum J
        (fun i ↦ ⟪T₁ (b i), P.dualChannelTensor x f (T₂ (b i))⟫_ℂ) fun i hiJ ↦ ?_
      obtain ⟨h1, _⟩ := hJ_vanish i hiJ
      simp [h1]
    let Yf : H →L[ℂ] H := S₁ ∘L P.dualChannelTensor x f
    have hYf : Yf.IsHilbertSchmidt := hS₁.comp_right (P.dualChannelTensor x f)
    have hYfT2_mem := hYf.comp_mem_traceClass hT₂
    calc
      (ρ ∘L P.dualChannelTensor x f).operatorTrace
          = (T₂ ∘L Yf).operatorTrace := by
            congr 1
            ext v
            simp [Yf, T₂, hρ_eq]
      _ = (Yf ∘L T₂).operatorTrace := hT₂.operatorTrace_comp_comm hYf
      _ = ∑' i : ι, ⟪b i, (Yf ∘L T₂) (b i)⟫_ℂ :=
            (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
              hYfT2_mem b).symm
      _ = ∑' i : ι, ⟪T₁ (b i), P.dualChannelTensor x f (T₂ (b i))⟫_ℂ := by
            refine tsum_congr fun i ↦ ?_
            dsimp only [Yf, T₁, T₂]
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
            simpa only [ContinuousLinearMap.adjoint_adjoint] using
              ContinuousLinearMap.adjoint_inner_right (S₁†) (b i) _
      _ = ∑' j : J, ⟪T₁ (b j.1), P.dualChannelTensor x f (T₂ (b j.1))⟫_ℂ :=
            htsum_inner_sub.symm
      _ = ∑' j : J, ∫ ω, f ω * G ω j.1 ∂ν := by
            refine tsum_congr fun j ↦ (hterm_inner j.1).symm
      _ = ∫ ω, f ω * tr ω ∂ν := htsum_int.trans hint_eq

private lemma trace_duality_summary (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    Integrable
        (fun ω ↦ f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace) ν ∧
      (∫ ω, ‖f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace‖ ∂ν ≤
        ‖f‖ * ρ.nuclearENorm.toReal * ‖x‖) ∧
      ((ρ ∘L P.dualChannelTensor x f).operatorTrace =
        ∫ ω, f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace ∂ν) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hρ_eq, hS₁_sq, hS₂_sq, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hρ
  exact P.trace_duality_aux (exists_hilbertBasis ℂ H).choose_spec.choose S₁ S₂ hS₁ hS₂
    hρ_eq hS₁_sq hS₂_sq x f

/-- Integrability of `ω ↦ f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace`
for any trace-class operator `ρ`, bounded operator `x`, and `f : Lp ℂ ∞ ν`. -/
theorem integrable_trace_dualChannelTensor (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    Integrable
      (fun ω ↦ f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace) ν :=
  (P.trace_duality_summary hρ x f).1

/-- Sharp nuclear-norm variation inequality:
`∫ ω, ‖f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace‖ ∂ν ≤
‖f‖ * ρ.nuclearENorm.toReal * ‖x‖`. -/
theorem integral_norm_trace_dualChannelTensor_le (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    ∫ ω, ‖f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace‖ ∂ν ≤
      ‖f‖ * ρ.nuclearENorm.toReal * ‖x‖ :=
  (P.trace_duality_summary hρ x f).2.1

/-- Exact trace-class duality for generalized quantum channels:
`(ρ ∘L P.dualChannelTensor x f).operatorTrace =
∫ ω, f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace ∂ν`. -/
theorem operatorTrace_comp_dualChannelTensor (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (x : H →L[ℂ] H) (f : Lp ℂ ∞ ν) :
    (ρ ∘L P.dualChannelTensor x f).operatorTrace =
      ∫ ω, f ω * (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L x).operatorTrace ∂ν :=
  (P.trace_duality_summary hρ x f).2.2

/-- State-normalization identity: for every trace-class operator `ρ` on `H`,
`∫ ω, (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω)).operatorTrace ∂ν = ρ.operatorTrace`. -/
theorem integral_operatorTrace_sqrt_comp_sqrt (P : OperatorDensityPOVM H ν) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    ∫ ω, (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω)).operatorTrace ∂ν = ρ.operatorTrace := by
  have hdual := P.operatorTrace_comp_dualChannelTensor hρ 1 1
  rw [P.dualChannelTensor_one_one] at hdual
  change ρ.operatorTrace =
    ∫ ω, (1 : Lp ℂ ∞ ν) ω *
      (CFC.sqrt (P ω) ∘L ρ ∘L CFC.sqrt (P ω) ∘L 1).operatorTrace ∂ν at hdual
  rw [hdual]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_one (E := ℂ) (μ := ν)] with ω h1
  rw [h1, Pi.one_apply, one_mul]
  rfl

end DualChannel

/-! ### Quantum-Classical Channel `hatPsiStar` and Complementary Operator Graphs -/

section HatPsiStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Quantum-classical channel dual `P.hatPsiStar : Lp ℂ ∞ ν →L[ℂ] (H →L[ℂ] H)` given by
`f ↦ P.dualChannelTensor 1 f`. -/
def hatPsiStar (P : OperatorDensityPOVM H ν) : Lp ℂ ∞ ν →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ P.dualChannelTensor 1 f
      map_add' := fun f g ↦ by
        change P.dualChannelOp (tensorFieldCLM 1 (f + g)) =
          P.dualChannelOp (tensorFieldCLM 1 f) + P.dualChannelOp (tensorFieldCLM 1 g)
        rw [tensorFieldCLM_add_right, dualChannelOp_def, dualChannelOp_def, dualChannelOp_def,
          ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        change P.dualChannelOp (tensorFieldCLM 1 (c • f)) =
          c • P.dualChannelOp (tensorFieldCLM 1 f)
        rw [tensorFieldCLM_smul_right, dualChannelOp_def, dualChannelOp_def,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] }
    1
    fun f ↦ by
      rw [one_mul]
      exact (P.norm_dualChannelTensor_le 1 f).trans
        (mul_le_of_le_one_left (norm_nonneg f) ContinuousLinearMap.norm_id_le)

/-- Pointwise evaluation of `OperatorDensityPOVM.hatPsiStar`. -/
@[simp, grind =]
theorem hatPsiStar_apply (P : OperatorDensityPOVM H ν) (f : Lp ℂ ∞ ν) :
    P.hatPsiStar f = P.dualChannelTensor 1 f :=
  LinearMap.mkContinuous_apply _ _ _ f

/-- Agreement `P.hatPsiStar f = P.weakIntegral f` for all `f : Lp ℂ ∞ ν`. -/
theorem hatPsiStar_apply_eq_weakIntegral (P : OperatorDensityPOVM H ν) (f : Lp ℂ ∞ ν) :
    P.hatPsiStar f = P.weakIntegral f := by
  ext η
  refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [P.hatPsiStar_apply, P.inner_dualChannelTensor, P.inner_weakIntegral]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [P.inner_eq_inner_sqrt]

/-- Unitality `P.hatPsiStar 1 = 1`. -/
theorem hatPsiStar_one (P : OperatorDensityPOVM H ν) : P.hatPsiStar 1 = 1 := by
  rw [P.hatPsiStar_apply, P.dualChannelTensor_one_one]

/-- Adjoint compatibility `P.hatPsiStar (star f) = star (P.hatPsiStar f)`. -/
theorem hatPsiStar_star (P : OperatorDensityPOVM H ν) (f : Lp ℂ ∞ ν) :
    P.hatPsiStar (star f) = star (P.hatPsiStar f) := by
  rw [P.hatPsiStar_apply_eq_weakIntegral, P.hatPsiStar_apply_eq_weakIntegral, P.star_weakIntegral]

/-- Complete positivity of `P.hatPsiStar` at all matrix orders `k : ℕ`. -/
theorem hatPsiStar_map_nonneg (P : OperatorDensityPOVM H ν) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (Lp ℂ ∞ ν)) (hM : 0 ≤ M) :
    0 ≤ M.map P.hatPsiStar := by
  let Φ := CStarMatrix.mapₙₐ (n := Fin k) (lpMulLeftStarAlgHom H ν).toNonUnitalStarAlgHom
  have hΦ_eq : ∀ N : CStarMatrix (Fin k) (Fin k) (Lp ℂ ∞ ν),
      N.map P.hatPsiStar = (Φ N).map P.dualChannelOp := fun N ↦ by
    ext i j
    simp only [CStarMatrix.map_apply, hatPsiStar_apply, dualChannelTensor_def]
    rfl
  rw [hΦ_eq M]
  rw [StarOrderedRing.nonneg_iff] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ (fun A B _ _ hA hB ↦ ?_) hM
  · rintro _ ⟨R, rfl⟩
    rw [map_mul, map_star]
    exact P.dualChannelOp_map_nonneg k _ (star_mul_self_nonneg _)
  · have hzero :
        (0 : CStarMatrix (Fin k) (Fin k) ((Ω →₂[ν] H) →L[ℂ] (Ω →₂[ν] H))).map P.dualChannelOp =
          0 := by
      ext i j
      simp [dualChannelOp_def]
    rw [map_zero, hzero]
  · rw [map_add]
    have hadd : (Φ A + Φ B).map P.dualChannelOp =
        (Φ A).map P.dualChannelOp + (Φ B).map P.dualChannelOp := by
      ext i j
      simp [dualChannelOp_def, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    rw [hadd]
    exact add_nonneg hA hB

/-- Ultraweak continuity of `f ↦ ContinuousLinearMapUltraweak.ofCLM (P.hatPsiStar f)`. -/
theorem continuous_ultraweak_hatPsiStar (P : OperatorDensityPOVM H ν) :
    Continuous fun f : Lp ℂ ∞ ν ↦ ContinuousLinearMapUltraweak.ofCLM (P.hatPsiStar f) :=
  ContinuousLinearMapUltraweak.continuous_ofCLM.comp P.hatPsiStar.continuous

/-- Evaluation of `P.hatPsiStar` on indicator classes:
`P.hatPsiStar ((memLp_indicator_one B hB).toLp (B.indicator fun _ ↦ 1)) = P.measure B`. -/
theorem hatPsiStar_indicator_eq_measure (P : OperatorDensityPOVM H ν) {B : Set Ω}
    (hB : MeasurableSet B) :
    P.hatPsiStar ((memLp_indicator_one B hB).toLp (B.indicator fun _ ↦ 1)) = P.measure B := by
  rw [P.hatPsiStar_apply_eq_weakIntegral, ← P.measure_eq_weakIntegral_toLp hB]

private lemma sum_Icc_indicator_approx {M y : ℝ} (hM : 0 ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M)
    (n : ℕ) :
    |y - ∑ m ∈ Finset.Icc 1 (n + 1),
        (M / ((n + 1 : ℕ) : ℝ)) *
          (if ((m : ℝ) * M / ((n + 1 : ℕ) : ℝ)) ≤ y then (1 : ℝ) else 0)| ≤
      M / ((n + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hy : y = 0 := le_antisymm hyM hy0
    subst hy
    simp
  set K : ℕ := n + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  set δ : ℝ := M / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos hM_pos hK_pos
  have hM_eq : M = (K : ℝ) * δ := (mul_div_cancel₀ M hK_pos.ne').symm
  set k : ℕ := Nat.floor (y / δ)
  have hk_le_K : k ≤ K := Nat.floor_le_of_le ((div_le_iff₀ hδ_pos).mpr (hyM.trans_eq hM_eq))
  have hk_mul_le : (k : ℝ) * δ ≤ y :=
    (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hy0 hδ_pos.le))
  have hy_lt_succ : y < ((k : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (y / δ))
  have hsum_eq : (∑ m ∈ Finset.Icc 1 K,
      δ * (if ((m : ℝ) * M / (K : ℝ)) ≤ y then (1 : ℝ) else 0)) = (k : ℝ) * δ := by
    have hrew : (∑ m ∈ Finset.Icc 1 K,
        δ * (if ((m : ℝ) * M / (K : ℝ)) ≤ y then (1 : ℝ) else 0)) =
        ∑ m ∈ (Finset.Icc 1 K).filter (fun m ↦ m ≤ k), δ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hiff : ((m : ℝ) * M / (K : ℝ)) ≤ y ↔ m ≤ k := by
        rw [mul_div_assoc]
        change (m : ℝ) * δ ≤ y ↔ m ≤ Nat.floor (y / δ)
        rw [← le_div_iff₀ hδ_pos, Nat.le_floor_iff (div_nonneg hy0 hδ_pos.le)]
      by_cases hm : m ≤ k
      · simp [hiff.mpr hm, hm]
      · simp [mt hiff.mp hm, hm]
    have hfilt : (Finset.Icc 1 K).filter (fun m ↦ m ≤ k) = Finset.Icc 1 k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hrew, hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hsum_eq, abs_le]
  constructor <;> linarith

private lemma hatPsiStar_nonneg_bounded_mem_normOperatorGraph (P : OperatorDensityPOVM H ν)
    {h : Ω → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bound : ∀ ω, 0 ≤ h ω ∧ h ω ≤ M) :
    P.hatPsiStar ((memLp_top_of_bound
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas.aestronglyMeasurable) M
      (ae_of_all _ fun ω ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hh_bound ω).1]
        exact (hh_bound ω).2)).toLp (fun ω ↦ (h ω : ℂ))) ∈ P.normOperatorGraph := by
  let h_mem : MemLp (fun ω ↦ (h ω : ℂ)) ∞ ν :=
    memLp_top_of_bound
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas.aestronglyMeasurable) M
      (ae_of_all _ fun ω ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hh_bound ω).1]
        exact (hh_bound ω).2)
  let hLp : Lp ℂ ∞ ν := h_mem.toLp (fun ω ↦ (h ω : ℂ))
  let B : ℕ → ℕ → Set Ω := fun n m ↦
    { ω : Ω | ((m : ℝ) * M / ((n + 1 : ℕ) : ℝ)) ≤ h ω }
  have hBm : ∀ n m, MeasurableSet (B n m) := fun n m ↦
    measurableSet_le measurable_const hh_meas
  let g : ℕ → Lp ℂ ∞ ν := fun n ↦
    ∑ m ∈ Finset.Icc 1 (n + 1),
      (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
        ((memLp_indicator_one (B n m) (hBm n m)).toLp ((B n m).indicator fun _ ↦ 1))
  have hg_mem : ∀ n, P.hatPsiStar (g n) ∈ P.measureSpan := fun n ↦ by
    simp only [g, map_sum, map_smul]
    refine Submodule.sum_mem P.measureSpan fun m _ ↦ Submodule.smul_mem P.measureSpan _ ?_
    rw [P.hatPsiStar_indicator_eq_measure (hBm n m)]
    exact P.measure_mem_measureSpan (hBm n m)
  have hg_norm : ∀ n : ℕ, ‖hLp - g n‖ ≤ M / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hK_nonneg : 0 ≤ M / ((n + 1 : ℕ) : ℝ) := div_nonneg hM (Nat.cast_nonneg _)
    refine Lp.norm_top_le_of_ae_bound hK_nonneg ?_
    have hsum_ae : (g n) =ᵐ[ν] fun ω ↦
        ∑ m ∈ Finset.Icc 1 (n + 1),
          (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            ((B n m).indicator (fun _ ↦ (1 : ℂ)) ω) := by
      have hterm : ∀ m ∈ Finset.Icc 1 (n + 1),
          (((((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
            ((memLp_indicator_one (B n m) (hBm n m)).toLp ((B n m).indicator fun _ ↦ 1)) :
              Lp ℂ ∞ ν) : Ω → ℂ) =ᵐ[ν]
            fun ω ↦ (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
              ((B n m).indicator (fun _ ↦ (1 : ℂ)) ω) := by
        intro m _
        filter_upwards [Lp.coeFn_smul (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
            ((memLp_indicator_one (B n m) (hBm n m)).toLp ((B n m).indicator fun _ ↦ 1)),
          MemLp.coeFn_toLp (memLp_indicator_one (B n m) (hBm n m))] with ω hs hi
        rw [hs, Pi.smul_apply, hi, smul_eq_mul]
      have hfin := (eventually_all_finset (Finset.Icc 1 (n + 1))).mpr hterm
      filter_upwards [Lp.coeFn_finsetSum (Finset.Icc 1 (n + 1)) (fun m ↦
        (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          ((memLp_indicator_one (B n m) (hBm n m)).toLp ((B n m).indicator fun _ ↦ 1))),
        hfin] with ω hsum hm
      rw [hsum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m hm_mem ↦ hm m hm_mem
    filter_upwards [Lp.coeFn_sub hLp (g n), MemLp.coeFn_toLp h_mem, hsum_ae] with ω hsub hh hg
    rw [hsub, Pi.sub_apply, hh, hg]
    have hterm_eq : ∀ m : ℕ,
        (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * ((B n m).indicator (fun _ ↦ (1 : ℂ)) ω) =
          (((M / ((n + 1 : ℕ) : ℝ)) *
            (if ((m : ℝ) * M / ((n + 1 : ℕ) : ℝ)) ≤ h ω then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      intro m
      split_ifs with hcmp
      · rw [Set.indicator_of_mem hcmp, mul_one, mul_one]
      · rw [Set.indicator_of_notMem hcmp, mul_zero, mul_zero, Complex.ofReal_zero]
    have hreal_eq :
        ((h ω : ℂ) - ∑ m ∈ Finset.Icc 1 (n + 1),
          (((M / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * ((B n m).indicator (fun _ ↦ (1 : ℂ)) ω)) =
          ((h ω - ∑ m ∈ Finset.Icc 1 (n + 1),
            (M / ((n + 1 : ℕ) : ℝ)) *
              (if ((m : ℝ) * M / ((n + 1 : ℕ) : ℝ)) ≤ h ω then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      simp only [hterm_eq, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
    rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
    exact sum_Icc_indicator_approx hM (hh_bound ω).1 (hh_bound ω).2 n
  have htend_g : Tendsto g atTop (𝓝 hLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [norm_sub_rev] using hg_norm n)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.comp (tendsto_add_atTop_nat 1))
  have htend_phi : Tendsto (fun n ↦ P.hatPsiStar (g n)) atTop (𝓝 (P.hatPsiStar hLp)) :=
    (P.hatPsiStar.continuous.tendsto hLp).comp htend_g
  change P.hatPsiStar hLp ∈ closure (P.measureSpan : Set (H →L[ℂ] H))
  exact mem_closure_of_tendsto htend_phi (Eventually.of_forall hg_mem)

/-- **Norm Closure Graph Identity**: the norm closure of the range of `P.hatPsiStar` equals
`P.normOperatorGraph`. -/
theorem topologicalClosure_range_hatPsiStar_eq_normOperatorGraph (P : OperatorDensityPOVM H ν) :
    (LinearMap.range P.hatPsiStar.toLinearMap).topologicalClosure = P.normOperatorGraph := by
  have hspan_le : P.measureSpan ≤ LinearMap.range P.hatPsiStar.toLinearMap := by
    rw [measureSpan_def, Submodule.span_le]
    rintro _ ⟨⟨B, hB⟩, rfl⟩
    exact ⟨(memLp_indicator_one B hB).toLp (B.indicator fun _ ↦ 1),
      P.hatPsiStar_indicator_eq_measure hB⟩
  have hrange_le : LinearMap.range P.hatPsiStar.toLinearMap ≤ P.normOperatorGraph := by
    rintro _ ⟨f, rfl⟩
    let f₀ : Ω → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    let M : ℝ := ‖f‖
    have hM : 0 ≤ M := norm_nonneg f
    let h₁ : Ω → ℝ := fun ω ↦ min M (max 0 (f₀ ω).re)
    let h₂ : Ω → ℝ := fun ω ↦ min M (max 0 (-(f₀ ω).re))
    let h₃ : Ω → ℝ := fun ω ↦ min M (max 0 (f₀ ω).im)
    let h₄ : Ω → ℝ := fun ω ↦ min M (max 0 (-(f₀ ω).im))
    have hm₁ : Measurable h₁ :=
      measurable_const.min (measurable_const.max (Complex.continuous_re.measurable.comp hf₀_meas))
    have hm₂ : Measurable h₂ :=
      measurable_const.min
        (measurable_const.max (Complex.continuous_re.measurable.comp hf₀_meas).neg)
    have hm₃ : Measurable h₃ :=
      measurable_const.min (measurable_const.max (Complex.continuous_im.measurable.comp hf₀_meas))
    have hm₄ : Measurable h₄ :=
      measurable_const.min
        (measurable_const.max (Complex.continuous_im.measurable.comp hf₀_meas).neg)
    have hb₁ : ∀ ω, 0 ≤ h₁ ω ∧ h₁ ω ≤ M := fun ω ↦
      ⟨le_min hM (le_max_left 0 _), min_le_left M _⟩
    have hb₂ : ∀ ω, 0 ≤ h₂ ω ∧ h₂ ω ≤ M := fun ω ↦
      ⟨le_min hM (le_max_left 0 _), min_le_left M _⟩
    have hb₃ : ∀ ω, 0 ≤ h₃ ω ∧ h₃ ω ≤ M := fun ω ↦
      ⟨le_min hM (le_max_left 0 _), min_le_left M _⟩
    have hb₄ : ∀ ω, 0 ≤ h₄ ω ∧ h₄ ω ≤ M := fun ω ↦
      ⟨le_min hM (le_max_left 0 _), min_le_left M _⟩
    have mem_of_real : ∀ (h : Ω → ℝ) (hm : Measurable h) (hb : ∀ ω, 0 ≤ h ω ∧ h ω ≤ M),
        MemLp (fun ω ↦ (h ω : ℂ)) ∞ ν := fun h hm hb ↦
      memLp_top_of_bound
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hm.aestronglyMeasurable) M
        (ae_of_all _ fun ω ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hb ω).1]
          exact (hb ω).2)
    let L₁ := (mem_of_real h₁ hm₁ hb₁).toLp (fun ω ↦ (h₁ ω : ℂ))
    let L₂ := (mem_of_real h₂ hm₂ hb₂).toLp (fun ω ↦ (h₂ ω : ℂ))
    let L₃ := (mem_of_real h₃ hm₃ hb₃).toLp (fun ω ↦ (h₃ ω : ℂ))
    let L₄ := (mem_of_real h₄ hm₄ hb₄).toLp (fun ω ↦ (h₄ ω : ℂ))
    have hf_decomp : f = (L₁ - L₂) + Complex.I • (L₃ - L₄) := by
      apply Lp.ext
      filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, Lp.ae_norm_le_norm_top f,
        Lp.coeFn_add (L₁ - L₂) (Complex.I • (L₃ - L₄)),
        Lp.coeFn_sub L₁ L₂, Lp.coeFn_smul Complex.I (L₃ - L₄), Lp.coeFn_sub L₃ L₄,
        MemLp.coeFn_toLp (mem_of_real h₁ hm₁ hb₁), MemLp.coeFn_toLp (mem_of_real h₂ hm₂ hb₂),
        MemLp.coeFn_toLp (mem_of_real h₃ hm₃ hb₃),
        MemLp.coeFn_toLp (mem_of_real h₄ hm₄ hb₄)] with ω hmk hnorm hadd hsub1 hsmul hsub2
        hl1 hl2 hl3 hl4
      rw [hadd, Pi.add_apply, hsub1, Pi.sub_apply, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply,
        hl1, hl2, hl3, hl4, hmk]
      have hre_abs : |(f₀ ω).re| ≤ M := by
        dsimp only [f₀]
        rw [← hmk]
        exact (Complex.abs_re_le_norm (f ω)).trans hnorm
      have him_abs : |(f₀ ω).im| ≤ M := by
        dsimp only [f₀]
        rw [← hmk]
        exact (Complex.abs_im_le_norm (f ω)).trans hnorm
      obtain ⟨hre_ge, hre_le⟩ := abs_le.mp hre_abs
      obtain ⟨him_ge, him_le⟩ := abs_le.mp him_abs
      have h1_eq : h₁ ω = max 0 (f₀ ω).re := min_eq_right (max_le hM hre_le)
      have h2_eq : h₂ ω = max 0 (-(f₀ ω).re) := min_eq_right (max_le hM (neg_le.mpr hre_ge))
      have h3_eq : h₃ ω = max 0 (f₀ ω).im := min_eq_right (max_le hM him_le)
      have h4_eq : h₄ ω = max 0 (-(f₀ ω).im) := min_eq_right (max_le hM (neg_le.mpr him_ge))
      have hre_sub : h₁ ω - h₂ ω = (f₀ ω).re := by
        rw [h1_eq, h2_eq, max_comm 0 _, max_comm 0 _]
        exact max_zero_sub_max_neg_zero_eq_self (f₀ ω).re
      have him_sub : h₃ ω - h₄ ω = (f₀ ω).im := by
        rw [h3_eq, h4_eq, max_comm 0 _, max_comm 0 _]
        exact max_zero_sub_max_neg_zero_eq_self (f₀ ω).im
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hre_sub, him_sub, smul_eq_mul,
        mul_comm Complex.I _, Complex.re_add_im]
    rw [hf_decomp, map_add, map_sub, map_smul, map_sub]
    exact P.normOperatorGraph.add_mem
      (P.normOperatorGraph.sub_mem
        (P.hatPsiStar_nonneg_bounded_mem_normOperatorGraph hm₁ hM hb₁)
        (P.hatPsiStar_nonneg_bounded_mem_normOperatorGraph hm₂ hM hb₂))
      (P.normOperatorGraph.smul_mem Complex.I
        (P.normOperatorGraph.sub_mem
          (P.hatPsiStar_nonneg_bounded_mem_normOperatorGraph hm₃ hM hb₃)
          (P.hatPsiStar_nonneg_bounded_mem_normOperatorGraph hm₄ hM hb₄)))
  refine le_antisymm ?_ ?_
  · rw [normOperatorGraph_def]
    exact (LinearMap.range P.hatPsiStar.toLinearMap).topologicalClosure_minimal
      hrange_le P.measureSpan.isClosed_topologicalClosure
  · rw [normOperatorGraph_def]
    exact Submodule.topologicalClosure_mono hspan_le

/-- **Ultraweak Closure Graph Identity**: the ultraweak closure of the range of `P.hatPsiStar`
equals `P.ultraweakOperatorGraph`. -/
theorem ultraweakClosure_range_hatPsiStar_eq_ultraweakOperatorGraph
    (P : OperatorDensityPOVM H ν) :
    ultraweakClosureSubmodule (LinearMap.range P.hatPsiStar.toLinearMap) =
      P.ultraweakOperatorGraph := by
  refine le_antisymm ?_ ?_
  · intro A hA
    rw [mem_ultraweakClosureSubmodule_iff] at hA
    have hsub : ContinuousLinearMapUltraweak.ofCLM ''
        ((LinearMap.range P.hatPsiStar.toLinearMap : Submodule ℂ (H →L[ℂ] H)) :
          Set (H →L[ℂ] H)) ⊆
        ContinuousLinearMapUltraweak.ofCLM ''
          (P.ultraweakOperatorGraph : Set (H →L[ℂ] H)) := by
      rintro _ ⟨B, hB, rfl⟩
      have hB_norm : B ∈ P.normOperatorGraph := by
        rw [← P.topologicalClosure_range_hatPsiStar_eq_normOperatorGraph]
        exact Submodule.le_topologicalClosure _ hB
      exact ⟨B, P.normOperatorGraph_le_ultraweakOperatorGraph hB_norm, rfl⟩
    have hmem : ContinuousLinearMapUltraweak.ofCLM A ∈
        ContinuousLinearMapUltraweak.ofCLM ''
          (P.ultraweakOperatorGraph : Set (H →L[ℂ] H)) :=
      (closure_minimal hsub P.isClosed_ultraweakOperatorGraph) hA
    obtain ⟨B, hB, hAB⟩ := hmem
    have hBA : B = A := congrArg ContinuousLinearMapUltraweak.toCLM hAB
    rwa [← hBA]
  · intro A hA
    rw [P.mem_ultraweakOperatorGraph_iff] at hA
    rw [mem_ultraweakClosureSubmodule_iff]
    refine closure_mono ?_ hA
    rintro _ ⟨B, hB, rfl⟩
    have hspan : P.measureSpan ≤ LinearMap.range P.hatPsiStar.toLinearMap := by
      rw [measureSpan_def, Submodule.span_le]
      rintro _ ⟨⟨C, hC⟩, rfl⟩
      exact ⟨(memLp_indicator_one C hC).toLp (C.indicator fun _ ↦ 1),
        P.hatPsiStar_indicator_eq_measure hC⟩
    exact ⟨B, hspan hB, rfl⟩

/-- **Quantum Anticlique Equivalence**: a closed subspace `K : Submodule ℂ H` is a
Knill–Laflamme quantum anticlique for `range P.hatPsiStar` if and only if it is a quantum
anticlique for `P.ultraweakOperatorGraph`. -/
theorem isQuantumAnticlique_range_hatPsiStar_iff (P : OperatorDensityPOVM H ν)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    IsQuantumAnticlique (LinearMap.range P.hatPsiStar.toLinearMap) K ↔
      IsQuantumAnticlique P.ultraweakOperatorGraph K := by
  by_cases hK : K = ⊥
  · subst hK
    simp only [not_isQuantumAnticlique_bot]
  · have h1 : (1 : H →L[ℂ] H) ∈ LinearMap.range P.hatPsiStar.toLinearMap :=
      ⟨1, P.hatPsiStar_one⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← P.ultraweakClosure_range_hatPsiStar_eq_ultraweakOperatorGraph]
      exact h.ultraweakClosure h1 hK
    · refine h.mono ?_ h1
      rw [← P.ultraweakClosure_range_hatPsiStar_eq_ultraweakOperatorGraph]
      exact le_ultraweakClosureSubmodule _

end HatPsiStar

end OperatorDensityPOVM

section BenchmarkWitness

/-- Concrete non-degenerate benchmark witness on `H = EuclideanSpace ℂ (Fin 2)` and `Ω = Bool`
with counting measure: constructs a non-scalar 2-outcome operator-valued POVM density `P`, its
Stinespring–Naimark dilation isometry `P.stinespringIsometry`, and its quantum-classical dual
channel `P.hatPsiStar`, exhibiting a 1-dimensional quantum anticlique `K` and a 2-dimensional
non-anticlique `⊤` for `range P.hatPsiStar`. -/
theorem exists_stinespringIsometry_and_hatPsiStar_witness :
    ∃ (P : OperatorDensityPOVM (EuclideanSpace ℂ (Fin 2)) (Measure.count : Measure Bool))
      (K : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : K.HasOrthogonalProjection),
      (P.stinespringIsometry)† ∘L P.stinespringIsometry = 1 ∧
      P.hatPsiStar 1 = 1 ∧
      IsQuantumAnticlique (LinearMap.range P.hatPsiStar.toLinearMap) K ∧
      ¬ IsQuantumAnticlique (LinearMap.range P.hatPsiStar.toLinearMap) ⊤ := by
  obtain ⟨P, K, _, _, hK_anti, htop_not⟩ := exists_operatorDensityPOVM_and_quantumAnticlique
  refine ⟨P, K, inferInstance, P.adjoint_comp_stinespringIsometry, P.hatPsiStar_one, ?_, ?_⟩
  · exact (P.isQuantumAnticlique_range_hatPsiStar_iff).mpr hK_anti
  · exact mt (P.isQuantumAnticlique_range_hatPsiStar_iff).mp htop_not

end BenchmarkWitness

end QuantumInfo
