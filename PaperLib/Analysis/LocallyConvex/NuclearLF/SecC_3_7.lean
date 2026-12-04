module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.Brislawn
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.Partition
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.SliceAvg
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.Volterra
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

/-!
# Nuclear Integral Operators, Brislawn's Diagonal Trace Formula, and Positive Nuclearity

This module assembles the theory of Hilbert–Schmidt and nuclear integral operators on `L²(X, μ)`
over `[RCLike 𝕜]` for second-countable Borel spaces equipped with σ-finite (in particular, Radon)
measures, building on the generating-partition martingale framework in
`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.{Partition,SliceAvg,Brislawn,Volterra}`:

1. **Hilbert–Schmidt kernel representation of nuclear operators**: every Hilbert–Schmidt (and in
   particular every nuclear) operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` corresponds to a unique kernel
   `K ∈ Lp 𝕜 2 (μ.prod μ)` with `hilbertSchmidtIntegralCLM K = T` and exact Hilbert–Schmidt norm
   `T.hilbertSchmidtNorm = ‖K‖`.
2. **Trace formula for integral nuclear operators**: using the canonical shrinking generating
   partition `GeneratingPartition.ofSecondCountable μ` and its diagonal smoothening
   `canonicalDiagSmoothening K`:
   - If `hilbertSchmidtIntegralCLM K` is nuclear, then its diagonal square averages converge
     `μ`-almost everywhere and in `L¹(μ)` to `canonicalDiagSmoothening K`, which is `μ`-integrable,
     agrees `μ`-a.e. with `P.diagSmoothening K` for every generating partition `P`, and satisfies
     `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, canonicalDiagSmoothening K x ∂μ`.
   - If `K =ᵐ[μ.prod μ] k` is continuous `μ`-almost everywhere along the diagonal (in particular,
     if `k` is continuous everywhere as in Mercer's trace formula), then `x ↦ k (x, x)` is
     `μ`-integrable and `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ`.
   - On locally compact second-countable Borel spaces with `[IsFiniteMeasureOnCompacts μ]` (Radon
     measures), `SigmaFinite μ` is synthesized automatically and the full trace formula applies
     directly.
3. **Hilbert–Schmidt factorization and diagonal convolution**: every nuclear integral operator
   `hilbertSchmidtIntegralCLM K` factors as
   `hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂` with `K = compKernelL2 K₁ K₂`,
   and the diagonal convolution `x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ` is `μ`-integrable, agrees
   `μ`-a.e. with `canonicalDiagSmoothening K`, and integrates to the operator trace.
4. **Characterization of positive nuclear integral operators**: a positive Hilbert–Schmidt
   integral operator `hilbertSchmidtIntegralCLM K` is nuclear if and only if its diagonal square
   averages converge `μ`-a.e. to an integrable limit (`canonicalDiagSmoothening K`); under a.e.
   continuity along the diagonal, this holds if and only if `Integrable (fun x ↦ k (x, x)) μ`.
5. **Sharpness on `L²([0, 1], λ)`**:
   - **Volterra counterexample**: `volterraOp 𝕜` is Hilbert–Schmidt with norm `1 / √2` and has
     constant integrable diagonal smoothening `1 / 2` along every generating partition (in
     particular `canonicalDiagSmoothening`), yet is neither nuclear nor positive.

## Main declarations (in `MeasureTheory`)

- `isHilbertSchmidt_of_mem_nuclearOperators`, `existsUnique_kernel_of_isHilbertSchmidt`,
  `existsUnique_kernel_of_mem_nuclearOperators`.
- `canonicalDiagSmoothening`, `canonicalDiagSmoothening_def`,
  `canonicalDiagSmoothening_ae_eq_diagSmoothening`.
- `integrable_canonicalDiagSmoothening_of_mem_nuclearOperators`,
  `ae_tendsto_diagAvg_canonicalDiagSmoothening_of_mem_nuclearOperators`,
  `tendsto_L1_diagAvg_canonicalDiagSmoothening_of_mem_nuclearOperators`,
  `operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_canonicalDiagSmoothening`,
  `integrable_diag_of_mem_nuclearOperators_of_ae_continuousAt`,
  `operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag_of_ae_continuousAt`.
- `isHilbertSchmidt_and_norm_hilbertSchmidtIntegralCLM`,
  `trace_formula_of_mem_nuclearOperators`,
  `trace_formula_of_mem_nuclearOperators_of_ae_continuousAt_diag`,
  `trace_formula_of_mem_nuclearOperators_of_continuous`,
  `integralNuclearTraceFormula_radon`.
- `exists_factorization_diagConv_trace_of_mem_nuclearOperators`.
- `mem_nuclearOperators_iff_canonicalDiagSmoothening_of_isPositive`,
  `mem_nuclearOperators_iff_integrable_diag_of_isPositive_of_ae_continuousAt`.
- `ae_diagAvg_volterraKernelLp`, `ae_tendsto_diagAvg_volterraKernelLp`,
  `canonicalDiagSmoothening_volterraKernelLp`, `not_isPositive_volterraOp`,
  `volterraOp_counterexample`.
- `constOneKernelLp`.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace MeasureTheory

/-! ### Hilbert–Schmidt and nuclear kernel representation on `L²(X, μ)` -/

section KernelRepresentation

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Every nuclear operator on a Hilbert space `H` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_mem_nuclearOperators {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 H H) :
    T.IsHilbertSchmidt := by
  have htc := TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 hT
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass htc
  rw [hfac]
  exact hS₂.adjoint.comp_right S₁

/-- Every Hilbert–Schmidt operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` is represented by a unique
`L²(μ ⊗ μ)` kernel `K`, with `‖K‖ = T.hilbertSchmidtNorm`. -/
theorem existsUnique_kernel_of_isHilbertSchmidt {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (hT : T.IsHilbertSchmidt) :
    ∃! K : Lp 𝕜 2 (μ.prod μ), hilbertSchmidtIntegralCLM K = T := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  exact PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b T
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T b).1 hT)

/-- Every nuclear operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` is represented by a unique
`L²(μ ⊗ μ)` kernel `K`. -/
theorem existsUnique_kernel_of_mem_nuclearOperators {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    ∃! K : Lp 𝕜 2 (μ.prod μ), hilbertSchmidtIntegralCLM K = T :=
  existsUnique_kernel_of_isHilbertSchmidt (isHilbertSchmidt_of_mem_nuclearOperators hT)

/-- Every square-integrable kernel `K ∈ Lp 𝕜 2 (μ.prod μ)` defines a Hilbert–Schmidt integral
operator `hilbertSchmidtIntegralCLM K` whose Hilbert–Schmidt norm equals `‖K‖`. -/
theorem isHilbertSchmidt_and_norm_hilbertSchmidtIntegralCLM (K : Lp 𝕜 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt ∧
      (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ :=
  ⟨PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K,
    PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM K⟩

end KernelRepresentation

/-! ### Canonical diagonal smoothening and Brislawn's trace formula -/

section CanonicalTraceFormula

variable {X 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Canonical diagonal smoothening `k̃(x, x)` of `K : Lp 𝕜 2 (μ.prod μ)` on a second-countable
σ-finite Borel space, defined along `GeneratingPartition.ofSecondCountable μ`. -/
def canonicalDiagSmoothening (K : Lp 𝕜 2 (μ.prod μ)) : X → 𝕜 :=
  (GeneratingPartition.ofSecondCountable μ).diagSmoothening K

theorem canonicalDiagSmoothening_def (K : Lp 𝕜 2 (μ.prod μ)) :
    canonicalDiagSmoothening K = (GeneratingPartition.ofSecondCountable μ).diagSmoothening K := by
  rfl

/-- For any nuclear integral operator `hilbertSchmidtIntegralCLM K`, `canonicalDiagSmoothening K`
agrees `μ`-almost everywhere with `P.diagSmoothening K` for every generating partition `P`. -/
theorem canonicalDiagSmoothening_ae_eq_diagSmoothening (P : GeneratingPartition μ)
    {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    canonicalDiagSmoothening K =ᵐ[μ] P.diagSmoothening K :=
  (GeneratingPartition.ofSecondCountable μ).diagSmoothening_congr_partition P hK

/-- **Trace formula via diagonal smoothening**: if `hilbertSchmidtIntegralCLM K` is nuclear on
`L²(X, μ)`, then `canonicalDiagSmoothening K` is `μ`-integrable, is the `μ`-a.e. and `L¹(μ)`
limit of the diagonal-square averages along `GeneratingPartition.ofSecondCountable μ`, and
satisfies `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, canonicalDiagSmoothening K x ∂μ`. -/
theorem trace_formula_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    Integrable (canonicalDiagSmoothening K) μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ (GeneratingPartition.ofSecondCountable μ).diagAvg K n x)
        atTop (𝓝 (canonicalDiagSmoothening K x))) ∧
      Tendsto (fun n ↦ ∫ x,
          ‖(GeneratingPartition.ofSecondCountable μ).diagAvg K n x -
            canonicalDiagSmoothening K x‖ ∂μ) atTop (𝓝 0) ∧
      (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, canonicalDiagSmoothening K x ∂μ := by
  let P := GeneratingPartition.ofSecondCountable μ
  exact ⟨P.integrable_diagSmoothening_of_mem_nuclearOperators hK,
    P.ae_tendsto_diagAvg_of_mem_nuclearOperators hK,
    P.tendsto_L1_diagAvg_of_mem_nuclearOperators hK,
    P.operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diagSmoothening hK⟩

/-- **Trace formula for kernels continuous a.e. along the diagonal**: if
`hilbertSchmidtIntegralCLM K` is nuclear and `K =ᵐ[μ.prod μ] k` is continuous at `(x, x)` for
`μ`-almost every `x`, then `x ↦ k (x, x)` is `μ`-integrable and
`(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ`. -/
theorem trace_formula_of_mem_nuclearOperators_of_ae_continuousAt_diag {K : Lp 𝕜 2 (μ.prod μ)}
    {k : X × X → 𝕜}
    (hK : hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ))
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    Integrable (fun x ↦ k (x, x)) μ ∧
      (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ := by
  let P := GeneratingPartition.ofSecondCountable μ
  have hP := GeneratingPartition.shrinksToPoints_ofSecondCountable μ
  exact ⟨P.integrable_diag_of_mem_nuclearOperators_of_ae_continuousAt hP hK hk hcont,
    P.operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag_of_ae_continuousAt hP hK hk hcont⟩

/-- **Mercer-type continuity trace formula**: if `hilbertSchmidtIntegralCLM K` is nuclear and
`K =ᵐ[μ.prod μ] k` for an everywhere-continuous kernel `k : X × X → 𝕜`, then `x ↦ k (x, x)` is
`μ`-integrable and `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ`. -/
theorem trace_formula_of_mem_nuclearOperators_of_continuous {K : Lp 𝕜 2 (μ.prod μ)}
    {k : X × X → 𝕜}
    (hK : hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ))
    (hk : K =ᵐ[μ.prod μ] k) (hcont : Continuous k) :
    Integrable (fun x ↦ k (x, x)) μ ∧
      (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ :=
  trace_formula_of_mem_nuclearOperators_of_ae_continuousAt_diag hK hk
    (.of_forall fun _ ↦ hcont.continuousAt)

/-- **Factorization diagonal convolution trace theorem**: every nuclear integral operator
`hilbertSchmidtIntegralCLM K` factors as
`hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂` with `K = compKernelL2 K₁ K₂`,
such that the diagonal convolution `x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ` is `μ`-integrable, agrees
`μ`-a.e. with `canonicalDiagSmoothening K`, and satisfies
`(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, (∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) ∂μ`. -/
theorem exists_factorization_diagConv_trace_of_mem_nuclearOperators {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    ∃ K₁ K₂ : Lp 𝕜 2 (μ.prod μ),
      K = compKernelL2 K₁ K₂ ∧
      hilbertSchmidtIntegralCLM K =
        hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂ ∧
      Integrable (fun x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) μ ∧
      canonicalDiagSmoothening K =ᵐ[μ] (fun x ↦ ∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) ∧
      (hilbertSchmidtIntegralCLM K).operatorTrace =
        ∫ x, (∫ z, K₁ (x, z) * K₂ (z, x) ∂μ) ∂μ := by
  obtain ⟨K₁, K₂, rfl⟩ :=
    GeneratingPartition.exists_compKernelL2_eq_of_mem_nuclearOperators hK
  have hconv := GeneratingPartition.integrable_diagConv_and_integral_eq_operatorTrace K₁ K₂
  refine ⟨K₁, K₂, rfl, hilbertSchmidtIntegralCLM_compKernelL2 K₁ K₂, hconv.1,
    (GeneratingPartition.ofSecondCountable μ).diagSmoothening_compKernelL2_ae_eq K₁ K₂, ?_⟩
  rw [hilbertSchmidtIntegralCLM_compKernelL2, hconv.2]

/-- **Positive nuclearity characterization via canonical diagonal smoothening**: a positive
Hilbert–Schmidt integral operator `hilbertSchmidtIntegralCLM K` is nuclear if and only if its
diagonal-square averages along `GeneratingPartition.ofSecondCountable μ` converge `μ`-a.e. to
`canonicalDiagSmoothening K` and `canonicalDiagSmoothening K` is `μ`-integrable. -/
theorem mem_nuclearOperators_iff_canonicalDiagSmoothening_of_isPositive
    {K : Lp 𝕜 2 (μ.prod μ)} (hpos : (hilbertSchmidtIntegralCLM K).IsPositive) :
    hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ↔
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ (GeneratingPartition.ofSecondCountable μ).diagAvg K n x)
        atTop (𝓝 (canonicalDiagSmoothening K x))) ∧
      Integrable (canonicalDiagSmoothening K) μ := by
  let P := GeneratingPartition.ofSecondCountable μ
  exact P.mem_nuclearOperators_iff_ae_tendsto_and_integrable_diagSmoothening_of_isPositive hpos

/-- **Positive nuclearity characterization under a.e. diagonal continuity**: if
`hilbertSchmidtIntegralCLM K` is positive and `K =ᵐ[μ.prod μ] k` is continuous a.e. along the
diagonal, then `hilbertSchmidtIntegralCLM K` is nuclear if and only if `x ↦ k (x, x)` is
`μ`-integrable. -/
theorem mem_nuclearOperators_iff_integrable_diag_of_isPositive_of_ae_continuousAt
    {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜}
    (hpos : (hilbertSchmidtIntegralCLM K).IsPositive)
    (hk : K =ᵐ[μ.prod μ] k) (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ↔
      Integrable (fun x ↦ k (x, x)) μ := by
  let P := GeneratingPartition.ofSecondCountable μ
  have hP := GeneratingPartition.shrinksToPoints_ofSecondCountable μ
  exact P.mem_nuclearOperators_iff_integrable_diag_of_isPositive_of_ae_continuousAt
    hP hpos hk hcont

end CanonicalTraceFormula

/-! ### Radon-measure specialization on locally compact second-countable Borel spaces -/

section RadonSpecialization

variable {X 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- **Trace formula for integral nuclear operators on locally compact second-countable spaces with
a Radon measure**: for any `K ∈ Lp 𝕜 2 (μ.prod μ)`:
1. `hilbertSchmidtIntegralCLM K` is Hilbert–Schmidt with norm `‖K‖`;
2. if `hilbertSchmidtIntegralCLM K` is nuclear, then:
   - (a) whenever `K =ᵐ[μ.prod μ] k` is continuous `μ`-a.e. along the diagonal, `x ↦ k (x, x)` is
     `μ`-integrable and `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ`;
   - (b) `canonicalDiagSmoothening K` is `μ`-integrable and
     `(hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, canonicalDiagSmoothening K x ∂μ`. -/
theorem integralNuclearTraceFormula_radon (K : Lp 𝕜 2 (μ.prod μ)) :
    ((hilbertSchmidtIntegralCLM K).IsHilbertSchmidt ∧
        (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖) ∧
      (hilbertSchmidtIntegralCLM K ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) →
        (∀ (k : X × X → 𝕜), K =ᵐ[μ.prod μ] k → (∀ᵐ x ∂μ, ContinuousAt k (x, x)) →
          Integrable (fun x ↦ k (x, x)) μ ∧
            (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, k (x, x) ∂μ) ∧
        (Integrable (canonicalDiagSmoothening K) μ ∧
          (hilbertSchmidtIntegralCLM K).operatorTrace = ∫ x, canonicalDiagSmoothening K x ∂μ)) := by
  refine ⟨isHilbertSchmidt_and_norm_hilbertSchmidtIntegralCLM K, fun hK ↦ ?_⟩
  have htr := trace_formula_of_mem_nuclearOperators hK
  exact ⟨fun k hk hcont ↦ trace_formula_of_mem_nuclearOperators_of_ae_continuousAt_diag hK hk hcont,
    ⟨htr.1, htr.2.2.2⟩⟩

end RadonSpecialization

/-! ### Volterra counterexample and positive nuclear non-vacuity witness on `L²([0, 1], λ)` -/

section ConcreteWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Along any generating partition `P` of `([0, 1], volterraMeasure)`, the diagonal square averages
of the Volterra kernel equal `1 / 2` almost everywhere at every level `n`. -/
theorem ae_diagAvg_volterraKernelLp (P : GeneratingPartition volterraMeasure) :
    ∀ᵐ x ∂volterraMeasure, ∀ n, P.diagAvg (volterraKernelLp 𝕜) n x = (1 / 2 : 𝕜) := by
  filter_upwards [P.ae_notMem_nullUnion] with x hx n
  rw [P.diagAvg_def]
  exact diagAvg_volterraKernelLp_of_measure_ne_zero 𝕜 (P.measurableSet_cellAt n x)
    (P.measure_cellAt_pos_of_notMem_nullUnion hx n).ne'

/-- The canonical diagonal smoothening of the Volterra kernel on `[0, 1]` equals `1 / 2` almost
everywhere, is integrable, and integrates to `1 / 2`. -/
theorem canonicalDiagSmoothening_volterraKernelLp :
    canonicalDiagSmoothening (volterraKernelLp 𝕜) =ᵐ[volterraMeasure] (fun _ ↦ (1 / 2 : 𝕜)) ∧
      Integrable (canonicalDiagSmoothening (volterraKernelLp 𝕜)) volterraMeasure ∧
      ∫ x, canonicalDiagSmoothening (volterraKernelLp 𝕜) x ∂volterraMeasure = (1 / 2 : 𝕜) := by
  have hae : canonicalDiagSmoothening (volterraKernelLp 𝕜) =ᵐ[volterraMeasure]
      fun _ ↦ (1 / 2 : 𝕜) := by
    filter_upwards [ae_diagAvg_volterraKernelLp 𝕜
      (GeneratingPartition.ofSecondCountable volterraMeasure)] with x hx
    rw [canonicalDiagSmoothening_def]
    exact GeneratingPartition.diagSmoothening_eq_of_tendsto _
      (by simpa only [hx] using tendsto_const_nhds)
  have hint : Integrable (canonicalDiagSmoothening (volterraKernelLp 𝕜)) volterraMeasure :=
    (integrable_const (1 / 2 : 𝕜)).congr hae.symm
  have hval : ∫ x, canonicalDiagSmoothening (volterraKernelLp 𝕜) x ∂volterraMeasure =
      (1 / 2 : 𝕜) := by
    rw [integral_congr_ae hae, integral_const, measureReal_comap_subtype_Icc_univ zero_le_one,
      sub_zero, one_smul]
  exact ⟨hae, hint, hval⟩

/-- **Sharpness counterexample (`[Bris-b, Ex. 3.2]`)**: the Volterra operator on `L²([0, 1], λ)`
is Hilbert–Schmidt with norm `1 / √2` and has a constant integrable diagonal smoothening `1 / 2`
along `GeneratingPartition.ofSecondCountable volterraMeasure`, yet is neither nuclear nor
positive. -/
theorem volterraOp_counterexample :
    (volterraOp 𝕜).IsHilbertSchmidt ∧
      (volterraOp 𝕜).hilbertSchmidtNorm = 1 / Real.sqrt 2 ∧
      (∀ᵐ x ∂volterraMeasure,
        Tendsto (fun n ↦ (GeneratingPartition.ofSecondCountable volterraMeasure).diagAvg
          (volterraKernelLp 𝕜) n x) atTop (𝓝 (1 / 2 : 𝕜))) ∧
      Integrable (canonicalDiagSmoothening (volterraKernelLp 𝕜)) volterraMeasure ∧
      volterraOp 𝕜 ∉
        TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 volterraMeasure) (Lp 𝕜 2 volterraMeasure) ∧
      ¬ (volterraOp 𝕜).IsPositive := by
  have hsm := canonicalDiagSmoothening_volterraKernelLp 𝕜
  have htend : ∀ᵐ x ∂volterraMeasure,
      Tendsto (fun n ↦ (GeneratingPartition.ofSecondCountable volterraMeasure).diagAvg
        (volterraKernelLp 𝕜) n x) atTop (𝓝 (1 / 2 : 𝕜)) := by
    filter_upwards [ae_diagAvg_volterraKernelLp 𝕜
      (GeneratingPartition.ofSecondCountable volterraMeasure)] with x hx
    simpa only [hx] using tendsto_const_nhds
  have hnot_nuc := not_mem_nuclearOperators_volterraOp 𝕜
  have hnot_pos : ¬ (volterraOp 𝕜).IsPositive := by
    intro hpos
    rw [volterraOp_def] at hpos
    have hnuc := (GeneratingPartition.ofSecondCountable
      volterraMeasure).mem_nuclearOperators_of_isPositive_of_ae_tendsto_integrable
      hpos htend (integrable_const (1 / 2 : 𝕜))
    rw [← volterraOp_def] at hnuc
    exact hnot_nuc hnuc
  exact ⟨isHilbertSchmidt_volterraOp 𝕜, hilbertSchmidtNorm_volterraOp 𝕜, htend, hsm.2.1,
    hnot_nuc, hnot_pos⟩

/-- The constant-`1` kernel on `[0, 1] × [0, 1]` as an element of
`Lp 𝕜 2 (volterraMeasure.prod volterraMeasure)`. -/
def constOneKernelLp : Lp 𝕜 2 (volterraMeasure.prod volterraMeasure) :=
  (memLp_const (1 : 𝕜)).toLp fun _ ↦ (1 : 𝕜)

/-- **Joint non-vacuity witness on `L²([0, 1], λ)`**: the constant-`1` integral operator on
`Lp 𝕜 2 volterraMeasure` is positive, Hilbert–Schmidt with norm `1`, nuclear, has canonical
diagonal smoothening a.e. equal to `1`, and satisfies Brislawn's trace formula with trace `1`. -/
theorem constOneOp_positive_nuclear_trace_witness :
    let T := hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜)
    T.IsHilbertSchmidt ∧
      T.hilbertSchmidtNorm = 1 ∧
      T.IsPositive ∧
      T ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 volterraMeasure) (Lp 𝕜 2 volterraMeasure) ∧
      canonicalDiagSmoothening (constOneKernelLp 𝕜) =ᵐ[volterraMeasure] (fun _ ↦ (1 : 𝕜)) ∧
      T.operatorTrace = 1 ∧
      T.operatorTrace = ∫ x, canonicalDiagSmoothening (constOneKernelLp 𝕜) x ∂volterraMeasure := by
  let u : Lp 𝕜 2 volterraMeasure := (memLp_const (1 : 𝕜)).toLp fun _ ↦ (1 : 𝕜)
  have hu_coe : u =ᵐ[volterraMeasure] fun _ ↦ (1 : 𝕜) := MemLp.coeFn_toLp _
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      have h := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def u u)
      rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply (K := 𝕜),
        ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner u u)] at h
      have hcongr : (∫ x, RCLike.reCLM ⟪u x, u x⟫_𝕜 ∂volterraMeasure) = 1 := by
        have hae : (fun x ↦ RCLike.reCLM ⟪u x, u x⟫_𝕜) =ᵐ[volterraMeasure] fun _ ↦ (1 : ℝ) :=
          hu_coe.mono fun x hx ↦ by
            dsimp only
            rw [RCLike.reCLM_apply, inner_self_eq_norm_sq, hx, norm_one, one_pow]
        rw [integral_congr_ae hae, integral_const, measureReal_comap_subtype_Icc_univ zero_le_one,
          sub_zero, smul_eq_mul, mul_one]
      rw [hcongr] at h
      exact h
    nlinarith [norm_nonneg u]
  have hK_eq : constOneKernelLp 𝕜 = Lp.prodMul u u := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : 𝕜)), Lp.coeFn_prodMul u u,
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hu_coe,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hu_coe] with p hK hp hu1 hu2
    dsimp only [Function.comp_apply] at hu1 hu2
    rw [constOneKernelLp, hK, hp, hu1, hu2, mul_one]
  have hT_eq : hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜) =
      InnerProductSpace.rankOne 𝕜 u u := by
    refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    have hinner : ⟪u, f⟫_𝕜 = ∫ y, f y ∂volterraMeasure := by
      rw [L2.inner_def]
      refine integral_congr_ae (hu_coe.mono fun y hy ↦ ?_)
      dsimp only
      rw [hy, RCLike.inner_apply, map_one, mul_one]
    have hK_row : ∀ᵐ x ∂volterraMeasure, ∀ᵐ y ∂volterraMeasure,
        constOneKernelLp 𝕜 (x, y) = (1 : 𝕜) :=
      Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp (memLp_const (1 : 𝕜)))
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜) f,
      Lp.coeFn_smul ⟪u, f⟫_𝕜 u, hu_coe, hK_row] with x hx hsmul hux hrowx
    rw [InnerProductSpace.rankOne_apply, hx, hsmul, Pi.smul_apply, smul_eq_mul, hux, mul_one,
      hinner]
    refine integral_congr_ae (hrowx.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, one_mul]
  have hpos : (hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜)).IsPositive := by
    rw [hT_eq]
    refine ⟨?_, fun v ↦ ?_⟩
    · intro x y
      change ⟪InnerProductSpace.rankOne 𝕜 u u x, y⟫_𝕜 = ⟪x, InnerProductSpace.rankOne 𝕜 u u y⟫_𝕜
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
        inner_smul_right, ← inner_conj_symm x u, mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, InnerProductSpace.rankOne_apply,
        inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      exact sq_nonneg _
  have hnuc : hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜) ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 volterraMeasure) (Lp 𝕜 2 volterraMeasure) := by
    rw [hT_eq, TauCeti.mem_nuclearOperators_iff_mem_traceClass]
    exact ContinuousLinearMap.rankOne_mem_traceClass u u
  have hnorm : (hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜)).hilbertSchmidtNorm = 1 := by
    rw [PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM, hK_eq,
      Lp.norm_prodMul, hu_norm, mul_one]
  have hsm : canonicalDiagSmoothening (constOneKernelLp 𝕜) =ᵐ[volterraMeasure]
      fun _ ↦ (1 : 𝕜) := by
    rw [canonicalDiagSmoothening_def]
    exact (GeneratingPartition.ofSecondCountable
      volterraMeasure).diagSmoothening_ae_eq_diag_of_ae_continuousAt
      (GeneratingPartition.shrinksToPoints_ofSecondCountable volterraMeasure)
      (MemLp.coeFn_toLp (memLp_const (1 : 𝕜)))
      (.of_forall fun _ ↦ continuousAt_const)
  have htr1 : (hilbertSchmidtIntegralCLM (constOneKernelLp 𝕜)).operatorTrace = 1 := by
    rw [hT_eq, ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have htr2 := (trace_formula_of_mem_nuclearOperators hnuc).2.2.2
  exact ⟨PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _, hnorm, hpos, hnuc,
    hsm, htr1, htr2⟩

end ConcreteWitnesses

end MeasureTheory
