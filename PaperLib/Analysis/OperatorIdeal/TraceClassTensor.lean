module

public import PaperLib.Analysis.OperatorIdeal.BipartitePartialTrace

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
import TauCeti.Analysis.Normed.Operator.Nuclear

/-!
# Bipartite Trace-Class Operator Tensor Products

This module constructs the bipartite trace-class operator tensor product
`PaperLib.HilbertTensor.traceClassTensor` ($\rho_1 \mathbin{\widehat{\otimes}} \rho_2$) and its
curried continuous bilinear operator `PaperLib.HilbertTensor.traceClassTensorCLM` on
`PaperLib.OperatorIdeal.TraceClassEnd (HilbertTensor ℂ H₁ H₂)` for arbitrary universe-polymorphic
complete complex Hilbert spaces `H₁` and `H₂`, without finite-dimensionality or separability
assumptions.

## Main declarations

- `PaperLib.HilbertTensor.isPositive_mapL`: positivity of completed spatial operator tensor
  products.
- `PaperLib.HilbertTensor.mapL_mem_traceClass`, `PaperLib.HilbertTensor.traceClassTensor`,
  `PaperLib.HilbertTensor.traceClassTensorCLM`, `PaperLib.HilbertTensor.norm_traceClassTensor_le`:
  bipartite trace-class operator tensor product, its curried continuous `ℂ`-bilinear map, and its
  submultiplicative trace-norm bound.
- `PaperLib.HilbertTensor.partialTraceRightCLM_traceClassTensor`,
  `PaperLib.HilbertTensor.partialTraceLeftCLM_traceClassTensor`,
  `PaperLib.HilbertTensor.traceClassTraceCLM_traceClassTensor`: partial-trace and operator-trace
  factorization on product trace-class operators.
- `PaperLib.HilbertTensor.sandwichCLM_mapL_traceClassTensor`,
  `PaperLib.HilbertTensor.unitaryConjCLM_mapL_traceClassTensor`,
  `PaperLib.HilbertTensor.isTraceClassPositive_traceClassTensor`,
  `PaperLib.HilbertTensor.isDensityState_traceClassTensor`: Kraus-sandwich, unitary-conjugation,
  positivity, and density-state preservation.
- `PaperLib.HilbertTensor.isTracePreserving_traceClassTensor_partialTraceRightCLM`,
  `PaperLib.HilbertTensor.isTracePreserving_traceClassTensor_partialTraceLeftCLM`,
  `PaperLib.HilbertTensor.isTracePreserving_partialTraceRightCLM_comp_traceClassTensor`,
  `PaperLib.HilbertTensor.isTracePreserving_partialTraceLeftCLM_comp_traceClassTensor`:
  ancilla-replacement and reduced Stinespring `PaperLib.OperatorIdeal.IsTracePreserving` theorems.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2010), doi:10.1090/surv/120.
- R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer London (2002),
  doi:10.1007/978-1-4471-3903-4.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), doi:10.1090/memo/0016.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2003),
  doi:10.1017/cbo9780511546631.
-/

public section
noncomputable section

open InnerProductSpace PaperLib.OperatorIdeal
open _root_.HilbertTensor
open scoped ComplexOrder ENNReal NNReal InnerProductSpace TensorProduct

namespace PaperLib.HilbertTensor

universe u v

section InternalHelpers
private def toTraceClassCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    TauCeti.CompletedProjectiveTensor ℂ (StrongDual ℂ E) E →L[ℂ] TraceClassEnd E :=
  (TauCeti.NuclearOperator.traceClassEquiv ℂ E E).toLinearIsometry.toContinuousLinearMap.comp
    ((TauCeti.NuclearOperator.quotKerEquiv ℂ E E).toLinearIsometry.toContinuousLinearMap.comp
      (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℂ E E).ker.mkQL)

private theorem toTraceClassCLM_coe_tmul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (f : StrongDual ℂ E) (Ψ : E) :
    toTraceClassCLM E ((⟨f ⊗ₜ Ψ⟩ : TauCeti.ProjectiveTensor ℂ (StrongDual ℂ E) E) :
      TauCeti.CompletedProjectiveTensor ℂ (StrongDual ℂ E) E) =
      traceClassRankOne Ψ ((InnerProductSpace.toDual ℂ E).symm f) := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext ξ
  simp [toTraceClassCLM, TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul,
    rankOne_apply]

private theorem toTraceClassCLM_surjective (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Function.Surjective (toTraceClassCLM E) :=
  (TauCeti.NuclearOperator.traceClassEquiv ℂ E E).surjective.comp
    ((TauCeti.NuclearOperator.quotKerEquiv ℂ E E).surjective.comp fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H u => exact ⟨u, rfl⟩)

private theorem traceClassEnd_hom_ext {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [AddCommGroup M] [Module ℂ M]
    [TopologicalSpace M] [T2Space M] {F G : TraceClassEnd E →L[ℂ] M}
    (h : ∀ Ψ Φ : E, F (traceClassRankOne Ψ Φ) = G (traceClassRankOne Ψ Φ)) :
    F = G := by
  have hcomp : F.comp (toTraceClassCLM E) = G.comp (toTraceClassCLM E) :=
    TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun f Ψ ↦ by
      simp only [ContinuousLinearMap.comp_apply, toTraceClassCLM_coe_tmul]; exact h Ψ _
  ext ρ; obtain ⟨u, rfl⟩ := toTraceClassCLM_surjective E ρ; exact DFunLike.congr_fun hcomp u

private theorem mulLeftCLM_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    mulLeftCLM (.id ℂ E) = ContinuousLinearMap.id ℂ (TraceClassEnd E) := by
  ext ρ x; simp

private theorem mulRightCLM_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    mulRightCLM (.id ℂ E) = ContinuousLinearMap.id ℂ (TraceClassEnd E) := by
  ext ρ x; simp
end InternalHelpers

/-! ### Bipartite trace-class tensor product `traceClassTensor` -/

section TraceClassTensor

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The completed operator tensor product `mapL T₁ T₂` of two positive operators is positive. -/
theorem isPositive_mapL {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (h₁ : T₁.IsPositive) (h₂ : T₂.IsPositive) : (mapL T₁ T₂).IsPositive := by
  obtain ⟨B₁, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (ContinuousLinearMap.nonneg_iff_isPositive.2 h₁)
  obtain ⟨B₂, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (ContinuousLinearMap.nonneg_iff_isPositive.2 h₂)
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, mapL_mul, ← star_mapL]
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.2 ⟨mapL B₁ B₂, rfl⟩

private theorem nuclearGauge_mapL_le_of_lt {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {c₁ c₂ : ℝ≥0∞}
    (h₁ : TauCeti.nuclearGauge ℂ H₁ H₁ T₁ < c₁) (h₂ : TauCeti.nuclearGauge ℂ H₂ H₂ T₂ < c₂) :
    TauCeti.nuclearGauge ℂ (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ H₁ H₂) (mapL T₁ T₂) ≤
      c₁ * c₂ := by
  obtain ⟨f, y, hf_sum, hf_norm, hf_lt⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt h₁
  obtain ⟨g, z, hg_sum, hg_norm, hg_lt⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt h₂
  let u : ℕ → H₁ := fun m ↦ (InnerProductSpace.toDual ℂ H₁).symm (f m)
  let v : ℕ → H₂ := fun n ↦ (InnerProductSpace.toDual ℂ H₂).symm (g n)
  let φ : ℕ × ℕ → StrongDual ℂ (HilbertTensor ℂ H₁ H₂) :=
    fun p ↦ InnerProductSpace.toDual ℂ (HilbertTensor ℂ H₁ H₂) (tmul ℂ (u p.1) (v p.2))
  have hφ_norm (p : ℕ × ℕ) : ‖φ p‖ = ‖f p.1‖ * ‖g p.2‖ := by
    dsimp [φ, u, v]
    rw [LinearIsometryEquiv.norm_map, norm_tmul,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hprod_summable : Summable fun p : ℕ × ℕ ↦ (‖f p.1‖ * ‖y p.1‖) * (‖g p.2‖ * ‖z p.2‖) :=
    hf_norm.mul_of_nonneg hg_norm (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsmul_summable : Summable fun p : ℕ × ℕ ↦ (φ p).smulRight (tmul ℂ (y p.1) (z p.2)) := by
    refine .of_norm_bounded hprod_summable fun p ↦ ?_
    have hsm : ‖(φ p).smulRight (tmul ℂ (y p.1) (z p.2))‖ ≤
        ‖φ p‖ * ‖tmul ℂ (y p.1) (z p.2)‖ :=
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg (φ p)) (norm_nonneg (tmul ℂ (y p.1) (z p.2)))) fun ξ ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm (‖φ p‖)]
        exact mul_le_mul_of_nonneg_right ((φ p).le_opNorm ξ)
          (norm_nonneg (tmul ℂ (y p.1) (z p.2)))
    exact hsm.trans_eq (by rw [hφ_norm, norm_tmul]; ring)
  let S : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
    ∑' p : ℕ × ℕ, (φ p).smulRight (tmul ℂ (y p.1) (z p.2))
  have hS_eq : S = mapL T₁ T₂ := by
    refine hom_ext fun x w ↦ ?_
    have heval : HasSum (fun p : ℕ × ℕ ↦ φ p (tmul ℂ x w) • tmul ℂ (y p.1) (z p.2))
        (S (tmul ℂ x w)) := hasSum_apply hsmul_summable.hasSum (tmul ℂ x w)
    have hterm (p : ℕ × ℕ) : φ p (tmul ℂ x w) • tmul ℂ (y p.1) (z p.2) =
        tmul ℂ (f p.1 x • y p.1) (g p.2 w • z p.2) := by
      have hφ_app : φ p (tmul ℂ x w) = f p.1 x * g p.2 w := by simp [φ, u, v, inner_tmul]
      rw [hφ_app, smul_tmul' (f p.1 x), tmul_smul (g p.2 w), smul_smul]
    rw [← heval.tsum_eq, Summable.tsum_prod heval.summable, mapL_tmul]
    simp_rw [hterm]
    have hinner (m : ℕ) :
        (∑' n : ℕ, tmul ℂ (f m x • y m) (g n w • z n)) = tmul ℂ (f m x • y m) (T₂ w) := by
      simpa [tmulRight_apply] using
        ((tmulRight ℂ (f m x • y m)).hasSum (hasSum_apply hg_sum w)).tsum_eq
    simp_rw [hinner]
    simpa [tmulLeft_apply] using ((tmulLeft ℂ (T₂ w)).hasSum (hasSum_apply hf_sum x)).tsum_eq
  have hpt_hasSum (ξ : HilbertTensor ℂ H₁ H₂) :
      HasSum (fun p : ℕ × ℕ ↦ φ p ξ • tmul ℂ (y p.1) (z p.2)) (mapL T₁ T₂ ξ) :=
    hS_eq ▸ hasSum_apply hsmul_summable.hasSum ξ
  calc TauCeti.nuclearGauge ℂ _ _ (mapL T₁ T₂)
      ≤ ∑' p : ℕ × ℕ, ‖φ p‖ₑ * ‖tmul ℂ (y p.1) (z p.2)‖ₑ :=
        TauCeti.nuclearGauge_le_tsum_of_hasSum hpt_hasSum
    _ = ∑' p : ℕ × ℕ, (‖f p.1‖ₑ * ‖y p.1‖ₑ) * (‖g p.2‖ₑ * ‖z p.2‖ₑ) := by
        refine tsum_congr fun p ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, hφ_norm, norm_tmul,
          ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm]; ring
    _ = (∑' m : ℕ, ‖f m‖ₑ * ‖y m‖ₑ) * (∑' n : ℕ, ‖g n‖ₑ * ‖z n‖ₑ) := by
        rw [tsum_prod (f := fun m n : ℕ ↦ (‖f m‖ₑ * ‖y m‖ₑ) * (‖g n‖ₑ * ‖z n‖ₑ))]
        simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
    _ ≤ c₁ * c₂ := mul_le_mul' hf_lt.le hg_lt.le

/-- If `T₁` and `T₂` are trace-class endomorphisms on `H₁` and `H₂`, then `mapL T₁ T₂` is a
trace-class endomorphism on `HilbertTensor ℂ H₁ H₂`. -/
theorem mapL_mem_traceClass {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (h₁ : T₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₁).finiteSubmodule)
    (h₂ : T₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂).finiteSubmodule) :
    mapL T₁ T₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ H₁ H₂)).finiteSubmodule := by
  rw [← TauCeti.mem_nuclearOperators_iff_mem_traceClass, ← TauCeti.nuclearGauge_lt_top_iff] at *
  obtain ⟨c₁, hc₁, hc₁_top⟩ := exists_between h₁
  obtain ⟨c₂, hc₂, hc₂_top⟩ := exists_between h₂
  exact (nuclearGauge_mapL_le_of_lt hc₁ hc₂).trans_lt (ENNReal.mul_lt_top hc₁_top hc₂_top)

/-- **Trace-class operator tensor product** $\rho_1 \mathbin{\widehat{\otimes}} \rho_2$ in
`TraceClassEnd (HilbertTensor ℂ H₁ H₂)`. -/
def traceClassTensor (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TraceClassEnd (HilbertTensor ℂ H₁ H₂) :=
  ⟨mapL ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap,
    mapL_mem_traceClass ρ₁.mem_finiteSubmodule ρ₂.mem_finiteSubmodule⟩

/-- Definitional construction of `PaperLib.HilbertTensor.traceClassTensor`. -/
theorem traceClassTensor_def (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassTensor ρ₁ ρ₂ = ⟨mapL ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap,
      mapL_mem_traceClass ρ₁.mem_finiteSubmodule ρ₂.mem_finiteSubmodule⟩ := (rfl)

@[simp, grind =] theorem toContinuousLinearMap_traceClassTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    (traceClassTensor ρ₁ ρ₂).toContinuousLinearMap =
      mapL ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap := (rfl)

@[simp] theorem traceClassTensor_zero_left (ρ₂ : TraceClassEnd H₂) :
    traceClassTensor (0 : TraceClassEnd H₁) ρ₂ = 0 :=
  TauCeti.OperatorGauge.Carrier.ext
    (by simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero])

@[simp] theorem traceClassTensor_zero_right (ρ₁ : TraceClassEnd H₁) :
    traceClassTensor ρ₁ (0 : TraceClassEnd H₂) = 0 :=
  TauCeti.OperatorGauge.Carrier.ext
    (by simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero])

/-- Left additivity of `traceClassTensor`. -/
theorem traceClassTensor_add_left
    (ρ₁ σ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassTensor (ρ₁ + σ₁) ρ₂ = traceClassTensor ρ₁ ρ₂ + traceClassTensor σ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, mapL_add_left]

/-- Right additivity of `traceClassTensor`. -/
theorem traceClassTensor_add_right
    (ρ₁ : TraceClassEnd H₁) (ρ₂ σ₂ : TraceClassEnd H₂) :
    traceClassTensor ρ₁ (ρ₂ + σ₂) = traceClassTensor ρ₁ ρ₂ + traceClassTensor ρ₁ σ₂ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, mapL_add_right]

/-- Left scalar linearity of `traceClassTensor`. -/
theorem traceClassTensor_smul_left
    (c : ℂ) (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassTensor (c • ρ₁) ρ₂ = c • traceClassTensor ρ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, mapL_smul_left]

/-- Right scalar linearity of `traceClassTensor`. -/
theorem traceClassTensor_smul_right
    (c : ℂ) (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassTensor ρ₁ (c • ρ₂) = c • traceClassTensor ρ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, mapL_smul_right]

/-- Submultiplicative trace-norm bound `‖ρ₁ ⊗ ρ₂‖₁ ≤ ‖ρ₁‖₁ * ‖ρ₂‖₁`. -/
theorem norm_traceClassTensor_le
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    ‖traceClassTensor ρ₁ ρ₂‖ ≤ ‖ρ₁‖ * ‖ρ₂‖ := by
  have heps (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
      ‖traceClassTensor ρ₁ ρ₂‖ ≤ (‖ρ₁‖ + ε₁) * (‖ρ₂‖ + ε₂) := by
    have hg₁ : TauCeti.nuclearGauge ℂ H₁ H₁ ρ₁.toContinuousLinearMap <
        ENNReal.ofReal (‖ρ₁‖ + ε₁) := by
      rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass,
        ← TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg ρ₁)).2 (by linarith)
    have hg₂ : TauCeti.nuclearGauge ℂ H₂ H₂ ρ₂.toContinuousLinearMap <
        ENNReal.ofReal (‖ρ₂‖ + ε₂) := by
      rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass,
        ← TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg ρ₂)).2 (by linarith)
    have hle := nuclearGauge_mapL_le_of_lt hg₁ hg₂
    have h₁_pos : 0 ≤ ‖ρ₁‖ + ε₁ := by positivity
    have h₂_pos : 0 ≤ ‖ρ₂‖ + ε₂ := by positivity
    rw [← ENNReal.ofReal_mul h₁_pos] at hle
    have hnorm_eq : ‖traceClassTensor ρ₁ ρ₂‖ = (TauCeti.nuclearGauge ℂ _ _
        (mapL ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap)).toReal := by
      rw [TauCeti.OperatorGauge.Carrier.norm_def, toContinuousLinearMap_traceClassTensor]
      exact congrArg ENNReal.toReal
        (DFunLike.congr_fun TauCeti.nuclearGauge_eq_operatorGauge_traceClass.symm _)
    rw [hnorm_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg h₁_pos h₂_pos))
  have hstep₁ (ε₂ : ℝ) (hε₂ : 0 < ε₂) : ‖traceClassTensor ρ₁ ρ₂‖ ≤ ‖ρ₁‖ * (‖ρ₂‖ + ε₂) :=
    le_of_forall_pos_le_add fun δ hδ ↦ by
      have hpos : 0 < ‖ρ₂‖ + ε₂ := by positivity
      exact (heps (δ / (‖ρ₂‖ + ε₂)) ε₂ (div_pos hδ hpos) hε₂).trans_eq
        (by rw [add_mul, div_mul_cancel₀ _ hpos.ne'])
  by_cases hρ₁ : ‖ρ₁‖ = 0
  · rw [norm_eq_zero.1 hρ₁, traceClassTensor_zero_left, norm_zero, norm_zero, zero_mul]
  · have hρ₁_pos : 0 < ‖ρ₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ₁)
    exact le_of_forall_pos_le_add fun δ hδ ↦
      (hstep₁ (δ / ‖ρ₁‖) (div_pos hδ hρ₁_pos)).trans_eq
        (by rw [mul_add, mul_div_cancel₀ _ hρ₁_pos.ne'])

/-- Curried continuous `ℂ`-bilinear operator for `PaperLib.HilbertTensor.traceClassTensor`. -/
def traceClassTensorCLM :
    TraceClassEnd H₁ →L[ℂ] TraceClassEnd H₂ →L[ℂ]
      TraceClassEnd (HilbertTensor ℂ H₁ H₂) :=
  LinearMap.mkContinuous₂
    { toFun ρ₁ :=
        { toFun ρ₂ := traceClassTensor ρ₁ ρ₂
          map_add' := traceClassTensor_add_right ρ₁
          map_smul' := fun c ρ₂ ↦ traceClassTensor_smul_right c ρ₁ ρ₂ }
      map_add' ρ₁ σ₁ := LinearMap.ext fun ρ₂ ↦ traceClassTensor_add_left ρ₁ σ₁ ρ₂
      map_smul' c ρ₁ := LinearMap.ext fun ρ₂ ↦ traceClassTensor_smul_left c ρ₁ ρ₂ }
    1 fun ρ₁ ρ₂ ↦ by rw [one_mul]; exact norm_traceClassTensor_le ρ₁ ρ₂

@[simp, grind =] theorem traceClassTensorCLM_apply
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassTensorCLM ρ₁ ρ₂ = traceClassTensor ρ₁ ρ₂ := (rfl)

/-- Rank-one factorization `|u₁⟩⟨v₁| ⊗ |u₂⟩⟨v₂| = |u₁ ⊗ u₂⟩⟨v₁ ⊗ v₂|`. -/
@[simp, grind =] theorem traceClassTensor_traceClassRankOne (u₁ v₁ : H₁) (u₂ v₂ : H₂) :
    traceClassTensor (traceClassRankOne u₁ v₁) (traceClassRankOne u₂ v₂) =
      traceClassRankOne (tmul ℂ u₁ u₂) (tmul ℂ v₁ v₂) := by
  apply TauCeti.OperatorGauge.Carrier.ext; refine hom_ext fun x y ↦ ?_
  simp only [toContinuousLinearMap_traceClassTensor,
    toContinuousLinearMap_traceClassRankOne, mapL_tmul, rankOne_apply, smul_tmul',
    tmul_smul, smul_smul, inner_tmul]; rw [mul_comm]

/-- Swap compatibility `Σ (ρ₁ ⊗ ρ₂) Σ* = ρ₂ ⊗ ρ₁`. -/
theorem traceClassTensor_comm (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    commTraceClassLIE (traceClassTensor ρ₁ ρ₂) = traceClassTensor ρ₂ ρ₁ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  have h₁ : (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L
      mapL ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap =
      mapL ρ₂.toContinuousLinearMap ρ₁.toContinuousLinearMap ∘L
        (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap :=
    commIsometry_comp_mapL (𝕜 := ℂ) ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap
  rw [toContinuousLinearMap_commTraceClassLIE, toContinuousLinearMap_traceClassTensor,
    toContinuousLinearMap_traceClassTensor, ← ContinuousLinearMap.comp_assoc, h₁,
    ContinuousLinearMap.comp_assoc]; ext ξ; simp

/-- Factorized Kraus sandwich on product trace-class operators. -/
theorem sandwichCLM_mapL_traceClassTensor
    (A₁ B₁ : H₁ →L[ℂ] H₁) (A₂ B₂ : H₂ →L[ℂ] H₂)
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    sandwichCLM (mapL A₁ A₂) (mapL B₁ B₂) (traceClassTensor ρ₁ ρ₂) =
      traceClassTensor (sandwichCLM A₁ B₁ ρ₁) (sandwichCLM A₂ B₂ ρ₂) := by
  apply TauCeti.OperatorGauge.Carrier.ext; simp [← mapL_comp]

/-- Factorized Kraus / unitary conjugation on product trace-class operators. -/
theorem unitaryConjCLM_mapL_traceClassTensor
    (U₁ : H₁ →L[ℂ] H₁) (U₂ : H₂ →L[ℂ] H₂)
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    unitaryConjCLM (mapL U₁ U₂) (traceClassTensor ρ₁ ρ₂) =
      traceClassTensor (unitaryConjCLM U₁ ρ₁) (unitaryConjCLM U₂ ρ₂) := by
  rw [unitaryConjCLM_def, unitaryConjCLM_def, unitaryConjCLM_def,
    adjoint_mapL]
  exact sandwichCLM_mapL_traceClassTensor U₁ U₁.adjoint U₂ U₂.adjoint ρ₁ ρ₂

/-- Right partial trace of a tensor product: `Tr_{H₂}(ρ₁ ⊗ ρ₂) = tr(ρ₂) • ρ₁`. -/
@[simp, grind =] theorem partialTraceRightCLM_traceClassTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    partialTraceRightCLM (traceClassTensor ρ₁ ρ₂) =
      (TauCeti.traceClassTraceCLM ℂ H₂ ρ₂) • ρ₁ := by
  have hext₁ : partialTraceRightCLM.comp (traceClassTensorCLM.flip ρ₂) =
      (TauCeti.traceClassTraceCLM ℂ H₂ ρ₂) • ContinuousLinearMap.id ℂ (TraceClassEnd H₁) :=
    traceClassEnd_hom_ext fun u₁ v₁ ↦ DFunLike.congr_fun
      (traceClassEnd_hom_ext fun u₂ v₂ ↦ by simp :
        partialTraceRightCLM.comp (traceClassTensorCLM (traceClassRankOne u₁ v₁)) =
          (TauCeti.traceClassTraceCLM ℂ H₂).smulRight (traceClassRankOne u₁ v₁)) ρ₂
  exact DFunLike.congr_fun hext₁ ρ₁

/-- Left partial trace of a tensor product: `Tr_{H₁}(ρ₁ ⊗ ρ₂) = tr(ρ₁) • ρ₂`. -/
@[simp, grind =] theorem partialTraceLeftCLM_traceClassTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    partialTraceLeftCLM (traceClassTensor ρ₁ ρ₂) =
      (TauCeti.traceClassTraceCLM ℂ H₁ ρ₁) • ρ₂ := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, traceClassTensor_comm,
    partialTraceRightCLM_traceClassTensor]

/-- Multiplicativity of the operator trace: `tr(ρ₁ ⊗ ρ₂) = tr(ρ₁) * tr(ρ₂)`. -/
@[grind =] theorem traceClassTraceCLM_traceClassTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) (traceClassTensor ρ₁ ρ₂) =
      TauCeti.traceClassTraceCLM ℂ H₁ ρ₁ * TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ := by
  rw [← traceClassTraceCLM_partialTraceRightCLM, partialTraceRightCLM_traceClassTensor,
    map_smul, smul_eq_mul, mul_comm]

/-- Expectation factorization `tr((A ⊗ B) ∘ (ρ₁ ⊗ ρ₂)) = tr(A ∘ ρ₁) * tr(B ∘ ρ₂)`. -/
theorem traceClassTraceCLM_mulLeftCLM_mapL_traceClassTensor
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂)
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂)
        (mulLeftCLM (mapL A B) (traceClassTensor ρ₁ ρ₂)) =
      TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A ρ₁) *
        TauCeti.traceClassTraceCLM ℂ H₂ (mulLeftCLM B ρ₂) := by
  have hmul : mulLeftCLM (mapL A B) (traceClassTensor ρ₁ ρ₂) =
      traceClassTensor (mulLeftCLM A ρ₁) (mulLeftCLM B ρ₂) := by
    simpa [sandwichCLM_def, mapL_id_id, mulRightCLM_id] using
      sandwichCLM_mapL_traceClassTensor A (.id ℂ H₁) B (.id ℂ H₂) ρ₁ ρ₂
  rw [hmul, traceClassTraceCLM_traceClassTensor]

/-- Expectation factorization `tr((ρ₁ ⊗ ρ₂) ∘ (A ⊗ B)) = tr(ρ₁ ∘ A) * tr(ρ₂ ∘ B)`. -/
theorem traceClassTraceCLM_mulRightCLM_mapL_traceClassTensor
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂)
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂)
        (mulRightCLM (mapL A B) (traceClassTensor ρ₁ ρ₂)) =
      TauCeti.traceClassTraceCLM ℂ H₁ (mulRightCLM A ρ₁) *
        TauCeti.traceClassTraceCLM ℂ H₂ (mulRightCLM B ρ₂) := by
  have hmul : mulRightCLM (mapL A B) (traceClassTensor ρ₁ ρ₂) =
      traceClassTensor (mulRightCLM A ρ₁) (mulRightCLM B ρ₂) := by
    simpa [sandwichCLM_def, mapL_id_id, mulLeftCLM_id] using
      sandwichCLM_mapL_traceClassTensor (.id ℂ H₁) A (.id ℂ H₂) B ρ₁ ρ₂
  rw [hmul, traceClassTraceCLM_traceClassTensor]

/-- Positivity of `traceClassTensor` on positive trace-class operators. -/
theorem isTraceClassPositive_traceClassTensor
    {ρ₁ : TraceClassEnd H₁} {ρ₂ : TraceClassEnd H₂}
    (h₁ : IsTraceClassPositive ρ₁) (h₂ : IsTraceClassPositive ρ₂) :
    IsTraceClassPositive (traceClassTensor ρ₁ ρ₂) :=
  isTraceClassPositive_iff.2
    (isPositive_mapL (isTraceClassPositive_iff.1 h₁)
      (isTraceClassPositive_iff.1 h₂))

/-- Exact trace-norm multiplicativity `‖ρ₁ ⊗ ρ₂‖₁ = ‖ρ₁‖₁ * ‖ρ₂‖₁` for positive operators. -/
theorem norm_traceClassTensor_of_isTraceClassPositive
    {ρ₁ : TraceClassEnd H₁} {ρ₂ : TraceClassEnd H₂}
    (h₁ : IsTraceClassPositive ρ₁) (h₂ : IsTraceClassPositive ρ₂) :
    ‖traceClassTensor ρ₁ ρ₂‖ = ‖ρ₁‖ * ‖ρ₂‖ := by
  rw [(isTraceClassPositive_traceClassTensor h₁ h₂).norm_eq_re_traceClassTraceCLM,
    traceClassTraceCLM_traceClassTensor, h₁.traceClassTraceCLM_eq_ofReal_norm,
    h₂.traceClassTraceCLM_eq_ofReal_norm, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Product of two density states is a bipartite density state. -/
theorem isDensityState_traceClassTensor
    {ρ₁ : TraceClassEnd H₁} {ρ₂ : TraceClassEnd H₂}
    (h₁ : IsDensityState ρ₁) (h₂ : IsDensityState ρ₂) :
    IsDensityState (traceClassTensor ρ₁ ρ₂) := by
  obtain ⟨hp₁, ht₁⟩ := isDensityState_iff.1 h₁
  obtain ⟨hp₂, ht₂⟩ := isDensityState_iff.1 h₂
  exact isDensityState_iff.2 ⟨isTraceClassPositive_traceClassTensor hp₁ hp₂,
    by rw [traceClassTraceCLM_traceClassTensor, ht₁, ht₂, mul_one]⟩

variable (H₁) in
/-- Ancilla-replacement map `ρ ↦ Tr_{H₂}(ρ) ⊗ σ₂` is trace-preserving when `tr(σ₂) = 1`. -/
theorem isTracePreserving_traceClassTensor_partialTraceRightCLM
    {σ₂ : TraceClassEnd H₂} (hσ₂ : TauCeti.traceClassTraceCLM ℂ H₂ σ₂ = 1) :
    IsTracePreserving
      (((traceClassTensorCLM (H₁ := H₁) (H₂ := H₂)).flip σ₂).comp partialTraceRightCLM) :=
  isTracePreserving_iff.2 fun ρ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      traceClassTensorCLM_apply, traceClassTraceCLM_traceClassTensor,
      traceClassTraceCLM_partialTraceRightCLM, hσ₂, mul_one]

variable (H₂) in
/-- Ancilla-replacement map `ρ ↦ σ₁ ⊗ Tr_{H₁}(ρ)` is trace-preserving when `tr(σ₁) = 1`. -/
theorem isTracePreserving_traceClassTensor_partialTraceLeftCLM
    {σ₁ : TraceClassEnd H₁} (hσ₁ : TauCeti.traceClassTraceCLM ℂ H₁ σ₁ = 1) :
    IsTracePreserving
      ((traceClassTensorCLM (H₁ := H₁) (H₂ := H₂) σ₁).comp partialTraceLeftCLM) :=
  isTracePreserving_iff.2 fun ρ ↦ by
    simp only [ContinuousLinearMap.comp_apply, traceClassTensorCLM_apply,
      traceClassTraceCLM_traceClassTensor, traceClassTraceCLM_partialTraceLeftCLM, hσ₁, one_mul]

/-- Reduced Stinespring map `ρ₁ ↦ Tr_{H₂}(Φ(ρ₁ ⊗ σ₂))` is trace-preserving when `Φ` is
trace-preserving and `tr(σ₂) = 1`. -/
theorem isTracePreserving_partialTraceRightCLM_comp_traceClassTensor
    {Φ : TraceClassEnd (HilbertTensor ℂ H₁ H₂) →L[ℂ]
      TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hΦ : IsTracePreserving Φ)
    {σ₂ : TraceClassEnd H₂} (hσ₂ : TauCeti.traceClassTraceCLM ℂ H₂ σ₂ = 1) :
    IsTracePreserving
      ((partialTraceRightCLM.comp Φ).comp (traceClassTensorCLM.flip σ₂)) :=
  isTracePreserving_iff.2 fun ρ₁ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      traceClassTensorCLM_apply, traceClassTraceCLM_partialTraceRightCLM,
      isTracePreserving_iff.1 hΦ _, traceClassTraceCLM_traceClassTensor, hσ₂, mul_one]

/-- Reduced Stinespring map `ρ₂ ↦ Tr_{H₁}(Φ(σ₁ ⊗ ρ₂))` is trace-preserving when `Φ` is
trace-preserving and `tr(σ₁) = 1`. -/
theorem isTracePreserving_partialTraceLeftCLM_comp_traceClassTensor
    {Φ : TraceClassEnd (HilbertTensor ℂ H₁ H₂) →L[ℂ]
      TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hΦ : IsTracePreserving Φ)
    {σ₁ : TraceClassEnd H₁} (hσ₁ : TauCeti.traceClassTraceCLM ℂ H₁ σ₁ = 1) :
    IsTracePreserving
      ((partialTraceLeftCLM.comp Φ).comp (traceClassTensorCLM σ₁)) :=
  isTracePreserving_iff.2 fun ρ₂ ↦ by
    simp only [ContinuousLinearMap.comp_apply, traceClassTensorCLM_apply,
      traceClassTraceCLM_partialTraceLeftCLM, isTracePreserving_iff.1 hΦ _,
      traceClassTraceCLM_traceClassTensor, hσ₁, one_mul]

end TraceClassTensor

/-! ### Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- Concrete two-qubit witness on `EuclideanSpace ℂ (Fin 2)` exhibiting a product density state
`ρ_prod` with pure rank-one reduced states and a maximally entangled Bell density state `ρ_bell`
whose left and right reduced density states both equal `(1 / 2) • id` and which admits no
factorization `traceClassTensor σ₁ σ₂`. -/
private theorem exists_product_and_bell_traceClassEnd_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ ρ_prod ρ_bell : TraceClassEnd (HilbertTensor ℂ H H),
      IsDensityState ρ_prod ∧
      ρ_prod = traceClassTensor (traceClassRankOne (e 0) (e 0))
        (traceClassRankOne (e 0) (e 0)) ∧
      partialTraceRightCLM ρ_prod = traceClassRankOne (e 0) (e 0) ∧
      partialTraceLeftCLM ρ_prod = traceClassRankOne (e 0) (e 0) ∧
      IsDensityState ρ_bell ∧
      IsDensityState (partialTraceRightCLM ρ_bell) ∧
      (partialTraceRightCLM ρ_bell).toContinuousLinearMap =
        ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H ∧
      (partialTraceLeftCLM ρ_bell).toContinuousLinearMap =
        ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H ∧
      ∀ σ₁ σ₂ : TraceClassEnd H, ρ_bell ≠ traceClassTensor σ₁ σ₂ := by
  intro H e; let e0 : H := e 0; let e1 : H := e 1
  have he0_norm : ‖e0‖ = 1 := e.orthonormal.1 0; have he1_norm : ‖e1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let p0 : TraceClassEnd H := traceClassRankOne e0 e0
  have hp0_state : IsDensityState p0 := isDensityState_traceClassRankOne he0_norm
  have hp0_tr : TauCeti.traceClassTraceCLM ℂ H p0 = 1 := (isDensityState_iff.1 hp0_state).2
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let Ψ_bell : HilbertTensor ℂ H H := c • (tmul ℂ e0 e0 + tmul ℂ e1 e1)
  have hc_mul : starRingEnd ℂ c * c = (2 : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [c, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq]
  have hbell_norm : ‖Ψ_bell‖ = 1 := by
    have h00 : ⟪tmul ℂ e0 e0, tmul ℂ e0 e0⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, norm_tmul, he0_norm]
    have h11 : ⟪tmul ℂ e1 e1, tmul ℂ e1 e1⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, norm_tmul, he1_norm]
    have hin : ⟪Ψ_bell, Ψ_bell⟫_ℂ = 1 := by
      rw [show Ψ_bell = c • (tmul ℂ e0 e0 + tmul ℂ e1 e1) from rfl, inner_smul_left,
        inner_smul_right, inner_add_left, inner_add_right, inner_add_right, h00, h11]
      simp only [inner_tmul, he01, he10, mul_zero]
      have hrew : starRingEnd ℂ c * (c * (1 + 0 + (0 + 1))) = 2 * (starRingEnd ℂ c * c) := by ring
      rw [hrew, hc_mul]; norm_num
    have hre := congrArg RCLike.re hin; rw [inner_self_eq_norm_sq, RCLike.one_re] at hre
    nlinarith [norm_nonneg Ψ_bell]
  let ρ_bell : TraceClassEnd (HilbertTensor ℂ H H) :=
    traceClassRankOne Ψ_bell Ψ_bell
  have hbell_state : IsDensityState ρ_bell :=
    isDensityState_traceClassRankOne hbell_norm
  have hbell_tr : TauCeti.traceClassTraceCLM ℂ _ ρ_bell = 1 :=
    (isDensityState_iff.1 hbell_state).2
  have hid_eq : rankOne ℂ e0 e0 + rankOne ℂ e1 e1 = ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext fun x ↦ by
      have hx := e.sum_repr' x; rw [Fin.sum_univ_two] at hx
      simpa [e0, e1, rankOne_apply] using hx
  have hbell_right : (partialTraceRightCLM ρ_bell).toContinuousLinearMap =
      ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H := by
    rw [toContinuousLinearMap_partialTraceRightCLM_traceClassRankOne]
    change ContinuousLinearMap.partialTraceSnd Ψ_bell Ψ_bell = _
    simp only [Ψ_bell, ContinuousLinearMap.partialTraceSnd_smul_left,
      ContinuousLinearMap.partialTraceSnd_smul_right, ContinuousLinearMap.partialTraceSnd_add_left,
      ContinuousLinearMap.partialTraceSnd_add_right]
    rw [← smul_add, smul_smul, hc_mul]
    simp only [tmul_def, ContinuousLinearMap.partialTraceSnd_coe_tmul, he01, he10,
      inner_self_eq_norm_sq_to_K, he0_norm, he1_norm]; simp [hid_eq]
  have hbell_left : (partialTraceLeftCLM ρ_bell).toContinuousLinearMap =
      ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H := by
    have hcomm_ρ : commTraceClassLIE ρ_bell = ρ_bell := by simp [ρ_bell, Ψ_bell]
    rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, hcomm_ρ, hbell_right]
  refine ⟨traceClassTensor p0 p0, ρ_bell, isDensityState_traceClassTensor hp0_state hp0_state, rfl,
    by rw [partialTraceRightCLM_traceClassTensor, hp0_tr, one_smul],
    by rw [partialTraceLeftCLM_traceClassTensor, hp0_tr, one_smul],
    hbell_state, isDensityState_partialTraceRightCLM hbell_state, hbell_right, hbell_left, ?_⟩
  intro σ₁ σ₂ hfac
  have htr_prod : TauCeti.traceClassTraceCLM ℂ H σ₁ * TauCeti.traceClassTraceCLM ℂ H σ₂ = 1 := by
    rw [← traceClassTraceCLM_traceClassTensor, ← hfac, hbell_tr]
  have ht₁_ne : TauCeti.traceClassTraceCLM ℂ H σ₁ ≠ 0 := left_ne_zero_of_mul_eq_one htr_prod
  have ht₂_ne : TauCeti.traceClassTraceCLM ℂ H σ₂ ≠ 0 := right_ne_zero_of_mul_eq_one htr_prod
  have hσ₁ : σ₁.toContinuousLinearMap =
      ((TauCeti.traceClassTraceCLM ℂ H σ₂)⁻¹ * (2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H := by
    have hpt := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
      (congrArg partialTraceRightCLM hfac)
    rw [partialTraceRightCLM_traceClassTensor, hbell_right,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul] at hpt
    rw [← inv_smul_smul₀ ht₂_ne σ₁.toContinuousLinearMap, ← hpt, smul_smul]
  have hσ₂ : σ₂.toContinuousLinearMap =
      ((TauCeti.traceClassTraceCLM ℂ H σ₁)⁻¹ * (2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H := by
    have hpt := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
      (congrArg partialTraceLeftCLM hfac)
    rw [partialTraceLeftCLM_traceClassTensor, hbell_left,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul] at hpt
    rw [← inv_smul_smul₀ ht₁_ne σ₂.toContinuousLinearMap, ← hpt, smul_smul]
  have happ := DFunLike.congr_fun
    (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hfac) (tmul ℂ e0 e1)
  have hLHS : ρ_bell.toContinuousLinearMap (tmul ℂ e0 e1) = 0 := by
    rw [show ρ_bell = traceClassRankOne Ψ_bell Ψ_bell from rfl,
      toContinuousLinearMap_traceClassRankOne, rankOne_apply]
    have hin : ⟪Ψ_bell, tmul ℂ e0 e1⟫_ℂ = 0 := by
      rw [show Ψ_bell = c • (tmul ℂ e0 e0 + tmul ℂ e1 e1) from rfl, inner_smul_left,
        inner_add_left, inner_tmul, inner_tmul, he01, he10]; simp
    rw [hin, zero_smul]
  have hRHS : (traceClassTensor σ₁ σ₂).toContinuousLinearMap (tmul ℂ e0 e1) =
      (4 : ℂ)⁻¹ • tmul ℂ e0 e1 := by
    rw [toContinuousLinearMap_traceClassTensor, hσ₁, hσ₂, mapL_smul_left, mapL_smul_right,
      mapL_id_id, smul_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    have hinv : (TauCeti.traceClassTraceCLM ℂ H σ₁)⁻¹ *
        (TauCeti.traceClassTraceCLM ℂ H σ₂)⁻¹ = 1 := by rw [← mul_inv, htr_prod, inv_one]
    calc ((TauCeti.traceClassTraceCLM ℂ H σ₂)⁻¹ * (2 : ℂ)⁻¹) *
          ((TauCeti.traceClassTraceCLM ℂ H σ₁)⁻¹ * (2 : ℂ)⁻¹)
        = ((TauCeti.traceClassTraceCLM ℂ H σ₁)⁻¹ *
            (TauCeti.traceClassTraceCLM ℂ H σ₂)⁻¹) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) := by ring
      _ = (4 : ℂ)⁻¹ := by rw [hinv]; norm_num
  rw [hLHS, hRHS] at happ
  have hnorm : ‖((4 : ℂ)⁻¹) • tmul ℂ e0 e1‖ = (4 : ℝ)⁻¹ := by
    rw [norm_smul, norm_tmul, he0_norm, he1_norm]; norm_num
  rw [← happ, norm_zero] at hnorm; norm_num at hnorm

end Witness

end PaperLib.HilbertTensor
