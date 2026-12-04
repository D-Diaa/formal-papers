module

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import PaperLib.Analysis.CStarAlgebra.Stinespring
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Basic.Countable.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Kraus's Representation Theorem for Normal Unital Completely Positive Maps

Operator-algebraic Kraus theory for normal (ultraweakly continuous) completely positive maps
`(H →L[ℂ] H) →CP (K →L[ℂ] K)` on complex Hilbert spaces `H` and `K` under standard Lean axioms
(following E. B. Davies, *Quantum Theory of Open Systems*, Academic Press, 1976):
1. **Normal CP / UCP maps and predual duality**: `PaperLib.CStarAlgebra.IsNormalCPMap`,
   `PaperLib.CStarAlgebra.IsNormalUCPMap`, and trace-class predual duality
   `PaperLib.CStarAlgebra.IsPredualMapOf`.
2. **Kraus families and channels**: SOT partition-of-unity families
   `PaperLib.CStarAlgebra.IsKrausFamily`, SOT channels `PaperLib.CStarAlgebra.krausChannel`,
   ultraweak continuity, and weak `S¹` trace duality.
3. **Kraus's representation theorem** (`PaperLib.CStarAlgebra.isNormalUCP_iff_exists_krausFamily`):
   every normal UCP map admits a Kraus family `v : J → (K →L[ℂ] H)` over `J : Type (max u v)`.

## Main declarations

- `PaperLib.CStarAlgebra.IsNormalCPMap`, `PaperLib.CStarAlgebra.IsNormalUCPMap`,
  `PaperLib.CStarAlgebra.IsPredualMapOf`.
- `PaperLib.CStarAlgebra.IsKrausFamily`, `PaperLib.CStarAlgebra.isKrausFamily_iff_forall_hasSum`,
  `PaperLib.CStarAlgebra.isKrausFamily_iff_forall_hasSum_norm_sq`.
- `PaperLib.CStarAlgebra.krausChannel`, `PaperLib.CStarAlgebra.krausChannel_hasSum_sot`,
  `PaperLib.CStarAlgebra.isNormalUCPMap_krausChannel`,
  `PaperLib.CStarAlgebra.krausChannel_predual_iff`.
- `PaperLib.CStarAlgebra.isNormalUCP_iff_exists_krausFamily`,
  `PaperLib.CStarAlgebra.isNormalUCP_iff_exists_krausFamily_hasSum_sot`,
  `PaperLib.CStarAlgebra.IsNormalUCPMap.exists_krausFamily_predual`.

## References

- K. Kraus, *General state changes in quantum theory*, Ann. Physics **64** (1971), 311–335,
  doi:10.1016/0003-4916(71)90108-4.
- E. B. Davies, *Quantum Theory of Open Systems*, Academic Press, 1976.
- W. F. Stinespring, *Positive functions on C*-algebras*, Proc. Amer. Math. Soc. **6** (1955),
  211–216, doi:10.2307/2032342.
- M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra Appl. **10**
  (1975), 285–290, doi:10.1016/0024-3795(75)90075-0.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2003,
  doi:10.1017/cbo9780511546631.
- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, doi:10.1007/978-1-4612-6188-9.
-/

public section

open Filter Topology InnerProductSpace _root_.CStarAlgebra
open scoped CStarAlgebra ComplexOrder InnerProductSpace lp ENNReal

namespace PaperLib.CStarAlgebra

universe u v w

/-! ### Normal completely positive maps and trace-class predual duality -/

section NormalAndPredual

variable {H : Type u} {K : Type v} {L : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A completely positive map `Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)` is **normal** if it is continuous
from the ultraweak operator topology on `H →L[ℂ] H` to that on `K →L[ℂ] K`. -/
def IsNormalCPMap (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) : Prop :=
  Continuous fun x : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
    TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ x.toCLM)

/-- Definitional equality for `PaperLib.CStarAlgebra.IsNormalCPMap`. -/
theorem isNormalCPMap_def (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) :
    IsNormalCPMap Φ = Continuous fun x : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ x.toCLM) := propext Iff.rfl

/-- Ultraweak continuity characterization of `PaperLib.CStarAlgebra.IsNormalCPMap`. -/
@[grind =] theorem isNormalCPMap_iff {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} :
    IsNormalCPMap Φ ↔ Continuous fun x : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ x.toCLM) := Iff.rfl

/-- The identity completely positive map on `H →L[ℂ] H` is normal. -/
theorem IsNormalCPMap.id : IsNormalCPMap (CompletelyPositiveMap.id (H →L[ℂ] H)) := by
  rw [isNormalCPMap_iff]; exact continuous_id

/-- The composition of normal completely positive maps is normal. -/
theorem IsNormalCPMap.comp {Ψ : (K →L[ℂ] K) →CP (L →L[ℂ] L)}
    {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} (hΨ : IsNormalCPMap Ψ) (hΦ : IsNormalCPMap Φ) :
    IsNormalCPMap (Ψ.comp Φ) := by
  rw [isNormalCPMap_iff] at hΨ hΦ ⊢; exact hΨ.comp hΦ

/-- A completely positive map `Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)` is **normal and unital** if it is
ultraweakly continuous and satisfies `Φ 1 = 1`. -/
def IsNormalUCPMap (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) : Prop := IsNormalCPMap Φ ∧ Φ 1 = 1

/-- Definitional equality for `PaperLib.CStarAlgebra.IsNormalUCPMap`. -/
theorem isNormalUCPMap_def (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) :
    IsNormalUCPMap Φ = (IsNormalCPMap Φ ∧ Φ 1 = 1) := propext Iff.rfl

/-- Conjunction characterization of `PaperLib.CStarAlgebra.IsNormalUCPMap`. -/
@[grind =] theorem isNormalUCPMap_iff {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} :
    IsNormalUCPMap Φ ↔ IsNormalCPMap Φ ∧ Φ 1 = 1 := Iff.rfl

/-- Every normal unital completely positive map is normal. -/
theorem IsNormalUCPMap.isNormalCPMap {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} (hΦ : IsNormalUCPMap Φ) :
    IsNormalCPMap Φ := hΦ.1

/-- Every normal unital completely positive map sends `1` to `1`. -/
theorem IsNormalUCPMap.map_one {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} (hΦ : IsNormalUCPMap Φ) :
    Φ 1 = 1 := hΦ.2

/-- The identity completely positive map on `H →L[ℂ] H` is normal and unital. -/
theorem IsNormalUCPMap.id : IsNormalUCPMap (CompletelyPositiveMap.id (H →L[ℂ] H)) :=
  ⟨IsNormalCPMap.id, rfl⟩

/-- The composition of normal unital completely positive maps is normal and unital. -/
theorem IsNormalUCPMap.comp {Ψ : (K →L[ℂ] K) →CP (L →L[ℂ] L)}
    {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} (hΨ : IsNormalUCPMap Ψ) (hΦ : IsNormalUCPMap Φ) :
    IsNormalUCPMap (Ψ.comp Φ) :=
  ⟨hΨ.1.comp hΦ.1, by rw [CompletelyPositiveMap.comp_apply, hΦ.2, hΨ.2]⟩

/-- Trace-class predual relation `Φ_*(σ) = ρ` between `σ : TraceClassEnd K` and
`ρ : TraceClassEnd H`, defined by `Tr_K(Φ(x) σ) = Tr_H(x ρ)` for all `x : H →L[ℂ] H`. -/
def IsPredualMapOf (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K))
    (σ : PaperLib.OperatorIdeal.TraceClassEnd K) (ρ : PaperLib.OperatorIdeal.TraceClassEnd H) :
    Prop :=
  ∀ x : H →L[ℂ] H,
    (Φ x ∘L σ.toContinuousLinearMap).operatorTrace = (x ∘L ρ.toContinuousLinearMap).operatorTrace

/-- Definitional equality for `PaperLib.CStarAlgebra.IsPredualMapOf`. -/
theorem isPredualMapOf_def (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K))
    (σ : PaperLib.OperatorIdeal.TraceClassEnd K) (ρ : PaperLib.OperatorIdeal.TraceClassEnd H) :
    IsPredualMapOf Φ σ ρ = ∀ x : H →L[ℂ] H,
      (Φ x ∘L σ.toContinuousLinearMap).operatorTrace =
        (x ∘L ρ.toContinuousLinearMap).operatorTrace := propext Iff.rfl

/-- Universal observable trace characterization of `PaperLib.CStarAlgebra.IsPredualMapOf`. -/
@[grind =] theorem isPredualMapOf_iff {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ : PaperLib.OperatorIdeal.TraceClassEnd H} :
    IsPredualMapOf Φ σ ρ ↔ ∀ x : H →L[ℂ] H,
      (Φ x ∘L σ.toContinuousLinearMap).operatorTrace =
        (x ∘L ρ.toContinuousLinearMap).operatorTrace := Iff.rfl

/-- The predual relation of the identity CP map is equality on `TraceClassEnd H`. -/
theorem IsPredualMapOf.id (ρ : PaperLib.OperatorIdeal.TraceClassEnd H) :
    IsPredualMapOf (CompletelyPositiveMap.id (H →L[ℂ] H)) ρ ρ := fun _ ↦ rfl

/-- Contravariant composition of `PaperLib.CStarAlgebra.IsPredualMapOf`. -/
theorem IsPredualMapOf.comp {Ψ : (K →L[ℂ] K) →CP (L →L[ℂ] L)}
    {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} {τ : PaperLib.OperatorIdeal.TraceClassEnd L}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (hΨ : IsPredualMapOf Ψ τ σ) (hΦ : IsPredualMapOf Φ σ ρ) :
    IsPredualMapOf (Ψ.comp Φ) τ ρ := by
  rw [isPredualMapOf_iff] at hΨ hΦ ⊢
  intro x; rw [CompletelyPositiveMap.comp_apply, hΨ (Φ x), hΦ x]

private lemma operatorTrace_rankOne_comp (u v : H) (T : H →L[ℂ] H) :
    (rankOne ℂ u v ∘L T).operatorTrace = ⟪v, T u⟫_ℂ := by
  rw [← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
    (ContinuousLinearMap.rankOne_mem_traceClass u v) T,
    InnerProductSpace.comp_rankOne, ContinuousLinearMap.operatorTrace_rankOne]

/-- A trace-class predual image `ρ` of `σ` under `Φ` is uniquely determined. -/
theorem IsPredualMapOf.unique {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ₁ ρ₂ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (h₁ : IsPredualMapOf Φ σ ρ₁) (h₂ : IsPredualMapOf Φ σ ρ₂) : ρ₁ = ρ₂ := by
  rw [isPredualMapOf_iff] at h₁ h₂
  ext u; refine ext_inner_left ℂ fun v ↦ ?_
  rw [← operatorTrace_rankOne_comp u v ρ₁.toContinuousLinearMap,
    ← operatorTrace_rankOne_comp u v ρ₂.toContinuousLinearMap,
    ← h₁ (rankOne ℂ u v), ← h₂ (rankOne ℂ u v)]

/-- If `Φ 1 = 1` and `IsPredualMapOf Φ σ ρ`, then `ρ` and `σ` have the same trace. -/
theorem IsPredualMapOf.traceClassTraceCLM_eq {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (h : IsPredualMapOf Φ σ ρ) (h1 : Φ 1 = 1) :
    TauCeti.traceClassTraceCLM ℂ H ρ = TauCeti.traceClassTraceCLM ℂ K σ := by
  have htr := (isPredualMapOf_iff.mp h 1).symm
  rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at htr
  simpa only [TauCeti.traceClassTraceCLM_apply] using htr

private lemma complex_nonneg_of_tsum_nonneg {ι : Type*} {f : ι → ℂ} (hf : Summable f)
    (h0 : ∀ i, 0 ≤ f i) : 0 ≤ ∑' i, f i := by
  rw [Complex.nonneg_iff]
  have hre : ∀ i, 0 ≤ (f i).re := fun i ↦ (Complex.nonneg_iff.mp (h0 i)).1
  have him : ∀ i, (f i).im = 0 := fun i ↦ (Complex.nonneg_iff.mp (h0 i)).2.symm
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← (Complex.reCLM.hasSum hf.hasSum).tsum_eq]
    exact tsum_nonneg fun i ↦ hre i
  · have him0 : HasSum (fun i ↦ (f i).im) 0 := by simpa only [him] using hasSum_zero
    exact him0.unique (Complex.imCLM.hasSum hf.hasSum)

private lemma inner_symm_of_complex_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v w : E} (h : 0 ≤ ⟪v, w⟫_ℂ) : ⟪w, v⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [← inner_conj_symm w v, Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h).2.symm]

private lemma operatorTrace_comp_nonneg_of_nonneg {A : K →L[ℂ] K} (hA : 0 ≤ A)
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K}
      (hσ : PaperLib.OperatorIdeal.IsTraceClassPositive σ) :
    0 ≤ (A ∘L σ.toContinuousLinearMap).operatorTrace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  have hBσ := TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule B σ.mem_finiteSubmodule
  have hT_mem := TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hBσ B.adjoint
  have heq : ((star B * B) ∘L σ.toContinuousLinearMap).operatorTrace =
      ((B ∘L σ.toContinuousLinearMap) ∘L B.adjoint).operatorTrace :=
    ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hBσ B.adjoint
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  rw [heq, ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem b]
  have hT_pos : ((B ∘L σ.toContinuousLinearMap) ∘L B.adjoint).IsPositive := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      (PaperLib.OperatorIdeal.isTraceClassPositive_iff.mp hσ).conj_adjoint B
  have hsum : Summable fun i : w ↦ ⟪b i, ((B ∘L σ.toContinuousLinearMap) ∘L B.adjoint) (b i)⟫_ℂ :=
    (ContinuousLinearMap.hasSummableDiagonalTrace_iff _ b).mp
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT_mem b)
  exact complex_nonneg_of_tsum_nonneg hsum fun i ↦ hT_pos.inner_nonneg_right (b i)

/-- Predual positivity preservation: if `IsPredualMapOf Φ σ ρ` and `σ` is a positive trace-class
operator, then `ρ` is a positive trace-class operator. -/
theorem IsPredualMapOf.isTraceClassPositive {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (h : IsPredualMapOf Φ σ ρ) (hσ : PaperLib.OperatorIdeal.IsTraceClassPositive σ) :
    PaperLib.OperatorIdeal.IsTraceClassPositive ρ := by
  rw [PaperLib.OperatorIdeal.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have hu_pos : 0 ≤ (rankOne ℂ u u : H →L[ℂ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self u)
  have hΦu_pos : 0 ≤ Φ (rankOne ℂ u u) := by
    simpa only [map_zero] using OrderHomClass.mono Φ hu_pos
  have htr_nonneg : 0 ≤ (rankOne ℂ u u ∘L ρ.toContinuousLinearMap).operatorTrace := by
    rw [← isPredualMapOf_iff.mp h (rankOne ℂ u u)]
    exact operatorTrace_comp_nonneg_of_nonneg hΦu_pos hσ
  rw [operatorTrace_rankOne_comp] at htr_nonneg
  rw [inner_symm_of_complex_nonneg htr_nonneg]
  exact ⟨(Complex.eq_re_of_ofReal_le htr_nonneg).symm, (Complex.nonneg_iff.mp htr_nonneg).1⟩

/-- If `Φ 1 = 1`, `IsPredualMapOf Φ σ ρ`, and `σ` is a quantum density state on `K`, then `ρ` is
a quantum density state on `H`. -/
theorem IsPredualMapOf.isDensityState {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    {σ : PaperLib.OperatorIdeal.TraceClassEnd K} {ρ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (h : IsPredualMapOf Φ σ ρ) (h1 : Φ 1 = 1) (hσ : PaperLib.OperatorIdeal.IsDensityState σ) :
    PaperLib.OperatorIdeal.IsDensityState ρ := by
  rw [PaperLib.OperatorIdeal.isDensityState_iff] at hσ ⊢
  exact ⟨h.isTraceClassPositive hσ.1, (h.traceClassTraceCLM_eq h1).trans hσ.2⟩

end NormalAndPredual

/-! ### Kraus families and strong-operator Kraus channels -/

section KrausChannel

variable {H : Type u} {K : Type v} {J : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A family `v : J → (K →L[ℂ] H)` of bounded linear operators is a **Kraus family** if
`∑_{j ∈ J} v_j† ∘ v_j = 1` unconditionally in the strong operator topology on `K →L[ℂ] K`. -/
def IsKrausFamily (v : J → (K →L[ℂ] H)) : Prop :=
  HasSum (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
    ((v j).adjoint.comp (v j)))
    (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K 1)

/-- Definitional equality for `PaperLib.CStarAlgebra.IsKrausFamily`. -/
theorem isKrausFamily_def (v : J → (K →L[ℂ] H)) :
    IsKrausFamily v = HasSum
      (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
        ((v j).adjoint.comp (v j)))
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K 1) := propext Iff.rfl

/-- Strong-operator `HasSum` characterization of `PaperLib.CStarAlgebra.IsKrausFamily`. -/
@[grind =] theorem isKrausFamily_iff {v : J → (K →L[ℂ] H)} :
    IsKrausFamily v ↔ HasSum
      (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
        ((v j).adjoint.comp (v j)))
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K 1) := Iff.rfl

/-- Pointwise vector `HasSum` characterization of `PaperLib.CStarAlgebra.IsKrausFamily`. -/
theorem isKrausFamily_iff_forall_hasSum {v : J → (K →L[ℂ] H)} :
    IsKrausFamily v ↔ ∀ η : K, HasSum (fun j : J ↦ (v j).adjoint (v j η)) η := by
  rw [isKrausFamily_iff, HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  exact forall_congr' fun η ↦ by simp only [HasSum, sum_apply]; rfl

/-- Pointwise SOT resolution of the identity for a Kraus family. -/
theorem IsKrausFamily.hasSum_adjoint_apply {v : J → (K →L[ℂ] H)} (hv : IsKrausFamily v)
    (η : K) : HasSum (fun j : J ↦ (v j).adjoint (v j η)) η :=
  isKrausFamily_iff_forall_hasSum.mp hv η

/-- Parseval norm-squared identity `∑_{j ∈ J} ‖v_j η‖² = ‖η‖²` for a Kraus family. -/
theorem IsKrausFamily.hasSum_norm_sq {v : J → (K →L[ℂ] H)} (hv : IsKrausFamily v) (η : K) :
    HasSum (fun j : J ↦ ‖v j η‖ ^ 2) (‖η‖ ^ 2) := by
  have h1 := Complex.reCLM.hasSum ((innerSL ℂ η).hasSum (hv.hasSum_adjoint_apply η))
  have hsum_eq : Complex.reCLM (innerSL ℂ η η) = ‖η‖ ^ 2 := by
    rw [Complex.reCLM_apply, innerSL_apply_apply]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) η).symm
  rw [hsum_eq] at h1
  refine h1.congr_fun fun j ↦ ?_
  rw [Complex.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (v j η)

/-- Summability of `j ↦ ‖v_j η‖²` for a Kraus family. -/
theorem IsKrausFamily.summable_norm_sq {v : J → (K →L[ℂ] H)} (hv : IsKrausFamily v) (η : K) :
    Summable fun j : J ↦ ‖v j η‖ ^ 2 := (hv.hasSum_norm_sq η).summable

/-- Total sum `∑' j, ‖v_j η‖² = ‖η‖²` for a Kraus family. -/
theorem IsKrausFamily.tsum_norm_sq {v : J → (K →L[ℂ] H)} (hv : IsKrausFamily v) (η : K) :
    (∑' j : J, ‖v j η‖ ^ 2) = ‖η‖ ^ 2 := (hv.hasSum_norm_sq η).tsum_eq

omit [CompleteSpace H] [CompleteSpace K] in
private lemma finset_sum_norm_sq_le_of_hasSum_norm_sq {v : J → (K →L[ℂ] H)}
    (hsq : ∀ η : K, HasSum (fun j : J ↦ ‖v j η‖ ^ 2) (‖η‖ ^ 2)) (s : Finset J) (η : K) :
    ∑ j ∈ s, ‖v j η‖ ^ 2 ≤ ‖η‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) (hsq η)

/-- Every operator in a Kraus family is a contraction (`‖v_j‖ ≤ 1`). -/
theorem IsKrausFamily.norm_le_one {v : J → (K →L[ℂ] H)} (hv : IsKrausFamily v) (j : J) :
    ‖v j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa using finset_sum_norm_sq_le_of_hasSum_norm_sq hv.hasSum_norm_sq {j} η

private lemma norm_finset_sum_kraus_term_le {v : J → (K →L[ℂ] H)}
    (hsq : ∀ ζ : K, HasSum (fun j : J ↦ ‖v j ζ‖ ^ 2) (‖ζ‖ ^ 2))
    (x : H →L[ℂ] H) (s : Finset J) (η : K) :
    ‖∑ j ∈ s, (v j).adjoint (x (v j η))‖ ≤ ‖x‖ * √(∑ j ∈ s, ‖v j η‖ ^ 2) := by
  set w : K := ∑ j ∈ s, (v j).adjoint (x (v j η))
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinner : ‖w‖ ^ 2 ≤ ‖w‖ * (‖x‖ * √(∑ j ∈ s, ‖v j η‖ ^ 2)) := by
      calc ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ‖∑ j ∈ s, ⟪v j w, x (v j η)⟫_ℂ‖ := by
            rw [inner_sum]
            exact congrArg norm (Finset.sum_congr rfl fun j _ ↦ by
              rw [ContinuousLinearMap.adjoint_inner_right])
        _ ≤ ∑ j ∈ s, ‖⟪v j w, x (v j η)⟫_ℂ‖ := norm_sum_le s _
        _ ≤ ∑ j ∈ s, ‖x‖ * (‖v j w‖ * ‖v j η‖) := Finset.sum_le_sum fun j _ ↦ by
            calc ‖⟪v j w, x (v j η)⟫_ℂ‖ ≤ ‖v j w‖ * ‖x (v j η)‖ := norm_inner_le_norm _ _
              _ ≤ ‖v j w‖ * (‖x‖ * ‖v j η‖) :=
                mul_le_mul_of_nonneg_left (x.le_opNorm (v j η)) (norm_nonneg _)
              _ = ‖x‖ * (‖v j w‖ * ‖v j η‖) := by ring
        _ = ‖x‖ * ∑ j ∈ s, ‖v j w‖ * ‖v j η‖ := by rw [← Finset.mul_sum]
        _ ≤ ‖x‖ * (√(∑ j ∈ s, ‖v j w‖ ^ 2) * √(∑ j ∈ s, ‖v j η‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s _ _) (norm_nonneg x)
        _ ≤ ‖x‖ * (‖w‖ * √(∑ j ∈ s, ‖v j η‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
              (norm_nonneg x)
            rw [← Real.sqrt_sq (norm_nonneg w)]
            exact Real.sqrt_le_sqrt (finset_sum_norm_sq_le_of_hasSum_norm_sq hsq s w)
        _ = ‖w‖ * (‖x‖ * √(∑ j ∈ s, ‖v j η‖ ^ 2)) := by ring
    exact le_of_mul_le_mul_left (by simpa [sq] using hinner) hw_pos

private lemma summable_kraus_term_of_hasSum_norm_sq {v : J → (K →L[ℂ] H)}
    (hsq : ∀ ζ : K, HasSum (fun j : J ↦ ‖v j ζ‖ ^ 2) (‖ζ‖ ^ 2))
    (x : H →L[ℂ] H) (η : K) : Summable fun j : J ↦ (v j).adjoint (x (v j η)) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hpos : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hsq η).summable ((ε / (‖x‖ + 1)) ^ 2)
    (sq_pos_of_pos (div_pos hε hpos))
  refine ⟨s, fun t hts ↦ ?_⟩
  have ht_nonneg : 0 ≤ ∑ j ∈ t, ‖v j η‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht_lt : ∑ j ∈ t, ‖v j η‖ ^ 2 < (ε / (‖x‖ + 1)) ^ 2 := by
    simpa [Real.norm_of_nonneg ht_nonneg] using hs t hts
  have hsqrt_lt : √(∑ j ∈ t, ‖v j η‖ ^ 2) ≤ ε / (‖x‖ + 1) := by
    rw [← Real.sqrt_sq (le_of_lt (div_pos hε hpos))]
    exact Real.sqrt_le_sqrt (le_of_lt ht_lt)
  calc ‖∑ j ∈ t, (v j).adjoint (x (v j η))‖
      ≤ ‖x‖ * √(∑ j ∈ t, ‖v j η‖ ^ 2) := norm_finset_sum_kraus_term_le hsq x t η
    _ ≤ ‖x‖ * (ε / (‖x‖ + 1)) := mul_le_mul_of_nonneg_left hsqrt_lt (norm_nonneg x)
    _ < (‖x‖ + 1) * (ε / (‖x‖ + 1)) := mul_lt_mul_of_pos_right (lt_add_one ‖x‖) (div_pos hε hpos)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos)

/-- Parseval equivalence for Kraus families: `v : J → (K →L[ℂ] H)` is a Kraus family if and only
if `∑_{j ∈ J} ‖v_j η‖² = ‖η‖²` unconditionally for every `η : K`. -/
theorem isKrausFamily_iff_forall_hasSum_norm_sq {v : J → (K →L[ℂ] H)} :
    IsKrausFamily v ↔ ∀ η : K, HasSum (fun j : J ↦ ‖v j η‖ ^ 2) (‖η‖ ^ 2) := by
  refine ⟨fun hv ↦ hv.hasSum_norm_sq, fun hsq ↦ isKrausFamily_iff_forall_hasSum.mpr ?_⟩
  have hsum : ∀ η : K, Summable fun j : J ↦ (v j).adjoint (v j η) := fun η ↦ by
    simpa using summable_kraus_term_of_hasSum_norm_sq hsq 1 η
  let T : K →ₗ[ℂ] K :=
    { toFun := fun η ↦ ∑' j : J, (v j).adjoint (v j η)
      map_add' := fun η₁ η₂ ↦ by simpa [map_add] using (hsum η₁).tsum_add (hsum η₂)
      map_smul' := fun c η ↦ by simpa [map_smul] using (hsum η).tsum_const_smul c }
  have hT_apply (η : K) : T η = ∑' j : J, (v j).adjoint (v j η) := rfl
  have hT_id : T = LinearMap.id := by
    rw [← ext_inner_map]; intro η
    have hinner : HasSum (fun j : J ↦ ⟪(v j).adjoint (v j η), η⟫_ℂ) ⟪T η, η⟫_ℂ := by
      rw [hT_apply]; exact (innerSLFlip ℂ η).hasSum (hsum η).hasSum
    have hinner' : HasSum (fun j : J ↦ ((‖v j η‖ ^ 2 : ℝ) : ℂ)) ⟪T η, η⟫_ℂ :=
      hinner.congr_fun fun j ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; simp
    rw [hinner'.unique (Complex.ofRealCLM.hasSum (hsq η)), LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K]
    simp
  intro η
  have hTη : ∑' j : J, (v j).adjoint (v j η) = η :=
    (hT_apply η).symm.trans (DFunLike.congr_fun hT_id η)
  have hh := (hsum η).hasSum
  rwa [hTη] at hh

/-- A single-element family `v : J → (K →L[ℂ] H)` over `[Unique J]` is a Kraus family if and
only if `v default` is an isometry. -/
theorem isKrausFamily_unique_iff_isometry [Unique J] {v : J → (K →L[ℂ] H)} :
    IsKrausFamily v ↔ Isometry (v default) := by
  rw [isKrausFamily_iff_forall_hasSum_norm_sq, ContinuousLinearMap.isometry_iff_adjoint_comp_self,
    ← ContinuousLinearMap.norm_map_iff_adjoint_comp_self]
  refine ⟨fun h η ↦ ?_, fun h η ↦ ?_⟩
  · have h1 : (∑ j : J, ‖v j η‖ ^ 2) = ‖η‖ ^ 2 := (hasSum_fintype _).unique (h η)
    rw [Finset.univ_unique, Finset.sum_singleton] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  · have hf := hasSum_fintype fun j : J ↦ ‖v j η‖ ^ 2
    rwa [Finset.univ_unique, Finset.sum_singleton, h η] at hf

private noncomputable def krausCLM (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (x : H →L[ℂ] H) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ∑' j : J, (v j).adjoint (x (v j η))
      map_add' := fun η₁ η₂ ↦ by
        simpa [map_add] using
          (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η₁).tsum_add
            (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η₂)
      map_smul' := fun c η ↦ by
        simpa [map_smul] using
          (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η).tsum_const_smul c }
    ‖x‖ fun η ↦ by
      have hsum := (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η).hasSum
      refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hsum)
        (Eventually.of_forall fun s ↦ ?_)
      calc ‖∑ j ∈ s, (v j).adjoint (x (v j η))‖
          ≤ ‖x‖ * √(∑ j ∈ s, ‖v j η‖ ^ 2) := norm_finset_sum_kraus_term_le hv.hasSum_norm_sq x s η
        _ ≤ ‖x‖ * ‖η‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
            rw [← Real.sqrt_sq (norm_nonneg η)]
            exact Real.sqrt_le_sqrt
              (finset_sum_norm_sq_le_of_hasSum_norm_sq hv.hasSum_norm_sq s η)

private noncomputable def krausLinearMap (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) :
    (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) where
  toFun := krausCLM v hv
  map_add' x₁ x₂ := by
    ext η; simpa [krausCLM, map_add] using
      (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x₁ η).tsum_add
        (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x₂ η)
  map_smul' c x := by
    ext η; simpa [krausCLM, map_smul] using
      (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η).tsum_const_smul c

/-- The **Kraus channel** `(H →L[ℂ] H) →CP (K →L[ℂ] K)` associated to a Kraus family
`v : J → (K →L[ℂ] H)`, sending every bounded operator `x` to `∑_{j ∈ J} v_j† ∘ x ∘ v_j`. -/
noncomputable def krausChannel (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) :
    (H →L[ℂ] H) →CP (K →L[ℂ] K) where
  toLinearMap := krausLinearMap v hv
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro y
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro η
    let cCP (j : J) := compressionCP (StarAlgHom.id ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom (v j)
    have hterm_pos (j : J) := ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((cCP j).map_cstarMatrix_nonneg' k M hM) y)
    have hpq_hasSum (p q : Fin k) :
        HasSum (fun j : J ↦ ⟪η, (star (y p) * (cCP j (M p q)) * y q) η⟫_ℂ)
          ⟪η, (star (y p) * krausLinearMap v hv (M p q) * y q) η⟫_ℂ :=
      (innerSL ℂ η).hasSum ((star (y p)).hasSum
        (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq (M p q) (y q η)).hasSum)
    have hsum_pq :
        HasSum (fun j : J ↦ ⟪η, (∑ p : Fin k, ∑ q : Fin k,
            star (y p) * (M.map (cCP j).toLinearMap) p q * y q) η⟫_ℂ)
          ⟪η, (∑ p : Fin k, ∑ q : Fin k,
            star (y p) * (M.map (krausLinearMap v hv)) p q * y q) η⟫_ℂ := by
      have h1 := hasSum_sum (s := Finset.univ) fun p _ ↦
        hasSum_sum (s := Finset.univ) fun q _ ↦ hpq_hasSum p q
      refine (h1.congr_fun fun j ↦ ?_).trans_eq ?_
      · simp only [CStarMatrix.map_apply, sum_apply, inner_sum]; rfl
      · simp only [CStarMatrix.map_apply, sum_apply, inner_sum]
    have hlim_nonneg : 0 ≤ ⟪η, (∑ p : Fin k, ∑ q : Fin k,
        star (y p) * (M.map (krausLinearMap v hv)) p q * y q) η⟫_ℂ := by
      rw [← hsum_pq.tsum_eq]
      exact complex_nonneg_of_tsum_nonneg hsum_pq.summable fun j ↦
        (hterm_pos j).inner_nonneg_right η
    rw [inner_symm_of_complex_nonneg hlim_nonneg]
    exact ⟨(Complex.eq_re_of_ofReal_le hlim_nonneg).symm, (Complex.nonneg_iff.mp hlim_nonneg).1⟩

/-- Pointwise vector evaluation formula for `PaperLib.CStarAlgebra.krausChannel`. -/
@[simp, grind =] theorem krausChannel_apply_apply (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (x : H →L[ℂ] H) (η : K) :
    krausChannel v hv x η = ∑' j : J, (v j).adjoint (x (v j η)) := id rfl

/-- Pointwise norm `HasSum` convergence of `PaperLib.CStarAlgebra.krausChannel` at every
vector `η : K`. -/
theorem krausChannel_hasSum_apply (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (x : H →L[ℂ] H) (η : K) :
    HasSum (fun j : J ↦ (v j).adjoint (x (v j η))) (krausChannel v hv x η) :=
  (summable_kraus_term_of_hasSum_norm_sq hv.hasSum_norm_sq x η).hasSum

private lemma hasSum_inner_krausChannel_apply (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (x : H →L[ℂ] H) (ζ ξ : K) :
    HasSum (fun j : J ↦ ⟪v j ζ, x (v j ξ)⟫_ℂ) ⟪ζ, krausChannel v hv x ξ⟫_ℂ := by
  refine ((innerSL ℂ ζ).hasSum (krausChannel_hasSum_apply v hv x ξ)).congr_fun fun j ↦ ?_
  simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Strong-operator `HasSum` convergence `∑_{j ∈ J} v_j† ∘ x ∘ v_j = krausChannel v hv x` in
`PointwiseConvergenceCLM`. -/
theorem krausChannel_hasSum_sot (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) (x : H →L[ℂ] H) :
    HasSum (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
      ((v j).adjoint.comp (x.comp (v j))))
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
        (krausChannel v hv x)) := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]; intro η
  exact (krausChannel_hasSum_apply v hv x η).congr fun s ↦ by simp only [sum_apply]; rfl

/-- Every Kraus channel is unital (`krausChannel v hv 1 = 1`). -/
@[simp] theorem krausChannel_one (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) :
    krausChannel v hv 1 = 1 := by
  ext η; exact (krausChannel_hasSum_apply v hv 1 η).unique (hv.hasSum_adjoint_apply η)

private lemma summable_prod_kraus_norm_sq {ι : Type*} (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    {ξ : ι → K} (hξ : Summable fun i : ι ↦ ‖ξ i‖ ^ 2) :
    Summable fun p : ι × J ↦ ‖v p.2 (ξ p.1)‖ ^ 2 := by
  rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
  exact ⟨fun i ↦ hv.summable_norm_sq (ξ i), by simpa [hv.tsum_norm_sq] using hξ⟩

private lemma summable_prod_kraus_inner {ι : Type*} (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    {ξ ζ : ι → K} (hξ : Summable fun i : ι ↦ ‖ξ i‖ ^ 2) (hζ : Summable fun i : ι ↦ ‖ζ i‖ ^ 2)
    (x : H →L[ℂ] H) : Summable fun p : ι × J ↦ ⟪v p.2 (ζ p.1), x (v p.2 (ξ p.1))⟫_ℂ := by
  refine Summable.of_norm_bounded
    (((summable_prod_kraus_norm_sq v hv hζ).add (summable_prod_kraus_norm_sq v hv hξ)).mul_left
      (‖x‖ / 2)) fun p ↦ ?_
  calc ‖⟪v p.2 (ζ p.1), x (v p.2 (ξ p.1))⟫_ℂ‖
      ≤ ‖v p.2 (ζ p.1)‖ * ‖x (v p.2 (ξ p.1))‖ := norm_inner_le_norm _ _
    _ ≤ ‖v p.2 (ζ p.1)‖ * (‖x‖ * ‖v p.2 (ξ p.1)‖) :=
        mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖x‖ / 2 * (‖v p.2 (ζ p.1)‖ ^ 2 + ‖v p.2 (ξ p.1)‖ ^ 2) := by
        linarith [mul_nonneg (norm_nonneg x) (sq_nonneg (‖v p.2 (ζ p.1)‖ - ‖v p.2 (ξ p.1)‖))]

/-- Every Kraus channel is ultraweakly continuous (`IsNormalCPMap`). -/
theorem isNormalCPMap_krausChannel (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) :
    IsNormalCPMap (krausChannel v hv) := by
  classical
  rw [isNormalCPMap_iff]
  refine TauCeti.ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
    fun ξ ζ ↦ ?_
  have hξ : Summable fun n : ℕ ↦ ‖ξ n‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp ξ).summable two_pos
  have hζ : Summable fun n : ℕ ↦ ‖ζ n‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp ζ).summable two_pos
  have hξ_prod := summable_prod_kraus_norm_sq v hv hξ
  have hζ_prod := summable_prod_kraus_norm_sq v hv hζ
  let S : Set (ℕ × J) :=
    Function.support (fun p : ℕ × J ↦ ‖v p.2 (ξ p.1)‖ ^ 2) ∪
      Function.support (fun p : ℕ × J ↦ ‖v p.2 (ζ p.1)‖ ^ 2)
  have : Countable S := (hξ_prod.countable_support.union hζ_prod.countable_support).to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  let mkExt (u : ℕ → K) : ℕ → H := Function.extend e (fun s : S ↦ v s.1.2 (u s.1.1)) 0
  have hExt_e (u : ℕ → K) (s : S) : mkExt u (e s) = v s.1.2 (u s.1.1) :=
    he.extend_apply (fun s : S ↦ v s.1.2 (u s.1.1)) 0 s
  have hExt_not (u : ℕ → K) {m : ℕ} (hm : m ∉ Set.range e) : mkExt u m = 0 :=
    (Function.extend_apply' (fun s : S ↦ v s.1.2 (u s.1.1)) (0 : ℕ → H) m hm).trans rfl
  have hExt_mem (u : ℕ → K) (hu : Summable fun p : ℕ × J ↦ ‖v p.2 (u p.1)‖ ^ 2) :
      Memℓp (mkExt u) 2 := by
    rw [memℓp_gen_iff two_pos]
    have hsub : Summable fun s : S ↦ ‖v s.1.2 (u s.1.1)‖ ^ 2 :=
      hu.comp_injective Subtype.val_injective
    have hext : Summable fun m : ℕ ↦ ‖mkExt u m‖ ^ 2 :=
      (Function.Injective.summable_iff he fun m hm ↦ by simp [hExt_not u hm]).mp
        (hsub.congr fun s ↦ by simp [Function.comp_apply, hExt_e u s])
    simpa [Real.rpow_two] using hext
  let Ξ : ℓ²(ℕ, H) := ⟨mkExt ξ, hExt_mem ξ hξ_prod⟩
  let Ζ : ℓ²(ℕ, H) := ⟨mkExt ζ, hExt_mem ζ hζ_prod⟩
  refine (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply Ξ Ζ).congr
    fun x ↦ ?_
  rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
  have htsum_e : (∑' m : ℕ, ⟪Ζ m, x.toCLM (Ξ m)⟫_ℂ) =
      ∑' s : S, ⟪v s.1.2 (ζ s.1.1), x.toCLM (v s.1.2 (ξ s.1.1))⟫_ℂ := by
    have hsupp : Function.support (fun m : ℕ ↦ ⟪Ζ m, x.toCLM (Ξ m)⟫_ℂ) ⊆ Set.range e := by
      intro m hm; by_contra hmr
      have h0 : Ξ m = 0 := hExt_not ξ hmr
      exact hm (by simp [h0])
    rw [← he.tsum_eq hsupp]
    exact tsum_congr fun s ↦
      congrArg₂ (fun a b : H ↦ ⟪a, b⟫_ℂ) (hExt_e ζ s) (congrArg x.toCLM (hExt_e ξ s))
  have htsum_S : (∑' s : S, ⟪v s.1.2 (ζ s.1.1), x.toCLM (v s.1.2 (ξ s.1.1))⟫_ℂ) =
      ∑' p : ℕ × J, ⟪v p.2 (ζ p.1), x.toCLM (v p.2 (ξ p.1))⟫_ℂ := by
    refine tsum_subtype_eq_of_support_subset
      (f := fun p : ℕ × J ↦ ⟪v p.2 (ζ p.1), x.toCLM (v p.2 (ξ p.1))⟫_ℂ) ?_
    intro p hp; by_contra hpS
    have hv0 : v p.2 (ξ p.1) = 0 := by
      by_contra hne
      exact hpS (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
    exact hp (by simp [hv0])
  rw [htsum_e, htsum_S, (summable_prod_kraus_inner v hv hξ hζ x.toCLM).tsum_prod]
  exact tsum_congr fun n ↦ (hasSum_inner_krausChannel_apply v hv x.toCLM (ζ n) (ξ n)).tsum_eq

/-- Every Kraus channel is a normal unital completely positive map (`IsNormalUCPMap`). -/
theorem isNormalUCPMap_krausChannel (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v) :
    IsNormalUCPMap (krausChannel v hv) :=
  ⟨isNormalCPMap_krausChannel v hv, krausChannel_one v hv⟩

/-- Weak `S¹` trace-series identity for `CStarAlgebra.krausChannel`: for every observable
`x : H →L[ℂ] H` and every trace-class operator `σ : TraceClassEnd K`,
`∑_{j ∈ J} Tr_H(x v_j σ v_j†) = Tr_K(krausChannel v hv x ∘ σ)`. -/
theorem krausChannel_hasSum_operatorTrace (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (σ : PaperLib.OperatorIdeal.TraceClassEnd K) (x : H →L[ℂ] H) :
    HasSum (fun j : J ↦ (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace)
      ((krausChannel v hv x ∘L σ.toContinuousLinearMap).operatorTrace) := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hS, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass
      σ.mem_finiteSubmodule
  let b := (exists_hilbertBasis ℂ K).choose_spec.choose
  have hR₁b : Summable fun i ↦ ‖R₁.adjoint (b i)‖ ^ 2 := hR₁.adjoint.summable_norm_sq_apply b
  have hR₂b : Summable fun i ↦ ‖R₂.adjoint (b i)‖ ^ 2 := hR₂.adjoint.summable_norm_sq_apply b
  have htrace_A (A : K →L[ℂ] K) : (A ∘L σ.toContinuousLinearMap).operatorTrace =
      ∑' i, ⟪R₁.adjoint (b i), A (R₂.adjoint (b i))⟫_ℂ := by
    calc (A ∘L σ.toContinuousLinearMap).operatorTrace
        = ((A ∘L R₂.adjoint) ∘L R₁).operatorTrace := by rw [hS, ContinuousLinearMap.comp_assoc]
      _ = (R₁ ∘L (A ∘L R₂.adjoint)).operatorTrace :=
            (hR₂.adjoint.comp_left A).operatorTrace_comp_comm hR₁
      _ = ((R₁.adjoint).adjoint ∘L (A ∘L R₂.adjoint)).operatorTrace := by
            rw [ContinuousLinearMap.adjoint_adjoint]
      _ = R₁.adjoint.hilbertSchmidtInner (A ∘L R₂.adjoint) :=
            ContinuousLinearMap.operatorTrace_adjoint_comp _ _
      _ = ∑' i, ⟪R₁.adjoint (b i), A (R₂.adjoint (b i))⟫_ℂ := by
            rw [ContinuousLinearMap.hilbertSchmidtInner_def]; rfl
  have hterm_j (j : J) :
      (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace =
        ∑' i, ⟪v j (R₁.adjoint (b i)), x (v j (R₂.adjoint (b i)))⟫_ℂ := by
    have hcyc : (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace =
        (((v j).adjoint.comp (x.comp (v j))) ∘L σ.toContinuousLinearMap).operatorTrace := by
      calc (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace
          = ((x ∘L v j ∘L R₂.adjoint) ∘L (R₁ ∘L (v j).adjoint)).operatorTrace := by
              rw [hS]; simp only [ContinuousLinearMap.comp_assoc]
        _ = ((R₁ ∘L (v j).adjoint) ∘L (x ∘L v j ∘L R₂.adjoint)).operatorTrace :=
              (hR₂.adjoint.comp_left (x ∘L v j)).operatorTrace_comp_comm
                (hR₁.comp_right (v j).adjoint)
        _ = (((v j).adjoint.comp (x.comp (v j))) ∘L (R₂.adjoint ∘L R₁)).operatorTrace := by
              simpa only [ContinuousLinearMap.comp_assoc] using
                ((hR₂.adjoint.comp_left ((v j).adjoint ∘L x ∘L v j)).operatorTrace_comp_comm
                  hR₁).symm
        _ = (((v j).adjoint.comp (x.comp (v j))) ∘L σ.toContinuousLinearMap).operatorTrace := by
              rw [← hS]
    rw [hcyc, htrace_A]
    exact tsum_congr fun i ↦ by simp [ContinuousLinearMap.adjoint_inner_right]
  have hprod : Summable fun p : _ × J ↦
      ⟪v p.2 (R₁.adjoint (b p.1)), x (v p.2 (R₂.adjoint (b p.1)))⟫_ℂ :=
    summable_prod_kraus_inner v hv hR₂b hR₁b x
  have hprod_swap : Summable fun p : J × _ ↦
      ⟪v p.1 (R₁.adjoint (b p.2)), x (v p.1 (R₂.adjoint (b p.2)))⟫_ℂ := hprod.prod_symm
  have hhs_j := hprod_swap.hasSum.prod_fiberwise fun j ↦ (hprod_swap.prod_factor j).hasSum
  have hrhs_eq :
      (∑' p : J × _, ⟪v p.1 (R₁.adjoint (b p.2)), x (v p.1 (R₂.adjoint (b p.2)))⟫_ℂ) =
        (krausChannel v hv x ∘L σ.toContinuousLinearMap).operatorTrace := by
    have hswap : (∑' p : J × _, ⟪v p.1 (R₁.adjoint (b p.2)), x (v p.1 (R₂.adjoint (b p.2)))⟫_ℂ) =
        ∑' p : _ × J, ⟪v p.2 (R₁.adjoint (b p.1)), x (v p.2 (R₂.adjoint (b p.1)))⟫_ℂ :=
      (Equiv.prodComm J _).tsum_eq fun p ↦
        ⟪v p.2 (R₁.adjoint (b p.1)), x (v p.2 (R₂.adjoint (b p.1)))⟫_ℂ
    rw [hswap, hprod.tsum_prod, htrace_A (krausChannel v hv x)]
    exact tsum_congr fun i ↦
      (hasSum_inner_krausChannel_apply v hv x (R₁.adjoint (b i)) (R₂.adjoint (b i))).tsum_eq
  simpa only [hterm_j, hrhs_eq] using hhs_j

/-- Predual trace-series characterization of `PaperLib.CStarAlgebra.krausChannel`. -/
theorem krausChannel_predual_iff (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v)
    (σ : PaperLib.OperatorIdeal.TraceClassEnd K) (ρ : PaperLib.OperatorIdeal.TraceClassEnd H) :
    IsPredualMapOf (krausChannel v hv) σ ρ ↔ ∀ x : H →L[ℂ] H,
      HasSum (fun j : J ↦ (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace)
        ((x ∘L ρ.toContinuousLinearMap).operatorTrace) := by
  rw [isPredualMapOf_iff]
  exact ⟨fun h x ↦ h x ▸ krausChannel_hasSum_operatorTrace v hv σ x,
    fun h x ↦ (krausChannel_hasSum_operatorTrace v hv σ x).unique (h x)⟩

end KrausChannel

/-! ### Kraus's representation theorem via minimal Stinespring dilation -/

section KrausRepresentation

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private noncomputable def finRankProj {I : Type*} (u : HilbertBasis I ℂ H) (F : Finset I) :
    H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (u i) (u i)

private lemma isSelfAdjoint_finRankProj {I : Type*} (u : HilbertBasis I ℂ H) (F : Finset I) :
    IsSelfAdjoint (finRankProj u F) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; simp [finRankProj, map_sum]

omit [CompleteSpace H] in
private lemma finRankProj_idem {I : Type*} (u : HilbertBasis I ℂ H) (F : Finset I) :
    finRankProj u F ∘L finRankProj u F = finRankProj u F := by
  classical
  change finRankProj u F * finRankProj u F = finRankProj u F
  rw [finRankProj, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  have hortho : ∀ j ∈ F, rankOne ℂ (u i) (u i) * rankOne ℂ (u j) (u j) =
      if j = i then rankOne ℂ (u i) (u i) else 0 := fun j _ ↦ by
    change rankOne ℂ (u i) (u i) ∘L rankOne ℂ (u j) (u j) = _
    rw [InnerProductSpace.rankOne_comp_rankOne]
    split_ifs with hji
    · subst hji
      have hnorm : ⟪u j, u j⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 j]; simp
      rw [hnorm, one_smul]
    · rw [u.orthonormal.2 (Ne.symm hji), zero_smul]
  rw [Finset.sum_congr rfl hortho, Finset.sum_ite_eq' F i]; simp [hi]

private lemma norm_finRankProj_le_one {I : Type*} (u : HilbertBasis I ℂ H) (F : Finset I) :
    ‖finRankProj u F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 : ⟪finRankProj u F ξ, finRankProj u F ξ⟫_ℂ = ⟪ξ, finRankProj u F ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (isSelfAdjoint_finRankProj u F).adjoint_eq,
      ← ContinuousLinearMap.comp_apply, finRankProj_idem]
  have hsq : ‖finRankProj u F ξ‖ ^ 2 ≤ (‖ξ‖ ^ 2 + ‖finRankProj u F ξ‖ ^ 2) / 2 := by
    calc ‖finRankProj u F ξ‖ ^ 2
        = RCLike.re ⟪finRankProj u F ξ, finRankProj u F ξ⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = RCLike.re ⟪ξ, finRankProj u F ξ⟫_ℂ := by rw [h1]
      _ ≤ ‖⟪ξ, finRankProj u F ξ⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖ξ‖ * ‖finRankProj u F ξ‖ := norm_inner_le_norm _ _
      _ ≤ (‖ξ‖ ^ 2 + ‖finRankProj u F ξ‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖ξ‖ - ‖finRankProj u F ξ‖)]
  linarith

omit [CompleteSpace H] in
private lemma tendsto_finRankProj_apply {I : Type*} (u : HilbertBasis I ℂ H) (ξ : H) :
    Tendsto (fun F : Finset I ↦ finRankProj u F ξ) atTop (𝓝 ξ) := by
  have hrepr : HasSum (fun i : I ↦ rankOne ℂ (u i) (u i) ξ) ξ := (u.hasSum_repr ξ).congr_fun
    fun i ↦ by rw [u.repr_apply_apply, InnerProductSpace.rankOne_apply]
  simpa [HasSum, finRankProj, sum_apply] using hrepr

private lemma tendsto_ultraweak_finRankProj_one {I : Type*} (u : HilbertBasis I ℂ H) :
    Tendsto (fun F : Finset I ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (finRankProj u F))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H))) := by
  refine (TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
    (C := 1) (Eventually.of_forall fun F ↦ norm_finRankProj_le_one u F)).mpr ?_
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro ξ η
  exact tendsto_const_nhds.inner (tendsto_finRankProj_apply u ξ)

private lemma tendsto_ultraweak_finRankProj_conj {I : Type*} (u : HilbertBasis I ℂ H)
    (x : H →L[ℂ] H) :
    Tendsto (fun F : Finset I ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
      (finRankProj u F ∘L x ∘L finRankProj u F))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM x)) := by
  have hnorm : ∀ F : Finset I, ‖finRankProj u F ∘L x ∘L finRankProj u F‖ ≤ ‖x‖ := fun F ↦ by
    calc ‖finRankProj u F ∘L x ∘L finRankProj u F‖
        ≤ ‖finRankProj u F‖ * ‖x ∘L finRankProj u F‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖x‖ * ‖finRankProj u F‖) :=
          mul_le_mul (norm_finRankProj_le_one u F) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖x‖ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_finRankProj_le_one u F) (norm_nonneg x)) zero_le_one
      _ = ‖x‖ := by ring
  refine (TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
    (C := ‖x‖) (Eventually.of_forall hnorm)).mpr ?_
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro ξ η
  refine ((tendsto_finRankProj_apply u η).inner
    (x.continuous.tendsto _ |>.comp (tendsto_finRankProj_apply u ξ))).congr fun F ↦ ?_
  change ⟪finRankProj u F η, x (finRankProj u F ξ)⟫_ℂ =
    ⟪η, (finRankProj u F ∘L x ∘L finRankProj u F) ξ⟫_ℂ
  symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_finRankProj u F).adjoint_eq]

omit [CompleteSpace H] in
private lemma finRankProj_conj_eq_sum_rankOne {I : Type*} (u : HilbertBasis I ℂ H)
    (F : Finset I) (x : H →L[ℂ] H) :
    finRankProj u F ∘L x ∘L finRankProj u F =
      ∑ i ∈ F, ∑ i' ∈ F, ⟪u i, x (u i')⟫_ℂ • rankOne ℂ (u i) (u i') := by
  change finRankProj u F * (x * finRankProj u F) = _
  rw [finRankProj, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
  change rankOne ℂ (u i) (u i) ∘L (x ∘L rankOne ℂ (u i') (u i')) = _
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp_rankOne]

private noncomputable def rankOneLeftCLM (e₀ : H) : H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ rankOne ℂ ξ e₀
      map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
      map_smul' := fun c ξ ↦ by simp [map_smul] }
    ‖e₀‖ fun ξ ↦ by simp [InnerProductSpace.norm_rankOne, mul_comm]

private lemma exists_krausFamily_of_nontrivial [Nontrivial H]
    {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)} (hΦ : IsNormalUCPMap Φ) :
    ∃ (J : Type (max u v)) (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v),
      ∀ x : H →L[ℂ] H, Φ x = krausChannel v hv x := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
  let e₀ : H := (‖ξ₀‖⁻¹ : ℂ) • ξ₀
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hξ₀
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  let p : H →L[ℂ] H := rankOne ℂ e₀ e₀
  have hp_mul : p * p = p := by
    change p ∘L p = p; rw [InnerProductSpace.rankOne_comp_rankOne, he₀_inner, one_smul]
  let π := Φ.stinespringRep
  let V := Φ.stinespringOp
  let P : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace := π p
  have hP_idem : ∀ z : Φ.StinespringSpace, P (P z) = P z := fun z ↦ by
    change (π p * π p) z = π p z; rw [← map_mul, hp_mul]
  let M : Submodule ℂ Φ.StinespringSpace := LinearMap.range P.toLinearMap
  have hM_mem : ∀ z : Φ.StinespringSpace, z ∈ M ↔ P z = z := fun z ↦
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ hP_idem y, fun hz ↦ ⟨z, hz⟩⟩
  have hM_closed : IsClosed (M : Set Φ.StinespringSpace) := by
    rw [show (M : Set Φ.StinespringSpace) = {z | P z = z} from Set.ext hM_mem]
    exact isClosed_eq P.continuous continuous_id
  have : CompleteSpace M := hM_closed.completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ M
  let J : Type (max u v) := w
  let wOp (j : J) : H →L[ℂ] Φ.StinespringSpace :=
    (ContinuousLinearMap.apply ℂ Φ.StinespringSpace (b j : Φ.StinespringSpace)).comp
      (π.toNonUnitalStarAlgHom.toContinuousLinearMap.comp (rankOneLeftCLM e₀))
  let v (j : J) : K →L[ℂ] H := (wOp j).adjoint.comp V
  have hv_inner (j : J) (ξ : H) (η : K) :
      ⟪ξ, v j η⟫_ℂ = ⟪(b j : Φ.StinespringSpace), π (rankOne ℂ e₀ ξ) (V η)⟫_ℂ := by
    have hπ_adj : (π (rankOne ℂ ξ e₀)).adjoint = π (rankOne ℂ e₀ ξ) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ContinuousLinearMap.star_eq_adjoint,
        InnerProductSpace.adjoint_rankOne]
    calc ⟪ξ, v j η⟫_ℂ = ⟪wOp j ξ, V η⟫_ℂ := by simp [v, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪π (rankOne ℂ ξ e₀) (b j : Φ.StinespringSpace), V η⟫_ℂ := rfl
      _ = ⟪(b j : Φ.StinespringSpace), π (rankOne ℂ e₀ ξ) (V η)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hπ_adj]
  have hz_mem (ξ : H) (η : K) : π (rankOne ℂ e₀ ξ) (V η) ∈ M := by
    rw [hM_mem]; change (π p * π (rankOne ℂ e₀ ξ)) (V η) = _; rw [← map_mul]
    have hmul : p * rankOne ℂ e₀ ξ = rankOne ℂ e₀ ξ := by
      change rankOne ℂ e₀ e₀ ∘L rankOne ℂ e₀ ξ = _
      rw [InnerProductSpace.rankOne_comp_rankOne, he₀_inner, one_smul]
    rw [hmul]
  have hrankOne_hasSum (ξ₁ ξ₂ : H) (η₁ η₂ : K) :
      HasSum (fun j : J ↦ ⟪η₁, (v j).adjoint (rankOne ℂ ξ₁ ξ₂ (v j η₂))⟫_ℂ)
        ⟪η₁, Φ (rankOne ℂ ξ₁ ξ₂) η₂⟫_ℂ := by
    let z₁ : M := ⟨π (rankOne ℂ e₀ ξ₁) (V η₁), hz_mem ξ₁ η₁⟩
    let z₂ : M := ⟨π (rankOne ℂ e₀ ξ₂) (V η₂), hz_mem ξ₂ η₂⟩
    have hterm (j : J) :
        ⟪η₁, (v j).adjoint (rankOne ℂ ξ₁ ξ₂ (v j η₂))⟫_ℂ = ⟪z₁, b j⟫_ℂ * ⟪b j, z₂⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
        inner_smul_right, mul_comm, hv_inner j ξ₂ η₂, ← inner_conj_symm (v j η₁) ξ₁,
        hv_inner j ξ₁ η₁, inner_conj_symm]
      rfl
    have hrhs : ⟪z₁, z₂⟫_ℂ = ⟪η₁, Φ (rankOne ℂ ξ₁ ξ₂) η₂⟫_ℂ := by
      have hmul_rk : rankOne ℂ ξ₁ e₀ * rankOne ℂ e₀ ξ₂ = rankOne ℂ ξ₁ ξ₂ := by
        change rankOne ℂ ξ₁ e₀ ∘L rankOne ℂ e₀ ξ₂ = _
        rw [InnerProductSpace.rankOne_comp_rankOne, he₀_inner, one_smul]
      calc ⟪z₁, z₂⟫_ℂ
          = ⟪π (rankOne ℂ e₀ ξ₁) (V η₁), π (rankOne ℂ e₀ ξ₂) (V η₂)⟫_ℂ := rfl
        _ = ⟪V η₁, ((π (rankOne ℂ e₀ ξ₁)).adjoint * π (rankOne ℂ e₀ ξ₂)) (V η₂)⟫_ℂ := by
              rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪V η₁, π (rankOne ℂ ξ₁ ξ₂) (V η₂)⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul,
                ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne, hmul_rk]
        _ = ⟪η₁, (V.adjoint.comp ((π (rankOne ℂ ξ₁ ξ₂)).comp V)) η₂⟫_ℂ := by
              simp [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪η₁, Φ (rankOne ℂ ξ₁ ξ₂) η₂⟫_ℂ := by
              rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp]
    simpa only [hterm, hrhs] using b.hasSum_inner_mul_inner z₁ z₂
  obtain ⟨I, u, -⟩ := exists_hilbertBasis ℂ H
  have hv : IsKrausFamily v := by
    rw [isKrausFamily_iff_forall_hasSum_norm_sq]; intro η
    let c (q : I × J) : ℝ := ‖⟪u q.1, v q.2 η⟫_ℂ‖ ^ 2
    have hc_row (i : I) :
        HasSum (fun j : J ↦ c (i, j)) (Complex.re ⟪η, Φ (rankOne ℂ (u i) (u i)) η⟫_ℂ) := by
      refine (Complex.reCLM.hasSum (hrankOne_hasSum (u i) (u i) η η)).congr_fun fun j ↦ ?_
      simp only [Complex.reCLM_apply, ContinuousLinearMap.adjoint_inner_right,
        InnerProductSpace.rankOne_apply, inner_smul_right]
      rw [← inner_conj_symm (v j η) (u i), Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hc_col (j : J) : HasSum (fun i : I ↦ c (i, j)) (‖v j η‖ ^ 2) := by
      have hu_sum := Complex.reCLM.hasSum (u.hasSum_inner_mul_inner (v j η) (v j η))
      have hsum_eq : Complex.reCLM ⟪v j η, v j η⟫_ℂ = ‖v j η‖ ^ 2 := by
        rw [Complex.reCLM_apply]; exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v j η)).symm
      rw [hsum_eq] at hu_sum; refine hu_sum.congr_fun fun i ↦ ?_
      simp only [Complex.reCLM_apply]
      rw [← inner_conj_symm (v j η) (u i), Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hrow_total :
        HasSum (fun i : I ↦ Complex.re ⟪η, Φ (rankOne ℂ (u i) (u i)) η⟫_ℂ) (‖η‖ ^ 2) := by
      rw [HasSum]
      have huw := (hΦ.1.tendsto _).comp (tendsto_ultraweak_finRankProj_one u)
      have hwot := (TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT.tendsto _).comp huw
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hwot
      have hη := (Complex.continuous_re.tendsto _).comp (hwot η η)
      have hlim_eq : (⟪η, (ContinuousLinearMapWOT.ofCLM (Φ 1)) η⟫_ℂ).re = ‖η‖ ^ 2 := by
        rw [ContinuousLinearMapWOT.ofCLM_apply, hΦ.2, one_apply_eq_self]
        exact (norm_sq_eq_re_inner (𝕜 := ℂ) η).symm
      refine (hη.congr fun F ↦ ?_).trans (le_of_eq (congrArg nhds hlim_eq))
      simp only [Function.comp_apply, ContinuousLinearMapWOT.ofCLM_apply, finRankProj,
        map_sum, sum_apply, inner_sum, Complex.re_sum]
    have hc_row_tsum (i : I) :
        (∑' j : J, ‖⟪u i, v j η⟫_ℂ‖ ^ 2) = (⟪η, Φ (rankOne ℂ (u i) (u i)) η⟫_ℂ).re :=
      (hc_row i).tsum_eq
    have hc_summable : Summable c := (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
      ⟨fun i ↦ (hc_row i).summable, by simpa only [hc_row_tsum] using hrow_total.summable⟩
    have htotal : ∑' q : I × J, c q = ‖η‖ ^ 2 := by
      rw [hc_summable.tsum_prod, ← hrow_total.tsum_eq]
      exact tsum_congr fun i ↦ (hc_row i).tsum_eq
    have hcol_hasSum := hc_summable.prod_symm.hasSum.prod_fiberwise fun j ↦ hc_col j
    have hswap_eq : (∑' q : J × I, c q.swap) = ∑' q : I × J, c q := (Equiv.prodComm J I).tsum_eq c
    rwa [hswap_eq, htotal] at hcol_hasSum
  have hrankOne_eq (ξ₁ ξ₂ : H) : Φ (rankOne ℂ ξ₁ ξ₂) = krausChannel v hv (rankOne ℂ ξ₁ ξ₂) := by
    ext η₂; refine ext_inner_left ℂ fun η₁ ↦ (hrankOne_hasSum ξ₁ ξ₂ η₁ η₂).unique ?_
    exact (innerSL ℂ η₁).hasSum (krausChannel_hasSum_apply v hv (rankOne ℂ ξ₁ ξ₂) η₂)
  refine ⟨J, v, hv, fun x ↦ ?_⟩
  have hfin_eq (F : Finset I) : Φ (finRankProj u F ∘L x ∘L finRankProj u F) =
      krausChannel v hv (finRankProj u F ∘L x ∘L finRankProj u F) := by
    rw [finRankProj_conj_eq_sum_rankOne]; simp only [map_sum, map_smul, hrankOne_eq]
  have hlim₁' : Tendsto (fun F : Finset I ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
      (krausChannel v hv (finRankProj u F ∘L x ∘L finRankProj u F)))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ x))) :=
    ((hΦ.1.tendsto _).comp (tendsto_ultraweak_finRankProj_conj u x)).congr
      fun F ↦ by simp [hfin_eq F]
  have hlim₂ : Tendsto (fun F : Finset I ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
      (krausChannel v hv (finRankProj u F ∘L x ∘L finRankProj u F)))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (krausChannel v hv x))) :=
    ((isNormalCPMap_krausChannel v hv).tendsto _).comp (tendsto_ultraweak_finRankProj_conj u x)
  exact congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM (tendsto_nhds_unique hlim₁' hlim₂)

/-- **Kraus's Representation Theorem**: a CP map `Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)` on complex
Hilbert spaces `H : Type u` and `K : Type v` is normal and unital if and only if it equals
`krausChannel v hv` for some Kraus family `v : J → (K →L[ℂ] H)` over `J : Type (max u v)`. -/
theorem isNormalUCP_iff_exists_krausFamily (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) :
    IsNormalUCPMap Φ ↔ ∃ (J : Type (max u v)) (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v),
      ∀ x : H →L[ℂ] H, Φ x = krausChannel v hv x := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨J, v, hv, hΦ⟩ ↦ ?_⟩
  · by_cases hH : Subsingleton H
    · have hK10 : (1 : K →L[ℂ] K) = 0 := by
        rw [← hΦ.2, Subsingleton.elim (1 : H →L[ℂ] H) 0, map_zero]
      have hK : Subsingleton K := ⟨fun η₁ η₂ ↦ by
        calc η₁ = (0 : K →L[ℂ] K) η₁ := by change (1 : K →L[ℂ] K) η₁ = _; rw [hK10]
          _ = η₂ := by change (0 : K →L[ℂ] K) η₂ = (1 : K →L[ℂ] K) η₂; rw [← hK10]⟩
      let v : PEmpty.{max u v + 1} → (K →L[ℂ] H) := PEmpty.elim
      have hv : IsKrausFamily v := isKrausFamily_iff_forall_hasSum.mpr fun η ↦ by
        rw [Subsingleton.elim η 0]; exact hasSum_empty
      exact ⟨PEmpty.{max u v + 1}, v, hv, fun _ ↦ Subsingleton.elim _ _⟩
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
      exact exists_krausFamily_of_nontrivial hΦ
  · rw [CompletelyPositiveMap.ext hΦ]; exact isNormalUCPMap_krausChannel v hv

/-- Strong-operator `HasSum` formulation of **Kraus's Representation Theorem**. -/
theorem isNormalUCP_iff_exists_krausFamily_hasSum_sot (Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)) :
    IsNormalUCPMap Φ ↔ ∃ (J : Type (max u v)) (v : J → (K →L[ℂ] H)),
      IsKrausFamily v ∧ ∀ x : H →L[ℂ] H,
        HasSum (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
          ((v j).adjoint.comp (x.comp (v j))))
          (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K (Φ x)) := by
  rw [isNormalUCP_iff_exists_krausFamily]
  refine ⟨fun ⟨J, v, hv, hΦ⟩ ↦ ⟨J, v, hv, fun x ↦ hΦ x ▸ krausChannel_hasSum_sot v hv x⟩,
    fun ⟨J, v, hv, hsum⟩ ↦ ⟨J, v, hv, fun x ↦ ?_⟩⟩
  exact ContinuousLinearMap.toPointwiseConvergenceCLM_injective
    ((hsum x).unique (krausChannel_hasSum_sot v hv x))

/-- Combined Heisenberg SOT and Schrödinger weak-`S¹` Kraus expansion for a normal UCP map. -/
theorem IsNormalUCPMap.exists_krausFamily_predual {Φ : (H →L[ℂ] H) →CP (K →L[ℂ] K)}
    (hΦ : IsNormalUCPMap Φ) :
    ∃ (J : Type (max u v)) (v : J → (K →L[ℂ] H)) (hv : IsKrausFamily v),
      (∀ x : H →L[ℂ] H, Φ x = krausChannel v hv x) ∧
      (∀ x : H →L[ℂ] H,
        HasSum (fun j : J ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K
          ((v j).adjoint.comp (x.comp (v j))))
          (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) K K (Φ x))) ∧
      ∀ (σ : PaperLib.OperatorIdeal.TraceClassEnd K) (ρ : PaperLib.OperatorIdeal.TraceClassEnd H),
        IsPredualMapOf Φ σ ρ ↔ ∀ x : H →L[ℂ] H,
          HasSum (fun j : J ↦
            (x ∘L v j ∘L σ.toContinuousLinearMap ∘L (v j).adjoint).operatorTrace)
            ((x ∘L ρ.toContinuousLinearMap).operatorTrace) := by
  obtain ⟨J, v, hv, h_eq⟩ := (isNormalUCP_iff_exists_krausFamily Φ).mp hΦ
  refine ⟨J, v, hv, h_eq, fun x ↦ h_eq x ▸ krausChannel_hasSum_sot v hv x, fun σ ρ ↦ ?_⟩
  rw [CompletelyPositiveMap.ext h_eq, krausChannel_predual_iff]

end KrausRepresentation

/-! ### Non-vacuity and non-multiplicativity witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- Qubit projective dephasing Kraus witness on `EuclideanSpace ℂ (Fin 2)`: a two-element Kraus
family `v` of nonzero orthogonal projections whose Kraus channel is normal, unital, strictly
non-multiplicative, and maps a pure superposition state `σ` to a distinct diagonal state `ρ`. -/
private theorem exists_krausFamily_euclidFinTwo_not_mul :
    ∃ (v : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hv : IsKrausFamily v) (x y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (σ ρ : PaperLib.OperatorIdeal.TraceClassEnd (EuclideanSpace ℂ (Fin 2))),
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ IsNormalUCPMap (krausChannel v hv) ∧
      krausChannel v hv (x * y) ≠ krausChannel v hv x * krausChannel v hv y ∧
      PaperLib.OperatorIdeal.IsDensityState σ ∧ PaperLib.OperatorIdeal.IsDensityState ρ ∧
      IsPredualMapOf (krausChannel v hv) σ ρ ∧ σ ≠ ρ := by
  obtain ⟨e₀, e₁, he₀, he₁, he₀₁, hspan⟩ : ∃ e₀ e₁ : EuclideanSpace ℂ (Fin 2),
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℂ = 0 ∧
      ∀ η : EuclideanSpace ℂ (Fin 2), η = ⟪e₀, η⟫_ℂ • e₀ + ⟪e₁, η⟫_ℂ • e₁ := by
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    refine ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.2 (by decide),
      fun η ↦ ?_⟩
    have hrepr := (b.sum_repr η).symm; rw [Fin.sum_univ_two] at hrepr
    have h0 : (b.repr η).ofLp 0 = ⟪b 0, η⟫_ℂ := b.repr_apply_apply η 0
    have h1 : (b.repr η).ofLp 1 = ⟪b 1, η⟫_ℂ := b.repr_apply_apply η 1
    rwa [h0, h1] at hrepr
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₁, map_zero]
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; simp
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁
  let v : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ![rankOne ℂ e₀ e₀, rankOne ℂ e₁ e₁]
  have hv₀ : v 0 = rankOne ℂ e₀ e₀ := rfl
  have hv₁ : v 1 = rankOne ℂ e₁ e₁ := rfl
  have hv₀_adj : (v 0).adjoint = v 0 := by rw [hv₀, InnerProductSpace.adjoint_rankOne]
  have hv₁_adj : (v 1).adjoint = v 1 := by rw [hv₁, InnerProductSpace.adjoint_rankOne]
  have hv : IsKrausFamily v := isKrausFamily_iff_forall_hasSum.mpr fun η ↦ by
    have hsum_eq : (∑ j : Fin 2, (v j).adjoint (v j η)) = η := by
      rw [Fin.sum_univ_two, hv₀_adj, hv₁_adj, hv₀, hv₁, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right, he₀₀, he₁₁,
        mul_one, mul_one]
      exact (hspan η).symm
    have hf := hasSum_fintype fun j : Fin 2 ↦ (v j).adjoint (v j η); rwa [hsum_eq] at hf
  let x := rankOne ℂ e₀ e₁; let y := rankOne ℂ e₁ e₀
  have hxy : x * y = rankOne ℂ e₀ e₀ := by
    change rankOne ℂ e₀ e₁ ∘L rankOne ℂ e₁ e₀ = _
    rw [InnerProductSpace.rankOne_comp_rankOne, he₁₁, one_smul]
  have hkx : krausChannel v hv x = 0 := ContinuousLinearMap.ext fun η ↦ by
    rw [krausChannel_apply_apply, tsum_fintype, Fin.sum_univ_two, hv₀_adj, hv₁_adj, hv₀, hv₁]
    simp [x, InnerProductSpace.rankOne_apply, he₁₀]
  have hkxy_e₀ : krausChannel v hv (x * y) e₀ = e₀ := by
    rw [hxy, krausChannel_apply_apply, tsum_fintype, Fin.sum_univ_two, hv₀_adj, hv₁_adj, hv₀, hv₁]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, he₁₀, mul_zero,
      one_smul, zero_smul, add_zero]
  have hnot_mul : krausChannel v hv (x * y) ≠ krausChannel v hv x * krausChannel v hv y :=
    fun h_eq ↦ he₀_ne (by
      have h_app := DFunLike.congr_fun h_eq e₀; rwa [hkxy_e₀, hkx, zero_mul, zero_apply] at h_app)
  have he_sum_ne : e₀ + e₁ ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 : ⟪e₀, e₀ + e₁⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    rwa [inner_add_right, he₀₀, he₀₁, add_zero] at h1)
  have hnorm_sum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ he₀₁, he₀, he₁]; norm_num
  let c₀ : ℂ := (‖e₀ + e₁‖⁻¹ : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 2) := c₀ • (e₀ + e₁)
  let σ := PaperLib.OperatorIdeal.traceClassRankOne ψ ψ
  let ρ := (1 / 2 : ℂ) • PaperLib.OperatorIdeal.traceClassRankOne e₀ e₀ +
    (1 / 2 : ℂ) • PaperLib.OperatorIdeal.traceClassRankOne e₁ e₁
  have hσ_dens : PaperLib.OperatorIdeal.IsDensityState σ :=
    PaperLib.OperatorIdeal.isDensityState_traceClassRankOne (norm_smul_inv_norm he_sum_ne)
  have hc₀_sq : (starRingEnd ℂ c₀) * c₀ = (1 / 2 : ℂ) := by
    have h2 : ((‖e₀ + e₁‖ ^ 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hnorm_sum_sq
    simp only [c₀, map_inv₀, Complex.conj_ofReal]
    calc (‖e₀ + e₁‖ : ℂ)⁻¹ * (‖e₀ + e₁‖ : ℂ)⁻¹ = ((‖e₀ + e₁‖ : ℂ) ^ 2)⁻¹ := by ring
      _ = (1 / 2 : ℂ) := by rw [← Complex.ofReal_pow, h2]; ring
  have hρ_clm : ρ.toContinuousLinearMap =
      ((1 / 2 : ℂ) • rankOne ℂ e₀ e₀) + ((1 / 2 : ℂ) • rankOne ℂ e₁ e₁) := by
    simp [ρ, PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne]
  have hpredual : IsPredualMapOf (krausChannel v hv) σ ρ := isPredualMapOf_iff.mpr fun z ↦ by
    have h_lhs : (krausChannel v hv z ∘L σ.toContinuousLinearMap).operatorTrace =
        ⟪ψ, krausChannel v hv z ψ⟫_ℂ := by
      rw [PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne,
        InnerProductSpace.comp_rankOne,
        ContinuousLinearMap.operatorTrace_rankOne]
    have hv₀ψ : v 0 ψ = c₀ • e₀ := by
      rw [hv₀, InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_right, he₀₀, he₀₁,
        add_zero, mul_one]
    have hv₁ψ : v 1 ψ = c₀ • e₁ := by
      rw [hv₁, InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_right, he₁₀, he₁₁,
        zero_add, mul_one]
    have h_mid : ⟪ψ, krausChannel v hv z ψ⟫_ℂ =
        (1 / 2 : ℂ) * ⟪e₀, z e₀⟫_ℂ + (1 / 2 : ℂ) * ⟪e₁, z e₁⟫_ℂ := by
      rw [krausChannel_apply_apply, tsum_fintype, Fin.sum_univ_two, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        hv₀ψ, hv₁ψ, map_smul, map_smul, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, ← mul_assoc, ← mul_assoc, hc₀_sq]
    have h_rhs : (z ∘L ρ.toContinuousLinearMap).operatorTrace =
        (1 / 2 : ℂ) * ⟪e₀, z e₀⟫_ℂ + (1 / 2 : ℂ) * ⟪e₁, z e₁⟫_ℂ := by
      have hm (u : EuclideanSpace ℂ (Fin 2)) :=
        TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule z
          (Submodule.smul_mem _ (1 / 2 : ℂ) (ContinuousLinearMap.rankOne_mem_traceClass u u))
      rw [hρ_clm, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (hm e₀) (hm e₁),
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_smul,
        InnerProductSpace.comp_rankOne, InnerProductSpace.comp_rankOne,
        ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.operatorTrace_rankOne]
    rw [h_lhs, h_mid, h_rhs]
  have hρ_dens : PaperLib.OperatorIdeal.IsDensityState ρ :=
    hpredual.isDensityState (krausChannel_one v hv) hσ_dens
  have hσ_ne_ρ : σ ≠ ρ := fun h_eq ↦ by
    have h_in := congrArg (fun w ↦ ⟪e₁, w⟫_ℂ)
      (congrFun (congrArg
        (fun t : PaperLib.OperatorIdeal.TraceClassEnd _ ↦ ⇑t.toContinuousLinearMap) h_eq) e₀)
    have hσ_e₁ : ⟪e₁, σ.toContinuousLinearMap e₀⟫_ℂ = (1 / 2 : ℂ) := by
      rw [PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne,
        InnerProductSpace.rankOne_apply,
        inner_smul_right, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        he₀₀, he₁₀, he₁₁, add_zero, zero_add, mul_one, mul_one, hc₀_sq]
    have hρ_e₁ : ⟪e₁, ρ.toContinuousLinearMap e₀⟫_ℂ = 0 := by
      rw [hρ_clm, add_apply, smul_apply, smul_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, he₀₀, he₁₀, one_smul, zero_smul, smul_zero, add_zero,
        inner_smul_right, he₁₀, mul_zero]
    rw [hσ_e₁, hρ_e₁] at h_in; norm_num at h_in
  exact ⟨v, hv, x, y, σ, ρ, hv₀ ▸ InnerProductSpace.rankOne_ne_zero he₀_ne he₀_ne,
    hv₁ ▸ InnerProductSpace.rankOne_ne_zero he₁_ne he₁_ne, isNormalUCPMap_krausChannel v hv,
    hnot_mul, hσ_dens, hρ_dens, hpredual, hσ_ne_ρ⟩

end Witness

end PaperLib.CStarAlgebra
