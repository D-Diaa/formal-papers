module

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Analysis.OperatorSpace.SupportMapping
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Positive Operator-Valued Measures and Stinespring Correspondence

Positive operator-valued measures (`MeasureTheory.POVM`), quantum probability measures
(`MeasureTheory.QuantumProbMeasure`), weak-operator countable additivity, operator compressions,
continuous-function operator integrals `POVM.integral`, Stinespring correspondence with unital
completely positive maps `C(X, ℂ) →CP (H →L[ℂ] H)`, and finite-dimensional realization on
`CStarMatrix m m ℂ`.

## Main declarations

- `MeasureTheory.POVM`, `MeasureTheory.QuantumProbMeasure`: positive operator-valued and quantum
  probability measures via diagonal scalar measures `diag : H → Measure X` and effect operators.
- `MeasureTheory.POVM.hasSum_inner_effect_iUnion`, `MeasureTheory.POVM.tendsto_sum_effect_iUnion`:
  weak operator countable additivity on pairwise-disjoint measurable families.
- `MeasureTheory.POVM.compress`, `MeasureTheory.QuantumProbMeasure.ofProjValMeasure`,
  `MeasureTheory.QuantumProbMeasure.compressIsometry`: embedding of PVMs and operator
  compressions.
- `MeasureTheory.POVM.polarizedComplexMeasure`, `MeasureTheory.POVM.integral`,
  `MeasureTheory.POVM.toCompletelyPositiveMap`, `MeasureTheory.QuantumProbMeasure.ofUnitalCP`:
  continuous-function integral and Stinespring correspondence with unital CP maps.
- `MeasureTheory.POVM.cstarIntegral`, `MeasureTheory.POVM.cstarToCompletelyPositiveMap`,
  `MeasureTheory.QuantumProbMeasure.ofUnitalCPCStarMatrix`: finite-dimensional matrix realization
  via `CStarMatrix.toEuclideanCLM` and `CStarMatrix.ofEuclideanCLM`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Function Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal CStarAlgebra ComplexOrder MatrixOrder

namespace MeasureTheory

/-! ### `POVM` and `QuantumProbMeasure` -/

/-- A **positive operator-valued measure** (`POVM`) on the measurable sets of `X`, acting on a
complex Hilbert space `H`. -/
structure POVM (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Positive effect operator assigned to each measurable set. -/
  effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- Finite diagonal scalar measures, carried as data. -/
  diag : H → Measure X
  /-- Each diagonal measure is finite. -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements agree with `diag`. -/
  inner_effect : ∀ (B : Set X) (hB : MeasurableSet B) (ξ : H),
    ⟪ξ, effect B hB ξ⟫_ℂ = (((diag ξ) B).toReal : ℂ)
  /-- Sub-unital normalization on the whole space. -/
  effect_univ_le : effect Set.univ MeasurableSet.univ ≤ ContinuousLinearMap.id ℂ H

/-- A **quantum probability measure** (normalized `POVM`) satisfying
`effect Set.univ MeasurableSet.univ = id`. -/
structure QuantumProbMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends POVM X H where
  /-- Normalization: the whole space carries the identity operator. -/
  effect_univ : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H

attribute [simp] QuantumProbMeasure.effect_univ

namespace POVM

section Basic

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Each scalar diagonal measure of a `POVM` is finite. -/
instance instIsFiniteMeasureDiag (ν : POVM X H) (ξ : H) : IsFiniteMeasure (ν.diag ξ) :=
  ν.diag_finite ξ

/-- The diagonal identity with the effect operator in the first inner-product slot. -/
lemma inner_effect_apply_left (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) (ξ : H) :
    ⟪ν.effect B hB ξ, ξ⟫_ℂ = (((ν.diag ξ) B).toReal : ℂ) := by
  rw [← inner_conj_symm (ν.effect B hB ξ) ξ, ν.inner_effect, Complex.conj_ofReal]

/-- The diagonal measure at `0 : H` vanishes. -/
@[simp]
lemma diag_zero (ν : POVM X H) : ν.diag 0 = 0 := by
  refine Measure.ext fun B hB ↦ ?_
  have h : (((ν.diag 0) B).toReal : ℂ) = 0 := by rw [← ν.inner_effect B hB 0, inner_zero_left]
  exact ((ENNReal.toReal_eq_zero_iff _).1 (Complex.ofReal_eq_zero.1 h)).resolve_right
    (measure_ne_top (μ := ν.diag 0) (s := B))

/-- Effect operators are independent of the measurability proof. -/
lemma effect_congr (ν : POVM X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) : ν.effect B₁ h₁ = ν.effect B₂ h₂ := by
  subst h; rfl

/-- The effect of the empty measurable set is zero. -/
@[simp]
lemma effect_empty (ν : POVM X H) : ν.effect ∅ MeasurableSet.empty = 0 :=
  ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ by simp [ν.inner_effect]

/-- Every measurable-set effect operator is self-adjoint. -/
lemma isSelfAdjoint_effect (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) :
    IsSelfAdjoint (ν.effect B hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ν.inner_effect_apply_left, ν.inner_effect]

/-- Every measurable-set effect operator is positive in the sense of
`ContinuousLinearMap.IsPositive`. -/
lemma isPositive_effect (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) :
    (ν.effect B hB).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.2 ⟨ν.isSelfAdjoint_effect B hB, fun ξ ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪ν.effect B hB ξ, ξ⟫_ℂ
  rw [ν.inner_effect_apply_left]
  simp [ENNReal.toReal_nonneg]

/-- Every measurable-set effect operator satisfies `0 ≤ ν.effect B hB`. -/
lemma effect_nonneg (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) : 0 ≤ ν.effect B hB :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (ν.isPositive_effect B hB)

/-- Finite additivity on disjoint measurable sets. -/
lemma effect_union (ν : POVM X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    ν.effect (B₁ ∪ B₂) (hB₁.union hB₂) = ν.effect B₁ hB₁ + ν.effect B₂ hB₂ := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ ?_
  simp only [_root_.add_apply, inner_add_right, ν.inner_effect, measure_union hd hB₂,
    ENNReal.toReal_add (measure_ne_top (μ := ν.diag ξ) (s := B₁))
      (measure_ne_top (μ := ν.diag ξ) (s := B₂))]
  push_cast; ring

/-- Monotonicity of effect operators with respect to measurable set inclusion. -/
lemma effect_mono (ν : POVM X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    ν.effect B₁ hB₁ ≤ ν.effect B₂ hB₂ := by
  have heq : ν.effect B₂ hB₂ = ν.effect B₁ hB₁ + ν.effect (B₂ \ B₁) (hB₂.diff hB₁) := by
    rw [← ν.effect_congr (Set.union_sdiff_cancel hsub) (hB₁.union (hB₂.diff hB₁)) hB₂,
      ν.effect_union hB₁ _ disjoint_sdiff_self_right]
  rw [heq]
  exact le_add_of_nonneg_right (ν.effect_nonneg _ _)

/-- Every effect operator is bounded above by `1`. -/
lemma effect_le_one (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) : ν.effect B hB ≤ 1 :=
  (ν.effect_mono (Set.subset_univ B) hB MeasurableSet.univ).trans ν.effect_univ_le

/-- Every effect operator has operator norm at most `1`. -/
lemma norm_effect_le_one (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) :
    ‖ν.effect B hB‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (ν.effect B hB) (ν.effect_nonneg B hB)).2
    (ν.effect_le_one B hB)

/-- Total mass of each diagonal measure is bounded by `‖ξ‖ ^ 2`. -/
lemma diag_univ_toReal_le (ν : POVM X H) (ξ : H) : ((ν.diag ξ) Set.univ).toReal ≤ ‖ξ‖ ^ 2 := by
  have hpos : (1 - ν.effect Set.univ MeasurableSet.univ).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (sub_nonneg.2 ν.effect_univ_le)
  have hre := hpos.re_inner_nonneg_right ξ
  simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_right, inner_self_eq_norm_sq_to_K,
    map_sub, ν.inner_effect, RCLike.re_to_complex, Complex.coe_algebraMap, Complex.ofReal_re,
    ← Complex.ofReal_pow] at hre
  linarith

/-- Total mass of each diagonal measure in `ℝ` is bounded by `‖ξ‖ ^ 2`. -/
lemma diag_real_univ_le (ν : POVM X H) (ξ : H) : (ν.diag ξ).real Set.univ ≤ ‖ξ‖ ^ 2 := by
  simpa only [measureReal_def] using ν.diag_univ_toReal_le ξ

/-- Weak operator countable additivity of matrix elements on pairwise-disjoint families. -/
theorem hasSum_inner_effect_iUnion (ν : POVM X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ψ ξ : H) :
    HasSum (fun n ↦ ⟪ψ, ν.effect (f n) (hf n) ξ⟫_ℂ)
      ⟪ψ, ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  have hdiag (v : H) : HasSum (fun n ↦ ⟪v, ν.effect (f n) (hf n) v⟫_ℂ)
      ⟪v, ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) v⟫_ℂ := by
    simp only [ν.inner_effect]
    have hfin : (∑' n, (ν.diag v) (f n)) ≠ ∞ := by
      rw [← measure_iUnion hdisj hf]
      exact measure_ne_top (μ := ν.diag v) (s := ⋃ n, f n)
    have hr : HasSum (fun n ↦ ((ν.diag v) (f n)).toReal)
        ((ν.diag v) (⋃ n, f n)).toReal := by
      rw [measure_iUnion hdisj hf]
      exact (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top (μ := ν.diag v) (s := f n)).symm ▸
        ENNReal.hasSum_toReal hfin
    exact Complex.ofRealCLM.hasSum hr
  have hpol := fun T : H →L[ℂ] H ↦ ContinuousLinearMap.inner_polarization T ψ ξ
  have hsum : HasSum (fun n ↦ (1 / 4 : ℂ) *
      (⟪ξ + ψ, ν.effect (f n) (hf n) (ξ + ψ)⟫_ℂ
        + Complex.I * ⟪ξ + Complex.I • ψ, ν.effect (f n) (hf n) (ξ + Complex.I • ψ)⟫_ℂ
        - ⟪ξ - ψ, ν.effect (f n) (hf n) (ξ - ψ)⟫_ℂ
        - Complex.I * ⟪ξ - Complex.I • ψ, ν.effect (f n) (hf n) (ξ - Complex.I • ψ)⟫_ℂ))
      ((1 / 4 : ℂ) *
      (⟪ξ + ψ, ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) (ξ + ψ)⟫_ℂ
        + Complex.I * ⟪ξ + Complex.I • ψ,
            ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) (ξ + Complex.I • ψ)⟫_ℂ
        - ⟪ξ - ψ, ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) (ξ - ψ)⟫_ℂ
        - Complex.I * ⟪ξ - Complex.I • ψ,
            ν.effect (⋃ n, f n) (MeasurableSet.iUnion hf) (ξ - Complex.I • ψ)⟫_ℂ)) :=
    (((hdiag (ξ + ψ)).add ((hdiag (ξ + Complex.I • ψ)).mul_left Complex.I)).sub
      (hdiag (ξ - ψ)) |>.sub ((hdiag (ξ - Complex.I • ψ)).mul_left Complex.I)).mul_left
        (1 / 4 : ℂ)
  simpa only [hpol] using hsum

/-- Weak operator convergence of finite partial sums of effects on disjoint measurable families. -/
theorem tendsto_sum_effect_iUnion (ν : POVM X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ψ ξ : H) :
    Tendsto (fun n ↦ ⟪ψ, (∑ k ∈ Finset.range n, ν.effect (f k) (hf k)) ξ⟫_ℂ) Filter.atTop
      (𝓝 ⟪ψ, ν.effect (⋃ k, f k) (MeasurableSet.iUnion hf) ξ⟫_ℂ) := by
  simpa only [_root_.sum_apply, inner_sum] using
    (ν.hasSum_inner_effect_iUnion hf hdisj ψ ξ).tendsto_sum_nat

private lemma ext_fields {ν₁ ν₂ : POVM X H} (heff : ν₁.effect = ν₂.effect)
    (hdiag : ν₁.diag = ν₂.diag) : ν₁ = ν₂ := by
  obtain ⟨e₁, d₁, _, _, _⟩ := ν₁; obtain ⟨e₂, d₂, _, _, _⟩ := ν₂
  cases heff; cases hdiag; rfl

/-- Two `POVM`s with the same diagonal scalar measures are equal. -/
theorem ext_of_diag {ν₁ ν₂ : POVM X H} (h : ∀ ξ : H, ν₁.diag ξ = ν₂.diag ξ) : ν₁ = ν₂ := by
  refine ext_fields ?_ (funext h)
  funext B hB
  exact ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ by rw [ν₁.inner_effect, ν₂.inner_effect, h ξ]

/-- Two `POVM`s agreeing on all measurable-set effect operators are equal. -/
@[ext]
theorem ext {ν₁ ν₂ : POVM X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), ν₁.effect B hB = ν₂.effect B hB) : ν₁ = ν₂ := by
  refine ext_of_diag fun ξ ↦ Measure.ext fun B hB ↦ ?_
  have hr : (((ν₁.diag ξ) B).toReal : ℂ) = (((ν₂.diag ξ) B).toReal : ℂ) := by
    rw [← ν₁.inner_effect B hB ξ, ← ν₂.inner_effect B hB ξ, h B hB]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ := ν₁.diag ξ) (s := B))
    (measure_ne_top (μ := ν₂.diag ξ) (s := B))).1 (by exact_mod_cast hr)

/-- Equality of `POVM`s is equivalent to equality of all diagonal scalar measures. -/
theorem ext_iff_diag {ν₁ ν₂ : POVM X H} : ν₁ = ν₂ ↔ ∀ ξ : H, ν₁.diag ξ = ν₂.diag ξ :=
  ⟨fun h ξ ↦ by rw [h], ext_of_diag⟩

end Basic

/-! #### Compression of a `POVM` -/

section Compress

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Compress a `POVM` on `K` along a contractive linear map `W : H →L[ℂ] K` via
`B ↦ W† ∘ ν(B) ∘ W`. -/
def compress (ν : POVM X K) (W : H →L[ℂ] K) (hW : ‖W‖ ≤ 1) : POVM X H where
  effect B hB := W.adjoint.comp ((ν.effect B hB).comp W)
  diag ξ := ν.diag (W ξ)
  diag_finite ξ := ν.diag_finite (W ξ)
  inner_effect B hB ξ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ν.inner_effect]
  effect_univ_le := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.one (R := H →L[ℂ] H)).sub
      ((ν.isSelfAdjoint_effect Set.univ MeasurableSet.univ).adjoint_conj W), fun ξ ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(ContinuousLinearMap.id ℂ H -
      W.adjoint.comp ((ν.effect Set.univ MeasurableSet.univ).comp W)) ξ, ξ⟫_ℂ
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      ν.inner_effect_apply_left]
    simp only [RCLike.re_to_complex, Complex.coe_algebraMap, Complex.ofReal_re,
      ← Complex.ofReal_pow]
    have hdiag : ((ν.diag (W ξ)) Set.univ).toReal ≤ ‖W ξ‖ ^ 2 := ν.diag_univ_toReal_le (W ξ)
    have hWξ : ‖W ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      ((W.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hW))
    linarith

@[simp] theorem compress_effect (ν : POVM X K) (W : H →L[ℂ] K) (hW : ‖W‖ ≤ 1)
    (B : Set X) (hB : MeasurableSet B) :
    (ν.compress W hW).effect B hB = W.adjoint.comp ((ν.effect B hB).comp W) := rfl

@[simp] theorem compress_diag (ν : POVM X K) (W : H →L[ℂ] K) (hW : ‖W‖ ≤ 1) (ξ : H) :
    (ν.compress W hW).diag ξ = ν.diag (W ξ) := rfl

end Compress

/-! #### Polarized complex measures and total-variation bound -/

section Polarization

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite diagonal measure of a `POVM`, embedded as a complex vector measure. -/
def diagComplex (ν : POVM X H) (v : H) : ComplexMeasure X :=
  (@Measure.toSignedMeasure X _ (ν.diag v) (ν.diag_finite v)).toComplexMeasure 0

@[simp]
theorem diagComplex_apply (ν : POVM X H) (v : H) (B : Set X) (hB : MeasurableSet B) :
    diagComplex ν v B = (((ν.diag v) B).toReal : ℂ) := by
  unfold diagComplex
  rw [SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable hB,
    measureReal_def]; rfl

/-- The polarized complex measure associated to a pair of vectors for a `POVM`. -/
def polarizedComplexMeasure (ν : POVM X H) (ψ ξ : H) : ComplexMeasure X :=
  (1 / 4 : ℂ) •
    (diagComplex ν (ξ + ψ) + Complex.I • diagComplex ν (ξ + Complex.I • ψ) -
      diagComplex ν (ξ - ψ) - Complex.I • diagComplex ν (ξ - Complex.I • ψ))

/-- Polarization evaluates to the matrix element `⟪ψ, ν.effect B hB ξ⟫_ℂ`. -/
@[simp]
theorem polarizedComplexMeasure_apply (ν : POVM X H) (ψ ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    ν.polarizedComplexMeasure ψ ξ B = ⟪ψ, ν.effect B hB ξ⟫_ℂ := by
  have hpol := ContinuousLinearMap.inner_polarization (ν.effect B hB) ψ ξ
  rw [ν.inner_effect B hB (ξ + ψ), ν.inner_effect B hB (ξ + Complex.I • ψ),
    ν.inner_effect B hB (ξ - ψ), ν.inner_effect B hB (ξ - Complex.I • ψ)] at hpol
  simpa only [polarizedComplexMeasure, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
    diagComplex_apply ν (ξ + ψ) B hB, diagComplex_apply ν (ξ + Complex.I • ψ) B hB,
    diagComplex_apply ν (ξ - ψ) B hB, diagComplex_apply ν (ξ - Complex.I • ψ) B hB,
    smul_eq_mul] using hpol

/-- On the diagonal, the polarized measure recovers the `POVM`'s positive scalar measure. -/
theorem polarizedComplexMeasure_diag (ν : POVM X H) (ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    ν.polarizedComplexMeasure ξ ξ B = (((ν.diag ξ) B).toReal : ℂ) := by
  rw [ν.polarizedComplexMeasure_apply ξ ξ B hB, ν.inner_effect B hB ξ]

/-- On the diagonal, the polarized measure is `ν.diag ξ` with constant density `1`. -/
theorem polarizedComplexMeasure_self_eq_withDensityᵥ (ν : POVM X H) (ξ : H) :
    ν.polarizedComplexMeasure ξ ξ = (ν.diag ξ).withDensityᵥ fun _ ↦ (1 : ℂ) := by
  ext B hB
  rw [polarizedComplexMeasure_diag _ _ _ hB, withDensityᵥ_apply (integrable_const _) hB,
    setIntegral_const, measureReal_def, Complex.real_smul, mul_one]

@[simp] theorem polarizedComplexMeasure_zero_left (ν : POVM X H) (v : H) :
    ν.polarizedComplexMeasure 0 v = 0 := by
  ext B hB; rw [ν.polarizedComplexMeasure_apply 0 v B hB]; simp

@[simp] theorem polarizedComplexMeasure_zero_right (ν : POVM X H) (u : H) :
    ν.polarizedComplexMeasure u 0 = 0 := by
  ext B hB; rw [ν.polarizedComplexMeasure_apply u 0 B hB]; simp

theorem polarizedComplexMeasure_add_left (ν : POVM X H) (ψ ψ' ξ : H) :
    ν.polarizedComplexMeasure (ψ + ψ') ξ =
      ν.polarizedComplexMeasure ψ ξ + ν.polarizedComplexMeasure ψ' ξ := by
  ext B hB
  rw [_root_.add_apply, ν.polarizedComplexMeasure_apply _ _ B hB,
    ν.polarizedComplexMeasure_apply _ _ B hB, ν.polarizedComplexMeasure_apply _ _ B hB,
    inner_add_left]

theorem polarizedComplexMeasure_add_right (ν : POVM X H) (ψ ξ ξ' : H) :
    ν.polarizedComplexMeasure ψ (ξ + ξ') =
      ν.polarizedComplexMeasure ψ ξ + ν.polarizedComplexMeasure ψ ξ' := by
  ext B hB
  rw [_root_.add_apply, ν.polarizedComplexMeasure_apply _ _ B hB,
    ν.polarizedComplexMeasure_apply _ _ B hB, ν.polarizedComplexMeasure_apply _ _ B hB,
    map_add, inner_add_right]

theorem polarizedComplexMeasure_smul_left (ν : POVM X H) (c : ℂ) (ψ ξ : H) :
    ν.polarizedComplexMeasure (c • ψ) ξ = (star c) • ν.polarizedComplexMeasure ψ ξ := by
  ext B hB
  rw [_root_.smul_apply, ν.polarizedComplexMeasure_apply _ _ B hB,
    ν.polarizedComplexMeasure_apply _ _ B hB, inner_smul_left, starRingEnd_apply, smul_eq_mul]

theorem polarizedComplexMeasure_smul_right (ν : POVM X H) (c : ℂ) (ψ ξ : H) :
    ν.polarizedComplexMeasure ψ (c • ξ) = c • ν.polarizedComplexMeasure ψ ξ := by
  ext B hB
  rw [_root_.smul_apply, ν.polarizedComplexMeasure_apply _ _ B hB,
    ν.polarizedComplexMeasure_apply _ _ B hB, map_smul, inner_smul_right, smul_eq_mul]

theorem polarizedComplexMeasure_swap_apply (ν : POVM X H) (ψ ξ : H) (B : Set X)
    (hB : MeasurableSet B) :
    ν.polarizedComplexMeasure ξ ψ B = starRingEnd ℂ (ν.polarizedComplexMeasure ψ ξ B) := by
  rw [ν.polarizedComplexMeasure_apply _ _ B hB, ν.polarizedComplexMeasure_apply _ _ B hB,
    ← ContinuousLinearMap.adjoint_inner_left, (ν.isSelfAdjoint_effect B hB).adjoint_eq,
    inner_conj_symm]

@[simp]
theorem polarizedComplexMeasure_compress {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ν : POVM X K) (W : H →L[ℂ] K) (hW : ‖W‖ ≤ 1)
    (ψ ξ : H) :
    (ν.compress W hW).polarizedComplexMeasure ψ ξ = ν.polarizedComplexMeasure (W ψ) (W ξ) := by
  ext B hB
  rw [polarizedComplexMeasure_apply _ _ _ B hB, polarizedComplexMeasure_apply _ _ _ B hB,
    compress_effect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Diagonal square-root norm identity `‖CFC.sqrt (ν.effect B hB) ξ‖ ^ 2 = (ν.diag ξ).real B`. -/
lemma norm_sq_sqrt_effect_apply (ν : POVM X H) (B : Set X) (hB : MeasurableSet B) (ξ : H) :
    ‖CFC.sqrt (ν.effect B hB) ξ‖ ^ 2 = (ν.diag ξ).real B := by
  let S := CFC.sqrt (ν.effect B hB)
  have hinner : ⟪S ξ, S ξ⟫_ℂ = ⟪ξ, ν.effect B hB ξ⟫_ℂ := by
    calc ⟪S ξ, S ξ⟫_ℂ = ⟪ξ, S (S ξ)⟫_ℂ := (CFC.sqrt_nonneg _).isSelfAdjoint.isSymmetric ξ (S ξ)
      _ = ⟪ξ, (S * S) ξ⟫_ℂ := by rw [mul_apply_eq_comp]
      _ = ⟪ξ, ν.effect B hB ξ⟫_ℂ := by rw [CFC.sqrt_mul_sqrt_self _ (ν.effect_nonneg B hB)]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, ν.inner_effect B hB ξ, RCLike.re_eq_complex_re,
    Complex.ofReal_re, measureReal_def]

private lemma norm_polarizedComplexMeasure_apply_le (ν : POVM X H) {ψ ξ : H}
    (B : Set X) (hB : MeasurableSet B) :
    ‖ν.polarizedComplexMeasure ψ ξ B‖ ≤
      (‖ξ‖ / (2 * ‖ψ‖)) * (ν.diag ψ).real B + (‖ψ‖ / (2 * ‖ξ‖)) * (ν.diag ξ).real B := by
  by_cases hψz : ψ = 0
  · subst ψ; simp only [ν.polarizedComplexMeasure_zero_left, _root_.zero_apply, norm_zero]
    have := measureReal_nonneg (μ := ν.diag ξ) (s := B)
    have := measureReal_nonneg (μ := ν.diag (0 : H)) (s := B); positivity
  by_cases hξz : ξ = 0
  · subst ξ; simp only [ν.polarizedComplexMeasure_zero_right, _root_.zero_apply, norm_zero]
    have := measureReal_nonneg (μ := ν.diag ψ) (s := B)
    have := measureReal_nonneg (μ := ν.diag (0 : H)) (s := B); positivity
  have hψ : 0 < ‖ψ‖ := norm_pos_iff.2 hψz
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξz
  let S := CFC.sqrt (ν.effect B hB)
  have hcs : ‖ν.polarizedComplexMeasure ψ ξ B‖ ≤ ‖S ψ‖ * ‖S ξ‖ := by
    rw [ν.polarizedComplexMeasure_apply ψ ξ B hB]
    have hinner : ⟪ψ, ν.effect B hB ξ⟫_ℂ = ⟪S ψ, S ξ⟫_ℂ := by
      calc ⟪ψ, ν.effect B hB ξ⟫_ℂ = ⟪ψ, (S * S) ξ⟫_ℂ := by
            rw [CFC.sqrt_mul_sqrt_self _ (ν.effect_nonneg B hB)]
        _ = ⟪ψ, S (S ξ)⟫_ℂ := by rw [mul_apply_eq_comp]
        _ = ⟪S ψ, S ξ⟫_ℂ := ((CFC.sqrt_nonneg _).isSelfAdjoint.isSymmetric ψ (S ξ)).symm
    exact hinner ▸ norm_inner_le_norm _ _
  have hYoung := two_mul_le_add_mul_sq (a := ‖S ψ‖) (b := ‖S ξ‖) (ε := ‖ξ‖ / ‖ψ‖) (div_pos hξ hψ)
  have hscale : (‖ξ‖ / ‖ψ‖) * ‖S ψ‖ ^ 2 + (‖ξ‖ / ‖ψ‖)⁻¹ * ‖S ξ‖ ^ 2 =
      2 * ((‖ξ‖ / (2 * ‖ψ‖)) * ‖S ψ‖ ^ 2 + (‖ψ‖ / (2 * ‖ξ‖)) * ‖S ξ‖ ^ 2) := by
    field_simp [ne_of_gt hψ, ne_of_gt hξ]
  rw [← ν.norm_sq_sqrt_effect_apply B hB ψ, ← ν.norm_sq_sqrt_effect_apply B hB ξ]
  nlinarith only [hcs, hYoung, hscale]

/-- Sharp total-variation bound
`(ν.polarizedComplexMeasure ψ ξ).variation univ ≤ ofReal (‖ψ‖ * ‖ξ‖)`. -/
theorem polarizedComplexMeasure_variation_univ_le (ν : POVM X H) (ψ ξ : H) :
    (ν.polarizedComplexMeasure ψ ξ).variation Set.univ ≤ ENNReal.ofReal (‖ψ‖ * ‖ξ‖) := by
  by_cases hψz : ψ = 0
  · subst ψ; rw [ν.polarizedComplexMeasure_zero_left, VectorMeasure.variation_zero]; simp
  by_cases hξz : ξ = 0
  · subst ξ; rw [ν.polarizedComplexMeasure_zero_right, VectorMeasure.variation_zero]; simp
  have hψ : 0 < ‖ψ‖ := norm_pos_iff.2 hψz
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξz
  let a : ℝ≥0 := ⟨‖ξ‖ / (2 * ‖ψ‖), by positivity⟩
  let b : ℝ≥0 := ⟨‖ψ‖ / (2 * ‖ξ‖), by positivity⟩
  let m : Measure X := a • ν.diag ψ + b • ν.diag ξ
  have hm (B : Set X) :
      m.real B = (a : ℝ) * (ν.diag ψ).real B + (b : ℝ) * (ν.diag ξ).real B := by
    simp only [m]
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  have hmajor : (ν.polarizedComplexMeasure ψ ξ).variation ≤ m := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun B hB ↦ ?_
    rw [← ofReal_norm]
    have hle : ‖ν.polarizedComplexMeasure ψ ξ B‖ ≤ (m B).toReal := by
      rw [← measureReal_def, hm B]; exact ν.norm_polarizedComplexMeasure_apply_le B hB
    exact ENNReal.ofReal_le_of_le_toReal hle
  have hcalc : (a : ℝ) * ‖ψ‖ ^ 2 + (b : ℝ) * ‖ξ‖ ^ 2 = ‖ψ‖ * ‖ξ‖ := by
    change (‖ξ‖ / (2 * ‖ψ‖)) * ‖ψ‖ ^ 2 + (‖ψ‖ / (2 * ‖ξ‖)) * ‖ξ‖ ^ 2 = ‖ψ‖ * ‖ξ‖
    field_simp [ne_of_gt hψ, ne_of_gt hξ]; ring
  have hmass : m.real Set.univ ≤ ‖ψ‖ * ‖ξ‖ := by
    rw [hm Set.univ]
    calc (a : ℝ) * (ν.diag ψ).real Set.univ + (b : ℝ) * (ν.diag ξ).real Set.univ
        ≤ (a : ℝ) * ‖ψ‖ ^ 2 + (b : ℝ) * ‖ξ‖ ^ 2 := by
          gcongr <;> exact ν.diag_real_univ_le _
      _ = ‖ψ‖ * ‖ξ‖ := hcalc
  calc (ν.polarizedComplexMeasure ψ ξ).variation Set.univ ≤ m Set.univ := hmajor Set.univ
    _ = ENNReal.ofReal (m.real Set.univ) := (ofReal_measureReal (μ := m) (s := Set.univ)).symm
    _ ≤ ENNReal.ofReal (‖ψ‖ * ‖ξ‖) := ENNReal.ofReal_le_ofReal hmass

instance instIsFiniteMeasurePolarizedVariation (ν : POVM X H) (ψ ξ : H) :
    IsFiniteMeasure (ν.polarizedComplexMeasure ψ ξ).variation :=
  ⟨(ν.polarizedComplexMeasure_variation_univ_le ψ ξ).trans_lt ENNReal.ofReal_lt_top⟩

@[simp]
theorem variation_polarizedComplexMeasure_self (ν : POVM X H) (ξ : H) :
    (ν.polarizedComplexMeasure ξ ξ).variation = ν.diag ξ := by
  rw [polarizedComplexMeasure_self_eq_withDensityᵥ,
    Measure.variation_withDensityᵥ (integrable_const _)]
  simp

end Polarization

/-! #### Continuous-function operator integral `POVM.integral` -/

section ContinuousIntegral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [OpensMeasurableSpace X] in
lemma norm_integral_polarizedComplexMeasure_le_aux (ν : POVM X H) (f : C(X, ℂ))
    (ψ ξ : H) :
    ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν.polarizedComplexMeasure ψ ξ]‖ ≤
      ‖f‖ * ‖ψ‖ * ‖ξ‖ := by
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)).trans ?_
  have hvar : (ν.polarizedComplexMeasure ψ ξ).variation.real Set.univ ≤ ‖ψ‖ * ‖ξ‖ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (ν.polarizedComplexMeasure_variation_univ_le ψ ξ)
  calc ‖f‖ * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (ν.polarizedComplexMeasure ψ ξ).variation.real Set.univ
      ≤ ‖f‖ * 1 * (‖ψ‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    _ = ‖f‖ * ‖ψ‖ * ‖ξ‖ := by ring

/-- The **operator integral** `∫ f dν : H →L[ℂ] H` of `f : C(X, ℂ)` against a `POVM`. -/
def integral (ν : POVM X H) (f : C(X, ℂ)) : H →L[ℂ] H :=
  (InnerProductSpace.continuousLinearMapOfBilin
    ((LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun ψ ξ ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν.polarizedComplexMeasure ψ ξ])
      (fun ψ ψ' ξ ↦ by
        rw [ν.polarizedComplexMeasure_add_left,
          VectorMeasure.integral_add_vectorMeasure (f.integrable _) (f.integrable _)])
      (fun c ψ ξ ↦ by
        rw [ν.polarizedComplexMeasure_smul_left,
          VectorMeasure.integral_smul_vectorMeasure_mul, smul_eq_mul, starRingEnd_apply])
      (fun ψ ξ ξ' ↦ by
        rw [ν.polarizedComplexMeasure_add_right,
          VectorMeasure.integral_add_vectorMeasure (f.integrable _) (f.integrable _)])
      (fun c ψ ξ ↦ by
        rw [ν.polarizedComplexMeasure_smul_right,
          VectorMeasure.integral_smul_vectorMeasure_mul, smul_eq_mul,
          RingHom.id_apply])).mkContinuous₂
      ‖f‖ (norm_integral_polarizedComplexMeasure_le_aux ν f))).adjoint

/-- Matrix-element characterization of `POVM.integral`. -/
theorem inner_integral (ν : POVM X H) (f : C(X, ℂ)) (ψ ξ : H) :
    ⟪ψ, ν.integral f ξ⟫_ℂ =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν.polarizedComplexMeasure ψ ξ] := by
  rw [integral, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- Diagonal matrix elements of `POVM.integral` are Bochner integrals against `ν.diag ξ`. -/
theorem integral_diag_eq_inner_integral (ν : POVM X H) (f : C(X, ℂ)) (ξ : H) :
    ∫ x, f x ∂(ν.diag ξ) = ⟪ξ, ν.integral f ξ⟫_ℂ := by
  rw [ν.inner_integral f ξ ξ, ν.polarizedComplexMeasure_self_eq_withDensityᵥ,
    VectorMeasure.integral_mul_withDensityᵥ_one]

@[simp]
theorem integral_add (ν : POVM X H) (f g : C(X, ℂ)) :
    ν.integral (f + g) = ν.integral f + ν.integral g := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  simp only [_root_.add_apply, inner_add_right, ν.inner_integral,
    ContinuousMap.coe_add, Pi.add_apply]
  exact VectorMeasure.integral_add (f.integrable _) (g.integrable _)

@[simp]
theorem integral_smul (ν : POVM X H) (c : ℂ) (f : C(X, ℂ)) :
    ν.integral (c • f) = c • ν.integral f := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  simp only [_root_.smul_apply, inner_smul_right, ν.inner_integral,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact VectorMeasure.integral_const_mul _ c f

@[simp] theorem integral_zero (ν : POVM X H) : ν.integral 0 = 0 := by
  simpa using ν.integral_smul 0 0

@[simp]
theorem integral_star (ν : POVM X H) (f : C(X, ℂ)) :
    ν.integral (star f) = star (ν.integral f) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  have hdiag (v : H) : ⟪v, ν.integral (star f) v⟫_ℂ = ⟪v, star (ν.integral f) v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (ν.integral f v) v, ← ν.integral_diag_eq_inner_integral f v,
      ← ν.integral_diag_eq_inner_integral (star f) v, ← integral_conj]
    rfl
  rw [← ContinuousLinearMap.inner_polarization (ν.integral (star f)) ψ ξ,
    ← ContinuousLinearMap.inner_polarization (star (ν.integral f)) ψ ξ,
    hdiag (ξ + ψ), hdiag (ξ + Complex.I • ψ), hdiag (ξ - ψ), hdiag (ξ - Complex.I • ψ)]

/-- `POVM.integral` bundled as a `ℂ`-linear map `C(X, ℂ) →ₗ[ℂ] (H →L[ℂ] H)`. -/
def integralLinearMap (ν : POVM X H) : C(X, ℂ) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun := ν.integral; map_add' := ν.integral_add; map_smul' := ν.integral_smul

@[simp] theorem integralLinearMap_apply (ν : POVM X H) (f : C(X, ℂ)) :
    ν.integralLinearMap f = ν.integral f := rfl

/-- Contraction estimate `‖ν.integral f‖ ≤ ‖f‖`. -/
theorem norm_integral_le (ν : POVM X H) (f : C(X, ℂ)) : ‖ν.integral f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun ξ ↦ ?_
  by_cases hz : ν.integral f ξ = 0
  · rw [hz, norm_zero]; exact mul_nonneg (norm_nonneg f) (norm_nonneg ξ)
  have hsq : ‖ν.integral f ξ‖ * ‖ν.integral f ξ‖ ≤ (‖f‖ * ‖ξ‖) * ‖ν.integral f ξ‖ := by
    calc ‖ν.integral f ξ‖ * ‖ν.integral f ξ‖
        = ‖⟪ν.integral f ξ, ν.integral f ξ⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      _ ≤ ‖f‖ * ‖ν.integral f ξ‖ * ‖ξ‖ := by
          rw [ν.inner_integral]; exact norm_integral_polarizedComplexMeasure_le_aux ν f _ _
      _ = (‖f‖ * ‖ξ‖) * ‖ν.integral f ξ‖ := by ring
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.2 hz)

@[simp]
theorem integral_one (ν : POVM X H) : ν.integral 1 = ν.effect Set.univ MeasurableSet.univ := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ ?_
  rw [← ν.integral_diag_eq_inner_integral 1 ξ, ContinuousMap.coe_one, Pi.one_def,
    integral_const, Complex.real_smul, mul_one, measureReal_def, ν.inner_effect]

theorem integral_compress {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ν : POVM X K) (W : H →L[ℂ] K) (hW : ‖W‖ ≤ 1) (f : C(X, ℂ)) :
    (ν.compress W hW).integral f = W.adjoint.comp ((ν.integral f).comp W) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, (ν.compress W hW).inner_integral,
    ν.inner_integral, ν.polarizedComplexMeasure_compress W hW]

end ContinuousIntegral

end POVM

namespace QuantumProbMeasure

section Basic

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem diag_univ_toReal (ν : QuantumProbMeasure X H) (ξ : H) :
    ((ν.diag ξ) Set.univ).toReal = ‖ξ‖ ^ 2 := by
  have h := ν.inner_effect Set.univ MeasurableSet.univ ξ
  rw [ν.effect_univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa [← Complex.ofReal_pow] using h.symm)

@[simp]
theorem diag_real_univ (ν : QuantumProbMeasure X H) (ξ : H) :
    (ν.diag ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  simpa only [measureReal_def] using ν.diag_univ_toReal ξ

@[simp]
theorem diag_univ (ν : QuantumProbMeasure X H) (ξ : H) : ν.diag ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  rw [← ofReal_measureReal, ν.diag_real_univ, ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

private lemma ext_fields {ν₁ ν₂ : QuantumProbMeasure X H} (h : ν₁.toPOVM = ν₂.toPOVM) :
    ν₁ = ν₂ := by cases ν₁; cases ν₂; cases h; rfl

theorem ext_of_diag {ν₁ ν₂ : QuantumProbMeasure X H} (h : ∀ ξ : H, ν₁.diag ξ = ν₂.diag ξ) :
    ν₁ = ν₂ := ext_fields (POVM.ext_of_diag h)

@[ext]
theorem ext {ν₁ ν₂ : QuantumProbMeasure X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), ν₁.effect B hB = ν₂.effect B hB) : ν₁ = ν₂ :=
  ext_fields (POVM.ext h)

theorem ext_iff_diag {ν₁ ν₂ : QuantumProbMeasure X H} :
    ν₁ = ν₂ ↔ ∀ ξ : H, ν₁.diag ξ = ν₂.diag ξ := ⟨fun h ξ ↦ by rw [h], ext_of_diag⟩

/-- Every projection-valued measure `TauCeti.ProjValMeasure X H` defines a `QuantumProbMeasure`. -/
def ofProjValMeasure (P : TauCeti.ProjValMeasure X H) : QuantumProbMeasure X H where
  effect := P.proj
  diag := P.diag
  diag_finite := P.diag_finite
  inner_effect := P.inner_proj
  effect_univ_le := by rw [P.proj_univ]
  effect_univ := P.proj_univ

@[simp] theorem ofProjValMeasure_effect (P : TauCeti.ProjValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) : (ofProjValMeasure P).effect B hB = P.proj B hB := rfl

@[simp] theorem ofProjValMeasure_diag (P : TauCeti.ProjValMeasure X H) (ξ : H) :
    (ofProjValMeasure P).diag ξ = P.diag ξ := rfl

/-- Compress a `QuantumProbMeasure` on `K` along an isometry `W : H →L[ℂ] K`. -/
def compressIsometry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ν : QuantumProbMeasure X K) (W : H →L[ℂ] K) (hW : Isometry W) :
    QuantumProbMeasure X H where
  toPOVM := ν.toPOVM.compress W (W.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, hW.norm_map_of_map_zero (map_zero W) x])
  effect_univ := by
    dsimp only [POVM.compress]
    rw [ν.effect_univ, ContinuousLinearMap.id_comp]
    exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self (u := W)).1 hW

@[simp] theorem compressIsometry_toPOVM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ν : QuantumProbMeasure X K) (W : H →L[ℂ] K) (hW : Isometry W) :
    (ν.compressIsometry W hW).toPOVM =
      ν.toPOVM.compress W (W.opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul, hW.norm_map_of_map_zero (map_zero W) x]) := rfl

@[simp] theorem compressIsometry_effect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ν : QuantumProbMeasure X K) (W : H →L[ℂ] K) (hW : Isometry W)
    (B : Set X) (hB : MeasurableSet B) :
    (ν.compressIsometry W hW).effect B hB = W.adjoint.comp ((ν.effect B hB).comp W) := rfl

@[simp] theorem compressIsometry_diag {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ν : QuantumProbMeasure X K) (W : H →L[ℂ] K) (hW : Isometry W) (ξ : H) :
    (ν.compressIsometry W hW).diag ξ = ν.diag (W ξ) := rfl

section ContinuousIntegral

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

theorem integral_one (ν : QuantumProbMeasure X H) :
    ν.integral 1 = ContinuousLinearMap.id ℂ H := by rw [ν.toPOVM.integral_one, ν.effect_univ]

theorem integral_ofProjValMeasure (P : TauCeti.ProjValMeasure X H)
    (f : C(X, ℂ)) :
    (ofProjValMeasure P).integral f =
      P.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [(ofProjValMeasure P).toPOVM.inner_integral,
    ← P.integral_polarizedComplexMeasure_eq_inner_integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap f) ψ ξ]
  have hμ : (ofProjValMeasure P).toPOVM.polarizedComplexMeasure ψ ξ =
      P.polarizedComplexMeasure ψ ξ := by
    ext B hB
    rw [POVM.polarizedComplexMeasure_apply, ofProjValMeasure_effect]
    exact (TauCeti.ProjValMeasure.polarizedComplexMeasure_apply P ψ ξ B hB).symm
  rw [hμ, TauCeti.BoundedBorelFunction.coe_ofContinuousMap]

end ContinuousIntegral

end Basic

end QuantumProbMeasure

/-! ### Correspondence with completely positive maps on `C(X, ℂ)` -/

namespace POVM

section CPMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
private lemma simpleFunc_gram_re_nonneg (ν : POVM X H) {k : ℕ} (ξ : Fin k → H)
    (S : SimpleFunc X (Fin k → ℂ)) :
    0 ≤ RCLike.re (∑ i : Fin k, ∑ j : Fin k,
      ∫ᵛ x, star (S x i) * S x j ∂[ContinuousLinearMap.mul ℝ ℂ;
        ν.polarizedComplexMeasure (ξ i) (ξ j)]) := by
  have hind (i j : Fin k) :
      (fun x ↦ star (S x i) * S x j) =
        fun x ↦ ∑ v ∈ S.range, (S ⁻¹' {v}).indicator (fun _ ↦ star (v i) * v j) x := by
    ext x
    rw [Finset.sum_eq_single (S x)]
    · simp
    · intro v _ hv; simp [Set.indicator_of_notMem, hv.symm]
    · intro hx; exact False.elim (hx (S.mem_range_self x))
  have hterm (i j : Fin k) :
      ∫ᵛ x, star (S x i) * S x j ∂[ContinuousLinearMap.mul ℝ ℂ;
          ν.polarizedComplexMeasure (ξ i) (ξ j)] =
        ∑ v ∈ S.range, (star (v i) * v j) *
          ⟪ξ i, ν.effect (S ⁻¹' {v}) (S.measurableSet_fiber v) (ξ j)⟫_ℂ := by
    rw [hind i j, VectorMeasure.integral_finsetSum S.range fun v _ ↦
      (integrable_const _ (μ := (ν.polarizedComplexMeasure (ξ i) (ξ j)).variation)).indicator
        (S.measurableSet_fiber v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [VectorMeasure.integral_indicator_const _ (S.measurableSet_fiber v),
      ν.polarizedComplexMeasure_apply (ξ i) (ξ j) (S ⁻¹' {v}) (S.measurableSet_fiber v),
      ContinuousLinearMap.mul_apply']
  have hsum : (∑ i : Fin k, ∑ j : Fin k,
      ∫ᵛ x, star (S x i) * S x j ∂[ContinuousLinearMap.mul ℝ ℂ;
        ν.polarizedComplexMeasure (ξ i) (ξ j)]) =
      ∑ v ∈ S.range, ⟪∑ i : Fin k, v i • ξ i,
        ν.effect (S ⁻¹' {v}) (S.measurableSet_fiber v) (∑ j : Fin k, v j • ξ j)⟫_ℂ := by
    simp_rw [hterm]
    trans ∑ i : Fin k, ∑ v ∈ S.range, ∑ j : Fin k,
        (star (v i) * v j) * ⟪ξ i, ν.effect (S ⁻¹' {v}) (S.measurableSet_fiber v) (ξ j)⟫_ℂ
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [sum_inner, map_sum, inner_sum, map_smul, inner_smul_left, inner_smul_right,
        starRingEnd_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, map_sum]
  exact Finset.sum_nonneg fun v _ ↦ by
    rw [ν.inner_effect, RCLike.re_to_complex, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg

private lemma continuous_gram_re_nonneg (ν : POVM X H) {k : ℕ} (ξ : Fin k → H)
    (g : Fin k → C(X, ℂ)) :
    0 ≤ RCLike.re (∑ i : Fin k, ∑ j : Fin k,
      ∫ᵛ x, star (g i x) * g j x ∂[ContinuousLinearMap.mul ℝ ℂ;
        ν.polarizedComplexMeasure (ξ i) (ξ j)]) := by
  by_cases hemp : IsEmpty X
  · have hzero (i j : Fin k) : ν.polarizedComplexMeasure (ξ i) (ξ j) = 0 := by
      ext B _; rw [Set.eq_empty_of_isEmpty B]; simp
    simp [hzero]
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hemp
  let G : X → (Fin k → ℂ) := fun x i ↦ g i x
  have hG_cont : Continuous G := continuous_pi fun i ↦ (g i).continuous
  have hG_meas : Measurable G := hG_cont.measurable
  let s : Set (Fin k → ℂ) := Set.range G
  have hs_cpct : IsCompact s := isCompact_range hG_cont
  have h₀ : G x₀ ∈ s := ⟨x₀, rfl⟩
  let S : ℕ → SimpleFunc X (Fin k → ℂ) := fun n ↦
    SimpleFunc.approxOn G hG_meas s (G x₀) h₀ n
  have htend : TendstoUniformly (fun n ↦ ⇑(S n)) G atTop :=
    SimpleFunc.tendstoUniformly_approxOn hG_meas h₀ hs_cpct.totallyBounded
      fun x ↦ subset_closure (Set.mem_range_self x)
  have hS_bound (i : Fin k) (n : ℕ) (x : X) : ‖S n x i‖ ≤ ‖g i‖ := by
    have hmem : S n x ∈ s := SimpleFunc.approxOn_mem hG_meas h₀ n x
    obtain ⟨y, hy⟩ := hmem
    exact hy ▸ (g i).norm_coe_le_norm y
  have hterm_tend (i j : Fin k) :
      Tendsto (fun n ↦ ∫ᵛ x, star (S n x i) * S n x j ∂[ContinuousLinearMap.mul ℝ ℂ;
          ν.polarizedComplexMeasure (ξ i) (ξ j)]) atTop
        (𝓝 (∫ᵛ x, star (g i x) * g j x ∂[ContinuousLinearMap.mul ℝ ℂ;
          ν.polarizedComplexMeasure (ξ i) (ξ j)])) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖g i‖ + ‖g j‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := ε / (M * ((ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ + 1))
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 htend δ hδ] with n hn
    have hfn_int : (ν.polarizedComplexMeasure (ξ i) (ξ j)).Integrable
        (fun x ↦ star (S n x i) * S n x j) := by
      have hm : Measurable (fun x ↦ star (S n x i) * S n x j) :=
        (Complex.continuous_conj.measurable.comp ((continuous_apply i).measurable.comp
          (S n).measurable)).mul ((continuous_apply j).measurable.comp (S n).measurable)
      exact .of_bound hm.aestronglyMeasurable (‖g i‖ * ‖g j‖) (.of_forall fun x ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hS_bound i n x) (hS_bound j n x) (norm_nonneg _) (norm_nonneg _))
    have hg_int : (ν.polarizedComplexMeasure (ξ i) (ξ j)).Integrable
        (fun x ↦ star (g i x) * g j x) :=
      ((star (g i) * g j).integrable _)
    rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub hfn_int hg_int]
    have hpt (x : X) : ‖star (S n x i) * S n x j - star (g i x) * g j x‖ ≤ δ * M := by
      have hni : ‖S n x i - g i x‖ ≤ δ :=
        (norm_le_pi_norm (S n x - G x) i).trans (by rw [← dist_eq_norm, dist_comm]; exact (hn x).le)
      have hnj : ‖S n x j - g j x‖ ≤ δ :=
        (norm_le_pi_norm (S n x - G x) j).trans (by rw [← dist_eq_norm, dist_comm]; exact (hn x).le)
      have hsub : star (S n x i) * S n x j - star (g i x) * g j x =
          star (S n x i - g i x) * S n x j + star (g i x) * (S n x j - g j x) := by
        simp only [star_sub]; ring
      rw [hsub]
      have ht1 : ‖S n x i - g i x‖ * ‖S n x j‖ ≤ δ * ‖g j‖ :=
        (mul_le_mul_of_nonneg_right hni (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hS_bound j n x) hδ.le)
      have ht2 : ‖g i x‖ * ‖S n x j - g j x‖ ≤ ‖g i‖ * δ :=
        (mul_le_mul_of_nonneg_left hnj (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right ((g i).norm_coe_le_norm x) hδ.le)
      calc ‖star (S n x i - g i x) * S n x j + star (g i x) * (S n x j - g j x)‖
          ≤ ‖star (S n x i - g i x) * S n x j‖ + ‖star (g i x) * (S n x j - g j x)‖ :=
            norm_add_le _ _
        _ = ‖S n x i - g i x‖ * ‖S n x j‖ + ‖g i x‖ * ‖S n x j - g j x‖ := by
            simp only [norm_mul, norm_star]
        _ ≤ δ * ‖g j‖ + ‖g i‖ * δ := add_le_add ht1 ht2
        _ ≤ δ * M := by dsimp only [M]; nlinarith [hδ]
    have hop : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have hv : (ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ <
        (ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ + 1 := lt_add_one _
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_lt ?_
    calc (δ * M) * ‖ContinuousLinearMap.mul ℝ ℂ‖ *
          (ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ
        ≤ (δ * M) * 1 * (ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ := by
          gcongr
      _ < (δ * M) * ((ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ + 1) := by
          rw [mul_one]; exact mul_lt_mul_of_pos_left hv (mul_pos hδ hM)
      _ = ε := by
          dsimp only [δ]
          have hne :
              M * ((ν.polarizedComplexMeasure (ξ i) (ξ j)).variation.real Set.univ + 1) ≠ 0 :=
            ne_of_gt (mul_pos hM (by positivity))
          field_simp [hne]
  exact ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp
      (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hterm_tend i j))
    (Eventually.of_forall fun n ↦ simpleFunc_gram_re_nonneg ν ξ (S n))

/-- Every `POVM` defines a completely positive map `C(X, ℂ) →CP (H →L[ℂ] H)`. -/
def toCompletelyPositiveMap (ν : POVM X H) : C(X, ℂ) →CP (H →L[ℂ] H) where
  toLinearMap := ν.integralLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro T
    obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM
    have hM_sa : IsSelfAdjoint M := .of_nonneg hM
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [isSelfAdjoint_iff, star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, star_mul, star_star, mul_assoc, CStarMatrix.map_apply,
        ν.integralLinearMap_apply, CStarMatrix.map_apply, ν.integralLinearMap_apply,
        ← ν.integral_star]
      congr 2
      exact congrArg ν.integral (CStarMatrix.star_apply_of_isSelfAdjoint hM_sa (i := i) (j := j))
    · let ξ : Fin k → H := fun i ↦ T i v
      change 0 ≤ RCLike.re ⟪(∑ i : Fin k, ∑ j : Fin k,
        star (T i) * (ν.integral (M i j) * T j)) v, v⟫_ℂ
      have hinner :
          ⟪(∑ i : Fin k, ∑ j : Fin k, star (T i) * (ν.integral (M i j) * T j)) v, v⟫_ℂ =
            ∑ i : Fin k, ∑ j : Fin k, ⟪ν.integral (M i j) (ξ j), ξ i⟫_ℂ := by
        simp_rw [_root_.sum_apply, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hswap : (∑ i : Fin k, RCLike.re (∑ j : Fin k, ⟪ν.integral (M i j) (ξ j), ξ i⟫_ℂ)) =
          RCLike.re (∑ i : Fin k, ∑ j : Fin k, ⟪ξ i, ν.integral (M i j) (ξ j)⟫_ℂ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [map_sum, inner_re_symm (𝕜 := ℂ)]
      have hM_entry (i j : Fin k) : M i j = ∑ r : Fin k, star (G r i) * G r j := by
        simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using
          congrArg (fun Z : CStarMatrix (Fin k) (Fin k) C(X, ℂ) ↦ Z i j) hG
      have hterm_eq (i j : Fin k) :
          ⟪ξ i, ν.integral (M i j) (ξ j)⟫_ℂ =
            ∑ r : Fin k, ∫ᵛ x, star (G r i x) * G r j x ∂[ContinuousLinearMap.mul ℝ ℂ;
              ν.polarizedComplexMeasure (ξ i) (ξ j)] := by
        change ⟪ξ i, ν.integralLinearMap (M i j) (ξ j)⟫_ℂ = _
        rw [hM_entry i j, map_sum, sum_apply, inner_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by
          change ⟪ξ i, ν.integral (star (G r i) * G r j) (ξ j)⟫_ℂ = _
          rw [ν.inner_integral]; rfl
      have hexp :
          (∑ i : Fin k, ∑ j : Fin k, ⟪ξ i, ν.integral (M i j) (ξ j)⟫_ℂ) =
            ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
              ∫ᵛ x, star (G r i x) * G r j x ∂[ContinuousLinearMap.mul ℝ ℂ;
                ν.polarizedComplexMeasure (ξ i) (ξ j)] := by
        simp_rw [hterm_eq]
        trans ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k,
            ∫ᵛ x, star (G r i x) * G r j x ∂[ContinuousLinearMap.mul ℝ ℂ;
              ν.polarizedComplexMeasure (ξ i) (ξ j)]
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      rw [hinner, map_sum, hswap, hexp, map_sum]
      exact Finset.sum_nonneg fun r _ ↦ continuous_gram_re_nonneg ν ξ (fun i ↦ G r i)

@[simp] theorem toCompletelyPositiveMap_apply (ν : POVM X H) (f : C(X, ℂ)) :
    ν.toCompletelyPositiveMap f = ν.integral f := rfl

end CPMap

end POVM

namespace QuantumProbMeasure

section UnitalCP

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem toCompletelyPositiveMap_one (ν : QuantumProbMeasure X H) :
    ν.toPOVM.toCompletelyPositiveMap 1 = 1 := by
  simp [POVM.toCompletelyPositiveMap_apply]; rfl

/-- **Naimark–Stinespring correspondence**: construct a `QuantumProbMeasure` representing a unital
completely positive map `φ : C(X, ℂ) →CP (H →L[ℂ] H)`. -/
def ofUnitalCP [T2Space X] [BorelSpace X] (φ : C(X, ℂ) →CP (H →L[ℂ] H)) (h1 : φ 1 = 1) :
    QuantumProbMeasure X H :=
  (ofProjValMeasure (TauCeti.ProjValMeasure.ofRepresentation φ.stinespringRep)).compressIsometry
    φ.stinespringOp (φ.isometry_stinespringOp_iff.2 h1)

@[simp]
theorem integral_ofUnitalCP [T2Space X] [BorelSpace X] (φ : C(X, ℂ) →CP (H →L[ℂ] H))
    (h1 : φ 1 = 1) (f : C(X, ℂ)) : (ofUnitalCP φ h1).integral f = φ f := by
  unfold ofUnitalCP
  rw [compressIsometry_toPOVM, POVM.integral_compress, integral_ofProjValMeasure,
    TauCeti.ProjValMeasure.integral_ofRepresentation_ofContinuousMap]
  exact φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp f

end UnitalCP

end QuantumProbMeasure

/-! #### Finite-dimensional specialization to `CStarMatrix m m ℂ` -/

namespace POVM

section MatrixSpecialization

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Matrix-valued continuous-function integral of a `POVM` on `EuclideanSpace ℂ m`. -/
def cstarIntegral (ν : POVM X (EuclideanSpace ℂ m)) (f : C(X, ℂ)) : CStarMatrix m m ℂ :=
  CStarMatrix.ofEuclideanCLM (ν.integral f)

theorem cstarIntegral_def (ν : POVM X (EuclideanSpace ℂ m)) (f : C(X, ℂ)) :
    ν.cstarIntegral f = CStarMatrix.ofEuclideanCLM (ν.integral f) := rfl

theorem cstarIntegral_apply_entry (ν : POVM X (EuclideanSpace ℂ m)) (f : C(X, ℂ)) (i j : m) :
    ν.cstarIntegral f i j =
      ⟪EuclideanSpace.single i (1 : ℂ), ν.integral f (EuclideanSpace.single j 1)⟫_ℂ :=
  CStarMatrix.ofEuclideanCLM_apply_entry (ν.integral f) i j

/-- Completely positive map `C(X, ℂ) →CP CStarMatrix m m ℂ` induced by a `POVM`. -/
def cstarToCompletelyPositiveMap (ν : POVM X (EuclideanSpace ℂ m)) :
    C(X, ℂ) →CP CStarMatrix m m ℂ where
  toLinearMap :=
    (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).symm.toAlgEquiv.toLinearMap.comp
      ν.toCompletelyPositiveMap.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map ((CStarMatrix.toEuclideanCLMStarAlgEquiv
        (m := m)).symm.toAlgEquiv.toLinearMap.comp ν.toCompletelyPositiveMap.toLinearMap) =
        (M.map ν.toCompletelyPositiveMap.toLinearMap).map
          (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).symm.toAlgEquiv.toLinearMap := by
      ext i j; rfl
    rw [hmap]
    exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).symm
      k _ (ν.toCompletelyPositiveMap.map_cstarMatrix_nonneg' k M hM)

@[simp] theorem cstarToCompletelyPositiveMap_apply (ν : POVM X (EuclideanSpace ℂ m))
    (f : C(X, ℂ)) : ν.cstarToCompletelyPositiveMap f = ν.cstarIntegral f := rfl

end MatrixSpecialization

end POVM

namespace QuantumProbMeasure

section MatrixSpecialization

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem cstarToCompletelyPositiveMap_one (ν : QuantumProbMeasure X (EuclideanSpace ℂ m)) :
    ν.toPOVM.cstarToCompletelyPositiveMap 1 = 1 := by
  rw [POVM.cstarToCompletelyPositiveMap_apply, POVM.cstarIntegral, integral_one]
  change CStarMatrix.ofEuclideanCLM 1 = 1
  rw [CStarMatrix.ofEuclideanCLM_def, map_one]

/-- Recover a `QuantumProbMeasure` on `EuclideanSpace ℂ m` from a unital CP map
`φ : C(X, ℂ) →CP CStarMatrix m m ℂ`. -/
def ofUnitalCPCStarMatrix [T2Space X] [BorelSpace X]
    (φ : C(X, ℂ) →CP CStarMatrix m m ℂ) (h1 : φ 1 = 1) :
    QuantumProbMeasure X (EuclideanSpace ℂ m) :=
  ofUnitalCP
    { toLinearMap := (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).toAlgEquiv.toLinearMap.comp
        φ.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hmap : M.map ((CStarMatrix.toEuclideanCLMStarAlgEquiv
            (m := m)).toAlgEquiv.toLinearMap.comp φ.toLinearMap) =
            (M.map φ.toLinearMap).map
              (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).toAlgEquiv.toLinearMap := by
          ext i j; rfl
        rw [hmap]
        exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
          (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)) k _ (φ.map_cstarMatrix_nonneg' k M hM) }
    (by change CStarMatrix.toEuclideanCLMStarAlgEquiv (φ 1) = 1; rw [h1, map_one])

@[simp]
theorem cstarIntegral_ofUnitalCPCStarMatrix [T2Space X] [BorelSpace X]
    (φ : C(X, ℂ) →CP CStarMatrix m m ℂ) (h1 : φ 1 = 1) (f : C(X, ℂ)) :
    (ofUnitalCPCStarMatrix φ h1).cstarIntegral f = φ f := by
  unfold ofUnitalCPCStarMatrix POVM.cstarIntegral
  change CStarMatrix.ofEuclideanCLM ((ofUnitalCP _ _).integral f) = φ f
  rw [integral_ofUnitalCP]
  change (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := m)).symm
    (CStarMatrix.toEuclideanCLMStarAlgEquiv (φ f)) = φ f
  exact StarAlgEquiv.symm_apply_apply _ _

end MatrixSpecialization

end QuantumProbMeasure

end MeasureTheory
