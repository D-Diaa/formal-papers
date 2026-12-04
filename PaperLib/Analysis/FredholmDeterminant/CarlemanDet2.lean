module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Carleman Regularized Determinant $\det_2(I + A)$ for Hilbert–Schmidt Operators

This module defines and develops the Carleman (second regularized) determinant
$\det_2(I + A) = \det((I + A) e^{-A})$ for Hilbert–Schmidt endomorphisms $A : H \to_L H$ on a
complete complex Hilbert space `H`, establishes the trace-class bridge identity
$\det_2(I + A) = \det(I + A) e^{-\mathrm{tr}(A)}$, and proves the Hilbert–Schmidt Lipschitz
perturbation bound and continuity theorem.

## Main declarations

- `ContinuousLinearMap.carlemanRemainder`, `ContinuousLinearMap.carlemanRemainder_def`,
  `ContinuousLinearMap.carlemanRemainder_zero`,
  `ContinuousLinearMap.carlemanRemainder_nuclearENorm_lt_top`,
  `ContinuousLinearMap.carlemanRemainder_nuclearENorm_toReal_le`: the trace-class remainder
  $(1 + A) \circ_L \exp(-A) - 1$, its trace-class finiteness via quadratic factorization
  $(-1 + (1 + A) \circ_L \varphi_2(-A)) \circ_L A \circ_L A$, and nuclear-norm bound.
- `ContinuousLinearMap.carlemanDet`, `ContinuousLinearMap.carlemanDet_def`,
  `ContinuousLinearMap.carlemanDet_eq_fredholmDet_of_isHilbertSchmidt`,
  `ContinuousLinearMap.carlemanDet_of_not_isHilbertSchmidt`,
  `ContinuousLinearMap.carlemanDet_zero`: the Carleman determinant $\det_2(I + A)$, totalized to
  `0` outside `ContinuousLinearMap.IsHilbertSchmidt`.
- `ContinuousLinearMap.exists_finiteRank_tendsto_hilbertSchmidtNorm`: density of finite-rank
  operators in the Hilbert–Schmidt norm.
- `ContinuousLinearMap.carlemanDet_eq_fredholmDet_mul_exp`: bridge identity
  $\det_2(I + A) = \det(I + A) \exp(-\mathrm{tr}(A))$ for trace-class `A`.
- `ContinuousLinearMap.norm_carlemanDet_sub_le`,
  `ContinuousLinearMap.tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm`: Hilbert–Schmidt local
  Lipschitz perturbation estimate and convergence theorem.

Finite-basis Galerkin matrix convergence, the sharp quadratic exponential bound
$\|\det_2(I + A)\| \le \exp(\frac{1}{2}\|A\|_{\mathrm{HS}}^2)$, Carleman multiplicativity,
invertibility, adjoint and unitary symmetries, and infinite-dimensional non-trace-class
$\ell^2(\mathbb{N}, \mathbb{C})$ witnesses are established in
`PaperLib.Analysis.FredholmDeterminant.CarlemanSpectral`.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder

namespace ContinuousLinearMap

/-! ### Private Helpers -/

section PrivateHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_le_hs [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ‖A‖ ≤ A.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  exact A.norm_le_hilbertSchmidtNorm b (hA.hilbertSchmidtEnergy_ne_top b)

private lemma mul_eq_comp (A B : H →L[ℂ] H) : A * B = A ∘L B := rfl

private lemma pow_eq_comp_pow (A : H →L[ℂ] H) (n : ℕ) :
    A ^ (n + 1) = A ∘L A ^ n := pow_succ' A n

private lemma nuc_add_toReal_le [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A + B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [← ENNReal.toReal_add hA.ne hB.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.ne, hB.ne⟩) (nuclearENorm_add_le A B)

private lemma nuc_add_lt [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)

private lemma nuc_sub_lt [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuc_add_lt hA (by simpa [nuclearENorm_neg] using hB)

private lemma nuc_comp_left_le (B A : H →L[ℂ] H) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm := by
  have hid : ‖ContinuousLinearMap.id ℂ H‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (B ∘L A).nuclearENorm = (B ∘L A ∘L ContinuousLinearMap.id ℂ H).nuclearENorm := rfl
    _ ≤ ‖B‖ₑ * A.nuclearENorm * ‖ContinuousLinearMap.id ℂ H‖ₑ :=
      nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H)
    _ ≤ ‖B‖ₑ * A.nuclearENorm * 1 := mul_le_mul' le_rfl hid
    _ = ‖B‖ₑ * A.nuclearENorm := mul_one _

private lemma nuc_comp_right_le (A B : H →L[ℂ] H) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id ℂ H‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (A ∘L B).nuclearENorm = (ContinuousLinearMap.id ℂ H ∘L A ∘L B).nuclearENorm := rfl
    _ ≤ ‖ContinuousLinearMap.id ℂ H‖ₑ * A.nuclearENorm * ‖B‖ₑ :=
      nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H) A B
    _ ≤ 1 * A.nuclearENorm * ‖B‖ₑ := mul_le_mul' (mul_le_mul' hid le_rfl) le_rfl
    _ = A.nuclearENorm * ‖B‖ₑ := by rw [one_mul]

private lemma nuc_comp_left_toReal (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) :
    (B ∘L A).nuclearENorm.toReal ≤ ‖B‖ * A.nuclearENorm.toReal := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hA.ne) (nuc_comp_left_le B A)
  rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto

private lemma nuc_comp_right_toReal {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (B : H →L[ℂ] H) :
    (A ∘L B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal * ‖B‖ := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hA.ne eNorm_ne_top) (nuc_comp_right_le A B)
  rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto

private lemma hs_comp_toReal [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).nuclearENorm.toReal ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA.nuclearENorm_comp_le_ofReal hB)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)))

private lemma nuc_pow_succ_lt {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (n : ℕ) : (A ^ (n + 1)).nuclearENorm < ∞ := by
  induction n with
  | zero => simpa using hA
  | succ k ih =>
    rw [pow_eq_comp_pow]
    exact (nuc_comp_left_le A (A ^ (k + 1))).trans_lt (ENNReal.mul_lt_top eNorm_lt_top ih)

private lemma mem_traceClass_of_lt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma hs_of_nuc_lt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) : A.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, -, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_traceClass_of_lt hA)
  exact hS₁.comp_left (adjoint S₂)

private lemma nuc_lt_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _
  rw [Module.finrank_eq_rank]

private lemma finiteDimensional_range_of_le {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

private lemma hs_norm_comp_left_le [CompleteSpace H] (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    (B ∘L A).hilbertSchmidtNorm ≤ ‖B‖ * A.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hle := hilbertSchmidtNorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H) b
    (hA.hilbertSchmidtEnergy_ne_top b)
  have hid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hle.trans ((mul_le_mul_of_nonneg_left hid
    (mul_nonneg (norm_nonneg B) (hilbertSchmidtNorm_nonneg A))).trans_eq (mul_one _))

private lemma exp_sub_one_eq_neg_comp_phi [CompleteSpace H] (A : H →L[ℂ] H) :
    NormedSpace.exp (-A) - 1 = -(A ∘L NumericalAnalysis.phiSeries 1 (-A)) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have htail : NormedSpace.expTail (1 : ℕ) (-A) = NormedSpace.exp (-A) - 1 := by
    rw [NormedSpace.expTail_succ_of_algebra ℂ 0 (-A), NormedSpace.expTail_zero]
    simp
  rw [← htail, NormedSpace.expTail_eq_pow_mul_phiSeries, pow_one, mul_eq_comp, neg_comp]

private lemma carlemanRemainder_eq_factor [CompleteSpace H] (A : H →L[ℂ] H) :
    (1 + A) ∘L NormedSpace.exp (-A) - 1 =
      ((-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)) ∘L A) ∘L A := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have h1 : NormedSpace.expTail (1 : ℕ) (-A) = NormedSpace.exp (-A) - 1 := by
    rw [NormedSpace.expTail_succ_of_algebra ℂ 0 (-A), NormedSpace.expTail_zero]; simp
  have h2 : NormedSpace.expTail (2 : ℕ) (-A) = NormedSpace.exp (-A) - (1 - A) := by
    rw [NormedSpace.expTail_succ_of_algebra ℂ 1 (-A), h1]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
    abel
  have hexp : NormedSpace.exp (-A) =
      (1 - A) + (NumericalAnalysis.phiSeries 2 (-A) ∘L A) ∘L A := by
    have hfac := NormedSpace.expTail_eq_phiSeries_mul_pow (2 : ℕ) (-A)
    rw [h2, sub_eq_iff_eq_add] at hfac
    rw [hfac, add_comm, sq, neg_mul_neg, mul_eq_comp, mul_eq_comp, comp_assoc]
  rw [hexp]
  ext x
  simp [add_apply, sub_apply, comp_apply]
  abel

private lemma pow_sub_pow_eq_sum (X Y : H →L[ℂ] H) (m : ℕ) :
    X ^ m - Y ^ m =
      ∑ j ∈ Finset.range m, ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - 1 - j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hcomp1 : ((Y ^ m) ∘L (X - Y)) ∘L (1 : H →L[ℂ] H) = (Y ^ m) ∘L (X - Y) := rfl
    rw [hcomp1]
    have hsum_r : (∑ j ∈ Finset.range m, ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - 1 - j))) ∘L X =
        ∑ j ∈ Finset.range m, ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j)) := by
      ext v
      simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.1 hj
      have hpow : (X ^ (m - 1 - j)) (X v) = (X ^ (m - j)) v := by
        rw [← comp_apply, ← mul_eq_comp, ← pow_succ, show m - 1 - j + 1 = m - j by omega]
      rw [hpow]
    rw [← hsum_r, ← ih]
    ext v
    rw [pow_succ, pow_succ]
    simp [mul_eq_comp, sub_apply, comp_apply]

private lemma norm_le_tsum_of_hasSum_le {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {s : E} (hf : HasSum f s) {g : ℕ → ℝ} (hg : Summable g)
    (hle : ∀ k : ℕ, ‖f k‖ ≤ g k) {R : ℝ} (hsum : (∑' k : ℕ, g k) = R) :
    ‖s‖ ≤ R := by
  have hnorm_sum : Summable (fun k ↦ ‖f k‖) := hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ((hf.tsum_eq ▸ norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum hle hg)).trans_eq hsum

end PrivateHelpers

/-! ### Carleman Remainder and Trace-Class Factorization -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Carleman trace-class remainder** associated with `A : H →L[ℂ] H`, defined by
`(1 + A) ∘L NormedSpace.exp (-A) - 1`. Whenever `A` is Hilbert–Schmidt, this remainder factors
through `A ∘L A` and is trace-class. -/
noncomputable def carlemanRemainder (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 + A) ∘L NormedSpace.exp (-A) - 1

/-- Definitional expansion of `ContinuousLinearMap.carlemanRemainder`. -/
theorem carlemanRemainder_def (A : H →L[ℂ] H) :
    A.carlemanRemainder = (1 + A) ∘L NormedSpace.exp (-A) - 1 := by
  unfold carlemanRemainder; rfl

/-- At `0`, the Carleman remainder vanishes. -/
@[simp, grind =]
theorem carlemanRemainder_zero : (0 : H →L[ℂ] H).carlemanRemainder = 0 := by
  rw [carlemanRemainder_def, neg_zero, NormedSpace.exp_zero, add_zero]
  ext x; simp

/-- **Remainder trace-class property.** For every Hilbert–Schmidt operator `A : H →L[ℂ] H` on a
complete complex Hilbert space, `A.carlemanRemainder` has finite nuclear gauge. -/
theorem carlemanRemainder_nuclearENorm_lt_top [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) : A.carlemanRemainder.nuclearENorm < ∞ := by
  rw [carlemanRemainder_def, carlemanRemainder_eq_factor]
  exact (hA.comp_left (-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A))).nuclearENorm_comp_lt_top
    hA

/-- **Quantitative nuclear-norm bound for the Carleman remainder.** For every Hilbert–Schmidt
operator `A : H →L[ℂ] H`,
`A.carlemanRemainder.nuclearENorm.toReal ≤ ‖-1 + (1 + A) ∘L phiSeries 2 (-A)‖ * ‖A‖_HS ^ 2`. -/
theorem carlemanRemainder_nuclearENorm_toReal_le [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    A.carlemanRemainder.nuclearENorm.toReal ≤
      ‖-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖ * A.hilbertSchmidtNorm ^ 2 := by
  rw [carlemanRemainder_def, carlemanRemainder_eq_factor]
  have h1 := hs_comp_toReal (hA.comp_left (-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A))) hA
  have h2 := hs_norm_comp_left_le (-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)) hA
  calc (((-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)) ∘L A) ∘L A).nuclearENorm.toReal
      ≤ ((-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)) ∘L A).hilbertSchmidtNorm *
          A.hilbertSchmidtNorm := h1
    _ ≤ (‖-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖ * A.hilbertSchmidtNorm) *
          A.hilbertSchmidtNorm :=
        mul_le_mul_of_nonneg_right h2 (hilbertSchmidtNorm_nonneg _)
    _ = ‖-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖ * A.hilbertSchmidtNorm ^ 2 := by
        ring

/-- **Carleman (second regularized) determinant** $\det_2(I + A)$ for `A : H →L[ℂ] H`, defined
for Hilbert–Schmidt operators as `A.carlemanRemainder.fredholmDet` and totalized to `0` when
`¬ A.IsHilbertSchmidt`. -/
noncomputable def carlemanDet [CompleteSpace H] (A : H →L[ℂ] H) : ℂ := by
  classical
  exact if A.IsHilbertSchmidt then A.carlemanRemainder.fredholmDet else 0

/-- Definitional characterization of `ContinuousLinearMap.carlemanDet`. -/
theorem carlemanDet_def [CompleteSpace H] (A : H →L[ℂ] H) :
    A.carlemanDet = by
      classical
      exact if A.IsHilbertSchmidt then A.carlemanRemainder.fredholmDet else 0 := by
  unfold carlemanDet; rfl

/-- On Hilbert–Schmidt operators, `A.carlemanDet` equals `A.carlemanRemainder.fredholmDet`. -/
theorem carlemanDet_eq_fredholmDet_of_isHilbertSchmidt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    A.carlemanDet = A.carlemanRemainder.fredholmDet := by
  classical
  rw [carlemanDet_def, ite_eq_left hA]

/-- Totalized-value guard: `A.carlemanDet = 0` whenever `¬ A.IsHilbertSchmidt`. -/
theorem carlemanDet_of_not_isHilbertSchmidt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ¬ A.IsHilbertSchmidt) :
    A.carlemanDet = 0 := by
  classical
  unfold carlemanDet
  by_cases h : A.IsHilbertSchmidt
  · exact absurd h hA
  · rw [ite_eq_right h]

/-- The Carleman determinant of the zero operator equals `1`. -/
@[simp, grind =]
theorem carlemanDet_zero [CompleteSpace H] : (0 : H →L[ℂ] H).carlemanDet = 1 := by
  classical
  unfold carlemanDet
  rw [ite_eq_left isHilbertSchmidt_zero, carlemanRemainder_zero, fredholmDet_zero]

end Definitions

/-! ### Finite-Rank Density in Hilbert–Schmidt Norm and Trace-Class Bridge -/

section BridgeAndDensity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Density of finite-rank operators in the Hilbert–Schmidt norm.** Every Hilbert–Schmidt
operator `A : H →L[ℂ] H` is the Hilbert–Schmidt-norm limit of a sequence of finite-rank operators
`F n`. -/
theorem exists_finiteRank_tendsto_hilbertSchmidtNorm {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ∃ F : ℕ → (H →L[ℂ] H),
      (∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap)) ∧
      Tendsto (fun n ↦ (F n - A).hilbertSchmidtNorm) atTop (𝓝 0) := by
  classical
  let ι := (exists_hilbertBasis ℂ H).choose
  let b : HilbertBasis ι ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ ∑ i ∈ S, rankOne ℂ (b i) (b i)
  have hsq : Summable (fun i : ι ↦ ‖A (b i)‖ ^ 2) := hA.summable_norm_sq_apply b
  have htail_eq (S : Finset ι) :
      (A ∘L P S - A).hilbertSchmidtNorm = √((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ S, ‖A (b i)‖ ^ 2) := by
    have hnorm_i (i : ι) :
        ‖(A ∘L P S - A) (b i)‖ ^ 2 = if i ∈ S then 0 else ‖A (b i)‖ ^ 2 := by
      have hPb : P S (b i) = if i ∈ S then b i else 0 := by
        simp only [P, FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single i]
          · simp [hi, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
          · intro j _ hji; simp [b.orthonormal.2 hji]
          · intro hni; exact (hni hi).elim
        · rw [ite_eq_right hi]
          exact Finset.sum_eq_zero fun j hj ↦ by
            simp [b.orthonormal.2 (ne_of_mem_of_not_mem hj hi)]
      by_cases hi : i ∈ S <;> simp [sub_apply, comp_apply, hPb, hi]
    have hsub_hs : (A ∘L P S - A).IsHilbertSchmidt := (hA.comp_right (P S)).sub hA
    have h1 := (hsub_hs.tsum_norm_sq_apply b).symm
    simp_rw [hnorm_i] at h1
    have hsum_ite : Summable (fun i : ι ↦ if i ∈ S then (0 : ℝ) else ‖A (b i)‖ ^ 2) :=
      hsq.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> linarith [sq_nonneg ‖A (b i)‖])
    have hhs_fin : HasSum (fun i : ι ↦ if i ∈ S then ‖A (b i)‖ ^ 2 else 0)
        (∑ i ∈ S, ‖A (b i)‖ ^ 2) := by
      have hhs : HasSum (fun i : ι ↦ if i ∈ S then ‖A (b i)‖ ^ 2 else 0)
          (∑ i ∈ S, if i ∈ S then ‖A (b i)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at hhs
    have hadd : HasSum (fun i : ι ↦ ‖A (b i)‖ ^ 2)
        ((∑' i : ι, if i ∈ S then (0 : ℝ) else ‖A (b i)‖ ^ 2) + ∑ i ∈ S, ‖A (b i)‖ ^ 2) :=
      (hsum_ite.hasSum.add hhs_fin).congr_fun fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
    have hts : (∑' i : ι, if i ∈ S then (0 : ℝ) else ‖A (b i)‖ ^ 2) =
        (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ S, ‖A (b i)‖ ^ 2 := by linarith [hadd.unique hsq.hasSum]
    rw [hts] at h1
    rw [← h1, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
  have hlim_tail :
      Tendsto (fun S : Finset ι ↦ √((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ S, ‖A (b i)‖ ^ 2))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun S : Finset ι ↦ (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ S, ‖A (b i)‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' i, ‖A (b i)‖ ^ 2)).sub hsq.hasSum
      rwa [sub_self] at hsub
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp h0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  have hex (n : ℕ) : ∃ S : Finset ι, (A ∘L P S - A).hilbertSchmidtNorm < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨S, hS⟩ := ((hlim_tail.congr fun S ↦ (htail_eq S).symm).eventually
      (gt_mem_nhds (by positivity : 0 < ((n : ℝ) + 1)⁻¹))).exists
    exact ⟨S, hS⟩
  choose S hS using hex
  refine ⟨fun n ↦ A ∘L P (S n), fun n ↦ ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (A '' (b '' (S n : Set ι)))) :=
      FiniteDimensional.span_of_finite ℂ (((S n).finite_toSet.image b).image A)
    refine finiteDimensional_range_of_le (W := Submodule.span ℂ (A '' (b '' (S n : Set ι)))) ?_
    rintro _ ⟨x, rfl⟩
    simp only [coe_coe, comp_apply, P, FunLike.coe_sum, Finset.sum_apply, rankOne_apply,
      map_sum, map_smul]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, ⟨i, hi, rfl⟩, rfl⟩)
  · exact squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun n ↦ (hS n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div])

private lemma exp_neg_sub_one_nuc_lt {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    (NormedSpace.exp (-A) - 1).nuclearENorm < ∞ := by
  rw [exp_sub_one_eq_neg_comp_phi, nuclearENorm_neg]
  exact (nuc_comp_right_le A (NumericalAnalysis.phiSeries 1 (-A))).trans_lt
    (ENNReal.mul_lt_top hA eNorm_lt_top)

private lemma exp_neg_sub_one_nuc_sub_le {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    ((NormedSpace.exp (-A) - 1) - (NormedSpace.exp (-B) - 1)).nuclearENorm.toReal ≤
      Real.exp (max ‖A‖ ‖B‖) * (A - B).nuclearENorm.toReal := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let X := -A; let Y := -B
  let M : ℝ := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hXM : ‖X‖ ≤ M := by rw [norm_neg]; exact le_max_left _ _
  have hYM : ‖Y‖ ≤ M := by rw [norm_neg]; exact le_max_right _ _
  have hX_nuc : X.nuclearENorm < ∞ := by simpa [X, nuclearENorm_neg] using hA
  have hY_nuc : Y.nuclearENorm < ∞ := by simpa [Y, nuclearENorm_neg] using hB
  have hXY_nuc : (X - Y).nuclearENorm < ∞ := by
    rw [show X - Y = -(A - B) by ext x; simp [X, Y]; abel, nuclearENorm_neg]
    exact nuc_sub_lt hA hB
  have hXY_eq : (X - Y).nuclearENorm.toReal = (A - B).nuclearENorm.toReal := by
    rw [show X - Y = -(A - B) by ext x; simp [X, Y]; abel, nuclearENorm_neg]
  have hpow_nuc (k : ℕ) :
      ((((k + 1).factorial : ℝ)⁻¹ : ℂ) • (X ^ (k + 1) - Y ^ (k + 1))).nuclearENorm.toReal ≤
        (M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal := by
    have htele : X ^ (k + 1) - Y ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 1), ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j)) := by
      simpa only [Nat.add_sub_cancel] using pow_sub_pow_eq_sum X Y (k + 1)
    have hterm_lt (j : ℕ) : (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm < ∞ :=
      (nuc_comp_right_le _ _).trans_lt (ENNReal.mul_lt_top
        ((nuc_comp_left_le _ _).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hXY_nuc)) eNorm_lt_top)
    have hsum_le : (X ^ (k + 1) - Y ^ (k + 1)).nuclearENorm ≤
        ∑ j ∈ Finset.range (k + 1), (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm := by
      rw [htele]; exact nuclearENorm_sum_le _ _
    have hsum_lt : (∑ j ∈ Finset.range (k + 1),
        (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm) < ∞ :=
      ENNReal.sum_lt_top.2 fun j _ ↦ hterm_lt j
    have hsum_to : (X ^ (k + 1) - Y ^ (k + 1)).nuclearENorm.toReal ≤
        ∑ j ∈ Finset.range (k + 1),
          (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm.toReal := by
      rw [← ENNReal.toReal_sum fun j _ ↦ (hterm_lt j).ne]
      exact ENNReal.toReal_mono hsum_lt.ne hsum_le
    have hterm_bound (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm.toReal ≤
          M ^ k * (A - B).nuclearENorm.toReal := by
      have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 := nuc_comp_right_toReal
        ((nuc_comp_left_le (Y ^ j) (X - Y)).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hXY_nuc))
        (X ^ (k - j))
      have h2 := nuc_comp_left_toReal (Y ^ j) hXY_nuc
      have hy_or_1 : ‖Y ^ j‖ ≤ M ^ j := by
        rcases j with _ | j
        · exact norm_id_le
        · exact (norm_pow_le' Y (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hYM _)
      have hx_or_1 : ‖X ^ (k - j)‖ ≤ M ^ (k - j) := by
        rcases hkj : k - j with _ | m
        · exact norm_id_le
        · exact (norm_pow_le' X (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hXM _)
      have hmul : ‖Y ^ j‖ * (X - Y).nuclearENorm.toReal * ‖X ^ (k - j)‖ ≤
          M ^ k * (A - B).nuclearENorm.toReal := by
        calc ‖Y ^ j‖ * (X - Y).nuclearENorm.toReal * ‖X ^ (k - j)‖
            ≤ M ^ j * (A - B).nuclearENorm.toReal * M ^ (k - j) := by
              rw [← hXY_eq]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hy_or_1 ENNReal.toReal_nonneg)
                hx_or_1 (norm_nonneg _) (mul_nonneg (pow_nonneg hM j) ENNReal.toReal_nonneg)
          _ = M ^ (j + (k - j)) * (A - B).nuclearENorm.toReal := by rw [pow_add]; ring
          _ = M ^ k * (A - B).nuclearENorm.toReal := by rw [Nat.add_sub_of_le hj_le]
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans hmul)
    have hdiff_to : (X ^ (k + 1) - Y ^ (k + 1)).nuclearENorm.toReal ≤
        ((k + 1 : ℕ) : ℝ) * (M ^ k * (A - B).nuclearENorm.toReal) := by
      calc (X ^ (k + 1) - Y ^ (k + 1)).nuclearENorm.toReal
          ≤ ∑ j ∈ Finset.range (k + 1),
              (((Y ^ j) ∘L (X - Y)) ∘L (X ^ (k - j))).nuclearENorm.toReal := hsum_to
        _ ≤ ∑ _j ∈ Finset.range (k + 1), M ^ k * (A - B).nuclearENorm.toReal :=
            Finset.sum_le_sum hterm_bound
        _ = ((k + 1 : ℕ) : ℝ) * (M ^ k * (A - B).nuclearENorm.toReal) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)]
    have hnorm_fac : ‖((((k + 1).factorial : ℝ)⁻¹) : ℂ)‖ = ((k + 1).factorial : ℝ)⁻¹ := by
      norm_num
    rw [hnorm_fac]
    calc (((k + 1).factorial : ℝ)⁻¹) * (X ^ (k + 1) - Y ^ (k + 1)).nuclearENorm.toReal
        ≤ (((k + 1).factorial : ℝ)⁻¹) *
            (((k + 1 : ℕ) : ℝ) * (M ^ k * (A - B).nuclearENorm.toReal)) :=
          mul_le_mul_of_nonneg_left hdiff_to (by positivity)
      _ = (M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
          field_simp [hk1]
  have hhasX := NormedSpace.hasSum_expTail 1 X
  have hhasY := NormedSpace.hasSum_expTail 1 Y
  have hterm_eq (k : ℕ) (Z : H →L[ℂ] H) :
      (((k + 1).factorial : ℝ)⁻¹ : ℂ) • Z ^ (k + 1) =
        (((k + 1).factorial : ℚ)⁻¹) • Z ^ (k + 1) := by
    rw [← inv_natCast_smul_eq ℂ ℚ ((k + 1).factorial) (Z ^ (k + 1))]
    rfl
  have hsub_hasSum : HasSum
      (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ : ℂ) • (X ^ (k + 1) - Y ^ (k + 1)))
      ((NormedSpace.exp (-A) - 1) - (NormedSpace.exp (-B) - 1)) := by
    have heqX : NormedSpace.expTail (1 : ℕ) X = NormedSpace.exp (-A) - 1 := by
      rw [NormedSpace.expTail_succ_of_algebra ℂ 0 X, NormedSpace.expTail_zero]; simp [X]
    have heqY : NormedSpace.expTail (1 : ℕ) Y = NormedSpace.exp (-B) - 1 := by
      rw [NormedSpace.expTail_succ_of_algebra ℂ 0 Y, NormedSpace.expTail_zero]; simp [Y]
    have hX' := hhasX.congr_fun fun k ↦ hterm_eq k X
    have hY' := hhasY.congr_fun fun k ↦ hterm_eq k Y
    rw [heqX] at hX'; rw [heqY] at hY'
    exact (hX'.sub hY').congr_fun fun k ↦ smul_sub _ _ _
  have hdiff_le := nuclearENorm_le_tsum_of_hasSum hsub_hasSum
  have hs_maj : Summable (fun k : ℕ ↦ (M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal) :=
    (Real.summable_pow_div_factorial M).mul_right _
  have htsum_maj : (∑' k : ℕ, (M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal) =
      Real.exp M * (A - B).nuclearENorm.toReal := by
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hnuc_maj :
      (fun k : ℕ ↦
        ((((k + 1).factorial : ℝ)⁻¹ : ℂ) • (X ^ (k + 1) - Y ^ (k + 1))).nuclearENorm) ≤
      fun k : ℕ ↦ ENNReal.ofReal ((M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal) := by
    intro k
    change ((((k + 1).factorial : ℝ)⁻¹ : ℂ) • (X ^ (k + 1) - Y ^ (k + 1))).nuclearENorm ≤ _
    have hlt :
        ((((k + 1).factorial : ℝ)⁻¹ : ℂ) • (X ^ (k + 1) - Y ^ (k + 1))).nuclearENorm < ∞ := by
      rw [nuclearENorm_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top
        (nuc_sub_lt (nuc_pow_succ_lt hX_nuc k) (nuc_pow_succ_lt hY_nuc k))
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal (hpow_nuc k)
  calc ((NormedSpace.exp (-A) - 1) - (NormedSpace.exp (-B) - 1)).nuclearENorm.toReal
      ≤ (∑' k : ℕ, ((((k + 1).factorial : ℝ)⁻¹ : ℂ) •
            (X ^ (k + 1) - Y ^ (k + 1))).nuclearENorm).toReal :=
        ENNReal.toReal_mono (by
          have hfin_maj : (∑' k : ℕ, ENNReal.ofReal
              ((M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal)) < ∞ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_maj]
            exact ENNReal.ofReal_lt_top
          exact ((tsum_le_tsum hnuc_maj).trans_lt hfin_maj).ne)
          hdiff_le
    _ ≤ (∑' k : ℕ, ENNReal.ofReal
          ((M ^ k / (k.factorial : ℝ)) * (A - B).nuclearENorm.toReal)).toReal :=
        ENNReal.toReal_mono (by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_maj]
          exact ENNReal.ofReal_ne_top) (tsum_le_tsum hnuc_maj)
    _ = Real.exp M * (A - B).nuclearENorm.toReal := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_maj,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity), htsum_maj]

private lemma exp_neg_sub_one_fredholmDet_eq_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    (NormedSpace.exp (-F) - 1).fredholmDet = Complex.exp (-F.operatorTrace) := by
  classical
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let W : Submodule ℂ H := LinearMap.range F.toLinearMap
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have hrange : LinearMap.range (NormedSpace.exp (-F) - 1).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    rw [coe_coe, exp_sub_one_eq_neg_comp_phi]
    change -((F ∘L NumericalAnalysis.phiSeries 1 (-F)) x) ∈ W
    exact W.neg_mem ⟨NumericalAnalysis.phiSeries 1 (-F) x, rfl⟩
  rw [fredholmDet_eq_det_restrict hrange]
  let bW := stdOrthonormalBasis ℂ W
  let T : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
  let M : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    LinearMap.toMatrix bW.toBasis bW.toBasis T
  have hM_trace : M.trace = F.operatorTrace := by
    have hF_sum : F = ∑ i, rankOne ℂ (bW i : H) (adjoint F (bW i : H)) := by
      ext x
      have hFPW : W.starProjection (F x) = F x :=
        Submodule.starProjection_eq_self_iff.2 ⟨x, rfl⟩
      rw [← hFPW, bW.starProjection_eq_sum_rankOne]
      simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply, adjoint_inner_left]
    have htrF : F.operatorTrace = ∑ i, ⟪(bW i : H), F (bW i : H)⟫_ℂ := by
      conv_lhs => rw [hF_sum]
      have hmem (i : Fin (Module.finrank ℂ W)) :=
        rankOne_mem_traceClass (𝕜 := ℂ) (bW i : H) (adjoint F (bW i : H))
      have hsum_tr : ∀ s : Finset (Fin (Module.finrank ℂ W)),
          (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))).operatorTrace =
            ∑ i ∈ s, ⟪(bW i : H), F (bW i : H)⟫_ℂ ∧
          (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))) ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        intro s; induction s using Finset.induction_on with
        | empty => exact ⟨by simp [operatorTrace_def], Submodule.zero_mem _⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact ⟨by rw [operatorTrace_add_of_mem_traceClass (hmem a) ih.2, ih.1,
            operatorTrace_rankOne, adjoint_inner_left], Submodule.add_mem _ (hmem a) ih.2⟩
      exact (hsum_tr Finset.univ).1
    rw [htrF, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [Matrix.diag, M]
    rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply, bW.repr_apply_apply]
    rfl
  rw [← LinearMap.det_toMatrix bW.toBasis]
  have hmat_exp :
      LinearMap.toMatrix bW.toBasis bW.toBasis
        ((1 + (NormedSpace.exp (-F) - 1)).toLinearMap.restrict (p := W) fun x hx ↦ by
          simpa using W.add_mem hx (hrange ⟨x, rfl⟩)) =
        NormedSpace.exp (-M) := by
    have hinner_bW (a b : Fin (Module.finrank ℂ W)) :
        ⟪(bW a : H), (bW b : H)⟫_ℂ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        have h1 : ⟪bW a, bW a⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, bW.orthonormal.1 a]
        rw [ite_eq_left rfl]; exact h1
      · rw [ite_eq_right hab]; exact bW.orthonormal.2 hab
    have hpow (k : ℕ) (i j : Fin (Module.finrank ℂ W)) :
        ⟪(bW i : H), ((-F) ^ k) (bW j : H)⟫_ℂ = ((-M) ^ k) i j := by
      induction k generalizing i j with
      | zero =>
        simp only [pow_zero, Matrix.one_apply]
        exact hinner_bW i j
      | succ k ih =>
        rw [pow_succ, pow_succ, mul_eq_comp, comp_apply, Matrix.mul_apply]
        have hM_entry (a b : Fin (Module.finrank ℂ W)) :
            ⟪(bW a : H), (-F) (bW b : H)⟫_ℂ = (-M) a b := by
          rw [Matrix.neg_apply, neg_apply, inner_neg_right]
          dsimp only [M]
          rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply,
            bW.repr_apply_apply]
          rfl
        have hFj_exp : (-F) (bW j : H) =
            ∑ m, ⟪(bW m : H), (-F) (bW j : H)⟫_ℂ • (bW m : H) := by
          have hb := congrArg W.subtype (bW.sum_repr ⟨(-F) (bW j : H), W.neg_mem ⟨_, rfl⟩⟩)
          simpa only [map_sum, map_smul, Submodule.coe_subtype, bW.repr_apply_apply,
            Submodule.coe_inner] using hb.symm
        have hcomp_right : ⟪(bW i : H), ((-F) ^ k) ((-F) (bW j : H))⟫_ℂ =
            ∑ m, ⟪(bW i : H), ((-F) ^ k) (bW m : H)⟫_ℂ * ⟪(bW m : H), (-F) (bW j : H)⟫_ℂ := by
          conv_lhs => rw [hFj_exp, map_sum]
          simp only [map_smul, inner_sum, inner_smul_right, mul_comm]
        rw [hcomp_right]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ih i m, hM_entry m j]
    ext i j
    have hexp_op := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-F)
    let φ : (H →L[ℂ] H) →L[ℚ] ℂ :=
      { toFun := fun A ↦ ⟪(bW i : H), A (bW j : H)⟫_ℂ
        map_add' := fun A B ↦ by simp [inner_add_right]
        map_smul' := fun r A ↦ by
          dsimp only [RingHom.id_apply]
          have hsm : r • A = ((r : ℂ) • A) := by
            rw [← IsScalarTower.algebraMap_smul ℂ r A, eq_ratCast]
          rw [hsm, smul_apply, inner_smul_right, ← IsScalarTower.algebraMap_smul ℂ r, eq_ratCast,
            smul_eq_mul]
        cont := continuous_const.inner (ContinuousLinearMap.apply ℂ H (bW j : H)).continuous }
    have hhas1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((-M) ^ k) i j)
        ⟪(bW i : H), NormedSpace.exp (-F) (bW j : H)⟫_ℂ := by
      refine (hexp_op.mapL φ).congr_fun fun k ↦ ?_
      change (k.factorial⁻¹ : ℚ) • ((-M) ^ k) i j = φ ((k.factorial⁻¹ : ℚ) • (-F) ^ k)
      rw [map_smul]
      change (k.factorial⁻¹ : ℚ) • ((-M) ^ k) i j =
        (k.factorial⁻¹ : ℚ) • ⟪(bW i : H), ((-F) ^ k) (bW j : H)⟫_ℂ
      rw [hpow k i j]
    have hhas2 := Matrix.exp_series_hasSum_exp_apply (-M) i j
    have heq_entry := hhas1.unique hhas2
    dsimp only [M] at heq_entry
    rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply, bW.repr_apply_apply]
    change ⟪(bW i : H), (1 + (NormedSpace.exp (-F) - 1)) (bW j : H)⟫_ℂ = NormedSpace.exp (-M) i j
    simpa [add_sub_cancel] using heq_entry
  rw [hmat_exp, Matrix.det_exp, Matrix.trace_neg, hM_trace, Complex.exp_eq_exp_ℂ]

private lemma phiSeries2_sub_le (A B : H →L[ℂ] H) :
    ‖NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B)‖ ≤
      Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖ := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let X := -A; let Y := -B
  let M : ℝ := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hXM : ‖X‖ ≤ M := by rw [norm_neg]; exact le_max_left _ _
  have hYM : ‖Y‖ ≤ M := by rw [norm_neg]; exact le_max_right _ _
  have hXY : ‖X - Y‖ = ‖A - B‖ := by
    rw [show X - Y = -(A - B) by ext x; simp [X, Y]; abel, norm_neg]
  have hhasX := NumericalAnalysis.hasSum_phiSeries 2 X
  have hhasY := NumericalAnalysis.hasSum_phiSeries 2 Y
  have hterm_eq (k : ℕ) (Z : H →L[ℂ] H) :
      (((k + 2).factorial : ℝ)⁻¹ : ℂ) • Z ^ k =
        ((((k + 2).factorial : ℚ)⁻¹)) • Z ^ k := by
    rw [← inv_natCast_smul_eq ℂ ℚ ((k + 2).factorial) (Z ^ k)]
    rfl
  have hX' := hhasX.congr_fun fun k ↦ hterm_eq k X
  have hY' := hhasY.congr_fun fun k ↦ hterm_eq k Y
  have hsub : HasSum
      (fun k : ℕ ↦ (((k + 2).factorial : ℝ)⁻¹ : ℂ) • (X ^ k - Y ^ k))
      (NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B)) :=
    (hX'.sub hY').congr_fun fun k ↦ smul_sub _ _ _
  have hsub_shift : HasSum
      (fun m : ℕ ↦ (((m + 3).factorial : ℝ)⁻¹ : ℂ) • (X ^ (m + 1) - Y ^ (m + 1)))
      (NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B)) := by
    rw [← hasSum_nat_add_iff' 1] at hsub
    simpa [sub_self, smul_zero, Finset.sum_range_one] using hsub
  have hs_maj : Summable (fun m : ℕ ↦ (M ^ m / (m.factorial : ℝ)) * ‖A - B‖) :=
    (Real.summable_pow_div_factorial M).mul_right _
  have htsum_maj : (∑' m : ℕ, (M ^ m / (m.factorial : ℝ)) * ‖A - B‖) =
      Real.exp M * ‖A - B‖ := by
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine norm_le_tsum_of_hasSum_le hsub_shift hs_maj (fun m ↦ ?_) htsum_maj
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
  have htele : X ^ (m + 1) - Y ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1), ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j)) := by
    simpa only [Nat.add_sub_cancel] using pow_sub_pow_eq_sum X Y (m + 1)
  have hterm_norm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      ‖((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j))‖ ≤ M ^ m * ‖A - B‖ := by
    have hj_le : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hy_or_1 : ‖Y ^ j‖ ≤ M ^ j := by
      rcases j with _ | j
      · exact norm_id_le
      · exact (norm_pow_le' Y (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hYM _)
    have hx_or_1 : ‖X ^ (m - j)‖ ≤ M ^ (m - j) := by
      rcases hmj : m - j with _ | r
      · exact norm_id_le
      · exact (norm_pow_le' X (Nat.succ_pos r)).trans (pow_le_pow_left₀ (norm_nonneg _) hXM _)
    calc ‖((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j))‖
        ≤ ‖(Y ^ j) ∘L (X - Y)‖ * ‖X ^ (m - j)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Y ^ j‖ * ‖X - Y‖) * ‖X ^ (m - j)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (M ^ j * ‖A - B‖) * M ^ (m - j) := by
          rw [← hXY]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hy_or_1 (norm_nonneg _))
            hx_or_1 (norm_nonneg _) (mul_nonneg (pow_nonneg hM j) (norm_nonneg _))
      _ = M ^ (j + (m - j)) * ‖A - B‖ := by rw [pow_add]; ring
      _ = M ^ m * ‖A - B‖ := by rw [Nat.add_sub_of_le hj_le]
  have hsum_norm : ‖X ^ (m + 1) - Y ^ (m + 1)‖ ≤
      ((m + 1 : ℕ) : ℝ) * (M ^ m * ‖A - B‖) := by
    rw [htele]
    calc ‖∑ j ∈ Finset.range (m + 1), ((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j))‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖((Y ^ j) ∘L (X - Y)) ∘L (X ^ (m - j))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1), M ^ m * ‖A - B‖ := Finset.sum_le_sum hterm_norm
      _ = ((m + 1 : ℕ) : ℝ) * (M ^ m * ‖A - B‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfac_div : (((m + 1 : ℕ) : ℝ) / ((m + 3).factorial : ℝ)) ≤ (m.factorial : ℝ)⁻¹ := by
    have hfac : ((m.factorial : ℝ)) ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h3pos : (0 : ℝ) < (m + 3 : ℕ) := by positivity
    calc (((m + 1 : ℕ) : ℝ) / ((m + 3).factorial : ℝ))
        ≤ (((m + 3 : ℕ) : ℝ) / ((m + 3).factorial : ℝ)) := by
          gcongr; linarith
      _ = ((m + 2).factorial : ℝ)⁻¹ := by
          rw [Nat.factorial_succ (m + 2), Nat.cast_mul]
          field_simp [h3pos.ne']
      _ ≤ (m.factorial : ℝ)⁻¹ :=
          (inv_le_inv₀ (Nat.cast_pos.2 (Nat.factorial_pos _))
            (Nat.cast_pos.2 (Nat.factorial_pos _))).2 hfac
  calc (((m + 3).factorial : ℝ)⁻¹) * ‖X ^ (m + 1) - Y ^ (m + 1)‖
      ≤ (((m + 3).factorial : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * (M ^ m * ‖A - B‖)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) / ((m + 3).factorial : ℝ)) * (M ^ m * ‖A - B‖) := by ring
    _ ≤ (m.factorial : ℝ)⁻¹ * (M ^ m * ‖A - B‖) :=
        mul_le_mul_of_nonneg_right hfac_div (mul_nonneg (pow_nonneg hM m) (norm_nonneg _))
    _ = (M ^ m / (m.factorial : ℝ)) * ‖A - B‖ := by ring

private lemma phiSeries2_norm_le (A : H →L[ℂ] H) :
    ‖NumericalAnalysis.phiSeries 2 (-A)‖ ≤ Real.exp ‖A‖ := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hhas := NumericalAnalysis.hasSum_phiSeries 2 (-A)
  have hterm_eq (k : ℕ) :
      (((k + 2).factorial : ℝ)⁻¹ : ℂ) • (-A) ^ k =
        ((((k + 2).factorial : ℚ)⁻¹)) • (-A) ^ k := by
    rw [← inv_natCast_smul_eq ℂ ℚ ((k + 2).factorial) ((-A) ^ k)]
    rfl
  have hhas' := hhas.congr_fun hterm_eq
  have hs_maj : Summable (fun k : ℕ ↦ ‖A‖ ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ‖A‖
  refine norm_le_tsum_of_hasSum_le hhas' hs_maj (fun k ↦ ?_) ?_
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
    have hpow : ‖(-A) ^ k‖ ≤ ‖A‖ ^ k := by
      rcases k with _ | m
      · rw [pow_zero, pow_zero]; exact norm_id_le
      · rw [← norm_neg A]; exact norm_pow_le' (-A) (Nat.succ_pos m)
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc (((k + 2).factorial : ℝ)⁻¹) * ‖(-A) ^ k‖
        ≤ ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k := by
          refine mul_le_mul ((inv_le_inv₀ (Nat.cast_pos.2 (Nat.factorial_pos _))
            (Nat.cast_pos.2 (Nat.factorial_pos _))).2 hfac) hpow (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ k / (k.factorial : ℝ) := by ring
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma carlemanRemainder_norm_factor_le (A : H →L[ℂ] H) :
    ‖-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖ ≤ (2 + ‖A‖) * Real.exp ‖A‖ := by
  have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  have h1A : ‖(1 + A : H →L[ℂ] H)‖ ≤ 1 + ‖A‖ := (norm_add_le _ _).trans (add_le_add hid le_rfl)
  have hphi := phiSeries2_norm_le A
  have hexp1 : (1 : ℝ) ≤ Real.exp ‖A‖ := Real.one_le_exp (norm_nonneg _)
  calc ‖-1 + (1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖
      ≤ ‖(-1 : H →L[ℂ] H)‖ + ‖(1 + A) ∘L NumericalAnalysis.phiSeries 2 (-A)‖ := norm_add_le _ _
    _ ≤ 1 + ‖1 + A‖ * ‖NumericalAnalysis.phiSeries 2 (-A)‖ := by
        rw [norm_neg]; exact add_le_add hid (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * Real.exp ‖A‖ + (1 + ‖A‖) * Real.exp ‖A‖ := by
        refine add_le_add (by linarith) ?_
        exact mul_le_mul h1A hphi (norm_nonneg _) (by positivity)
    _ = (2 + ‖A‖) * Real.exp ‖A‖ := by ring

private lemma carlemanRemainder_sub_nuclearENorm_toReal_le {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A.carlemanRemainder - B.carlemanRemainder).nuclearENorm.toReal ≤
      (A - B).hilbertSchmidtNorm *
        (3 * (‖A‖ + ‖B‖ + A.hilbertSchmidtNorm + B.hilbertSchmidtNorm + 3) ^ 3 *
          Real.exp (max ‖A‖ ‖B‖ + 1)) := by
  let G (Z : H →L[ℂ] H) : H →L[ℂ] H := -1 + (1 + Z) ∘L NumericalAnalysis.phiSeries 2 (-Z)
  have hfactor (Z : H →L[ℂ] H) : Z.carlemanRemainder = (G Z ∘L Z) ∘L Z := by
    rw [carlemanRemainder_def, carlemanRemainder_eq_factor]
  have hdiff : A.carlemanRemainder - B.carlemanRemainder =
      ((G A - G B) ∘L A) ∘L A + (G B ∘L (A - B)) ∘L A + (G B ∘L B) ∘L (A - B) := by
    rw [hfactor A, hfactor B]
    ext x
    simp [sub_apply, comp_apply]
  have hGB_norm : ‖G B‖ ≤ (2 + ‖B‖) * Real.exp ‖B‖ := carlemanRemainder_norm_factor_le B
  have hGdiff_norm : ‖G A - G B‖ ≤ (2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖ := by
    have hsplit : G A - G B =
        (A - B) ∘L NumericalAnalysis.phiSeries 2 (-B) +
          (1 + A) ∘L (NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B)) := by
      ext x
      simp [G, add_apply, sub_apply, comp_apply]
      abel
    rw [hsplit]
    have h1 : ‖(A - B) ∘L NumericalAnalysis.phiSeries 2 (-B)‖ ≤
        ‖A - B‖ * Real.exp ‖B‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (phiSeries2_norm_le B) (norm_nonneg _))
    have h2 : ‖(1 + A) ∘L (NumericalAnalysis.phiSeries 2 (-A) -
        NumericalAnalysis.phiSeries 2 (-B))‖ ≤
        (1 + ‖A‖) * (Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
      have h1A : ‖(1 + A : H →L[ℂ] H)‖ ≤ 1 + ‖A‖ :=
        (norm_add_le _ _).trans (add_le_add hid le_rfl)
      exact mul_le_mul h1A (phiSeries2_sub_le A B) (norm_nonneg _) (by positivity)
    have hBexp : Real.exp ‖B‖ ≤ Real.exp (max ‖A‖ ‖B‖) := Real.exp_le_exp.2 (le_max_right _ _)
    calc ‖(A - B) ∘L NumericalAnalysis.phiSeries 2 (-B) +
          (1 + A) ∘L (NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B))‖
        ≤ ‖(A - B) ∘L NumericalAnalysis.phiSeries 2 (-B)‖ +
          ‖(1 + A) ∘L (NumericalAnalysis.phiSeries 2 (-A) - NumericalAnalysis.phiSeries 2 (-B))‖ :=
          norm_add_le _ _
      _ ≤ ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) +
          (1 + ‖A‖) * (Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hBexp (norm_nonneg _))) h2
      _ = (2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖ := by ring
  have hAB_hs : (A - B).IsHilbertSchmidt := hA.sub hB
  have hAB_nn : 0 ≤ (A - B).hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have hA_nn : 0 ≤ A.hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have hB_nn : 0 ≤ B.hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have ht1_lt : (((G A - G B) ∘L A) ∘L A).nuclearENorm < ∞ :=
    ((hA.comp_left (G A - G B)).nuclearENorm_comp_lt_top hA)
  have ht2_lt : ((G B ∘L (A - B)) ∘L A).nuclearENorm < ∞ :=
    ((hAB_hs.comp_left (G B)).nuclearENorm_comp_lt_top hA)
  have ht3_lt : ((G B ∘L B) ∘L (A - B)).nuclearENorm < ∞ :=
    ((hB.comp_left (G B)).nuclearENorm_comp_lt_top hAB_hs)
  have ht1_to : (((G A - G B) ∘L A) ∘L A).nuclearENorm.toReal ≤
      (2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) *
        (A - B).hilbertSchmidtNorm * A.hilbertSchmidtNorm ^ 2 := by
    have h1 := hs_comp_toReal (hA.comp_left (G A - G B)) hA
    have h2 := hs_norm_comp_left_le (G A - G B) hA
    have hAB_op : ‖A - B‖ ≤ (A - B).hilbertSchmidtNorm := norm_le_hs hAB_hs
    calc (((G A - G B) ∘L A) ∘L A).nuclearENorm.toReal
        ≤ ((G A - G B) ∘L A).hilbertSchmidtNorm * A.hilbertSchmidtNorm := h1
      _ ≤ (‖G A - G B‖ * A.hilbertSchmidtNorm) * A.hilbertSchmidtNorm :=
          mul_le_mul_of_nonneg_right h2 hA_nn
      _ ≤ ((2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖) * A.hilbertSchmidtNorm ^ 2 := by
          have : (‖G A - G B‖ * A.hilbertSchmidtNorm) * A.hilbertSchmidtNorm =
              ‖G A - G B‖ * A.hilbertSchmidtNorm ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hGdiff_norm (sq_nonneg _)
      _ ≤ ((2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * (A - B).hilbertSchmidtNorm) *
            A.hilbertSchmidtNorm ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_op (by positivity))
            (sq_nonneg _)
      _ = (2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * (A - B).hilbertSchmidtNorm *
            A.hilbertSchmidtNorm ^ 2 := by ring
  have ht2_to : ((G B ∘L (A - B)) ∘L A).nuclearENorm.toReal ≤
      (2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm * A.hilbertSchmidtNorm := by
    have h1 := hs_comp_toReal (hAB_hs.comp_left (G B)) hA
    have h2 := hs_norm_comp_left_le (G B) hAB_hs
    calc ((G B ∘L (A - B)) ∘L A).nuclearENorm.toReal
        ≤ (G B ∘L (A - B)).hilbertSchmidtNorm * A.hilbertSchmidtNorm := h1
      _ ≤ (‖G B‖ * (A - B).hilbertSchmidtNorm) * A.hilbertSchmidtNorm :=
          mul_le_mul_of_nonneg_right h2 hA_nn
      _ ≤ ((2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm) * A.hilbertSchmidtNorm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGB_norm hAB_nn) hA_nn
  have ht3_to : ((G B ∘L B) ∘L (A - B)).nuclearENorm.toReal ≤
      (2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
    have h1 := hs_comp_toReal (hB.comp_left (G B)) hAB_hs
    have h2 := hs_norm_comp_left_le (G B) hB
    calc ((G B ∘L B) ∘L (A - B)).nuclearENorm.toReal
        ≤ (G B ∘L B).hilbertSchmidtNorm * (A - B).hilbertSchmidtNorm := h1
      _ ≤ (‖G B‖ * B.hilbertSchmidtNorm) * (A - B).hilbertSchmidtNorm :=
          mul_le_mul_of_nonneg_right h2 hAB_nn
      _ ≤ ((2 + ‖B‖) * Real.exp ‖B‖ * B.hilbertSchmidtNorm) * (A - B).hilbertSchmidtNorm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGB_norm hB_nn) hAB_nn
      _ = (2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm * B.hilbertSchmidtNorm := by ring
  have hsum_to : (A.carlemanRemainder - B.carlemanRemainder).nuclearENorm.toReal ≤
      (((G A - G B) ∘L A) ∘L A).nuclearENorm.toReal + ((G B ∘L (A - B)) ∘L A).nuclearENorm.toReal +
        ((G B ∘L B) ∘L (A - B)).nuclearENorm.toReal := by
    rw [hdiff]
    have ha1 := nuc_add_toReal_le (nuc_add_lt ht1_lt ht2_lt) ht3_lt
    have ha2 := nuc_add_toReal_le ht1_lt ht2_lt
    linarith
  have hBexp : Real.exp ‖B‖ ≤ Real.exp (max ‖A‖ ‖B‖ + 1) :=
    Real.exp_le_exp.2 (le_trans (le_max_right _ _) (by linarith))
  have hMexp : Real.exp (max ‖A‖ ‖B‖) ≤ Real.exp (max ‖A‖ ‖B‖ + 1) :=
    Real.exp_le_exp.2 (by linarith)
  set S : ℝ := ‖A‖ + ‖B‖ + A.hilbertSchmidtNorm + B.hilbertSchmidtNorm + 3
  have hS_pos : 0 ≤ S := by dsimp [S]; linarith [norm_nonneg A, norm_nonneg B, hA_nn, hB_nn]
  have h2A : 2 + ‖A‖ ≤ S := by dsimp [S]; linarith [norm_nonneg B, hA_nn, hB_nn]
  have h2B : 2 + ‖B‖ ≤ S := by dsimp [S]; linarith [norm_nonneg A, hA_nn, hB_nn]
  have hAhs : A.hilbertSchmidtNorm ≤ S := by
    dsimp [S]; linarith [norm_nonneg A, norm_nonneg B, hB_nn]
  have hBhs : B.hilbertSchmidtNorm ≤ S := by
    dsimp [S]; linarith [norm_nonneg A, norm_nonneg B, hA_nn]
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [norm_nonneg A, norm_nonneg B, hA_nn, hB_nn]
  have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S := mul_le_mul_of_nonneg_left hS1 (sq_nonneg S)
      _ = S ^ 3 := by ring
  have ht1' : (((G A - G B) ∘L A) ∘L A).nuclearENorm.toReal ≤
      (A - B).hilbertSchmidtNorm * (S ^ 3 * Real.exp (max ‖A‖ ‖B‖ + 1)) := by
    refine ht1_to.trans ?_
    have hmul : (2 + ‖A‖) * Real.exp (max ‖A‖ ‖B‖) * (A - B).hilbertSchmidtNorm *
        A.hilbertSchmidtNorm ^ 2 ≤
        S * Real.exp (max ‖A‖ ‖B‖ + 1) * (A - B).hilbertSchmidtNorm * S ^ 2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h2A hMexp (Real.exp_nonneg _) hS_pos) hAB_nn)
        (pow_le_pow_left₀ hA_nn hAhs 2) (sq_nonneg _)
        (mul_nonneg (mul_nonneg hS_pos (Real.exp_nonneg _)) hAB_nn)
    exact hmul.trans_eq (by ring)
  have ht2' : ((G B ∘L (A - B)) ∘L A).nuclearENorm.toReal ≤
      (A - B).hilbertSchmidtNorm * (S ^ 3 * Real.exp (max ‖A‖ ‖B‖ + 1)) := by
    refine ht2_to.trans ?_
    have hmul : (2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm * A.hilbertSchmidtNorm ≤
        S * Real.exp (max ‖A‖ ‖B‖ + 1) * (A - B).hilbertSchmidtNorm * S :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h2B hBexp (Real.exp_nonneg _) hS_pos) hAB_nn)
        hAhs hA_nn (mul_nonneg (mul_nonneg hS_pos (Real.exp_nonneg _)) hAB_nn)
    refine hmul.trans ?_
    calc S * Real.exp (max ‖A‖ ‖B‖ + 1) * (A - B).hilbertSchmidtNorm * S
        = (A - B).hilbertSchmidtNorm * (S ^ 2 * Real.exp (max ‖A‖ ‖B‖ + 1)) := by ring
      _ ≤ (A - B).hilbertSchmidtNorm * (S ^ 3 * Real.exp (max ‖A‖ ‖B‖ + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS2_le_S3 (Real.exp_nonneg _)) hAB_nn
  have ht3' : ((G B ∘L B) ∘L (A - B)).nuclearENorm.toReal ≤
      (A - B).hilbertSchmidtNorm * (S ^ 3 * Real.exp (max ‖A‖ ‖B‖ + 1)) := by
    refine ht3_to.trans ?_
    have hmul : (2 + ‖B‖) * Real.exp ‖B‖ * (A - B).hilbertSchmidtNorm * B.hilbertSchmidtNorm ≤
        S * Real.exp (max ‖A‖ ‖B‖ + 1) * (A - B).hilbertSchmidtNorm * S :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h2B hBexp (Real.exp_nonneg _) hS_pos) hAB_nn)
        hBhs hB_nn (mul_nonneg (mul_nonneg hS_pos (Real.exp_nonneg _)) hAB_nn)
    refine hmul.trans ?_
    calc S * Real.exp (max ‖A‖ ‖B‖ + 1) * (A - B).hilbertSchmidtNorm * S
        = (A - B).hilbertSchmidtNorm * (S ^ 2 * Real.exp (max ‖A‖ ‖B‖ + 1)) := by ring
      _ ≤ (A - B).hilbertSchmidtNorm * (S ^ 3 * Real.exp (max ‖A‖ ‖B‖ + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS2_le_S3 (Real.exp_nonneg _)) hAB_nn
  linarith [hsum_to, ht1', ht2', ht3']

/-- **Trace-class bridge identity.** Whenever `A : H →L[ℂ] H` is trace-class (`A.nuclearENorm < ∞`),
its Carleman determinant equals `A.fredholmDet * Complex.exp (-A.operatorTrace)`. -/
theorem carlemanDet_eq_fredholmDet_mul_exp {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    A.carlemanDet = A.fredholmDet * Complex.exp (-A.operatorTrace) := by
  classical
  have hA_hs : A.IsHilbertSchmidt := hs_of_nuc_lt hA
  unfold carlemanDet
  rw [ite_eq_left hA_hs, carlemanRemainder_def]
  have h_eq : (1 + A) ∘L NormedSpace.exp (-A) - 1 =
      A + (NormedSpace.exp (-A) - 1) + A ∘L (NormedSpace.exp (-A) - 1) := by
    ext x
    simp [add_apply, sub_apply, comp_apply]
    abel
  rw [h_eq, fredholmDet_mul_formula hA (exp_neg_sub_one_nuc_lt hA)]
  congr 1
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) := nuc_lt_of_fd (hF_fd n)
  have hF_norm_bdd : ∀ᶠ n in atTop, ‖F n‖ ≤ ‖A‖ + 1 := by
    filter_upwards [hF_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hnorm_le : ‖F n - A‖ ≤ (F n - A).nuclearENorm.toReal := by
      have h2 := ENNReal.toReal_mono (nuc_sub_lt (hF_fin n) hA).ne (enorm_le_nuclearENorm _)
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    linarith [show ‖F n‖ ≤ ‖F n - A‖ + ‖A‖ by simpa using norm_add_le (F n - A) A]
  have hexp_lim : Tendsto (fun n ↦
      ((NormedSpace.exp (-F n) - 1) - (NormedSpace.exp (-A) - 1)).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ Real.exp (‖A‖ + 1) * (F n - A).nuclearENorm.toReal) ?_
      (by simpa using hF_lim.const_mul (Real.exp (‖A‖ + 1)))
    filter_upwards [hF_norm_bdd] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine (exp_neg_sub_one_nuc_sub_le (hF_fin n) hA).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (max_le hn (by linarith)))
      ENNReal.toReal_nonneg
  have hlhs := tendsto_fredholmDet_of_tendsto_nuclearENorm (exp_neg_sub_one_nuc_lt hA)
    (Eventually.of_forall fun n ↦ exp_neg_sub_one_nuc_lt (hF_fin n)) hexp_lim
  have htr_lim : Tendsto (fun n ↦ (F n).operatorTrace) atTop (𝓝 A.operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hF_lim
    rw [sub_eq_add_neg, ← operatorTrace_neg,
      ← operatorTrace_add_of_mem_traceClass (mem_traceClass_of_lt (hF_fin n))
        (Submodule.neg_mem _ (mem_traceClass_of_lt hA)),
      ← sub_eq_add_neg]
    exact norm_operatorTrace_le_nuclearENorm
      (mem_traceClass_of_lt (nuc_sub_lt (hF_fin n) hA))
  have hrhs := (Complex.continuous_exp.continuousAt.tendsto.comp htr_lim.neg)
  exact tendsto_nhds_unique (hlhs.congr fun n ↦ exp_neg_sub_one_fredholmDet_eq_of_fd (hF_fd n))
    hrhs

/-- **Hilbert–Schmidt local Lipschitz bound for the Carleman determinant.** For any two
Hilbert–Schmidt operators `A, B : H →L[ℂ] H`, `‖A.carlemanDet - B.carlemanDet‖` is controlled
linearly in `(A - B).hilbertSchmidtNorm`. -/
theorem norm_carlemanDet_sub_le {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    ‖A.carlemanDet - B.carlemanDet‖ ≤
      (A - B).hilbertSchmidtNorm *
        (3 * (‖A‖ + ‖B‖ + A.hilbertSchmidtNorm + B.hilbertSchmidtNorm + 3) ^ 3 *
          Real.exp (max ‖A‖ ‖B‖ + 1) *
          Real.exp (max A.carlemanRemainder.nuclearENorm.toReal
            B.carlemanRemainder.nuclearENorm.toReal + 1)) := by
  classical
  have hA_det : A.carlemanDet = A.carlemanRemainder.fredholmDet := by
    unfold carlemanDet; rw [ite_eq_left hA]
  have hB_det : B.carlemanDet = B.carlemanRemainder.fredholmDet := by
    unfold carlemanDet; rw [ite_eq_left hB]
  rw [hA_det, hB_det]
  have h_lip := norm_fredholmDet_sub_le (carlemanRemainder_nuclearENorm_lt_top hA)
    (carlemanRemainder_nuclearENorm_lt_top hB)
  have h_rem := carlemanRemainder_sub_nuclearENorm_toReal_le hA hB
  refine h_lip.trans ?_
  calc (A.carlemanRemainder - B.carlemanRemainder).nuclearENorm.toReal *
        Real.exp (max A.carlemanRemainder.nuclearENorm.toReal
          B.carlemanRemainder.nuclearENorm.toReal + 1)
      ≤ ((A - B).hilbertSchmidtNorm *
          (3 * (‖A‖ + ‖B‖ + A.hilbertSchmidtNorm + B.hilbertSchmidtNorm + 3) ^ 3 *
            Real.exp (max ‖A‖ ‖B‖ + 1))) *
          Real.exp (max A.carlemanRemainder.nuclearENorm.toReal
            B.carlemanRemainder.nuclearENorm.toReal + 1) :=
        mul_le_mul_of_nonneg_right h_rem (Real.exp_nonneg _)
    _ = _ := by ring

/-- **Hilbert–Schmidt continuity of the Carleman determinant.** If `A_n → A` in the
Hilbert–Schmidt norm along a filter `l`, then `(A_n).carlemanDet → A.carlemanDet`. -/
theorem tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm {α : Type*} {l : Filter α}
    {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hAn : ∀ᶠ n in l, (A_n n).IsHilbertSchmidt)
    (hlim : Tendsto (fun n ↦ (A_n n - A).hilbertSchmidtNorm) l (𝓝 0)) :
    Tendsto (fun n ↦ (A_n n).carlemanDet) l (𝓝 A.carlemanDet) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C₀ : ℝ := 3 * (2 * ‖A‖ + 2 * A.hilbertSchmidtNorm + 5) ^ 3 * Real.exp (‖A‖ + 2) *
    Real.exp (((2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) * (A.hilbertSchmidtNorm + 1) ^ 2) + 1)
  refine squeeze_zero_norm' (a := fun n ↦ (A_n n - A).hilbertSchmidtNorm * C₀) ?_
    (by simpa using hlim.mul_const C₀)
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hAn_hs hsmall
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hAnA_op : ‖A_n n - A‖ ≤ (A_n n - A).hilbertSchmidtNorm := norm_le_hs (hAn_hs.sub hA)
  have hAn_op : ‖A_n n‖ ≤ ‖A‖ + 1 := by
    linarith [show ‖A_n n‖ ≤ ‖A_n n - A‖ + ‖A‖ by simpa using norm_add_le (A_n n - A) A]
  have hAn_hs_le : (A_n n).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + 1 := by
    let b := (exists_hilbertBasis ℂ H).choose_spec.choose
    have hadd := hilbertSchmidtNorm_add_le (A_n n - A) A b
      ((hAn_hs.sub hA).hilbertSchmidtEnergy_ne_top b)
    rw [show A_n n - A + A = A_n n by abel] at hadd
    linarith
  have h1 : ‖A_n n‖ + ‖A‖ + (A_n n).hilbertSchmidtNorm + A.hilbertSchmidtNorm + 3 ≤
      2 * ‖A‖ + 2 * A.hilbertSchmidtNorm + 5 := by linarith
  have h2 : max ‖A_n n‖ ‖A‖ + 1 ≤ ‖A‖ + 2 := by
    have hmax : max ‖A_n n‖ ‖A‖ ≤ ‖A‖ + 1 := max_le hAn_op (by linarith)
    linarith
  have hrem_An : (A_n n).carlemanRemainder.nuclearENorm.toReal ≤
      (2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) * (A.hilbertSchmidtNorm + 1) ^ 2 := by
    refine (carlemanRemainder_nuclearENorm_toReal_le hAn_hs).trans ?_
    have hfac := carlemanRemainder_norm_factor_le (A_n n)
    have hpow : (2 + ‖A_n n‖) * Real.exp ‖A_n n‖ ≤ (2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.2 hAn_op) (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul (hfac.trans hpow)
      (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hAn_hs_le 2)
      (sq_nonneg _) (by positivity)
  have hrem_A : A.carlemanRemainder.nuclearENorm.toReal ≤
      (2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) * (A.hilbertSchmidtNorm + 1) ^ 2 := by
    refine (carlemanRemainder_nuclearENorm_toReal_le hA).trans ?_
    have hfac := carlemanRemainder_norm_factor_le A
    have hpow : (2 + ‖A‖) * Real.exp ‖A‖ ≤ (2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul (hfac.trans hpow)
      (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (by linarith) 2)
      (sq_nonneg _) (by positivity)
  have h3 : max (A_n n).carlemanRemainder.nuclearENorm.toReal
      A.carlemanRemainder.nuclearENorm.toReal + 1 ≤
      ((2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) * (A.hilbertSchmidtNorm + 1) ^ 2) + 1 := by
    linarith [max_le hrem_An hrem_A]
  refine (norm_carlemanDet_sub_le hAn_hs hA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hilbertSchmidtNorm_nonneg _)
  have hsum_nn : 0 ≤ ‖A_n n‖ + ‖A‖ + (A_n n).hilbertSchmidtNorm + A.hilbertSchmidtNorm + 3 := by
    linarith [norm_nonneg (A_n n), norm_nonneg A, hilbertSchmidtNorm_nonneg (A_n n),
      hilbertSchmidtNorm_nonneg A]
  have hsum_pos : 0 ≤ 2 * ‖A‖ + 2 * A.hilbertSchmidtNorm + 5 := hsum_nn.trans h1
  have hcube : 3 * (‖A_n n‖ + ‖A‖ + (A_n n).hilbertSchmidtNorm + A.hilbertSchmidtNorm + 3) ^ 3 ≤
      3 * (2 * ‖A‖ + 2 * A.hilbertSchmidtNorm + 5) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn h1 3) (by positivity)
  have hexp1 : Real.exp (max ‖A_n n‖ ‖A‖ + 1) ≤ Real.exp (‖A‖ + 2) := Real.exp_le_exp.2 h2
  have hexp2 : Real.exp (max (A_n n).carlemanRemainder.nuclearENorm.toReal
      A.carlemanRemainder.nuclearENorm.toReal + 1) ≤
      Real.exp (((2 + (‖A‖ + 1)) * Real.exp (‖A‖ + 1) * (A.hilbertSchmidtNorm + 1) ^ 2) + 1) :=
    Real.exp_le_exp.2 h3
  have hprod_nn : 0 ≤ 3 * (2 * ‖A‖ + 2 * A.hilbertSchmidtNorm + 5) ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg hsum_pos 3)
  exact mul_le_mul (mul_le_mul hcube hexp1 (Real.exp_nonneg _) hprod_nn)
    hexp2 (Real.exp_nonneg _) (mul_nonneg hprod_nn (Real.exp_nonneg _))

end BridgeAndDensity

end ContinuousLinearMap
