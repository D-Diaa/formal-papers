module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelUnitary
public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelEquiv
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule

import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.OperatorIdeal.Family.Modulus

/-!
# Measurable Trace-Class Fields: Modulus Trace, HS Products, and CFC Measurability

This module develops the foundational operator-ideal and measurability calculus for fields of
trace-class endomorphisms `F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)` over a measurable field
of separable Hilbert spaces `(X, μPl, H, e)`:

1. **Modulus trace identity and Hilbert–Schmidt square root**: for every
   `T : OperatorIdeal.TraceClassEnd H`,
   `(T.toContinuousLinearMap.modulus).operatorTrace = (‖T‖ : ℂ)`, `cfc Real.sqrt |T|` is
   Hilbert–Schmidt with `‖cfc Real.sqrt |T|‖_HS² = ‖T‖`, and `T` itself is Hilbert–Schmidt.
2. **Trace-class product of coordinate Hilbert–Schmidt matrices**: `traceClassOfHSProd he x A B`
   represents `(opOfHSMatrix he x B)† ∘L opOfHSMatrix he x A` in `OperatorIdeal.TraceClassEnd (H x)`
   with `‖traceClassOfHSProd he x A B‖ ≤ ‖A‖ * ‖B‖` and exact trace formula
   `Tr(traceClassOfHSProd he x A B ∘L U) = ⟪B, rightMulHSFiber he x U A⟫_ℂ`.
3. **Weierstrass continuous functional calculus measurability**: for any weakly `μPl`-a.e.
   measurable positive contractive operator field `x ↦ Q x` (`0 ≤ Q x`, `‖Q x‖ ≤ 1`),
   `x ↦ cfc f (Q x)` is weakly `μPl`-a.e. measurable for every `f : ℝ → ℝ` continuous on `[0, 1]`.
4. **Trace and trace-norm measurability**: for any weakly `μPl`-a.e. measurable trace-class field
   `F`, both `x ↦ (F x).toContinuousLinearMap.operatorTrace` and `x ↦ ‖F x‖` are
   `AEStronglyMeasurable`.

## References

- G. Arsac, *Sur l'espace de Banach engendré par les coefficients d'une représentation unitaire*,
  Publ. Dép. Math. (Lyon) **13** (1976), no. 2, 1–101.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press, 1980, Chapter VI.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace
open ComplexConjugate Filter MeasureTheory Topology ContinuousLinearMap
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv

namespace PaperLib

namespace TopologicalGroup

namespace Plancherel

universe u v w

/-! ### Section 1: Trace-class modulus, trace norm, and Hilbert–Schmidt square root -/

section ModulusTrace

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint commutes with real scalar multiplication. -/
lemma adjoint_real_smul (r : ℝ) (A : H →L[ℂ] H) : (r • A).adjoint = r • A.adjoint := by
  have h1 : (r • A) = (r : ℂ) • A := by ext v; exact (Complex.coe_smul r (A v)).symm
  have h2 : (r • A.adjoint) = (r : ℂ) • A.adjoint := by
    ext v; exact (Complex.coe_smul r (A.adjoint v)).symm
  rw [h1, h2, map_smulₛₗ, Complex.conj_ofReal]

/-- The modulus `|T|` of a trace-class operator `T` lies in the trace-class ideal. -/
lemma traceClass_modulus_mem (T : OperatorIdeal.TraceClassEnd H) :
    T.toContinuousLinearMap.modulus ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{0, v, v} ℂ).operatorGauge H H).finiteSubmodule :=
  (TauCeti.OperatorIdealFamily.modulus_mem_finiteSubmodule_iff T.toContinuousLinearMap).mpr
    T.mem_finiteSubmodule

/-- The nuclear extended norm of `|T|` equals `ENNReal.ofReal ‖T‖`. -/
lemma traceClass_modulus_nuclearENorm (T : OperatorIdeal.TraceClassEnd H) :
    T.toContinuousLinearMap.modulus.nuclearENorm = ENNReal.ofReal ‖T‖ := by
  have h1 := TauCeti.OperatorIdealFamily.gauge_modulus
    (TauCeti.OperatorIdealFamily.traceClass.{0, v, v} ℂ) T.toContinuousLinearMap
  have h2 := T.ofReal_norm_eq_gauge
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at h2
  rw [← TauCeti.OperatorIdealFamily.gauge_traceClass, h1, ← h2]

lemma traceClass_modulus_nuclearENorm_lt_top (T : OperatorIdeal.TraceClassEnd H) :
    T.toContinuousLinearMap.modulus.nuclearENorm < ∞ := by
  rw [traceClass_modulus_nuclearENorm]
  exact ENNReal.ofReal_lt_top

/-- Self-adjointness of `cfc f A` for any real-valued function `f : ℝ → ℝ`. -/
lemma adjoint_cfc_real (f : ℝ → ℝ) (A : H →L[ℂ] H) :
    (cfc f A).adjoint = cfc f A := by
  change star (cfc f A) = cfc f A
  exact (cfc_predicate (R := ℝ) (p := IsSelfAdjoint) f A).star_eq

/-- For `0 ≤ P : H →L[ℂ] H`, `(cfc Real.sqrt P) ∘L (cfc Real.sqrt P) = P`. -/
lemma cfc_sqrt_comp_cfc_sqrt {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    cfc Real.sqrt P ∘L cfc Real.sqrt P = P := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ P) := Real.continuous_sqrt.continuousOn
  have hmul : cfc Real.sqrt P * cfc Real.sqrt P = cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) P :=
    (cfc_mul (R := ℝ) Real.sqrt Real.sqrt P hcont hcont).symm
  change cfc Real.sqrt P * cfc Real.sqrt P = P
  rw [hmul]
  have heq : Set.EqOn (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) id (spectrum ℝ P) := fun t ht ↦
    Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hP ht)
  rw [cfc_congr heq, cfc_id ℝ P]

/-- For every `T : OperatorIdeal.TraceClassEnd H`, `cfc Real.sqrt |T|` is Hilbert–Schmidt. -/
theorem sqrt_modulus_isHilbertSchmidt (T : OperatorIdeal.TraceClassEnd H) :
    (cfc Real.sqrt T.toContinuousLinearMap.modulus).IsHilbertSchmidt := by
  set P := T.toContinuousLinearMap.modulus
  set B := cfc Real.sqrt P
  have hP_nn : 0 ≤ P := T.toContinuousLinearMap.modulus_nonneg
  have hP_mem := traceClass_modulus_mem T
  have hB_adj : B.adjoint = B := adjoint_cfc_real Real.sqrt P
  have hB_sq : B ∘L B = P := cfc_sqrt_comp_cfc_sqrt hP_nn
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have hterm (i : ι) : ‖B (b i)‖ ^ 2 = ‖⟪b i, P (b i)⟫_ℂ‖ := by
    have hinner : ⟪b i, P (b i)⟫_ℂ = ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hB_sq, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        hB_adj, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsum := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hP_mem b
  have hsum_sq : Summable fun i : ι ↦ ‖B (b i)‖ ^ 2 := by simpa [hterm] using hsum
  have hE_lt : B.hilbertSchmidtEnergy b < ∞ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hfun : (fun i : ι ↦ ‖B (b i)‖ₑ ^ 2) = fun i : ι ↦ ENNReal.ofReal (‖B (b i)‖ ^ 2) :=
      funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]
    exact ENNReal.ofReal_lt_top
  exact (B.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr hE_lt.ne

/-- Every trace-class endomorphism is Hilbert–Schmidt. -/
theorem traceClass_isHilbertSchmidt (T : OperatorIdeal.TraceClassEnd H) :
    T.toContinuousLinearMap.IsHilbertSchmidt := by
  set B := cfc Real.sqrt T.toContinuousLinearMap.modulus
  have hB_hs : B.IsHilbertSchmidt := sqrt_modulus_isHilbertSchmidt T
  have hB_sq : B ∘L B = T.toContinuousLinearMap.modulus :=
    cfc_sqrt_comp_cfc_sqrt T.toContinuousLinearMap.modulus_nonneg
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  rw [T.toContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]
  have hB_lt : B.hilbertSchmidtEnergy b < ∞ :=
    lt_top_iff_ne_top.mpr ((B.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mp hB_hs)
  have hle : T.toContinuousLinearMap.hilbertSchmidtEnergy b ≤
      ‖B‖ₑ ^ 2 * B.hilbertSchmidtEnergy b := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← mul_pow]
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← ContinuousLinearMap.norm_modulus_apply, ← hB_sq, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.le_opNorm B (B (b i))
  exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hB_lt)).ne

/-- Exact squared Hilbert–Schmidt norm `‖cfc Real.sqrt |T|‖_HS² = ‖T‖`. -/
theorem sq_hilbertSchmidtNorm_sqrt_modulus (T : OperatorIdeal.TraceClassEnd H) :
    (cfc Real.sqrt T.toContinuousLinearMap.modulus).hilbertSchmidtNorm ^ 2 = ‖T‖ := by
  set P := T.toContinuousLinearMap.modulus
  set B := cfc Real.sqrt P
  have hP_nn : 0 ≤ P := T.toContinuousLinearMap.modulus_nonneg
  have hP_mem := traceClass_modulus_mem T
  have hB_hs : B.IsHilbertSchmidt := sqrt_modulus_isHilbertSchmidt T
  have hB_adj : B.adjoint = B := adjoint_cfc_real Real.sqrt P
  have hB_sq : B ∘L B = P := cfc_sqrt_comp_cfc_sqrt hP_nn
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have hterm (i : ι) : ‖B (b i)‖ ^ 2 = ‖⟪b i, P (b i)⟫_ℂ‖ := by
    have hinner : ⟪b i, P (b i)⟫_ℂ = ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hB_sq, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        hB_adj, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsum : Summable fun i : ι ↦ ‖B (b i)‖ ^ 2 := by
    simpa [hterm] using ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hP_mem b
  have hsq_eq : B.hilbertSchmidtNorm ^ 2 = ∑' i : ι, ‖B (b i)‖ ^ 2 := by
    rw [B.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hfun : (fun i : ι ↦ ‖B (b i)‖ₑ ^ 2) = fun i : ι ↦ ENNReal.ofReal (‖B (b i)‖ ^ 2) :=
      funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hle : B.hilbertSchmidtNorm ^ 2 ≤ ‖T‖ := by
    rw [hsq_eq]
    have h1 := ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm hP_mem b
    simp_rw [hterm]
    rw [traceClass_modulus_nuclearENorm, ENNReal.toReal_ofReal (norm_nonneg T)] at h1
    exact h1
  have hge : ‖T‖ ≤ B.hilbertSchmidtNorm ^ 2 := by
    have hcomp := ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_comp_le_ofReal hB_hs hB_hs
    rw [hB_sq, traceClass_modulus_nuclearENorm, ← sq] at hcomp
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hcomp
  exact le_antisymm hle hge

/-- Exact trace of the modulus: `|T|.operatorTrace = (‖T‖ : ℂ)`. -/
theorem operatorTrace_modulus (T : OperatorIdeal.TraceClassEnd H) :
    T.toContinuousLinearMap.modulus.operatorTrace = (‖T‖ : ℂ) := by
  set P := T.toContinuousLinearMap.modulus
  set B := cfc Real.sqrt P
  have hP_nn : 0 ≤ P := T.toContinuousLinearMap.modulus_nonneg
  have hP_mem := traceClass_modulus_mem T
  have hB_adj : B.adjoint = B := adjoint_cfc_real Real.sqrt P
  have hB_sq : B ∘L B = P := cfc_sqrt_comp_cfc_sqrt hP_nn
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have hinner (i : ι) : ⟪b i, P (b i)⟫_ℂ = ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hB_sq, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hB_adj, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsum : Summable fun i : ι ↦ ‖B (b i)‖ ^ 2 := by
    have h1 := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hP_mem b
    refine h1.congr fun i ↦ ?_
    rw [hinner i, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hP_mem b]
  have hfun_eq : (fun i : ι ↦ ⟪b i, T.toContinuousLinearMap.modulus (b i)⟫_ℂ) =
      fun i : ι ↦ ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := funext hinner
  rw [hfun_eq, ← Complex.ofReal_tsum]
  congr 1
  have hsq_eq : B.hilbertSchmidtNorm ^ 2 = ∑' i : ι, ‖B (b i)‖ ^ 2 := by
    rw [B.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hfun : (fun i : ι ↦ ‖B (b i)‖ₑ ^ 2) = fun i : ι ↦ ENNReal.ofReal (‖B (b i)‖ ^ 2) :=
      funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  rw [← hsq_eq, sq_hilbertSchmidtNorm_sqrt_modulus T]

/-- Pointwise algebraic identity relating `|T|` to `r • cfc Real.sqrt Q` for
`Q = (r ^ 2)⁻¹ • (T† ∘L T)` with `0 < r`. -/
lemma modulus_eq_smul_cfc_sqrt (T : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    T.modulus = r • cfc Real.sqrt ((r ^ 2)⁻¹ • (T.adjoint ∘L T)) := by
  set Q : H →L[ℂ] H := (r ^ 2)⁻¹ • (T.adjoint ∘L T)
  have hQ_nn : 0 ≤ Q := smul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T))
  have hR_nn : 0 ≤ r • cfc Real.sqrt Q :=
    smul_nonneg hr.le (cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t)
  have hR_sq : (r • cfc Real.sqrt Q) ∘L (r • cfc Real.sqrt Q) = T.adjoint ∘L T := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul, ← sq,
      cfc_sqrt_comp_cfc_sqrt hQ_nn, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
  exact (ContinuousLinearMap.eq_modulus_iff.mpr
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hR_nn, hR_sq⟩).symm

/-- Pointwise algebraic identity `cfc Real.sqrt |T| = √r • cfc (t ↦ √(√t)) ((r^2)⁻¹ • T† ∘L T)`. -/
lemma sqrt_modulus_eq_smul_cfc_fourthRoot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    Real.sqrt r • cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) ((r ^ 2)⁻¹ • (T.adjoint ∘L T)) =
      cfc Real.sqrt T.modulus := by
  set Q : H →L[ℂ] H := (r ^ 2)⁻¹ • (T.adjoint ∘L T)
  set B : H →L[ℂ] H := Real.sqrt r • cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) Q
  have hB_nn : 0 ≤ B :=
    smul_nonneg (Real.sqrt_nonneg _) (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hB_sq : B ∘L B = T.modulus := by
    rw [modulus_eq_smul_cfc_sqrt T hr]
    simp only [B, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
      Real.mul_self_sqrt hr.le]
    congr 1
    change cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) Q *
      cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) Q = cfc Real.sqrt Q
    rw [← cfc_mul (R := ℝ) (fun t ↦ Real.sqrt (Real.sqrt t)) (fun t ↦ Real.sqrt (Real.sqrt t)) Q
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn]
    exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (Real.sqrt_nonneg t)
  have hB_mod : B.adjoint ∘L B = T.modulus := by
    rw [(ContinuousLinearMap.nonneg_iff_isPositive.mp hB_nn).isSelfAdjoint.adjoint_eq, hB_sq]
  have hM_nn : 0 ≤ cfc Real.sqrt T.modulus := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h1 : B = B.modulus := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_nn).modulus_eq.symm
  have h2 : B.modulus = cfc Real.sqrt T.modulus :=
    (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hM_nn,
        by rw [cfc_sqrt_comp_cfc_sqrt T.modulus_nonneg, hB_mod]⟩).symm
  rw [h1, h2]

end ModulusTrace

/-! ### Section 2: Trace-class product of coordinate Hilbert–Schmidt matrices -/

section TraceClassOfHS

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- Trace-class operator `(opOfHSMatrix he x B)† ∘L opOfHSMatrix he x A` built from two
coordinate Hilbert–Schmidt matrices `A, B : FiberSpace (gsSupportPair e) x`. -/
noncomputable def traceClassOfHSProd {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (A B : FiberSpace.{w, v} (gsSupportPair e) x) : OperatorIdeal.TraceClassEnd (H x) :=
  ⟨(opOfHSMatrix he x B).adjoint ∘L opOfHSMatrix he x A,
    ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass
      (isHilbertSchmidt_opOfHSMatrix he x B).adjoint (isHilbertSchmidt_opOfHSMatrix he x A)⟩

lemma toContinuousLinearMap_traceClassOfHSProd {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X)
    (A B : FiberSpace.{w, v} (gsSupportPair e) x) :
    (traceClassOfHSProd he x A B).toContinuousLinearMap =
      (opOfHSMatrix he x B).adjoint ∘L opOfHSMatrix he x A := by rfl

lemma norm_traceClassOfHSProd_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (A B : FiberSpace.{w, v} (gsSupportPair e) x) :
    ‖traceClassOfHSProd he x A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, toContinuousLinearMap_traceClassOfHSProd]
  have hle := ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_comp_le_ofReal
    (isHilbertSchmidt_opOfHSMatrix he x B).adjoint (isHilbertSchmidt_opOfHSMatrix he x A)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint,
    hilbertSchmidtNorm_opOfHSMatrix he x B, hilbertSchmidtNorm_opOfHSMatrix he x A,
    mul_comm ‖B‖ ‖A‖] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg A) (norm_nonneg B)))

/-- Exact trace pairing `Tr(traceClassOfHSProd he x A B ∘L U) = ⟪B, rightMulHSFiber he x U A⟫_ℂ`. -/
theorem traceClassTraceCLM_mulRight_traceClassOfHSProd {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (U : H x →L[ℂ] H x)
    (A B : FiberSpace.{w, v} (gsSupportPair e) x) :
    TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM U (traceClassOfHSProd he x A B)) =
      ⟪B, rightMulHSFiber he x U A⟫_ℂ := by
  rw [TauCeti.traceClassTraceCLM_apply, OperatorIdeal.toContinuousLinearMap_mulRightCLM,
    toContinuousLinearMap_traceClassOfHSProd, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.operatorTrace_adjoint_comp, inner_opOfHSMatrix,
    opOfHSMatrix_rightMulHSFiber]

end TraceClassOfHS

/-! ### Section 3: Weakly a.e.-measurable operator fields and Weierstrass CFC measurability -/

section WeaklyAEMeasurable

variable {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- An operator field `A : ∀ x : X, H x →L[ℂ] H x` is weakly `μPl`-a.e. measurable with respect to
a fundamental sequence `e` if every matrix entry `x ↦ ⟪e i x, A x (e j x)⟫_ℂ` is
`AEStronglyMeasurable`. -/
def WeaklyAEMeasurable (e : ℕ → ∀ x : X, H x) (μPl : Measure X)
    (A : ∀ x : X, H x →L[ℂ] H x) : Prop :=
  ∀ i j : ℕ, AEStronglyMeasurable (fun x : X ↦ ⟪e i x, A x (e j x)⟫_ℂ) μPl

omit [∀ x, CompleteSpace (H x)] in
lemma weaklyAEMeasurable_iff {e : ℕ → ∀ x : X, H x} {A : ∀ x : X, H x →L[ℂ] H x} :
    WeaklyAEMeasurable e μPl A ↔
      ∀ i j : ℕ, AEStronglyMeasurable (fun x : X ↦ ⟪e i x, A x (e j x)⟫_ℂ) μPl := Iff.rfl

/-- Transfer `AEStronglyMeasurable` of `⟪e i x, w x⟫_ℂ` to `⟪gsVec e n x, w x⟫_ℂ`. -/
lemma aestronglyMeasurable_inner_gsVec_of_inner_e {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {w : ∀ x : X, H x}
    (hw : ∀ i : ℕ, AEStronglyMeasurable (fun x : X ↦ ⟪e i x, w x⟫_ℂ) μPl) (n : ℕ) :
    AEStronglyMeasurable (fun x : X ↦ ⟪gsVec e n x, w x⟫_ℂ) μPl := by
  classical
  let g (i : ℕ) : X → ℂ := (hw i).mk (fun x : X ↦ ⟪e i x, w x⟫_ℂ)
  have hg_meas (i : ℕ) : Measurable (g i) := (hw i).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ᵐ x ∂μPl, ∀ i : ℕ, ⟪e i x, w x⟫_ℂ = g i x :=
    ae_all_iff.mpr fun i ↦ (hw i).ae_eq_mk
  have hnull : μPl {x : X | ¬ ∀ i : ℕ, ⟪e i x, w x⟫_ℂ = g i x} = 0 := ae_iff.mp hg_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let w' (x : X) : H x := if x ∈ N then 0 else w x
  have hw'_sec : IsMeasurableSection e w' := fun i ↦ by
    have heq : (fun x : X ↦ ⟪e i x, w' x⟫_ℂ) = Nᶜ.indicator (g i) := by
      funext x
      by_cases hxN : x ∈ N
      · simp [w', hxN]
      · have hgood : ∀ j : ℕ, ⟪e j x, w x⟫_ℂ = g j x := by
          by_contra hbad
          exact hxN (hN_sub hbad)
        simp [w', hxN, hgood i]
    rw [heq]
    exact (hg_meas i).indicator hN_meas.compl
  have hmeas' : Measurable fun x : X ↦ ⟪gsVec e n x, w' x⟫_ℂ :=
    he.measurable_inner (isMeasurableSection_gsVec he n) hw'_sec
  have hnotN : ∀ᵐ x ∂μPl, x ∉ N := by simp [ae_iff, hN_zero]
  refine hmeas'.aestronglyMeasurable.congr ?_
  filter_upwards [hnotN] with x hx
  simp [w', hx]

/-- Reverse transfer: `AEStronglyMeasurable` of `⟪gsVec e k x, w x⟫_ℂ` for all `k` implies
`AEStronglyMeasurable` of `⟪e i x, w x⟫_ℂ`. -/
lemma aestronglyMeasurable_inner_e_of_inner_gsVec {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {w : ∀ x : X, H x}
    (hw : ∀ k : ℕ, AEStronglyMeasurable (fun x : X ↦ ⟪gsVec e k x, w x⟫_ℂ) μPl) (i : ℕ) :
    AEStronglyMeasurable (fun x : X ↦ ⟪e i x, w x⟫_ℂ) μPl := by
  have hlim : ∀ x : X,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          conj ⟪gsVec e k x, e i x⟫_ℂ * ⟪gsVec e k x, w x⟫_ℂ)
        atTop (𝓝 ⟪e i x, w x⟫_ℂ) := by
    intro x
    have hparse := (gsHilbertBasis he x).hasSum_inner_mul_inner (e i x) (w x)
    have hsum : HasSum (fun k : ℕ ↦ ⟪e i x, gsVec e k x⟫_ℂ * ⟪gsVec e k x, w x⟫_ℂ)
        ⟪e i x, w x⟫_ℂ := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {k : ℕ | x ∈ gsSupport e k})]
      · convert hparse using 1
        funext ⟨k, hk⟩
        simp [gsHilbertBasis_apply]
      · intro k hk
        by_contra hnot
        simp only [Function.mem_support, ne_eq] at hk
        exact hk (by simp [gsVec_eq_zero_of_not_mem hnot])
    have hsum' : HasSum (fun k : ℕ ↦ conj ⟪gsVec e k x, e i x⟫_ℂ * ⟪gsVec e k x, w x⟫_ℂ)
        ⟪e i x, w x⟫_ℂ := by
      convert hsum using 1; funext k; rw [inner_conj_symm]
    exact hsum'.tendsto_sum_nat
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_) (Eventually.of_forall hlim)
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  have hmeas_c : Measurable fun x : X ↦ conj ⟪gsVec e k x, e i x⟫_ℂ := by
    have h1 : (fun x : X ↦ conj ⟪gsVec e k x, e i x⟫_ℂ) =
        fun x : X ↦ ⟪e i x, gsVec e k x⟫_ℂ := funext fun x ↦ inner_conj_symm _ _
    rw [h1]
    exact isMeasurableSection_gsVec he k i
  exact hmeas_c.aestronglyMeasurable.mul (hw k)

/-- Equivalence of weak a.e.-measurability in the original frame `e` and the Gram–Schmidt frame
`gsVec e`. -/
theorem weaklyAEMeasurable_iff_gsVec {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {A : ∀ x : X, H x →L[ℂ] H x} :
    WeaklyAEMeasurable e μPl A ↔
      ∀ i j : ℕ, AEStronglyMeasurable (fun x : X ↦ ⟪gsVec e i x, A x (gsVec e j x)⟫_ℂ) μPl := by
  constructor
  · intro hA i j
    have hleft (k : ℕ) :
        AEStronglyMeasurable (fun x : X ↦ ⟪gsVec e i x, A x (e k x)⟫_ℂ) μPl :=
      aestronglyMeasurable_inner_gsVec_of_inner_e he (fun m ↦ hA m k) i
    have hadj (k : ℕ) :
        AEStronglyMeasurable (fun x : X ↦ ⟪e k x, (A x).adjoint (gsVec e i x)⟫_ℂ) μPl := by
      have heq : (fun x : X ↦ ⟪e k x, (A x).adjoint (gsVec e i x)⟫_ℂ) =
          fun x : X ↦ conj ⟪gsVec e i x, A x (e k x)⟫_ℂ :=
        funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
      rw [heq]
      exact Complex.continuous_conj.comp_aestronglyMeasurable (hleft k)
    have hright := aestronglyMeasurable_inner_gsVec_of_inner_e he hadj j
    have heq : (fun x : X ↦ ⟪gsVec e i x, A x (gsVec e j x)⟫_ℂ) =
        fun x : X ↦ conj ⟪gsVec e j x, (A x).adjoint (gsVec e i x)⟫_ℂ :=
      funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rw [heq]
    exact Complex.continuous_conj.comp_aestronglyMeasurable hright
  · intro hA i j
    have hleft (k : ℕ) :
        AEStronglyMeasurable (fun x : X ↦ ⟪e i x, A x (gsVec e k x)⟫_ℂ) μPl :=
      aestronglyMeasurable_inner_e_of_inner_gsVec he (fun m ↦ hA m k) i
    have hadj (k : ℕ) :
        AEStronglyMeasurable (fun x : X ↦ ⟪gsVec e k x, (A x).adjoint (e i x)⟫_ℂ) μPl := by
      have heq : (fun x : X ↦ ⟪gsVec e k x, (A x).adjoint (e i x)⟫_ℂ) =
          fun x : X ↦ conj ⟪e i x, A x (gsVec e k x)⟫_ℂ :=
        funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
      rw [heq]
      exact Complex.continuous_conj.comp_aestronglyMeasurable (hleft k)
    have hright := aestronglyMeasurable_inner_e_of_inner_gsVec he hadj j
    have heq : (fun x : X ↦ ⟪e i x, A x (e j x)⟫_ℂ) =
        fun x : X ↦ conj ⟪e j x, (A x).adjoint (e i x)⟫_ℂ :=
      funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rw [heq]
    exact Complex.continuous_conj.comp_aestronglyMeasurable hright

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.zero {e : ℕ → ∀ x : X, H x} :
    WeaklyAEMeasurable e μPl (fun _ ↦ (0 : H _ →L[ℂ] H _)) := fun _ _ ↦ by
  simpa using aestronglyMeasurable_const

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.id {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) :
    WeaklyAEMeasurable e μPl (fun x ↦ ContinuousLinearMap.id ℂ (H x)) := fun i j ↦
  (he.2 i j).aestronglyMeasurable

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.add {e : ℕ → ∀ x : X, H x} {A B : ∀ x : X, H x →L[ℂ] H x}
    (hA : WeaklyAEMeasurable e μPl A) (hB : WeaklyAEMeasurable e μPl B) :
    WeaklyAEMeasurable e μPl (fun x ↦ A x + B x) := fun i j ↦ by
  have heq : (fun x : X ↦ ⟪e i x, (A x + B x) (e j x)⟫_ℂ) =
      fun x : X ↦ ⟪e i x, A x (e j x)⟫_ℂ + ⟪e i x, B x (e j x)⟫_ℂ :=
    funext fun x ↦ by simp [inner_add_right]
  rw [heq]
  exact (hA i j).add (hB i j)

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.smul_complex {e : ℕ → ∀ x : X, H x} {c : X → ℂ}
    {A : ∀ x : X, H x →L[ℂ] H x}
    (hc : AEStronglyMeasurable c μPl) (hA : WeaklyAEMeasurable e μPl A) :
    WeaklyAEMeasurable e μPl (fun x ↦ c x • A x) := fun i j ↦ by
  have heq : (fun x : X ↦ ⟪e i x, (c x • A x) (e j x)⟫_ℂ) =
      fun x : X ↦ c x * ⟪e i x, A x (e j x)⟫_ℂ :=
    funext fun x ↦ by simp [inner_smul_right]
  rw [heq]
  exact hc.mul (hA i j)

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.smul_real {e : ℕ → ∀ x : X, H x} {c : X → ℝ}
    {A : ∀ x : X, H x →L[ℂ] H x}
    (hc : AEStronglyMeasurable c μPl) (hA : WeaklyAEMeasurable e μPl A) :
    WeaklyAEMeasurable e μPl (fun x ↦ c x • A x) := fun i j ↦ by
  have heq : (fun x : X ↦ ⟪e i x, (c x • A x) (e j x)⟫_ℂ) =
      fun x : X ↦ (c x : ℂ) * ⟪e i x, A x (e j x)⟫_ℂ :=
    funext fun x ↦ by
      change ⟪e i x, c x • A x (e j x)⟫_ℂ = _
      rw [← Complex.coe_smul, inner_smul_right]
  rw [heq]
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hc).mul (hA i j)

lemma WeaklyAEMeasurable.adjoint {e : ℕ → ∀ x : X, H x} {A : ∀ x : X, H x →L[ℂ] H x}
    (hA : WeaklyAEMeasurable e μPl A) :
    WeaklyAEMeasurable e μPl (fun x ↦ (A x).adjoint) := fun i j ↦ by
  have heq : (fun x : X ↦ ⟪e i x, (A x).adjoint (e j x)⟫_ℂ) =
      fun x : X ↦ conj ⟪e j x, A x (e i x)⟫_ℂ :=
    funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [heq]
  exact Complex.continuous_conj.comp_aestronglyMeasurable (hA j i)

lemma WeaklyAEMeasurable.comp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {A B : ∀ x : X, H x →L[ℂ] H x}
    (hA : WeaklyAEMeasurable e μPl A) (hB : WeaklyAEMeasurable e μPl B) :
    WeaklyAEMeasurable e μPl (fun x ↦ A x ∘L B x) := by
  rw [weaklyAEMeasurable_iff_gsVec he] at hA hB ⊢
  intro i j
  have hlim : ∀ x : X,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          ⟪gsVec e i x, A x (gsVec e k x)⟫_ℂ * ⟪gsVec e k x, B x (gsVec e j x)⟫_ℂ)
        atTop (𝓝 ⟪gsVec e i x, (A x ∘L B x) (gsVec e j x)⟫_ℂ) := by
    intro x
    have hparse := (gsHilbertBasis he x).hasSum_inner_mul_inner
      ((A x).adjoint (gsVec e i x)) (B x (gsVec e j x))
    have hsum : HasSum (fun k : ℕ ↦
        ⟪gsVec e i x, A x (gsVec e k x)⟫_ℂ * ⟪gsVec e k x, B x (gsVec e j x)⟫_ℂ)
        ⟪gsVec e i x, (A x ∘L B x) (gsVec e j x)⟫_ℂ := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {k : ℕ | x ∈ gsSupport e k})]
      · convert hparse using 1
        · funext ⟨k, hk⟩
          simp only [Function.comp_apply, gsHilbertBasis_apply,
            ContinuousLinearMap.adjoint_inner_left]
        · rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
      · intro k hk
        by_contra hnot
        simp only [Function.mem_support, ne_eq] at hk
        exact hk (by simp [gsVec_eq_zero_of_not_mem hnot])
    exact hsum.tendsto_sum_nat
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_) (Eventually.of_forall hlim)
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hA i k).mul (hB k j)

lemma WeaklyAEMeasurable.pow {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {A : ∀ x : X, H x →L[ℂ] H x} (hA : WeaklyAEMeasurable e μPl A) (n : ℕ) :
    WeaklyAEMeasurable e μPl (fun x ↦ (A x) ^ n) := by
  induction n with
  | zero => exact WeaklyAEMeasurable.id he
  | succ n ih =>
    have heq : (fun x : X ↦ (A x) ^ (n + 1)) = fun x : X ↦ (A x ^ n) ∘L A x :=
      funext fun x ↦ (pow_succ (A x) n).trans (ContinuousLinearMap.mul_def (A x ^ n) (A x))
    rw [heq]
    exact ih.comp he hA

lemma WeaklyAEMeasurable.aeval {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {A : ∀ x : X, H x →L[ℂ] H x} (hA : WeaklyAEMeasurable e μPl A) (p : Polynomial ℝ) :
    WeaklyAEMeasurable e μPl (fun x ↦ Polynomial.aeval (A x) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have heq : (fun x : X ↦ Polynomial.aeval (A x) (p + q)) =
        fun x : X ↦ Polynomial.aeval (A x) p + Polynomial.aeval (A x) q :=
      funext fun x ↦ map_add _ p q
    rw [heq]
    exact ihp.add ihq
  | monomial n r =>
    have heq : (fun x : X ↦ Polynomial.aeval (A x) (Polynomial.monomial n r)) =
        fun x : X ↦ r • (A x) ^ n :=
      funext fun x ↦ by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [heq]
    exact (hA.pow he n).smul_real aestronglyMeasurable_const

omit [∀ x, CompleteSpace (H x)] in
lemma WeaklyAEMeasurable.of_tendsto_opNorm {e : ℕ → ∀ x : X, H x}
    {A : ℕ → ∀ x : X, H x →L[ℂ] H x} {B : ∀ x : X, H x →L[ℂ] H x}
    (hA : ∀ n, WeaklyAEMeasurable e μPl (A n))
    (hlim : ∀ᵐ x ∂μPl, Tendsto (fun n ↦ A n x) atTop (𝓝 (B x))) :
    WeaklyAEMeasurable e μPl B := fun i j ↦ by
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hA n i j) ?_
  filter_upwards [hlim] with x hx
  have h1 : Tendsto (fun n ↦ A n x (e j x)) atTop (𝓝 (B x (e j x))) :=
    (ContinuousLinearMap.apply ℂ (H x) (e j x)).continuous.continuousAt.tendsto.comp hx
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp h1

/-- Spectrum containment `spectrum ℝ Q ⊆ Set.Icc 0 1` for a positive contraction `Q : H →L[ℂ] H`. -/
lemma spectrum_subset_Icc_zero_one {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : K →L[ℂ] K} (hQ_nn : 0 ≤ Q) (hQ_norm : ‖Q‖ ≤ 1) :
    spectrum ℝ Q ⊆ Set.Icc 0 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg hQ_nn ht, ?_⟩
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · have : Subsingleton (K →L[ℂ] K) := inferInstance
    exact absurd (isUnit_of_subsingleton (algebraMap ℝ (K →L[ℂ] K) t - Q)) ht
  · have _ : NormOneClass (K →L[ℂ] K) := inferInstance
    exact (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hQ_norm)

/-- **Weierstrass CFC measurability**: if `x ↦ Q x` is a weakly `μPl`-a.e. measurable field of
positive contractions (`0 ≤ Q x`, `‖Q x‖ ≤ 1`), then `x ↦ cfc f (Q x)` is weakly `μPl`-a.e.
measurable for every `f : ℝ → ℝ` continuous on `[0, 1]`. -/
theorem WeaklyAEMeasurable.cfc_of_continuousOn {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {Q : ∀ x : X, H x →L[ℂ] H x}
    (hQ_meas : WeaklyAEMeasurable e μPl Q)
    (hQ_nn : ∀ x, 0 ≤ Q x) (hQ_norm : ∀ x, ‖Q x‖ ≤ 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    WeaklyAEMeasurable e μPl (fun x ↦ cfc f (Q x)) := by
  let fC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.domRestrict⟩
  have hpoly_ex (n : ℕ) :
      ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t - f t| < 1 / ((n : ℝ) + 1) := by
    have hmem : fC ∈ (polynomialFunctions (Set.Icc (0 : ℝ) 1)).topologicalClosure := by
      rw [polynomialFunctions_closure_eq_top]
      trivial
    change fC ∈ closure (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set _) at hmem
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg_mem, hg_dist⟩ := hmem (1 / ((n : ℝ) + 1)) (by positivity)
    rw [SetLike.mem_coe, polynomialFunctions, Subalgebra.mem_map] at hg_mem
    obtain ⟨p, -, rfl⟩ := hg_mem
    refine ⟨p, fun t ht ↦ ?_⟩
    have h1 : dist (fC ⟨t, ht⟩) (Polynomial.toContinuousMapOn p (Set.Icc 0 1) ⟨t, ht⟩) ≤
        dist fC (Polynomial.toContinuousMapOn p (Set.Icc 0 1)) :=
      ContinuousMap.dist_apply_le_dist (x := (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1))
    have h2 : dist (fC ⟨t, ht⟩) (Polynomial.toContinuousMapOn p (Set.Icc 0 1) ⟨t, ht⟩) <
        1 / ((n : ℝ) + 1) := h1.trans_lt hg_dist
    rw [Real.dist_eq, abs_sub_comm] at h2
    exact h2
  choose p hp using hpoly_ex
  refine WeaklyAEMeasurable.of_tendsto_opNorm (A := fun n x ↦ Polynomial.aeval (Q x) (p n))
    (fun n ↦ hQ_meas.aeval he (p n)) (Eventually.of_forall fun x ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hspec : spectrum ℝ (Q x) ⊆ Set.Icc 0 1 := spectrum_subset_Icc_zero_one (hQ_nn x) (hQ_norm x)
  have hdiff : Polynomial.aeval (Q x) (p n) - cfc f (Q x) =
      cfc (fun t ↦ (p n).eval t - f t) (Q x) := by
    rw [← cfc_polynomial (p n) (Q x)]
    exact (cfc_sub (R := ℝ) (p n).eval f (Q x)
      (p n).continuous.continuousOn (hf.mono hspec)).symm
  rw [hdiff]
  have hbd : ‖cfc (fun t ↦ (p n).eval t - f t) (Q x)‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    exact (hp n t (hspec ht)).le
  have hmono : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact hbd.trans_lt (hmono.trans_lt hN)

omit [∀ x, CompleteSpace (H x)] in
/-- Clean an `AEStronglyMeasurable` coordinate Hilbert–Schmidt section on a `μPl`-null measurable
set to obtain a strictly measurable square-integrable section equal to it `μPl`-a.e. -/
lemma exists_isSquareIntegrableSection_ae_eq {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs_meas : ∀ p : ℕ, AEStronglyMeasurable (fun x : X ↦ (s x).val p) μPl)
    (hs_int : Integrable (fun x : X ↦ ‖s x‖ ^ 2) μPl) :
    ∃ s' : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x,
      IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl s' ∧
      ∀ᵐ x ∂μPl, s' x = s x := by
  classical
  let g (p : ℕ) : X → ℂ := (hs_meas p).mk (fun x : X ↦ (s x).val p)
  have hg_meas (p : ℕ) : Measurable (g p) := (hs_meas p).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ᵐ x ∂μPl, ∀ p : ℕ, (s x).val p = g p x :=
    ae_all_iff.mpr fun p ↦ (hs_meas p).ae_eq_mk
  have hnull : μPl {x : X | ¬ ∀ p : ℕ, (s x).val p = g p x} = 0 := ae_iff.mp hg_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let s' (x : X) : FiberSpace.{w, v} (gsSupportPair e) x := if x ∈ N then 0 else s x
  have hnotN : ∀ᵐ x ∂μPl, x ∉ N := by simp [ae_iff, hN_zero]
  have hae : ∀ᵐ x ∂μPl, s' x = s x := hnotN.mono fun x hx ↦ by simp [s', hx]
  refine ⟨s', ⟨fun p ↦ ?_, hs_int.congr (hae.mono fun x hx ↦ by simp [hx])⟩, hae⟩
  have heq : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x, s' x⟫_ℂ) =
      (gsSupportPair e p ∩ Nᶜ).indicator (g p) := by
    funext x
    rw [inner_fiberBasis_left]
    by_cases hxN : x ∈ N
    · simp [s', hxN]
    · have hgood : ∀ q : ℕ, (s x).val q = g q x := by
        by_contra hbad
        exact hxN (hN_sub hbad)
      by_cases hp : x ∈ gsSupportPair e p
      · simp [s', hxN, hp, hgood p]
      · simp [s', hxN, hp, (s x).val_eq_zero_of_not_mem hp]
  rw [heq]
  exact (hg_meas p).indicator ((measurableSet_gsSupportPair he p).inter hN_meas.compl)

/-- Clean a weakly `μPl`-a.e. measurable contractive operator field `S` on a `μPl`-null measurable
set to obtain a strictly Gram–Schmidt-measurable contractive operator field `S'` equal to `S`
`μPl`-a.e. -/
lemma exists_measurable_contractive_ae_eq {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e)
    {S : ∀ x : X, H x →L[ℂ] H x}
    (hS_meas : WeaklyAEMeasurable e μPl S)
    (hS_norm : ∀ x : X, ‖S x‖ ≤ 1) :
    ∃ S' : ∀ x : X, H x →L[ℂ] H x,
      (∀ x : X, ‖S' x‖ ≤ 1) ∧
      (∀ i j : ℕ, Measurable fun x : X ↦ ⟪gsVec e i x, S' x (gsVec e j x)⟫_ℂ) ∧
      ∀ᵐ x ∂μPl, S' x = S x := by
  classical
  have hS_gs := (weaklyAEMeasurable_iff_gsVec he).mp hS_meas
  let g (i j : ℕ) : X → ℂ := (hS_gs i j).mk (fun x : X ↦ ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ)
  have hg_meas (i j : ℕ) : Measurable (g i j) := (hS_gs i j).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ᵐ x ∂μPl, ∀ i j : ℕ, ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ = g i j x :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hS_gs i j).ae_eq_mk
  have hnull : μPl {x : X | ¬ ∀ i j : ℕ, ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ = g i j x} = 0 :=
    ae_iff.mp hg_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let S' (x : X) : H x →L[ℂ] H x := if x ∈ N then 0 else S x
  refine ⟨S', fun x ↦ ?_, fun i j ↦ ?_, ?_⟩
  · by_cases hx : x ∈ N
    · simp [S', hx]
    · simp [S', hx, hS_norm x]
  · have heq : (fun x : X ↦ ⟪gsVec e i x, S' x (gsVec e j x)⟫_ℂ) = Nᶜ.indicator (g i j) := by
      funext x
      by_cases hxN : x ∈ N
      · simp [S', hxN]
      · have hgood : ∀ a b : ℕ, ⟪gsVec e a x, S x (gsVec e b x)⟫_ℂ = g a b x := by
          by_contra hbad
          exact hxN (hN_sub hbad)
        simp [S', hxN, hgood i j]
    rw [heq]
    exact (hg_meas i j).indicator hN_meas.compl
  · have hnotN : ∀ᵐ x ∂μPl, x ∉ N := by simp [ae_iff, hN_zero]
    filter_upwards [hnotN] with x hx
    simp [S', hx]

/-- The fiberwise operator trace of a weakly a.e.-measurable trace-class field is
`AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_operatorTrace {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {A : ∀ x : X, H x →L[ℂ] H x}
    (hA_mem : ∀ x : X, A x ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{0, v, v} ℂ).operatorGauge (H x)
        (H x)).finiteSubmodule)
    (hA_meas : WeaklyAEMeasurable e μPl A) :
    AEStronglyMeasurable (fun x : X ↦ (A x).operatorTrace) μPl := by
  have hlim (x : X) :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ⟪gsVec e i x, A x (gsVec e i x)⟫_ℂ)
        atTop (𝓝 (A x).operatorTrace) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (hA_mem x)
      (gsHilbertBasis he x)]
    have hsum_sub := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass (hA_mem x)
      (gsHilbertBasis he x)).of_norm.hasSum
    have hsum_nat : HasSum (fun i : ℕ ↦ ⟪gsVec e i x, A x (gsVec e i x)⟫_ℂ)
        (∑' i : {n : ℕ // x ∈ gsSupport e n},
          ⟪gsHilbertBasis he x i, A x (gsHilbertBasis he x i)⟫_ℂ) := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {n : ℕ | x ∈ gsSupport e n})]
      · convert hsum_sub using 1; funext ⟨i, hi⟩; simp [gsHilbertBasis_apply]
      · intro i hi; by_contra hnot
        simp only [Function.mem_support, ne_eq] at hi
        exact hi (by simp [gsVec_eq_zero_of_not_mem hnot])
    exact hsum_nat.tendsto_sum_nat
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ (weaklyAEMeasurable_iff_gsVec he).mp hA_meas i i) (Eventually.of_forall hlim)

/-- The fiberwise trace norm `x ↦ ‖F x‖` of any weakly a.e.-measurable trace-class field `F` is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_norm_traceClass {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)}
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap)) :
    AEStronglyMeasurable (fun x : X ↦ ‖F x‖) μPl := by
  let T (x : X) : H x →L[ℂ] H x := (F x).toContinuousLinearMap
  have hHS (x : X) : (T x).IsHilbertSchmidt := traceClass_isHilbertSchmidt (F x)
  have hhs_sq_meas : AEStronglyMeasurable (fun x : X ↦ (T x).hilbertSchmidtNorm ^ 2) μPl := by
    have hlim (x : X) :
        Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range N,
            ‖⟪gsVec e (Nat.unpair p).1 x, T x (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)
          atTop (𝓝 ((T x).hilbertSchmidtNorm ^ 2)) :=
      (hasSum_norm_sq_hsEntry he x (hHS x)).tendsto_sum_nat
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
        (((weaklyAEMeasurable_iff_gsVec he).mp hF_meas _ _).norm).pow 2)
      (Eventually.of_forall hlim)
  let r (x : X) : ℝ := (T x).hilbertSchmidtNorm + 1
  have hr_pos (x : X) : 0 < r x := by have := (T x).hilbertSchmidtNorm_nonneg; positivity
  have hr_ge (x : X) : ‖T x‖ ≤ r x := by
    have hE : (T x).hilbertSchmidtEnergy (gsHilbertBasis he x) ≠ ∞ :=
      ((T x).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _).mp (hHS x)
    exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm (T x) (gsHilbertBasis he x) hE).trans
      (le_add_of_nonneg_right zero_le_one)
  have hr_meas : AEStronglyMeasurable r μPl := by
    have h1 : (fun x : X ↦ (T x).hilbertSchmidtNorm) =
        fun x : X ↦ Real.sqrt ((T x).hilbertSchmidtNorm ^ 2) :=
      funext fun x ↦ (Real.sqrt_sq (T x).hilbertSchmidtNorm_nonneg).symm
    exact (h1 ▸ Real.continuous_sqrt.comp_aestronglyMeasurable hhs_sq_meas).add
      aestronglyMeasurable_const
  let Q (x : X) : H x →L[ℂ] H x := (r x ^ 2)⁻¹ • ((T x).adjoint ∘L T x)
  have hQ_nn (x : X) : 0 ≤ Q x :=
    smul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self (T x)))
  have hQ_norm (x : X) : ‖Q x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc (r x ^ 2)⁻¹ * ‖(T x).adjoint ∘L T x‖
        ≤ (r x ^ 2)⁻¹ * (‖(T x).adjoint‖ * ‖T x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (inv_nonneg.mpr (sq_nonneg _))
      _ = (r x ^ 2)⁻¹ * (‖T x‖ ^ 2) := by rw [LinearIsometryEquiv.norm_map, ← sq]
      _ ≤ (r x ^ 2)⁻¹ * (r x ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr_ge x) 2)
            (inv_nonneg.mpr (sq_nonneg _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hr_pos x).ne')
  have hmod_meas : WeaklyAEMeasurable e μPl (fun x ↦ (T x).modulus) := by
    have hinv_meas : AEStronglyMeasurable (fun x : X ↦ (r x ^ 2)⁻¹) μPl :=
      ((hr_meas.pow 2).aemeasurable.inv).aestronglyMeasurable
    have h1 := ((hF_meas.adjoint.comp he hF_meas).smul_real hinv_meas).cfc_of_continuousOn
      he hQ_nn hQ_norm Real.continuous_sqrt.continuousOn |>.smul_real hr_meas
    intro i j
    have heq : (fun x : X ↦ ⟪e i x, (T x).modulus (e j x)⟫_ℂ) =
        fun x : X ↦ ⟪e i x, (r x • cfc Real.sqrt (Q x)) (e j x)⟫_ℂ :=
      funext fun x ↦ by rw [modulus_eq_smul_cfc_sqrt (T x) (hr_pos x)]
    rw [heq]; exact h1 i j
  have htr_meas := aestronglyMeasurable_operatorTrace he
    (fun x ↦ traceClass_modulus_mem (F x)) hmod_meas
  have hre : (fun x : X ↦ ‖F x‖) = fun x : X ↦ ((T x).modulus.operatorTrace).re :=
    funext fun x ↦ by rw [operatorTrace_modulus (F x), Complex.ofReal_re]
  rw [hre]
  exact Complex.continuous_re.comp_aestronglyMeasurable htr_meas

end WeaklyAEMeasurable

end Plancherel

end TopologicalGroup

end PaperLib
