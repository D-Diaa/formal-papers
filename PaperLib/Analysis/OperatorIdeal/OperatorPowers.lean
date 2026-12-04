module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.PositiveTrace
import PaperLib.Analysis.Spectral.CompactCfc

/-!
# Positive Operator Resolvents, Diagonal Functional Calculus, and Hermitian Dilations

This module provides a universe-polymorphic API for bounded operators on real Hilbert spaces,
developed using only standard Lean axioms:

1. An elementary spectral-filter inequality `Real.rpow_div_add_le`.
2. Bounded inverses `ContinuousLinearMap.posAddSmulInv` of `A + lam • id` for positive operators
   `A` and positive scalars `lam`, together with positivity and operator-norm bounds.
3. Algebraic, Hilbert-Schmidt, and trace identities for real rank-one operators.
4. Loewner-order monotonicity for Bochner integrals of positive operators and for the operator
   trace on positive trace-class operators.
5. Diagonal operators `HilbertBasis.diagCLM` on an arbitrary Hilbert basis, including norm,
   Loewner order, continuous functional calculus, square roots, resolvents, and trace.
6. Continuous Hermitian dilations `ContinuousLinearMap.hermitianDilation` on `WithLp 2 (E × F)`,
   including self-adjointness, operator-norm preservation, and even power formulas.
7. An infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

public section

open scoped InnerProductSpace

/-! ### Section 1: Elementary spectral filter -/

namespace Real

/-- Elementary spectral-filter bound: for `0 ≤ x`, `0 < lam`, and `0 ≤ s ≤ 1`,
`x ^ s / (x + lam) ≤ lam ^ (s - 1)`. -/
theorem rpow_div_add_le {x lam s : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ s / (x + lam) ≤ lam ^ (s - 1) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hden : 0 < x + lam := by linarith
  have hamgm : x ^ s * lam ^ (1 - s) ≤ s * x + (1 - s) * lam :=
    Real.geom_mean_le_arith_mean2_weighted hs0 h1s hx hlam.le (by ring)
  have hlin : s * x + (1 - s) * lam ≤ x + lam := by
    have h1 : s * x ≤ 1 * x := mul_le_mul_of_nonneg_right hs1 hx
    have h2 : (1 - s) * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right (by linarith) hlam.le
    linarith
  have hmul : x ^ s * lam ^ (1 - s) ≤ x + lam := hamgm.trans hlin
  rw [div_le_iff₀ hden]
  calc
    x ^ s = x ^ s * lam ^ (1 - s) * lam ^ (s - 1) := by
      rw [mul_assoc, ← Real.rpow_add hlam]
      have : (1 - s) + (s - 1) = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    _ ≤ (x + lam) * lam ^ (s - 1) := by gcongr
    _ = lam ^ (s - 1) * (x + lam) := mul_comm _ _

end Real

/-! ### Section 2: Positive-plus-scalar inverse -/

namespace ContinuousLinearMap

section PosAddSmulInv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `A` is a positive bounded operator on a real Hilbert space and `0 < lam`, then
`A + lam • id` is invertible as a bounded linear operator. -/
theorem isUnit_add_smul_id_of_isPositive {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (A + lam • ContinuousLinearMap.id ℝ H) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (A + lam • ContinuousLinearMap.id ℝ H) (c := ⟨lam, hlam.le⟩) hlam fun x ↦ ?_
  have hinner : ⟪(A + lam • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ =
      ⟪A x, x⟫_ℝ + lam * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left]
  have hpos : 0 ≤ ⟪A x, x⟫_ℝ := hA.inner_nonneg_left x
  have hge : ‖x‖ ^ 2 * lam ≤ ⟪(A + lam • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ := by
    rw [hinner]
    nlinarith
  calc
    ‖x‖ ^ 2 * (⟨lam, hlam.le⟩ : NNReal) = ‖x‖ ^ 2 * lam := rfl
    _ ≤ ⟪(A + lam • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ := hge
    _ ≤ |⟪(A + lam • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ| := le_abs_self _
    _ = ‖⟪(A + lam • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ‖ := (Real.norm_eq_abs _).symm

/-- If `A` is a positive bounded operator on a real Hilbert space and `0 < lam`, then
`A + lam • id` is strictly positive. -/
theorem isStrictlyPositive_add_smul_id {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    IsStrictlyPositive (A + lam • ContinuousLinearMap.id ℝ H) := by
  have hnonneg : 0 ≤ A + lam • ContinuousLinearMap.id ℝ H := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hsmul : (lam • ContinuousLinearMap.id ℝ H).IsPositive := by
      rw [← ContinuousLinearMap.nonneg_iff_isPositive]
      exact smul_nonneg hlam.le (zero_le_one' (H →L[ℝ] H))
    exact hA.add hsmul
  exact (isUnit_add_smul_id_of_isPositive hA hlam).isStrictlyPositive hnonneg

/-- Bounded inverse of `A + lam • id` when `A` is positive and `0 < lam`, and `0` otherwise. -/
noncomputable def posAddSmulInv (A : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  by classical exact
    if h : A.IsPositive ∧ 0 < lam then (isUnit_add_smul_id_of_isPositive h.1 h.2).unit.inv else 0

/-- Unfolding formula for `posAddSmulInv`. -/
theorem posAddSmulInv_def (A : H →L[ℝ] H) (lam : ℝ) :
    posAddSmulInv A lam =
      @dite _ (A.IsPositive ∧ 0 < lam) (Classical.propDecidable _)
        (fun h ↦ (isUnit_add_smul_id_of_isPositive h.1 h.2).unit.inv) (fun _ ↦ 0) := by
  unfold posAddSmulInv
  split_ifs <;> rfl

/-- Left inverse identity for `posAddSmulInv`. -/
theorem posAddSmulInv_comp_self {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    posAddSmulInv A lam ∘L (A + lam • ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℝ H := by
  rw [posAddSmulInv_def]
  split_ifs with h
  · exact (isUnit_add_smul_id_of_isPositive h.1 h.2).unit.inv_val
  · exact (h ⟨hA, hlam⟩).elim

/-- Right inverse identity for `posAddSmulInv`. -/
theorem self_comp_posAddSmulInv {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    (A + lam • ContinuousLinearMap.id ℝ H) ∘L posAddSmulInv A lam =
      ContinuousLinearMap.id ℝ H := by
  rw [posAddSmulInv_def]
  split_ifs with h
  · exact (isUnit_add_smul_id_of_isPositive h.1 h.2).unit.val_inv
  · exact (h ⟨hA, hlam⟩).elim

/-- Pointwise left-cancellation identity for `posAddSmulInv`. -/
theorem posAddSmulInv_apply_add_smul {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    posAddSmulInv A lam ((A + lam • ContinuousLinearMap.id ℝ H) x) = x := by
  have h := congr_arg (fun T : H →L[ℝ] H ↦ T x) (posAddSmulInv_comp_self hA hlam)
  simpa using h

/-- Pointwise right-cancellation identity for `posAddSmulInv`. -/
theorem add_smul_posAddSmulInv_apply {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    (A + lam • ContinuousLinearMap.id ℝ H) (posAddSmulInv A lam x) = x := by
  have h := congr_arg (fun T : H →L[ℝ] H ↦ T x) (self_comp_posAddSmulInv hA hlam)
  simpa using h

/-- The resolvent `posAddSmulInv A lam` of a positive operator is self-adjoint. -/
theorem isSelfAdjoint_posAddSmulInv {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (posAddSmulInv A lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  set u := posAddSmulInv A lam x
  set v := posAddSmulInv A lam y
  have hx : (A + lam • ContinuousLinearMap.id ℝ H) u = x :=
    add_smul_posAddSmulInv_apply hA hlam x
  have hy : (A + lam • ContinuousLinearMap.id ℝ H) v = y :=
    add_smul_posAddSmulInv_apply hA hlam y
  have hsym : (A + lam • ContinuousLinearMap.id ℝ H).IsSymmetric := by
    intro a b
    change ⟪(A + lam • ContinuousLinearMap.id ℝ H) a, b⟫_ℝ =
      ⟪a, (A + lam • ContinuousLinearMap.id ℝ H) b⟫_ℝ
    simp only [add_apply, smul_apply, id_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hsymA : ⟪A a, b⟫_ℝ = ⟪a, A b⟫_ℝ := hA.isSymmetric a b
    rw [hsymA]
  calc
    ⟪u, y⟫_ℝ = ⟪u, (A + lam • ContinuousLinearMap.id ℝ H) v⟫_ℝ := by rw [hy]
    _ = ⟪(A + lam • ContinuousLinearMap.id ℝ H) u, v⟫_ℝ := (hsym u v).symm
    _ = ⟪x, v⟫_ℝ := by rw [hx]

/-- The resolvent `posAddSmulInv A lam` of a positive operator is positive. -/
theorem isPositive_posAddSmulInv {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    (posAddSmulInv A lam).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_posAddSmulInv hA hlam), fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  set y := posAddSmulInv A lam x
  have hx : (A + lam • ContinuousLinearMap.id ℝ H) y = x :=
    add_smul_posAddSmulInv_apply hA hlam x
  have hpos : 0 ≤ ⟪A y, y⟫_ℝ := hA.inner_nonneg_left y
  have hinner : ⟪y, x⟫_ℝ = ⟪A y, y⟫_ℝ + lam * ‖y‖ ^ 2 := by
    rw [← hx, real_inner_comm]
    simp [inner_add_left, inner_smul_left]
  rw [hinner]
  nlinarith [sq_nonneg ‖y‖]

/-- Operator-norm bound `‖posAddSmulInv A lam‖ ≤ lam⁻¹`. -/
theorem norm_posAddSmulInv_le {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖posAddSmulInv A lam‖ ≤ lam⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun x ↦ ?_
  set y := posAddSmulInv A lam x
  have hx : (A + lam • ContinuousLinearMap.id ℝ H) y = x :=
    add_smul_posAddSmulInv_apply hA hlam x
  have hpos : 0 ≤ ⟪A y, y⟫_ℝ := hA.inner_nonneg_left y
  have h1 : lam * ‖y‖ ^ 2 ≤ ⟪x, y⟫_ℝ := by
    rw [← hx]
    simp only [add_apply, smul_apply, id_apply, inner_add_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    linarith
  have h2 : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h3 : lam * ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1.trans h2
  by_cases hy : ‖y‖ = 0
  · rw [hy]
    exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg x)
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have h4 : lam * ‖y‖ ≤ ‖x‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' hlam]
    exact h4

/-- Contraction bound `‖A ∘L posAddSmulInv A lam‖ ≤ 1` for positive `A` and `0 < lam`. -/
theorem comp_posAddSmulInv_norm_le_one {A : H →L[ℝ] H} (hA : A.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖A ∘L posAddSmulInv A lam‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, comp_apply]
  set y := posAddSmulInv A lam x
  have hx : A y + lam • y = x := by
    simpa using add_smul_posAddSmulInv_apply hA hlam x
  have hpos : 0 ≤ ⟪A y, y⟫_ℝ := hA.inner_nonneg_left y
  have hsq : ‖A y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hx, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le]
    nlinarith [sq_nonneg (lam * ‖y‖)]
  nlinarith [norm_nonneg (A y), norm_nonneg x]

end PosAddSmulInv

/-! ### Section 3: Rank-one powers, adjoints, Hilbert-Schmidt norm, and trace -/

section RankOne

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Adjoint of a real rank-one operator `rankOne ℝ u v` is `rankOne ℝ v u`. -/
theorem adjoint_rankOne_real (u : F) (v : E) :
    (InnerProductSpace.rankOne ℝ u v).adjoint = InnerProductSpace.rankOne ℝ v u :=
  InnerProductSpace.adjoint_rankOne u v

/-- Gram product `(rankOne ℝ u v)† ∘L rankOne ℝ u v = ‖u‖² • rankOne ℝ v v`. -/
theorem adjoint_rankOne_comp_rankOne (u : F) (v : E) :
    (InnerProductSpace.rankOne ℝ u v).adjoint ∘L InnerProductSpace.rankOne ℝ u v =
      (‖u‖ ^ 2) • InnerProductSpace.rankOne ℝ v v := by
  ext x
  rw [adjoint_rankOne_real]
  simp only [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, smul_smul]
  ring_nf

/-- Outer product `rankOne ℝ u v ∘L (rankOne ℝ u v)† = ‖v‖² • rankOne ℝ u u`. -/
theorem rankOne_comp_adjoint_rankOne (u : F) (v : E) :
    InnerProductSpace.rankOne ℝ u v ∘L (InnerProductSpace.rankOne ℝ u v).adjoint =
      (‖v‖ ^ 2) • InnerProductSpace.rankOne ℝ u u := by
  ext y
  rw [adjoint_rankOne_real]
  simp only [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, smul_smul]
  ring_nf

/-- Positive powers of a symmetric real rank-one operator:
`(rankOne ℝ u u) ^ (k + 1) = ‖u‖ ^ (2 * k) • rankOne ℝ u u`. -/
theorem rankOne_self_pow_succ (u : E) (k : ℕ) :
    (InnerProductSpace.rankOne ℝ u u) ^ (k + 1) =
      (‖u‖ ^ (2 * k)) • InnerProductSpace.rankOne ℝ u u := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc]
    have hcomp :
        InnerProductSpace.rankOne ℝ u u * InnerProductSpace.rankOne ℝ u u =
          (‖u‖ ^ 2) • InnerProductSpace.rankOne ℝ u u := by
      simpa [ContinuousLinearMap.mul_def, adjoint_rankOne_real] using
        adjoint_rankOne_comp_rankOne u u
    rw [hcomp, smul_smul]
    congr 1
    ring

/-- Hilbert-Schmidt norm of a real rank-one operator:
`‖rankOne ℝ u v‖_HS = ‖u‖ * ‖v‖`. -/
theorem hilbertSchmidtNorm_rankOne_real (u : F) (v : E) :
    (InnerProductSpace.rankOne ℝ u v).hilbertSchmidtNorm = ‖u‖ * ‖v‖ := by
  have heq : InnerProductSpace.rankOne ℝ u v = (innerSL ℝ v).smulRight u := by
    ext x
    simp [InnerProductSpace.rankOne_apply, smulRight_apply]
  rw [heq, ContinuousLinearMap.hilbertSchmidtNorm_rankOne v u, mul_comm]

/-- Operator trace of a symmetric real rank-one operator:
`tr(rankOne ℝ u u) = ‖u‖ ^ 2`. -/
theorem operatorTrace_rankOne_self (u : E) :
    (InnerProductSpace.rankOne ℝ u u).operatorTrace = ‖u‖ ^ 2 := by
  rw [ContinuousLinearMap.operatorTrace_rankOne u u, real_inner_self_eq_norm_sq]

end RankOne

/-! ### Section 4: Bochner integral Loewner monotonicity and trace monotonicity -/

section IntegralAndTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Bochner integral of an a.e.-positive integrable operator-valued map is positive. -/
theorem isPositive_integral_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {A : Ω → H →L[ℝ] H} (hInt : MeasureTheory.Integrable A μ)
    (hpos : ∀ᵐ ω ∂μ, (A ω).IsPositive) :
    (∫ ω, A ω ∂μ).IsPositive := by
  have heval (x y : H) :
      ⟪(∫ ω, A ω ∂μ) x, y⟫_ℝ = ∫ ω, ⟪A ω x, y⟫_ℝ ∂μ := by
    let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)
    have hL : L (∫ ω, A ω ∂μ) = ∫ ω, L (A ω) ∂μ := (L.integral_comp_comm hInt).symm
    simpa [L, real_inner_comm] using hL
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(∫ ω, A ω ∂μ) x, y⟫_ℝ = ⟪x, (∫ ω, A ω ∂μ) y⟫_ℝ
    rw [heval x y, real_inner_comm, heval y x]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hpos] with ω hω
    have hsymω : ⟪A ω x, y⟫_ℝ = ⟪x, A ω y⟫_ℝ := hω.isSymmetric x y
    rw [hsymω, real_inner_comm]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, heval x x]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [hpos] with ω hω
    exact hω.inner_nonneg_left x

/-- Loewner-order monotonicity of the Bochner integral for integrable operator-valued maps. -/
theorem integral_le_integral_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {A B : Ω → H →L[ℝ] H}
    (hA : MeasureTheory.Integrable A μ) (hB : MeasureTheory.Integrable B μ)
    (hle : ∀ᵐ ω ∂μ, A ω ≤ B ω) :
    ∫ ω, A ω ∂μ ≤ ∫ ω, B ω ∂μ := by
  have hsub_pos : (∫ ω, (B ω - A ω) ∂μ).IsPositive := by
    refine isPositive_integral_of_ae (hB.sub hA) ?_
    filter_upwards [hle] with ω hω
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    exact sub_nonneg.mpr hω
  rw [MeasureTheory.integral_sub hB hA, ← ContinuousLinearMap.nonneg_iff_isPositive] at hsub_pos
  exact sub_nonneg.mp hsub_pos

/-- Domination in the Loewner order preserves finiteness of the nuclear norm. -/
theorem nuclearENorm_lt_top_of_le {A B : H →L[ℝ] H} (hA : A.IsPositive) (hAB : A ≤ B)
    (hBTr : B.nuclearENorm < ⊤) :
    A.nuclearENorm < ⊤ :=
  lt_of_le_of_lt (hA.nuclearENorm_le_of_le hAB) hBTr

/-- A positive trace-class operator on a real Hilbert space has nonnegative operator trace. -/
theorem operatorTrace_nonneg_of_isPositive {A : H →L[ℝ] H} (hA : A.IsPositive)
    (hTr : A.nuclearENorm < ⊤) :
    0 ≤ A.operatorTrace := by
  have hmem :
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hTr)
  have heq : A.operatorTrace = A.nuclearENorm.toReal := by
    simpa using hA.re_operatorTrace_eq_nuclearENorm_toReal hmem
  rw [heq]
  exact ENNReal.toReal_nonneg

/-- Loewner-order monotonicity of the operator trace on positive trace-class operators. -/
theorem operatorTrace_mono_of_le {A B : H →L[ℝ] H} (hA : A.IsPositive) (hAB : A ≤ B)
    (hBTr : B.nuclearENorm < ⊤) :
    A.operatorTrace ≤ B.operatorTrace := by
  have hBmem :
      B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hBTr)
  simpa using hA.re_operatorTrace_le_of_le hAB hBmem

/-- The operator norm of a positive trace-class operator is bounded above by its trace. -/
theorem opNorm_le_operatorTrace_of_isPositive {A : H →L[ℝ] H} (hA : A.IsPositive)
    (hTr : A.nuclearENorm < ⊤) :
    ‖A‖ ≤ A.operatorTrace := by
  have hmem :
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hTr)
  have heq : A.operatorTrace = A.nuclearENorm.toReal := by
    simpa using hA.re_operatorTrace_eq_nuclearENorm_toReal hmem
  rw [heq, ← ENNReal.toReal_ofReal (norm_nonneg A)]
  refine ENNReal.toReal_mono hTr.ne ?_
  simpa [ofReal_norm] using ContinuousLinearMap.enorm_le_nuclearENorm A

end IntegralAndTrace

end ContinuousLinearMap

/-! ### Section 5: Diagonal operators on a `HilbertBasis` -/

namespace HilbertBasis

section DiagCLM

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded diagonal operator associated to a Hilbert basis `b` and a bounded real sequence `d`. -/
noncomputable def diagCLM (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) : H →L[ℝ] H :=
  (b.repr.symm : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H) ∘L lp.diagonalCLM (p := 2) d ∘L
    (b.repr : H →L[ℝ] lp (fun _ : ι ↦ ℝ) 2)

/-- Unfolding identity for `HilbertBasis.diagCLM`. -/
theorem diagCLM_def (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) :
    b.diagCLM d =
      (b.repr.symm : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H) ∘L lp.diagonalCLM (p := 2) d ∘L
        (b.repr : H →L[ℝ] lp (fun _ : ι ↦ ℝ) 2) := by
  unfold diagCLM
  rfl

/-- Action of `b.diagCLM d` in the coordinate representation `b.repr`. -/
@[simp]
theorem diagCLM_repr_apply (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) (x : H) (i : ι) :
    b.repr (b.diagCLM d x) i = d i * b.repr x i := by
  simp [diagCLM_def, lp.diagonalCLM_apply]

/-- Action of `b.diagCLM d` on a basis vector `b i`. -/
@[simp]
theorem diagCLM_apply_basis (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) (i : ι) :
    b.diagCLM d (b i) = d i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [diagCLM_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The diagonal operator with zero entries is zero. -/
@[simp]
theorem diagCLM_zero (b : HilbertBasis ι ℝ H) : b.diagCLM 0 = 0 := by
  ext x
  apply b.repr.injective
  ext i
  simp

/-- The diagonal operator with unit entries is the identity operator. -/
@[simp]
theorem diagCLM_one (b : HilbertBasis ι ℝ H) :
    b.diagCLM 1 = ContinuousLinearMap.id ℝ H := by
  ext x
  apply b.repr.injective
  ext i
  simp

/-- Additivity of `HilbertBasis.diagCLM`. -/
theorem diagCLM_add (b : HilbertBasis ι ℝ H) (d₁ d₂ : lp (fun _ : ι ↦ ℝ) ⊤) :
    b.diagCLM (d₁ + d₂) = b.diagCLM d₁ + b.diagCLM d₂ := by
  ext x
  apply b.repr.injective
  ext i
  simp [add_mul]

/-- Scalar homogeneity of `HilbertBasis.diagCLM`. -/
theorem diagCLM_smul (b : HilbertBasis ι ℝ H) (c : ℝ) (d : lp (fun _ : ι ↦ ℝ) ⊤) :
    b.diagCLM (c • d) = c • b.diagCLM d := by
  ext x
  apply b.repr.injective
  ext i
  simp [mul_assoc]

/-- Multiplicativity of `HilbertBasis.diagCLM`. -/
theorem diagCLM_mul (b : HilbertBasis ι ℝ H) (d₁ d₂ : lp (fun _ : ι ↦ ℝ) ⊤) :
    b.diagCLM (d₁ * d₂) = b.diagCLM d₁ ∘L b.diagCLM d₂ := by
  ext x
  apply b.repr.injective
  ext i
  simp [mul_assoc]

/-- Operator norm of `b.diagCLM d` equals the `ℓ^∞` norm `‖d‖`. -/
theorem opNorm_diagCLM (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) :
    ‖b.diagCLM d‖ = ‖d‖ := by
  have h1 : ‖b.diagCLM d‖ = ‖lp.diagonalCLM (p := 2) d‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx : ‖b.diagCLM d x‖ = ‖lp.diagonalCLM (p := 2) d (b.repr x)‖ := by
        rw [diagCLM_def]
        simp
      rw [hx]
      calc
        ‖lp.diagonalCLM (p := 2) d (b.repr x)‖ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖lp.diagonalCLM (p := 2) d‖ * ‖x‖ := by rw [b.repr.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have hy : ‖lp.diagonalCLM (p := 2) d y‖ = ‖b.diagCLM d (b.repr.symm y)‖ := by
        rw [diagCLM_def]
        simp
      rw [hy]
      calc
        ‖b.diagCLM d (b.repr.symm y)‖ ≤ ‖b.diagCLM d‖ * ‖b.repr.symm y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖b.diagCLM d‖ * ‖y‖ := by rw [b.repr.symm.norm_map]
  rw [h1, lp.norm_diagonalCLM]

variable [CompleteSpace H]

/-- Every real diagonal operator `b.diagCLM d` is self-adjoint. -/
theorem isSelfAdjoint_diagCLM (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤) :
    IsSelfAdjoint (b.diagCLM d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hsa : IsSelfAdjoint (lp.diagonalCLM (p := 2) d) :=
    (lp.isSelfAdjoint_diagonalCLM_iff d).mpr fun _ ↦ star_trivial _
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  calc
    ⟪b.diagCLM d x, y⟫_ℝ = ⟪b.repr (b.diagCLM d x), b.repr y⟫_ℝ :=
      (b.repr.inner_map_map _ _).symm
    _ = ⟪lp.diagonalCLM (p := 2) d (b.repr x), b.repr y⟫_ℝ := by
      simp [diagCLM_def]
    _ = ⟪b.repr x, lp.diagonalCLM (p := 2) d (b.repr y)⟫_ℝ := hsym _ _
    _ = ⟪b.repr x, b.repr (b.diagCLM d y)⟫_ℝ := by
      simp [diagCLM_def]
    _ = ⟪x, b.diagCLM d y⟫_ℝ := b.repr.inner_map_map _ _

/-- A diagonal operator with nonnegative entries is positive. -/
theorem isPositive_diagCLM (b : HilbertBasis ι ℝ H) {d : lp (fun _ : ι ↦ ℝ) ⊤}
    (hd : ∀ i, 0 ≤ d i) :
    (b.diagCLM d).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (b.isSelfAdjoint_diagCLM d),
    fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  have hpos : (lp.diagonalCLM (p := 2) d).IsPositive :=
    (lp.isPositive_diagonalCLM_iff d).mpr hd
  calc
    0 ≤ ⟪lp.diagonalCLM (p := 2) d (b.repr x), b.repr x⟫_ℝ := hpos.inner_nonneg_left _
    _ = ⟪b.repr (b.diagCLM d x), b.repr x⟫_ℝ := by simp [diagCLM_def]
    _ = ⟪b.diagCLM d x, x⟫_ℝ := b.repr.inner_map_map _ _

/-- Entrywise inequality on diagonal entries implies the Loewner order inequality. -/
theorem diagCLM_le_diagCLM (b : HilbertBasis ι ℝ H) {d₁ d₂ : lp (fun _ : ι ↦ ℝ) ⊤}
    (hle : ∀ i, d₁ i ≤ d₂ i) :
    b.diagCLM d₁ ≤ b.diagCLM d₂ := by
  have hsub : b.diagCLM (d₂ - d₁) = b.diagCLM d₂ - b.diagCLM d₁ := by
    ext x
    apply b.repr.injective
    ext i
    simp [sub_mul]
  have hpos : (b.diagCLM d₂ - b.diagCLM d₁).IsPositive := by
    rw [← hsub]
    exact b.isPositive_diagCLM fun i ↦ sub_nonneg.mpr (hle i)
  rw [← ContinuousLinearMap.nonneg_iff_isPositive] at hpos
  exact sub_nonneg.mp hpos

/-- Action of the continuous functional calculus of `b.diagCLM d` on basis vectors. -/
theorem cfc_diagCLM_apply_basis (b : HilbertBasis ι ℝ H) (d : lp (fun _ : ι ↦ ℝ) ⊤)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ (b.diagCLM d))) (i : ι) :
    cfc f (b.diagCLM d) (b i) = f (d i) • b i :=
  ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuousOn
    (b.isSelfAdjoint_diagCLM d) hf (b.diagCLM_apply_basis d i)

/-- Action of the positive square root `CFC.sqrt (b.diagCLM d)` on basis vectors. -/
theorem cfc_sqrt_diagCLM_apply_basis (b : HilbertBasis ι ℝ H) {d : lp (fun _ : ι ↦ ℝ) ⊤}
    (hd : ∀ i, 0 ≤ d i) (i : ι) :
    CFC.sqrt (b.diagCLM d) (b i) = Real.sqrt (d i) • b i := by
  have hdSqrt_mem : Memℓp (fun j ↦ Real.sqrt (d j)) ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨Real.sqrt ‖d‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt
      ((le_abs_self _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero d j))
  let dSqrt : lp (fun _ : ι ↦ ℝ) ⊤ := ⟨fun j ↦ Real.sqrt (d j), hdSqrt_mem⟩
  have hsq : b.diagCLM dSqrt * b.diagCLM dSqrt = b.diagCLM d := by
    rw [ContinuousLinearMap.mul_def, ← b.diagCLM_mul]
    congr 1
    ext j
    exact Real.mul_self_sqrt (hd j)
  have hsqrt : CFC.sqrt (b.diagCLM d) = b.diagCLM dSqrt :=
    (CFC.sqrt_eq_iff (b.diagCLM d) (b.diagCLM dSqrt)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (b.isPositive_diagCLM hd))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (b.isPositive_diagCLM fun j ↦ Real.sqrt_nonneg (d j)))).mpr hsq
  rw [hsqrt, b.diagCLM_apply_basis]

/-- Action of the resolvent `posAddSmulInv (b.diagCLM d) lam` on basis vectors. -/
theorem posAddSmulInv_diagCLM_apply_basis (b : HilbertBasis ι ℝ H) {d : lp (fun _ : ι ↦ ℝ) ⊤}
    (hd : ∀ i, 0 ≤ d i) {lam : ℝ} (hlam : 0 < lam) (i : ι) :
    ContinuousLinearMap.posAddSmulInv (b.diagCLM d) lam (b i) = (d i + lam)⁻¹ • b i := by
  have hpos := b.isPositive_diagCLM hd
  have hne : d i + lam ≠ 0 := (add_pos_of_nonneg_of_pos (hd i) hlam).ne'
  have heig :
      (b.diagCLM d + lam • ContinuousLinearMap.id ℝ H) ((d i + lam)⁻¹ • b i) = b i := by
    rw [map_smul, add_apply, smul_apply, ContinuousLinearMap.id_apply, b.diagCLM_apply_basis,
      ← add_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  calc
    ContinuousLinearMap.posAddSmulInv (b.diagCLM d) lam (b i) =
        ContinuousLinearMap.posAddSmulInv (b.diagCLM d) lam
          ((b.diagCLM d + lam • ContinuousLinearMap.id ℝ H) ((d i + lam)⁻¹ • b i)) := by
      rw [heig]
    _ = (d i + lam)⁻¹ • b i :=
      ContinuousLinearMap.posAddSmulInv_apply_add_smul hpos hlam _

/-- A positive diagonal operator with summable entries has finite nuclear norm. -/
theorem nuclearENorm_diagCLM_lt_top (b : HilbertBasis ι ℝ H) {d : lp (fun _ : ι ↦ ℝ) ⊤}
    (hd : ∀ i, 0 ≤ d i) (hsum : Summable (fun i ↦ d i)) :
    (b.diagCLM d).nuclearENorm < ⊤ := by
  have hpos := b.isPositive_diagCLM hd
  have hdiag : ∀ i, RCLike.re ⟪b i, b.diagCLM d (b i)⟫_ℝ = d i := by
    intro i
    rw [b.diagCLM_apply_basis, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one]
    rfl
  have hmem :
      b.diagCLM d ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rw [← hpos.summable_re_inner_iff_mem_traceClass b]
    simp_rw [hdiag]
    exact hsum
  exact TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hmem)

/-- The operator trace of a positive summable diagonal operator equals the sum of its entries. -/
theorem operatorTrace_diagCLM_eq_tsum (b : HilbertBasis ι ℝ H) {d : lp (fun _ : ι ↦ ℝ) ⊤}
    (hd : ∀ i, 0 ≤ d i) (hsum : Summable (fun i ↦ d i)) :
    (b.diagCLM d).operatorTrace = ∑' i, d i := by
  have hmem :
      b.diagCLM d ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr
        (b.nuclearENorm_diagCLM_lt_top hd hsum))
  have hdiag : ∀ i, ⟪b i, b.diagCLM d (b i)⟫_ℝ = d i := by
    intro i
    rw [b.diagCLM_apply_basis, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one]
  have htsum := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b
  rw [← htsum]
  simp_rw [hdiag]

end DiagCLM

end HilbertBasis

/-! ### Section 6: Continuous Hermitian dilation -/

namespace ContinuousLinearMap

section HermitianDilation

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private noncomputable def hermitianDilationLinear (A : E →L[ℝ] F) :
    WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (A.adjoint (WithLp.ofLp x).2, A (WithLp.ofLp x).1)
  map_add' x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp

/-- Continuous Hermitian (Jordan-Wielandt) dilation of a bounded linear operator `A : E →L[ℝ] F`,
acting on `WithLp 2 (E × F)` by `(x, y) ↦ (A† y, A x)`. -/
noncomputable def hermitianDilation (A : E →L[ℝ] F) :
    WithLp 2 (E × F) →L[ℝ] WithLp 2 (E × F) :=
  (hermitianDilationLinear A).mkContinuous ‖A‖ fun x ↦ by
    have hsq : ‖hermitianDilationLinear A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖A.adjoint (WithLp.ofLp x).2‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖(WithLp.ofLp x).2‖ ^ 2 := by
        have hb := ContinuousLinearMap.le_opNorm A.adjoint (WithLp.ofLp x).2
        rw [LinearIsometryEquiv.norm_map] at hb
        nlinarith [norm_nonneg (A.adjoint (WithLp.ofLp x).2),
          mul_nonneg (norm_nonneg A) (norm_nonneg (WithLp.ofLp x).2)]
      have h2 : ‖A (WithLp.ofLp x).1‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 := by
        have hb := ContinuousLinearMap.le_opNorm A (WithLp.ofLp x).1
        nlinarith [norm_nonneg (A (WithLp.ofLp x).1),
          mul_nonneg (norm_nonneg A) (norm_nonneg (WithLp.ofLp x).1)]
      change ‖A.adjoint (WithLp.ofLp x).2‖ ^ 2 + ‖A (WithLp.ofLp x).1‖ ^ 2 ≤
        ‖A‖ ^ 2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2)
      linarith
    nlinarith [norm_nonneg (hermitianDilationLinear A x),
      mul_nonneg (norm_nonneg A) (norm_nonneg x)]

/-- Unfolding formula for `ContinuousLinearMap.hermitianDilation`. -/
theorem hermitianDilation_def (A : E →L[ℝ] F) :
    ⇑A.hermitianDilation =
      fun x ↦ WithLp.toLp 2 (A.adjoint (WithLp.ofLp x).2, A (WithLp.ofLp x).1) := by
  ext x
  unfold hermitianDilation
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.hermitianDilation`. -/
@[simp]
theorem hermitianDilation_apply (A : E →L[ℝ] F) (x : WithLp 2 (E × F)) :
    A.hermitianDilation x =
      WithLp.toLp 2 (A.adjoint (WithLp.ofLp x).2, A (WithLp.ofLp x).1) :=
  congr_fun (hermitianDilation_def A) x

/-- The Hermitian dilation of the zero operator is zero. -/
@[simp]
theorem hermitianDilation_zero :
    (0 : E →L[ℝ] F).hermitianDilation = 0 := by
  ext x
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp

/-- Additivity of `ContinuousLinearMap.hermitianDilation`. -/
theorem hermitianDilation_add (A B : E →L[ℝ] F) :
    (A + B).hermitianDilation = A.hermitianDilation + B.hermitianDilation := by
  ext x
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp

/-- Negation equivariance of `ContinuousLinearMap.hermitianDilation`. -/
theorem hermitianDilation_neg (A : E →L[ℝ] F) :
    (-A).hermitianDilation = -A.hermitianDilation := by
  ext x
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp

/-- Subtractivity of `ContinuousLinearMap.hermitianDilation`. -/
theorem hermitianDilation_sub (A B : E →L[ℝ] F) :
    (A - B).hermitianDilation = A.hermitianDilation - B.hermitianDilation := by
  ext x
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp

/-- Real scalar homogeneity of `ContinuousLinearMap.hermitianDilation`. -/
theorem hermitianDilation_smul (c : ℝ) (A : E →L[ℝ] F) :
    (c • A).hermitianDilation = c • A.hermitianDilation := by
  ext x
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp

/-- The continuous Hermitian dilation is self-adjoint. -/
theorem isSelfAdjoint_hermitianDilation (A : E →L[ℝ] F) :
    IsSelfAdjoint A.hermitianDilation := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(WithLp.ofLp (A.hermitianDilation x)).1, (WithLp.ofLp y).1⟫_ℝ +
      ⟪(WithLp.ofLp (A.hermitianDilation x)).2, (WithLp.ofLp y).2⟫_ℝ =
    ⟪(WithLp.ofLp x).1, (WithLp.ofLp (A.hermitianDilation y)).1⟫_ℝ +
      ⟪(WithLp.ofLp x).2, (WithLp.ofLp (A.hermitianDilation y)).2⟫_ℝ
  simp only [hermitianDilation_apply, WithLp.ofLp_toLp]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The continuous Hermitian dilation preserves the operator norm: `‖A.hermitianDilation‖ = ‖A‖`. -/
theorem norm_hermitianDilation (A : E →L[ℝ] F) :
    ‖A.hermitianDilation‖ = ‖A‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm1 : ‖A x‖ = ‖A.hermitianDilation (WithLp.toLp 2 (x, (0 : F)))‖ := by
      have hsq : ‖A.hermitianDilation (WithLp.toLp 2 (x, (0 : F)))‖ ^ 2 = ‖A x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [hermitianDilation_apply]
      nlinarith [norm_nonneg (A x), norm_nonneg (A.hermitianDilation (WithLp.toLp 2 (x, (0 : F))))]
    have hnorm2 : ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖ := by
      have hsq : ‖WithLp.toLp 2 (x, (0 : F))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (x, (0 : F)))]
    rw [hnorm1, ← hnorm2]
    exact ContinuousLinearMap.le_opNorm A.hermitianDilation _

/-- Square of the Hermitian dilation acts block-diagonally as `(A† ∘L A, A ∘L A†)`. -/
theorem hermitianDilation_pow_two_apply (A : E →L[ℝ] F) (x : WithLp 2 (E × F)) :
    (A.hermitianDilation ^ 2) x =
      WithLp.toLp 2
        ((A.adjoint ∘L A) (WithLp.ofLp x).1, (A ∘L A.adjoint) (WithLp.ofLp x).2) := by
  rw [pow_two, mul_apply_eq_comp]
  simp [hermitianDilation_apply, comp_apply]

/-- Even powers of the Hermitian dilation act block-diagonally as
`((A† ∘L A)^m, (A ∘L A†)^m)`. -/
theorem hermitianDilation_pow_two_mul_apply (A : E →L[ℝ] F) (m : ℕ) (x : WithLp 2 (E × F)) :
    (A.hermitianDilation ^ (2 * m)) x =
      WithLp.toLp 2
        (((A.adjoint ∘L A) ^ m) (WithLp.ofLp x).1, ((A ∘L A.adjoint) ^ m) (WithLp.ofLp x).2) := by
  induction m generalizing x with
  | zero =>
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, hermitianDilation_pow_two_apply, ih]
    simp [pow_succ, mul_apply_eq_comp]

end HermitianDilation

end ContinuousLinearMap

/-! ### Section 7: Infinite-dimensional non-vacuity witness -/

namespace HilbertBasis

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the geometric diagonal
operator `diag((1 / 2)^n)` is positive, trace-class with trace `2`, and satisfies the explicit
resolvent identity on every canonical basis vector. -/
theorem exists_infiniteDim_diagCLM_witness :
    ∃ (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (d : lp (fun _ : ℕ ↦ ℝ) ⊤),
      (∀ i, d i = (1 / 2 : ℝ) ^ i) ∧
      (b.diagCLM d).IsPositive ∧
      (b.diagCLM d).nuclearENorm < ⊤ ∧
      (b.diagCLM d).operatorTrace = 2 ∧
      ∀ (lam : ℝ), 0 < lam → ∀ i : ℕ,
        ContinuousLinearMap.posAddSmulInv (b.diagCLM d) lam (b i) =
          ((1 / 2 : ℝ) ^ i + lam)⁻¹ • b i := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hd_mem : Memℓp (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (pow_nonneg hhalf0 i)]
    exact pow_le_one₀ hhalf0 hhalf1.le
  let d : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun i ↦ (1 / 2 : ℝ) ^ i, hd_mem⟩
  have hd_nonneg : ∀ i : ℕ, 0 ≤ d i := fun i ↦ pow_nonneg hhalf0 i
  have hd_sum : Summable (fun i ↦ d i) :=
    summable_geometric_of_lt_one hhalf0 hhalf1
  have htsum : ∑' i : ℕ, d i = 2 := by
    change ∑' i : ℕ, (1 / 2 : ℝ) ^ i = 2
    rw [tsum_geometric_of_lt_one hhalf0 hhalf1]
    norm_num
  refine ⟨b, d, fun _ ↦ rfl, b.isPositive_diagCLM hd_nonneg,
    b.nuclearENorm_diagCLM_lt_top hd_nonneg hd_sum, ?_, ?_⟩
  · rw [b.operatorTrace_diagCLM_eq_tsum hd_nonneg hd_sum, htsum]
  · intro lam hlam i
    simpa [d] using b.posAddSmulInv_diagCLM_apply_basis hd_nonneg hlam i

end HilbertBasis
