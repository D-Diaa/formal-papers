/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Vector-Valued Taylor Polynomials and Constrained Variational Tensor Steps

Vector-valued (operator) Taylor polynomials, integral remainder bounds under Lipschitz continuity of
the $m$-th iterated Fréchet derivative on convex sets, gradient-operator specializations for scalar
functions with Lipschitz $p$-th derivatives, and constrained $p$-th order variational tensor steps
in real inner product spaces. All results are proved under standard Lean axioms.

## Main declarations

1. **Vector-valued (operator) Taylor polynomial**:
   - `Optimization.operatorTaylorPoly`, `Optimization.operatorTaylorPoly_def`,
     `Optimization.operatorTaylorPoly_zero`, `Optimization.operatorTaylorPoly_one`,
     `Optimization.operatorTaylorPoly_succ`, `Optimization.operatorTaylorPoly_self`,
     `Optimization.operatorTaylorPoly_add`, `Optimization.operatorTaylorPoly_const_smul`,
     `Optimization.operatorTaylorPoly_real_eq_highOrderTaylorPoly`.
2. **Vector-valued Taylor remainder bounds and gradient specialization**:
   - `Optimization.norm_sub_operatorTaylorPoly_le_of_contDiffAt`,
     `Optimization.norm_sub_operatorTaylorPoly_le`,
     `Optimization.norm_iteratedFDeriv_gradient_sub_eq`,
     `Optimization.norm_iteratedFDeriv_gradient_sub_le`,
     `Optimization.norm_gradient_sub_operatorTaylorPoly_le`,
     `Optimization.HasLipschitzIteratedFDeriv.norm_gradient_sub_operatorTaylorPoly_le`.
3. **Constrained $p$-th order variational tensor step**:
   - `Optimization.IsVariationalTensorStep`, `Optimization.isVariationalTensorStep_def`,
     `Optimization.isVariationalTensorStep_iff`, `Optimization.IsVariationalTensorStep.mem`,
     `Optimization.IsVariationalTensorStep.inner_nonneg`,
     `Optimization.IsVariationalTensorStep.neg_mem_normalCone`,
     `Optimization.isVariationalTensorStep_iff_isVariationalInequalitySol`,
     `Optimization.isVariationalTensorStep_one_iff_metricProj`,
     `Optimization.IsVariationalTensorStep.inexactProxBound_of_gradient`.
4. **Benchmark and sharpness witnesses**:
   - `Optimization.isVariationalTensorStep_one_Icc_witness`,
     `Optimization.isVariationalTensorStep_two_cubic_witness`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Section 1: Vector-Valued (Operator) Taylor Polynomial -/

section OperatorTaylorPoly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $m$-th order vector-valued (operator) Taylor polynomial of `F : E → E` around `zBar`
evaluated at `z`:
`∑ k ∈ Finset.range (m + 1), (k! : ℝ)⁻¹ • iteratedFDeriv ℝ k F zBar (fun _ : Fin k ↦ z - zBar)`. -/
noncomputable def operatorTaylorPoly (F : E → E) (m : ℕ) (zBar z : E) : E :=
  ∑ k ∈ Finset.range (m + 1),
    ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k F zBar (fun _ : Fin k ↦ z - zBar)

/-- Definitional unfolding of `Optimization.operatorTaylorPoly`. -/
theorem operatorTaylorPoly_def (F : E → E) (m : ℕ) (zBar z : E) :
    operatorTaylorPoly F m zBar z =
      ∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k F zBar (fun _ : Fin k ↦ z - zBar) := by
  rfl

/-- The zeroth-order operator Taylor polynomial is the constant value `F zBar`. -/
@[simp, grind =]
theorem operatorTaylorPoly_zero (F : E → E) (zBar z : E) :
    operatorTaylorPoly F 0 zBar z = F zBar := by
  simp [operatorTaylorPoly_def]

/-- The first-order operator Taylor polynomial is the affine linearization
`F zBar + fderiv ℝ F zBar (z - zBar)`. -/
theorem operatorTaylorPoly_one (F : E → E) (zBar z : E) :
    operatorTaylorPoly F 1 zBar z = F zBar + fderiv ℝ F zBar (z - zBar) := by
  simp [operatorTaylorPoly_def, Finset.sum_range_succ, iteratedFDeriv_one_apply]

/-- Recurrence relating the `(m + 1)`-th and `m`-th operator Taylor polynomials. -/
theorem operatorTaylorPoly_succ (F : E → E) (m : ℕ) (zBar z : E) :
    operatorTaylorPoly F (m + 1) zBar z =
      operatorTaylorPoly F m zBar z +
        (((m + 1).factorial : ℝ)⁻¹) •
          iteratedFDeriv ℝ (m + 1) F zBar (fun _ : Fin (m + 1) ↦ z - zBar) := by
  rw [operatorTaylorPoly_def, operatorTaylorPoly_def, Finset.sum_range_succ]

/-- Evaluating the operator Taylor polynomial at its expansion point `zBar` returns `F zBar`. -/
@[simp, grind =]
theorem operatorTaylorPoly_self (F : E → E) (m : ℕ) (zBar : E) :
    operatorTaylorPoly F m zBar zBar = F zBar := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [operatorTaylorPoly_succ, ih, sub_self]
    have hzero : iteratedFDeriv ℝ (m + 1) F zBar (fun _ : Fin (m + 1) ↦ (0 : E)) = 0 :=
      (iteratedFDeriv ℝ (m + 1) F zBar).map_coord_zero (0 : Fin (m + 1)) rfl
    rw [hzero, smul_zero, add_zero]

/-- Additivity of the $m$-th order operator Taylor polynomial for functions that are `C^m` at
`zBar`. -/
theorem operatorTaylorPoly_add {F₁ F₂ : E → E} {m : ℕ} {zBar : E}
    (hF₁ : ContDiffAt ℝ m F₁ zBar) (hF₂ : ContDiffAt ℝ m F₂ zBar) (z : E) :
    operatorTaylorPoly (fun x ↦ F₁ x + F₂ x) m zBar z =
      operatorTaylorPoly F₁ m zBar z + operatorTaylorPoly F₂ m zBar z := by
  simp only [operatorTaylorPoly_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : (k : WithTop ℕ∞) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [fun_iteratedFDeriv_add_apply (hF₁.of_le hkm) (hF₂.of_le hkm), add_apply, smul_add]

/-- Scalar homogeneity of the $m$-th order operator Taylor polynomial for a `C^m` function at
`zBar`. -/
theorem operatorTaylorPoly_const_smul {F : E → E} {m : ℕ} {zBar : E}
    (c : ℝ) (hF : ContDiffAt ℝ m F zBar) (z : E) :
    operatorTaylorPoly (fun x ↦ c • F x) m zBar z = c • operatorTaylorPoly F m zBar z := by
  simp only [operatorTaylorPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : (k : WithTop ℕ∞) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [show (fun x ↦ c • F x) = c • F from rfl,
    iteratedFDeriv_const_smul_apply (hF.of_le hkm), smul_apply, smul_comm]

/-- On `ℝ`, the operator Taylor polynomial coincides with `Optimization.highOrderTaylorPoly`. -/
theorem operatorTaylorPoly_real_eq_highOrderTaylorPoly (f : ℝ → ℝ) (m : ℕ) (zBar z : ℝ) :
    operatorTaylorPoly f m zBar z = highOrderTaylorPoly f m zBar z := by
  rw [operatorTaylorPoly_def, highOrderTaylorPoly_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [iteratedDirectionalDeriv_def, one_div, smul_eq_mul]

end OperatorTaylorPoly

/-! ### Section 2: Vector-Valued Taylor Remainder Bound and Gradient Specialization -/

section TaylorRemainderBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_one_sub_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_pow]
  simp

private lemma integral_one_sub_pow_mul_self (q : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ q * t = 1 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
  simp_rw [show ∀ t : ℝ, (1 - t) ^ q * t = (1 - t) ^ q - (1 - t) ^ (q + 1) from fun t ↦ by ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_one_sub_pow q, integral_one_sub_pow (q + 1)]
  push_cast
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hq1, hq2]
  ring

omit [CompleteSpace E] in
private lemma norm_iteratedFDeriv_zero_sub (F : E → E) (u v : E) :
    ‖iteratedFDeriv ℝ 0 F u - iteratedFDeriv ℝ 0 F v‖ = ‖F u - F v‖ := by
  have hmap : iteratedFDeriv ℝ 0 F u - iteratedFDeriv ℝ 0 F v =
      (continuousMultilinearCurryFin0 ℝ E E).symm (F u - F v) := by
    ext m
    simp [continuousMultilinearCurryFin0_symm_apply]
  rw [hmap, LinearIsometryEquiv.norm_map]

/-- **Vector-valued Taylor remainder bound** (localized along the segment from `zBar` to `z`):
if `S` is convex, `F` is `C^m` at every point of the segment `[zBar, z]`, and `iteratedFDeriv ℝ m F`
is `L`-Lipschitz on `S`, then
`‖F z - operatorTaylorPoly F m zBar z‖ ≤ (L / (m + 1)!) * ‖z - zBar‖ ^ (m + 1)`. -/
theorem norm_sub_operatorTaylorPoly_le_of_contDiffAt {S : Set E} {F : E → E} {m : ℕ} {L : ℝ}
    (hS : Convex ℝ S) {zBar z : E} (hzBar : zBar ∈ S) (hz : z ∈ S)
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ m F (zBar + t • (z - zBar)))
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖iteratedFDeriv ℝ m F u - iteratedFDeriv ℝ m F v‖ ≤ L * ‖u - v‖) :
    ‖F z - operatorTaylorPoly F m zBar z‖ ≤
      (L / ((m + 1).factorial : ℝ)) * ‖z - zBar‖ ^ (m + 1) := by
  cases m with
  | zero =>
    simp only [operatorTaylorPoly_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    rw [← norm_iteratedFDeriv_zero_sub]
    exact hLip z hz zBar hzBar
  | succ q =>
    set w := z - zBar
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := F) (n := q) (x := zBar) (y := w)
      hcd
    rw [add_sub_cancel] at htay
    have hpoly : operatorTaylorPoly F (q + 1) zBar z =
        (∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k F zBar (fun _ : Fin k ↦ w)) +
        (((q + 1).factorial : ℝ)⁻¹) •
          iteratedFDeriv ℝ (q + 1) F zBar (fun _ : Fin (q + 1) ↦ w) := by
      rw [operatorTaylorPoly_succ, operatorTaylorPoly_def]
    have hint_const :
        ((q.factorial : ℝ)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) F zBar (fun _ : Fin (q + 1) ↦ w)) =
          (((q + 1).factorial : ℝ)⁻¹) •
            iteratedFDeriv ℝ (q + 1) F zBar (fun _ : Fin (q + 1) ↦ w) := by
      rw [intervalIntegral.integral_smul_const, integral_one_sub_pow, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq0, hq1]
    have hc1 : ContinuousOn (fun t : ℝ ↦
        (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) F (zBar + t • w) (fun _ : Fin (q + 1) ↦ w))
        (Set.Icc 0 1) := by
      refine ContinuousOn.smul (by fun_prop) ?_
      have hcont_iter : ContinuousOn (fun t : ℝ ↦
          iteratedFDeriv ℝ (q + 1) F (zBar + t • w)) (Set.Icc 0 1) := by
        intro t ht
        have hct : ContinuousAt (iteratedFDeriv ℝ (q + 1) F) (zBar + t • w) :=
          (hcd t ht).continuousAt_iteratedFDeriv le_rfl
        have hlin : Continuous (fun s : ℝ ↦ zBar + s • w) := by fun_prop
        exact (ContinuousAt.comp (g := iteratedFDeriv ℝ (q + 1) F)
          (f := fun s : ℝ ↦ zBar + s • w) hct hlin.continuousAt).continuousWithinAt
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (q + 1) ↦ E) E
        (fun _ ↦ w)).continuous.comp_continuousOn hcont_iter
    have hint1 : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) F (zBar + t • w) (fun _ : Fin (q + 1) ↦ w))
        MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact hc1.integrableOn_Icc
    have hint2 : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) F zBar (fun _ : Fin (q + 1) ↦ w))
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hdiff : F z - operatorTaylorPoly F (q + 1) zBar z =
        (q.factorial : ℝ)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ q •
              (iteratedFDeriv ℝ (q + 1) F (zBar + t • w) - iteratedFDeriv ℝ (q + 1) F zBar)
                (fun _ : Fin (q + 1) ↦ w) := by
      rw [htay, hpoly, ← hint_const, add_sub_add_left_eq_sub, ← smul_sub,
        ← intervalIntegral.integral_sub hint1 hint2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_apply, smul_sub ((1 - t) ^ q)]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hbound :
        ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ q •
              (iteratedFDeriv ℝ (q + 1) F (zBar + t • w) - iteratedFDeriv ℝ (q + 1) F zBar)
                (fun _ : Fin (q + 1) ↦ w)‖ ≤
          ∫ t in (0 : ℝ)..1, (L * ‖w‖ ^ (q + 2)) * ((1 - t) ^ q * t) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hseg : zBar + t • w ∈ S := by
        have hcomb : zBar + t • w = (1 - t) • zBar + t • z := by
          dsimp only [w]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hcomb]
        exact hS hzBar hz (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht1) q)]
      have hop := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ (q + 1) F (zBar + t • w) - iteratedFDeriv ℝ (q + 1) F zBar)
        (fun _ : Fin (q + 1) ↦ w)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
      have hlip_t := hLip (zBar + t • w) hseg zBar hzBar
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hlip_t
      have hstep1 :
          ‖(iteratedFDeriv ℝ (q + 1) F (zBar + t • w) - iteratedFDeriv ℝ (q + 1) F zBar)
              (fun _ : Fin (q + 1) ↦ w)‖ ≤ L * (t * ‖w‖) * ‖w‖ ^ (q + 1) :=
        hop.trans (mul_le_mul_of_nonneg_right hlip_t (pow_nonneg (norm_nonneg w) (q + 1)))
      have hstep2 :
          (1 - t) ^ q *
            ‖(iteratedFDeriv ℝ (q + 1) F (zBar + t • w) - iteratedFDeriv ℝ (q + 1) F zBar)
                (fun _ : Fin (q + 1) ↦ w)‖ ≤
          (1 - t) ^ q * (L * (t * ‖w‖) * ‖w‖ ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hstep1 (pow_nonneg (sub_nonneg.mpr ht1) q)
      exact hstep2.trans_eq (by rw [pow_succ]; ring)
    rw [intervalIntegral.integral_const_mul, integral_one_sub_pow_mul_self] at hbound
    refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Nat.factorial_succ (q + 1), Nat.factorial_succ q]
    push_cast
    have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    have hq2 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hq0, hq1, hq2]
    ring

/-- **Vector-valued Taylor remainder bound**: for a globally `C^m` operator `F : E → E` whose
$m$-th iterated Fréchet derivative is `L`-Lipschitz on a convex set `S`,
`‖F z - operatorTaylorPoly F m zBar z‖ ≤ (L / (m + 1)!) * ‖z - zBar‖ ^ (m + 1)` for all
`zBar, z ∈ S`. -/
theorem norm_sub_operatorTaylorPoly_le {S : Set E} {F : E → E} {m : ℕ} {L : ℝ}
    (hS : Convex ℝ S) (hcd : ContDiff ℝ m F)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖iteratedFDeriv ℝ m F u - iteratedFDeriv ℝ m F v‖ ≤ L * ‖u - v‖)
    {zBar z : E} (hzBar : zBar ∈ S) (hz : z ∈ S) :
    ‖F z - operatorTaylorPoly F m zBar z‖ ≤
      (L / ((m + 1).factorial : ℝ)) * ‖z - zBar‖ ^ (m + 1) :=
  norm_sub_operatorTaylorPoly_le_of_contDiffAt hS hzBar hz (fun _ _ ↦ hcd.contDiffAt) hLip

end TaylorRemainderBound

/-! ### Section 3: Gradient Specialization of the Operator Taylor Bound -/

section GradientSpecialization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma norm_compContinuousMultilinearMap_linearIsometryEquiv
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (e : F ≃ₗᵢ[ℝ] G) (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F) :
    ‖(e.toContinuousLinearEquiv : F →L[ℝ] G).compContinuousMultilinearMap A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A) fun m ↦ ?_
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map]
    exact A.le_opNorm m
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    have h := ((e.toContinuousLinearEquiv : F →L[ℝ] G).compContinuousMultilinearMap A).le_opNorm m
    simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map] using h

/-- For any scalar function `h : E → ℝ` and `p ≥ 1` on a real Hilbert space, the operator-norm
difference of `iteratedFDeriv ℝ (p - 1) (gradient h)` equals the operator-norm difference of
`iteratedFDeriv ℝ p h`. -/
theorem norm_iteratedFDeriv_gradient_sub_eq {h : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (x y : E) :
    ‖iteratedFDeriv ℝ (p - 1) (gradient h) x - iteratedFDeriv ℝ (p - 1) (gradient h) y‖ =
      ‖iteratedFDeriv ℝ p h x - iteratedFDeriv ℝ p h y‖ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Nat.succ_sub_one]
  let e : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  have hgrad_eq : gradient h = e.toContinuousLinearEquiv ∘ fderiv ℝ h := by
    ext u
    rfl
  have hiter : ∀ u : E, iteratedFDeriv ℝ q (gradient h) u =
      (e.toContinuousLinearEquiv : StrongDual ℝ E →L[ℝ] E).compContinuousMultilinearMap
        (iteratedFDeriv ℝ q (fderiv ℝ h) u) := by
    intro u
    rw [hgrad_eq]
    exact e.toContinuousLinearEquiv.iteratedFDeriv_comp_left
  rw [hiter x, hiter y]
  have hsub :
      (e.toContinuousLinearEquiv : StrongDual ℝ E →L[ℝ] E).compContinuousMultilinearMap
          (iteratedFDeriv ℝ q (fderiv ℝ h) x) -
        (e.toContinuousLinearEquiv : StrongDual ℝ E →L[ℝ] E).compContinuousMultilinearMap
          (iteratedFDeriv ℝ q (fderiv ℝ h) y) =
      (e.toContinuousLinearEquiv : StrongDual ℝ E →L[ℝ] E).compContinuousMultilinearMap
        (iteratedFDeriv ℝ q (fderiv ℝ h) x - iteratedFDeriv ℝ q (fderiv ℝ h) y) := by
    ext m
    simp
  rw [hsub, norm_compContinuousMultilinearMap_linearIsometryEquiv]
  have hcurry :
      iteratedFDeriv ℝ (q + 1) h x - iteratedFDeriv ℝ (q + 1) h y =
        (continuousMultilinearCurryRightEquiv' ℝ q E ℝ).symm
          (iteratedFDeriv ℝ q (fderiv ℝ h) x - iteratedFDeriv ℝ q (fderiv ℝ h) y) := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, map_sub]
  rw [hcurry, LinearIsometryEquiv.norm_map]

/-- Inequality form of `Optimization.norm_iteratedFDeriv_gradient_sub_eq`. -/
theorem norm_iteratedFDeriv_gradient_sub_le {h : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (x y : E) :
    ‖iteratedFDeriv ℝ (p - 1) (gradient h) x - iteratedFDeriv ℝ (p - 1) (gradient h) y‖ ≤
      ‖iteratedFDeriv ℝ p h x - iteratedFDeriv ℝ p h y‖ :=
  (norm_iteratedFDeriv_gradient_sub_eq hp x y).le

/-- **Gradient operator Taylor remainder bound**: for a `C^p` scalar function `h : E → ℝ` (`p ≥ 1`)
whose $p$-th iterated Fréchet derivative is `L_p`-Lipschitz on a convex set `S`,
`‖gradient h z - operatorTaylorPoly (gradient h) (p - 1) zBar z‖ ≤ (L_p / p!) * ‖z - zBar‖ ^ p`
for all `zBar, z ∈ S`. -/
theorem norm_gradient_sub_operatorTaylorPoly_le {S : Set E} {h : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hp : 1 ≤ p) (hS : Convex ℝ S) (hcd : ContDiff ℝ p h)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖iteratedFDeriv ℝ p h u - iteratedFDeriv ℝ p h v‖ ≤ L_p * ‖u - v‖)
    {zBar z : E} (hzBar : zBar ∈ S) (hz : z ∈ S) :
    ‖gradient h z - operatorTaylorPoly (gradient h) (p - 1) zBar z‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖z - zBar‖ ^ p := by
  have hcd_grad : ContDiff ℝ ((p - 1 : ℕ) : WithTop ℕ∞) (gradient h) := by
    refine hcd.gradient_right ?_
    norm_cast
    omega
  have hLip_grad : ∀ u ∈ S, ∀ v ∈ S,
      ‖iteratedFDeriv ℝ (p - 1) (gradient h) u - iteratedFDeriv ℝ (p - 1) (gradient h) v‖ ≤
        L_p * ‖u - v‖ := fun u hu v hv ↦ by
    rw [norm_iteratedFDeriv_gradient_sub_eq hp u v]
    exact hLip u hu v hv
  have hbound := norm_sub_operatorTaylorPoly_le hS hcd_grad hLip_grad hzBar hz
  rwa [Nat.sub_add_cancel hp] at hbound

/-- Global specialization of `Optimization.norm_gradient_sub_operatorTaylorPoly_le` for
`Optimization.HasLipschitzIteratedFDeriv`. -/
theorem HasLipschitzIteratedFDeriv.norm_gradient_sub_operatorTaylorPoly_le {h : E → ℝ} {p : ℕ}
    {L_p : ℝ} (hp : 1 ≤ p) (hcd : ContDiff ℝ p h) (hh : HasLipschitzIteratedFDeriv h p L_p)
    (zBar z : E) :
    ‖gradient h z - operatorTaylorPoly (gradient h) (p - 1) zBar z‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖z - zBar‖ ^ p :=
  Optimization.norm_gradient_sub_operatorTaylorPoly_le hp convex_univ hcd
    (fun u _ v _ ↦ hh.2 u v) (Set.mem_univ zBar) (Set.mem_univ z)

end GradientSpecialization

/-! ### Section 4: Constrained Variational Tensor Steps -/

section VariationalTensorStep
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constrained $p$-th order variational tensor step for an operator `F : E → E` on a feasible set
`Z : Set E` from `zBar` to `z` with regularization parameter `M`:
`z ∈ Z` and `⟪T_{p-1}(F; zBar)(z) + (M / p! * ‖z - zBar‖ ^ (p - 1)) • (z - zBar), z' - z⟫_ℝ ≥ 0`
for all `z' ∈ Z`. -/
def IsVariationalTensorStep (Z : Set E) (F : E → E) (p : ℕ) (M : ℝ) (zBar z : E) : Prop :=
  z ∈ Z ∧ ∀ z' ∈ Z,
    0 ≤ ⟪operatorTaylorPoly F (p - 1) zBar z +
      (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar), z' - z⟫_ℝ

/-- Definitional unfolding of `Optimization.IsVariationalTensorStep`. -/
theorem isVariationalTensorStep_def (Z : Set E) (F : E → E) (p : ℕ) (M : ℝ) (zBar z : E) :
    IsVariationalTensorStep Z F p M zBar z =
      (z ∈ Z ∧ ∀ z' ∈ Z,
        0 ≤ ⟪operatorTaylorPoly F (p - 1) zBar z +
          (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar), z' - z⟫_ℝ) := by
  rfl

/-- Characterization of `Optimization.IsVariationalTensorStep`. -/
@[simp, grind =]
theorem isVariationalTensorStep_iff {Z : Set E} {F : E → E} {p : ℕ} {M : ℝ} {zBar z : E} :
    IsVariationalTensorStep Z F p M zBar z ↔
      z ∈ Z ∧ ∀ z' ∈ Z,
        0 ≤ ⟪operatorTaylorPoly F (p - 1) zBar z +
          (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar), z' - z⟫_ℝ := by
  rfl

/-- Feasibility of a variational tensor step. -/
theorem IsVariationalTensorStep.mem {Z : Set E} {F : E → E} {p : ℕ} {M : ℝ} {zBar z : E}
    (h : IsVariationalTensorStep Z F p M zBar z) : z ∈ Z :=
  (isVariationalTensorStep_iff.mp h).1

/-- First-order variational inequality satisfied by a variational tensor step. -/
theorem IsVariationalTensorStep.inner_nonneg {Z : Set E} {F : E → E} {p : ℕ} {M : ℝ} {zBar z : E}
    (h : IsVariationalTensorStep Z F p M zBar z) {z' : E} (hz' : z' ∈ Z) :
    0 ≤ ⟪operatorTaylorPoly F (p - 1) zBar z +
      (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar), z' - z⟫_ℝ :=
  (isVariationalTensorStep_iff.mp h).2 z' hz'

/-- Normal-cone inclusion for a variational tensor step: the negative regularized Taylor operator
belongs to `Optimization.normalCone Z z`. -/
theorem IsVariationalTensorStep.neg_mem_normalCone {Z : Set E} {F : E → E} {p : ℕ} {M : ℝ}
    {zBar z : E} (h : IsVariationalTensorStep Z F p M zBar z) :
    -(operatorTaylorPoly F (p - 1) zBar z +
      (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar)) ∈ normalCone Z z := by
  rw [mem_normalCone_iff]
  refine ⟨h.mem, fun z' hz' ↦ ?_⟩
  rw [inner_neg_left]
  linarith [h.inner_nonneg hz']

/-- Equivalence between `Optimization.IsVariationalTensorStep` and
`GameTheory.IsVariationalInequalitySol` for the regularized operator Taylor model. -/
theorem isVariationalTensorStep_iff_isVariationalInequalitySol
    {Z : Set E} {F : E → E} {p : ℕ} {M : ℝ} {zBar z : E} :
    IsVariationalTensorStep Z F p M zBar z ↔
      GameTheory.IsVariationalInequalitySol Z
        (fun x ↦ operatorTaylorPoly F (p - 1) zBar x +
          (M / (p.factorial : ℝ) * ‖x - zBar‖ ^ (p - 1)) • (x - zBar)) z := by
  rw [isVariationalTensorStep_iff, GameTheory.isVariationalInequalitySol_iff]

/-- **First-order tensor step equals projected gradient step**: in a complete real inner product
space, for nonempty closed convex `Z` and `0 < M`, a first-order variational tensor step (`p = 1`)
is equivalent to `z = metricProj Z (zBar - M⁻¹ • F zBar)`. -/
theorem isVariationalTensorStep_one_iff_metricProj [CompleteSpace E]
    {Z : Set E} (hne : Z.Nonempty) (hclosed : IsClosed Z) (hconv : Convex ℝ Z)
    {F : E → E} {M : ℝ} (hM : 0 < M) {zBar z : E} :
    IsVariationalTensorStep Z F 1 M zBar z ↔ z = metricProj Z (zBar - M⁻¹ • F zBar) := by
  rw [isVariationalTensorStep_iff, eq_metricProj_iff hne hclosed hconv]
  simp only [Nat.sub_self, operatorTaylorPoly_zero, Nat.factorial_one, Nat.cast_one, div_one,
    pow_zero, mul_one]
  refine and_congr_right fun _ ↦ forall₂_congr fun z' _ ↦ ?_
  have hvec : (zBar - M⁻¹ • F zBar) - z = -(M⁻¹ • (F zBar + M • (z - zBar))) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hM.ne', one_smul, neg_add, sub_eq_add_neg,
      sub_eq_add_neg, neg_sub]
    abel
  rw [hvec, inner_neg_left, real_inner_smul_left]
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  constructor
  · intro h
    linarith [mul_nonneg hMinv.le h]
  · intro h
    have hmul : 0 ≤ M⁻¹ * ⟪F zBar + M • (z - zBar), z' - z⟫_ℝ := by linarith
    exact (mul_nonneg_iff_of_pos_left hMinv).mp hmul

/-- **Inexact proximal residual bound for gradient variational tensor steps**: for a `C^p` scalar
function `h : E → ℝ` (`p ≥ 1`) with `L_p`-Lipschitz $p$-th iterated Fréchet derivative on a convex
set `Z`, any $p$-th order variational tensor step `z` from `zBar ∈ Z` admits a normal vector
`u ∈ normalCone Z z` such that
`‖gradient h z + u + (M / p! * ‖z - zBar‖ ^ (p - 1)) • (z - zBar)‖ ≤ (L_p / p!) * ‖z - zBar‖ ^ p`.
-/
theorem IsVariationalTensorStep.inexactProxBound_of_gradient [CompleteSpace E]
    {Z : Set E} {h : E → ℝ} {p : ℕ} {L_p M : ℝ} {zBar z : E}
    (hp : 1 ≤ p) (hZ : Convex ℝ Z) (hcd : ContDiff ℝ p h)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, ‖iteratedFDeriv ℝ p h u - iteratedFDeriv ℝ p h v‖ ≤ L_p * ‖u - v‖)
    (hzBar : zBar ∈ Z) (hstep : IsVariationalTensorStep Z (gradient h) p M zBar z) :
    ∃ u ∈ normalCone Z z,
      ‖gradient h z + u +
        (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar)‖ ≤
        (L_p / (p.factorial : ℝ)) * ‖z - zBar‖ ^ p := by
  refine ⟨-(operatorTaylorPoly (gradient h) (p - 1) zBar z +
    (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar)), hstep.neg_mem_normalCone, ?_⟩
  have heq :
      gradient h z +
          -(operatorTaylorPoly (gradient h) (p - 1) zBar z +
            (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar)) +
          (M / (p.factorial : ℝ) * ‖z - zBar‖ ^ (p - 1)) • (z - zBar) =
        gradient h z - operatorTaylorPoly (gradient h) (p - 1) zBar z := by
    abel
  rw [heq]
  exact norm_gradient_sub_operatorTaylorPoly_le hp hZ hcd hLip hzBar hstep.mem

end VariationalTensorStep

/-! ### Section 5: Benchmark and Sharpness Witnesses -/

section Witnesses

/-- **First-order active-projection benchmark witness (`p = 1`)**: on `Z = [0, 1] ⊆ ℝ` with
`F x = x + 1` and `M = 2`, the first-order variational tensor step from `zBar = 1 / 2` lands at the
active boundary point `z = 0 = metricProj [0, 1] (1 / 2 - 2⁻¹ • F (1 / 2))`, with nonzero normal
vector `-1 / 2 ∈ normalCone [0, 1] 0`. -/
theorem isVariationalTensorStep_one_Icc_witness :
    IsVariationalTensorStep (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x + 1) 1 2 (1 / 2) 0 ∧
      (0 : ℝ) = metricProj (Set.Icc (0 : ℝ) 1)
        ((1 / 2 : ℝ) - (2 : ℝ)⁻¹ • ((fun x : ℝ ↦ x + 1) (1 / 2))) ∧
      (-(1 / 2 : ℝ)) ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 := by
  have hstep : IsVariationalTensorStep (Set.Icc (0 : ℝ) 1) (fun x ↦ x + 1) 1 2 (1 / 2) 0 := by
    rw [isVariationalTensorStep_iff]
    refine ⟨by norm_num, fun z' hz' ↦ ?_⟩
    simp only [Nat.sub_self, operatorTaylorPoly_zero, Nat.factorial_one, Nat.cast_one, div_one,
      pow_zero, mul_one, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    nlinarith [hz'.1]
  have hproj :
      (0 : ℝ) = metricProj (Set.Icc (0 : ℝ) 1) ((1 / 2 : ℝ) - (2 : ℝ)⁻¹ • ((1 / 2 : ℝ) + 1)) :=
    (isVariationalTensorStep_one_iff_metricProj (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
      isClosed_Icc (convex_Icc 0 1) (by norm_num : (0 : ℝ) < 2)).mp hstep
  have hnorm : (-(1 / 2 : ℝ)) ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 := by
    rw [mem_normalCone_iff]
    refine ⟨by norm_num, fun z' hz' ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hz'.1]
  exact ⟨hstep, hproj, hnorm⟩

/-- **Second-order cubic-regularized tensor step and Taylor remainder sharpness witness (`p = 2`)**:
for `h x = x ^ 3 / 6` on `ℝ`, `D^2 h` is exact `1`-Lipschitz, `operatorTaylorPoly (gradient h) 1 1
(2 / 3) = 1 / 6`, the second-order gradient Taylor remainder bound is attained with exact equality
`‖gradient h (2 / 3) - operatorTaylorPoly (gradient h) 1 1 (2 / 3)‖ = (1 / 2!) * ‖2 / 3 - 1‖ ^ 2`,
and `IsVariationalTensorStep Set.univ (gradient h) 2 3 1 (2 / 3)` holds. -/
theorem isVariationalTensorStep_two_cubic_witness :
    (∀ u v : ℝ,
      ‖iteratedFDeriv ℝ 2 (fun x : ℝ ↦ x ^ 3 / 6) u -
          iteratedFDeriv ℝ 2 (fun x : ℝ ↦ x ^ 3 / 6) v‖ = ‖u - v‖) ∧
      operatorTaylorPoly (gradient (fun x : ℝ ↦ x ^ 3 / 6)) 1 1 (2 / 3) = 1 / 6 ∧
      ‖gradient (fun x : ℝ ↦ x ^ 3 / 6) (2 / 3) -
          operatorTaylorPoly (gradient (fun x : ℝ ↦ x ^ 3 / 6)) 1 1 (2 / 3)‖ =
        (1 / ((2 : ℕ).factorial : ℝ)) * ‖(2 / 3 : ℝ) - 1‖ ^ 2 ∧
      IsVariationalTensorStep (Set.univ : Set ℝ) (gradient (fun x : ℝ ↦ x ^ 3 / 6)) 2 3 1
        (2 / 3) := by
  set h : ℝ → ℝ := fun x ↦ x ^ 3 / 6
  have hgrad : gradient h = fun x : ℝ ↦ x ^ 2 / 2 := by
    ext x
    have hd : HasDerivAt h (x ^ 2 / 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      simpa [h, show (3 * x ^ 2) / 6 = x ^ 2 / 2 by ring] using h1.div_const 6
    simpa using hd.hasGradientAt.gradient
  have hfderiv_grad : ∀ u : ℝ, fderiv ℝ (gradient h) u = u • ContinuousLinearMap.id ℝ ℝ := by
    intro u
    rw [hgrad]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      simpa [show (2 * u) / 2 = u by ring] using h1.div_const 2
    ext
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hLip : ∀ u v : ℝ, ‖iteratedFDeriv ℝ 2 h u - iteratedFDeriv ℝ 2 h v‖ = ‖u - v‖ := by
    intro u v
    rw [← norm_iteratedFDeriv_gradient_sub_eq (p := 2) (by decide) u v]
    have h1 : iteratedFDeriv ℝ 1 (gradient h) u - iteratedFDeriv ℝ 1 (gradient h) v =
        (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm
          (fderiv ℝ (gradient h) u - fderiv ℝ (gradient h) v) := by
      ext
      simp [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply]
    rw [show (2 : ℕ) - 1 = 1 from rfl, h1, LinearIsometryEquiv.norm_map,
      hfderiv_grad u, hfderiv_grad v, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  have htay : operatorTaylorPoly (gradient h) 1 1 (2 / 3) = 1 / 6 := by
    rw [operatorTaylorPoly_one, hfderiv_grad 1, hgrad]
    norm_num
  refine ⟨hLip, htay, ?_, ?_⟩
  · rw [htay, hgrad]
    norm_num
  · rw [isVariationalTensorStep_iff]
    refine ⟨Set.mem_univ _, fun z' _ ↦ ?_⟩
    rw [show (2 : ℕ) - 1 = 1 from rfl, htay]
    simp only [RCLike.inner_apply, conj_trivial]
    have hcoeff : (1 / 6 : ℝ) +
        (3 / ((2 : ℕ).factorial : ℝ) * ‖(2 / 3 : ℝ) - 1‖ ^ 1) • ((2 / 3 : ℝ) - 1) = 0 := by
      rw [Real.norm_eq_abs, smul_eq_mul]
      norm_num
    rw [hcoeff, mul_zero]

end Witnesses

end Optimization
