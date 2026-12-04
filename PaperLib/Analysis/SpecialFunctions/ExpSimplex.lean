module

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Complex Exponential Simplex Averages and Confluent Baker--Graves-Morris Determinants

This module develops the theory of simplex averages `Lagrange.simplexAverage Complex.exp z` on the
complex exponential function across arbitrary (possibly coalescent) complex node tuples, together
with the confluent Baker--Graves-Morris determinantal matrices (`bgHankel`, `bgThetaPoly`,
`bgNumPoly`, `bgGammaMat`) for diagonal `[n/n]` rational exponential interpolation.

## Main declarations

* `Lagrange.simplexAverage_exp_zero`, `Lagrange.simplexAverage_exp_const_nodes`,
  `Lagrange.simplexAverage_exp_const_zero`: constant-node evaluations `(m!)⁻¹ * exp c`.
* `Lagrange.sub_mul_simplexAverage_exp`, `Lagrange.sub_snoc_mul_simplexAverage_exp`: exact
  simplex step recurrences for `Complex.exp` along arbitrary complex nodes.
* `Lagrange.exp_eq_newton_remainder`: exact confluent Newton interpolation expansion of
  `Complex.exp` with remainder expressed via `Lagrange.simplexAverage Complex.exp`.
* `Lagrange.continuous_simplexAverage_exp`, `Lagrange.differentiable_simplexAverage_exp_snoc`:
  joint continuity in the nodes and entire holomorphicity in an appended complex variable.
* `Lagrange.norm_simplexAverage_exp_le`, `Lagrange.norm_simplexAverage_exp_le_of_re_nonpos`,
  `Lagrange.norm_simplexAverage_exp_sub_inv_factorial_le`: sharp half-plane and left-half-plane
  perturbation bounds.
* `Lagrange.bgHankel`, `Lagrange.bgThetaPoly`, `Lagrange.bgNumPoly`, `Lagrange.bgGammaMat`,
  `Lagrange.det_bgThetaPoly_mul_exp_sub_det_bgNumPoly`,
  `Lagrange.det_bgThetaPoly_zero_eval_zero_ne_zero`: confluent Baker--Graves-Morris matrices, the
  exact linearized exponential remainder formula, and nonvanishing of the Padé limit determinant
  at the origin.
-/

@[expose] public section

open Finset MeasureTheory Set WithLp
open scoped BigOperators Matrix Nat Polynomial

namespace Lagrange

section ExponentialSimplex

/-- At order `0`, `Lagrange.simplexAverage Complex.exp z` evaluates to `Complex.exp (z 0)`. -/
theorem simplexAverage_exp_zero (z : Fin 1 → ℂ) :
    simplexAverage Complex.exp z = Complex.exp (z 0) :=
  simplexAverage_zero Complex.exp z

/-- Constant-node evaluation `Lagrange.simplexAverage Complex.exp (fun _ ↦ c) = (m!)⁻¹ * exp c`.
-/
theorem simplexAverage_exp_const_nodes {m : ℕ} (c : ℂ) :
    simplexAverage Complex.exp (fun _ : Fin (m + 1) ↦ c) = ((m ! : ℂ)⁻¹) * Complex.exp c := by
  rw [simplexAverage_const_nodes, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Constant-zero evaluation `Lagrange.simplexAverage Complex.exp 0 = (m!)⁻¹`. -/
theorem simplexAverage_exp_const_zero {m : ℕ} :
    simplexAverage Complex.exp (fun _ : Fin (m + 1) ↦ (0 : ℂ)) = (m ! : ℂ)⁻¹ := by
  rw [simplexAverage_exp_const_nodes, Complex.exp_zero, mul_one]

private lemma sub_mul_simplexAverage_exp_cons {m : ℕ} (z : Fin (m + 2) → ℂ) :
    (z (Fin.last (m + 1)) - z 0) * simplexAverage Complex.exp z =
      simplexAverage Complex.exp
          (Fin.cons (z (Fin.last (m + 1))) (fun i : Fin m ↦ z i.succ.castSucc)) -
        simplexAverage Complex.exp (Fin.init z) := by
  have hint : IntegrableOn (fun u ↦ (z (Fin.last (m + 1)) - z 0) •
      Complex.exp (simplexBarycenter z u)) (TauCeti.fullSimplex (m + 1)) := by
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (z (Fin.last (m + 1)) - z 0) • Complex.exp (simplexBarycenter z u) := by
      simp_rw [smul_eq_mul]
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_simplexBarycenter z))
    exact hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (m + 1))
  let zTop : Fin (m + 1) → ℂ := Fin.cons (z (Fin.last (m + 1))) (fun i : Fin m ↦ z i.succ.castSucc)
  rw [simplexAverage_apply, ← smul_eq_mul, ← integral_smul,
    TauCeti.setIntegral_fullSimplex_eq_iterated hint (Fin.last m)]
  have hslice (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
      ∫ t in Icc (0 : ℝ) (1 - ∑ k : Fin m, y k),
        (z (Fin.last (m + 1)) - z 0) •
          Complex.exp (simplexBarycenter z (toLp 2 ((Fin.last m).insertNth t y))) =
        Complex.exp (simplexBarycenter zTop (toLp 2 y)) -
          Complex.exp (simplexBarycenter (Fin.init z) (toLp 2 y)) := by
    set S : ℝ := 1 - ∑ k : Fin m, y k
    have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
    let γ : ℝ → ℂ := fun t ↦ z 0 + (∑ k : Fin m, (y k : ℂ) * (z k.succ.castSucc - z 0)) +
      (t : ℂ) * (z (Fin.last (m + 1)) - z 0)
    have hγ_eq : ∀ t : ℝ,
        simplexBarycenter z (toLp 2 ((Fin.last m).insertNth t y)) = γ t := fun t ↦ by
      rw [simplexBarycenter_eq_add_sum_sub]
      change z 0 + ∑ j : Fin (m + 1),
        (((Fin.last m).insertNth (α := fun _ ↦ ℝ) t y j : ℝ) : ℂ) * (z j.succ - z 0) = γ t
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m,
          (Fin.last m).insertNth (α := fun _ ↦ ℝ) t y i.castSucc = y i := fun i ↦ by
        rw [← congrFun Fin.succAbove_last i]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last m) t y i
      have hlast_app : (Fin.last m).insertNth (α := fun _ ↦ ℝ) t y (Fin.last m) = t :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last m) t y
      simp_rw [hcast, Fin.succ_castSucc, hlast_app, Fin.succ_last]
      dsimp only [γ]; ring
    have hγ0 : γ 0 = simplexBarycenter (Fin.init z) (toLp 2 y) := by
      rw [simplexBarycenter_eq_add_sum_sub]; dsimp only [γ, Fin.init]
      simp_rw [show ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ from fun i ↦
        (Fin.succ_castSucc i).symm]
      simp [Complex.real_smul]
    have hγS : γ S = simplexBarycenter zTop (toLp 2 y) := by
      rw [simplexBarycenter_eq_add_sum_sub]
      change z 0 + (∑ k : Fin m, (y k : ℂ) * (z k.succ.castSucc - z 0)) +
          ((1 - ∑ k : Fin m, y k : ℝ) : ℂ) * (z (Fin.last (m + 1)) - z 0) =
        zTop 0 + ∑ k : Fin m, (y k : ℂ) * (zTop k.succ - zTop 0)
      simp only [zTop, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    simp_rw [hγ_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS, ← hγS, ← hγ0]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z (Fin.last (m + 1)) - z 0) t := fun t ↦ by
      dsimp only [γ]
      have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z (Fin.last (m + 1)) - z 0)
      simpa using hd.const_add (z 0 + ∑ k : Fin m, (y k : ℂ) * (z k.succ.castSucc - z 0))
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (γ s))
        ((z (Fin.last (m + 1)) - z 0) • Complex.exp (γ t)) t := fun t ↦ by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (γ t)).scomp t (hγ_deriv t)
    have hcont : Continuous fun t : ℝ ↦ (z (Fin.last (m + 1)) - z 0) • Complex.exp (γ t) := by
      simp_rw [smul_eq_mul]
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
      (hcont.intervalIntegrable 0 S)
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hslice,
    TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex]
  simp only [toLp_ofLp]
  rw [simplexAverage_apply, simplexAverage_apply]
  exact integral_sub (integrableOn_comp_simplexBarycenter Complex.continuous_exp.continuousOn)
    (integrableOn_comp_simplexBarycenter Complex.continuous_exp.continuousOn)

/-- Step recurrence along the first and last complex nodes for
`Lagrange.simplexAverage Complex.exp`. -/
theorem sub_mul_simplexAverage_exp {m : ℕ} (z : Fin (m + 2) → ℂ) :
    (z (Fin.last (m + 1)) - z 0) * simplexAverage Complex.exp z =
      simplexAverage Complex.exp (Fin.tail z) - simplexAverage Complex.exp (Fin.init z) := by
  have hcons : Fin.cons (z (Fin.last (m + 1))) (fun i : Fin m ↦ z i.succ.castSucc) =
      Fin.tail z ∘ (finRotate (m + 1)).symm := by
    ext k; cases k using Fin.cases with
    | zero =>
      have h0 : (finRotate (m + 1)).symm 0 = Fin.last m :=
        (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
      simp [h0, Fin.tail]
    | succ i =>
      have hsymm : (finRotate (m + 1)).symm i.succ = i.castSucc :=
        (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
      simp [hsymm, Fin.tail, Fin.castSucc_succ]
  rw [sub_mul_simplexAverage_exp_cons, hcons, simplexAverage_comp_perm]

/-- Step recurrence along the last two appended nodes for
`Lagrange.simplexAverage Complex.exp`. -/
theorem sub_snoc_mul_simplexAverage_exp {m : ℕ} (u : Fin m → ℂ) (a b : ℂ) :
    (b - a) * simplexAverage Complex.exp (Fin.snoc (Fin.snoc u a) b) =
      simplexAverage Complex.exp (Fin.snoc u b) - simplexAverage Complex.exp (Fin.snoc u a) := by
  let z : Fin (m + 2) → ℂ := Fin.snoc (Fin.snoc u a) b
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.castSucc (Fin.last m))
  have hrec := sub_mul_simplexAverage_exp_cons (z ∘ τ)
  have hτ_last : τ (Fin.last (m + 1)) = Fin.last (m + 1) :=
    Equiv.swap_apply_of_ne_of_ne Fin.last_pos.ne' (Fin.castSucc_lt_last (Fin.last m)).ne'
  rw [simplexAverage_comp_perm Complex.exp z τ, Function.comp_apply, Function.comp_apply,
    hτ_last, Equiv.swap_apply_left] at hrec
  have hz_last : z (Fin.last (m + 1)) = b := Fin.snoc_last _ _
  have hz_prev : z (Fin.castSucc (Fin.last m)) = a := by
    dsimp only [z]; rw [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hz_last, hz_prev] at hrec
  rw [hrec]
  rcases m with _ | m
  · have htop0 : Fin.cons b (fun i : Fin 0 ↦ (z ∘ τ) i.succ.castSucc) =
        Fin.snoc (α := fun _ ↦ ℂ) u b := by
      ext k; fin_cases k; simp [Fin.snoc]
    have hbot0 : Fin.init (z ∘ τ) = Fin.snoc u a := by
      ext k; fin_cases k
      simp [Fin.init, τ, z]
    rw [htop0, hbot0]
  · let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.last (m + 1))
    have hmid_idx : ∀ j : Fin m,
        τ j.castSucc.succ.castSucc = j.castSucc.succ.castSucc ∧
          σ j.castSucc.succ = j.castSucc.succ := fun j ↦ by
      have hj_ne : j.castSucc.succ ≠ Fin.last (m + 1) := fun h ↦
        (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
      exact ⟨Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.castSucc_inj.not.mpr hj_ne),
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj_ne⟩
    have htop : Fin.cons b (fun i : Fin (m + 1) ↦ (z ∘ τ) i.succ.castSucc) = Fin.snoc u b ∘ σ := by
      ext k; cases k using Fin.cases with
      | zero => simp [σ, Fin.snoc_last]
      | succ i =>
        cases i using Fin.lastCases with
        | last =>
          have h1 : (Fin.last m).succ.castSucc = Fin.castSucc (Fin.last (m + 1)) := by
            rw [Fin.succ_last]
          have h2 : τ (Fin.castSucc (Fin.last (m + 1))) = 0 := Equiv.swap_apply_right _ _
          have h3 : σ (Fin.last m).succ = 0 := by
            rw [Fin.succ_last]; exact Equiv.swap_apply_right _ _
          simp only [Function.comp_apply, Fin.cons_succ, h1, h2, h3]
          simp only [z, Fin.snoc_apply_zero]
        | cast j =>
          simp only [Function.comp_apply, Fin.cons_succ, (hmid_idx j).1, (hmid_idx j).2]
          simp only [z, Fin.succ_castSucc, Fin.snoc_castSucc]
    have hbot : Fin.init (z ∘ τ) = Fin.snoc u a ∘ σ := by
      ext k; cases k using Fin.cases with
      | zero =>
        simp only [Fin.init, Function.comp_apply, Fin.castSucc_zero, τ, σ, Equiv.swap_apply_left]
        simp only [z, Fin.snoc_castSucc, Fin.snoc_last]
      | succ i =>
        cases i using Fin.lastCases with
        | last =>
          have h1 : (Fin.last m).succ.castSucc = Fin.castSucc (Fin.last (m + 1)) := by
            rw [Fin.succ_last]
          have h2 : τ (Fin.castSucc (Fin.last (m + 1))) = 0 := Equiv.swap_apply_right _ _
          have h3 : σ (Fin.last m).succ = 0 := by
            rw [Fin.succ_last]; exact Equiv.swap_apply_right _ _
          simp only [Fin.init, Function.comp_apply, h1, h2, h3]
          simp only [z, Fin.snoc_apply_zero]
        | cast j =>
          simp only [Fin.init, Function.comp_apply, (hmid_idx j).1, (hmid_idx j).2]
          simp only [z, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [htop, hbot, simplexAverage_comp_perm, simplexAverage_comp_perm]

/-- Exact confluent Newton interpolation expansion of `Complex.exp` at arbitrary complex nodes
`v : Fin M → ℂ` with simplex-average remainder. -/
theorem exp_eq_newton_remainder :
    ∀ (M : ℕ) (v : Fin M → ℂ) (z : ℂ),
      Complex.exp z =
        (∑ k : Fin M,
          (∏ r : Fin k.1, (z - v ⟨r.1, Nat.lt_trans r.2 k.2⟩)) *
            simplexAverage Complex.exp (fun i : Fin (k.1 + 1) ↦
              v ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)) +
          (∏ r : Fin M, (z - v r)) * simplexAverage Complex.exp (Fin.snoc v z)
  | 0, v, z => by
    rw [Fin.sum_univ_zero, Fin.prod_univ_zero, zero_add, one_mul, simplexAverage_zero,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | M + 1, v, z => by
    let v₀ : Fin M → ℂ := Fin.init v
    let a : ℂ := v (Fin.last M)
    have ih := exp_eq_newton_remainder M v₀ z
    have hv_snoc : Fin.snoc v₀ a = v := Fin.snoc_init_self v
    have hstep := sub_snoc_mul_simplexAverage_exp v₀ a z
    rw [hv_snoc] at hstep
    have hprod_split : (∏ r : Fin (M + 1), (z - v r)) =
        (∏ r : Fin M, (z - v₀ r)) * (z - a) := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hrem_split : (∏ r : Fin M, (z - v₀ r)) * simplexAverage Complex.exp (Fin.snoc v₀ z) =
        (∏ r : Fin M, (z - v₀ r)) * simplexAverage Complex.exp v +
          (∏ r : Fin (M + 1), (z - v r)) * simplexAverage Complex.exp (Fin.snoc v z) := by
      rw [hprod_split, mul_assoc, hstep, mul_sub, ← hv_snoc]; ring
    rw [ih, hrem_split, ← add_assoc, Fin.sum_univ_castSucc]
    congr 1

end ExponentialSimplex

section RegularityAndBounds

/-- Joint continuity of `w ↦ Lagrange.simplexAverage Complex.exp w` across coalescent nodes. -/
theorem continuous_simplexAverage_exp (m : ℕ) :
    Continuous fun w : Fin (m + 1) → ℂ ↦ simplexAverage Complex.exp w :=
  (contDiff_simplexAverage (m := m) (k := 0)
    (Complex.differentiable_exp.contDiff.restrict_scalars ℝ)).continuous

/-- Entire complex holomorphicity of `z ↦ Lagrange.simplexAverage Complex.exp (Fin.snoc w z)`. -/
theorem differentiable_simplexAverage_exp_snoc {m : ℕ} (w : Fin m → ℂ) :
    Differentiable ℂ fun z : ℂ ↦ simplexAverage Complex.exp (Fin.snoc w z) := by
  intro z₀
  cases m with
  | zero =>
    have heq : (fun z : ℂ ↦ simplexAverage Complex.exp (Fin.snoc w z)) = Complex.exp := by
      ext z; rw [simplexAverage_zero, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rw [heq]; exact Complex.differentiableAt_exp
  | succ m =>
    let μ : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
      volume.restrict (TauCeti.fullSimplex (m + 1))
    have : IsFiniteMeasure μ := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (TauCeti.isCompact_fullSimplex (m + 1)).measure_lt_top⟩
    let F : ℂ → EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun z u ↦
      Complex.exp (simplexBarycenter (Fin.snoc w z) u)
    let F' : ℂ → EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun z u ↦
      (u (Fin.last m) : ℂ) * Complex.exp (simplexBarycenter (Fin.snoc w z) u)
    have hF_meas : ∀ x : ℂ, AEStronglyMeasurable (F x) μ := fun x ↦
      (Complex.continuous_exp.comp
        (continuous_simplexBarycenter (Fin.snoc w x))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      (((Complex.ofRealCLM.continuous.comp
        (EuclideanSpace.proj (Fin.last m) :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous).mul
        (Complex.continuous_exp.comp
          (continuous_simplexBarycenter (Fin.snoc w z₀))))).aestronglyMeasurable
    let W0 : ℝ := ∑ i : Fin (m + 1), ‖w i‖
    let B : ℝ := Real.exp (W0 + (‖z₀‖ + 1))
    have hF_int : Integrable (F z₀) μ := by
      have hcont : Continuous (F z₀) :=
        Complex.continuous_exp.comp (continuous_simplexBarycenter (Fin.snoc w z₀))
      exact hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (m + 1))
    have hdiff : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · u) (F' z u) z := by
      refine Filter.Eventually.of_forall fun u z _ ↦ ?_
      have hlin : HasDerivAt (fun x : ℂ ↦ simplexBarycenter (Fin.snoc w x) u)
          (u (Fin.last m) : ℂ) z := by
        have hdecomp : (fun x : ℂ ↦ simplexBarycenter (Fin.snoc w x) u) = fun x : ℂ ↦
            ((1 - ∑ i : Fin (m + 1), u i : ℝ) : ℂ) * w 0 +
              (∑ i : Fin m, (u i.castSucc : ℂ) * w i.succ) + (u (Fin.last m) : ℂ) * x := by
          ext x
          rw [simplexBarycenter_apply]
          conv_lhs => rhs; rw [Fin.sum_univ_castSucc]
          have hsn0 : (Fin.snoc w x : Fin (m + 2) → ℂ) 0 = w 0 := by simp
          have hlast : (Fin.snoc w x : Fin (m + 2) → ℂ) (Fin.last m).succ = x := by
            rw [Fin.succ_last, Fin.snoc_last]
          have hmid : ∀ i : Fin m, (Fin.snoc w x : Fin (m + 2) → ℂ) i.castSucc.succ = w i.succ :=
            fun i ↦ by rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
            hsn0, hlast, hmid]
          ring
        rw [hdecomp]
        simpa using ((hasDerivAt_id z).const_mul (u (Fin.last m) : ℂ)).const_add
          (((1 - ∑ i : Fin (m + 1), u i : ℝ) : ℂ) * w 0 +
            ∑ i : Fin m, (u i.castSucc : ℂ) * w i.succ)
      simpa only [F', Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp (simplexBarycenter (Fin.snoc w z) u)).comp z hlin
    have hbound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ B := by
      refine (ae_restrict_mem (TauCeti.isClosed_fullSimplex (m + 1)).measurableSet).mono
        fun u hu z hz ↦ ?_
      have hu_mem : u ∈ TauCeti.fullSimplex (m + 1) := hu
      rw [TauCeti.mem_fullSimplex_iff] at hu
      have hu_le : ∀ i : Fin (m + 1), u i ≤ 1 := fun i ↦ by
        have hsum_le : u i ≤ ∑ j : Fin (m + 1), u j :=
          Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)
        linarith [hu.2]
      have hlast_norm : ‖(u (Fin.last m) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hu.1 _)]
        exact hu_le _
      have hre_le : (simplexBarycenter (Fin.snoc w z) u).re ≤ W0 + (‖z₀‖ + 1) := by
        have hmem_hull : simplexBarycenter (Fin.snoc w z) u ∈
            convexHull ℝ (Set.range (Fin.snoc w z)) :=
          simplexBarycenter_mem_convexHull (Fin.snoc w z) hu_mem
        have hball : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hz1 : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
          linarith [norm_sub_norm_le z z₀]
        have hconvex : Convex ℝ {ξ : ℂ | ξ.re ≤ W0 + (‖z₀‖ + 1)} :=
          convex_halfSpace_le (IsLinearMap.mk Complex.add_re Complex.smul_re) _
        have hsub : convexHull ℝ (Set.range (Fin.snoc w z)) ⊆
            {ξ : ℂ | ξ.re ≤ W0 + (‖z₀‖ + 1)} := by
          refine hconvex.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
          cases i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact (Complex.re_le_norm z).trans (hball.trans (le_add_of_nonneg_left (by positivity)))
          | cast j =>
            rw [Fin.snoc_castSucc]
            have hwj : ‖w j‖ ≤ W0 :=
              Finset.single_le_sum (fun k _ ↦ norm_nonneg (w k)) (Finset.mem_univ j)
            exact (Complex.re_le_norm (w j)).trans
              (hwj.trans (le_add_of_nonneg_right (by positivity)))
        exact hsub hmem_hull
      calc ‖F' z u‖ =
            ‖(u (Fin.last m) : ℂ)‖ * Real.exp (simplexBarycenter (Fin.snoc w z) u).re := by
            rw [norm_mul, Complex.norm_exp]
        _ ≤ 1 * Real.exp (W0 + (‖z₀‖ + 1)) :=
            mul_le_mul hlast_norm (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le zero_le_one
        _ = B := one_mul B
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
      hbound (integrable_const B) hdiff
    exact hderiv.2.differentiableAt

/-- Exponential half-plane bound: if `(z i).re ≤ M` for all `i`, then
`‖Lagrange.simplexAverage Complex.exp z‖ ≤ Real.exp M / m!`. -/
theorem norm_simplexAverage_exp_le {m : ℕ} {z : Fin (m + 1) → ℂ} {M : ℝ}
    (hz : ∀ i, (z i).re ≤ M) :
    ‖simplexAverage Complex.exp z‖ ≤ Real.exp M / (m ! : ℝ) := by
  refine norm_simplexAverage_le fun y hy ↦ ?_
  have hconv : Convex ℝ {w : ℂ | w.re ≤ M} :=
    convex_halfSpace_le (IsLinearMap.mk Complex.add_re Complex.smul_re) M
  have hsub : convexHull ℝ (Set.range z) ⊆ {w : ℂ | w.re ≤ M} :=
    hconv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hz)
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (hsub hy)

/-- Left-half-plane exponential bound: if `(z i).re ≤ 0` for all `i`, then
`‖Lagrange.simplexAverage Complex.exp z‖ ≤ 1 / m!`. -/
theorem norm_simplexAverage_exp_le_of_re_nonpos {m : ℕ} {z : Fin (m + 1) → ℂ}
    (hz : ∀ i, (z i).re ≤ 0) :
    ‖simplexAverage Complex.exp z‖ ≤ 1 / (m ! : ℝ) := by
  simpa using norm_simplexAverage_exp_le (M := 0) hz

private lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hint : Continuous fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w) := by fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) = Complex.exp w - 1 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * w)) (fun t _ ↦ ?_)
      (hint.intervalIntegrable 0 1)).trans (by simp)
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa only [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t hd
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖) fun t ht ↦ ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have hre : ((t : ℂ) * w).re ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos ht.1.le hw
  calc ‖w * Complex.exp ((t : ℂ) * w)‖ = ‖w‖ * Real.exp ((t : ℂ) * w).re := by
        rw [norm_mul, Complex.norm_exp]
    _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre) (norm_nonneg w)
    _ = ‖w‖ := mul_one _

/-- Left-half-plane perturbation bound: if `(z i).re ≤ 0` and `‖z i‖ ≤ R` for all `i`, then
`‖Lagrange.simplexAverage Complex.exp z - (m!)⁻¹‖ ≤ R / m!`. -/
theorem norm_simplexAverage_exp_sub_inv_factorial_le {m : ℕ} {z : Fin (m + 1) → ℂ} {R : ℝ}
    (hz_re : ∀ i, (z i).re ≤ 0) (hz_norm : ∀ i, ‖z i‖ ≤ R) :
    ‖simplexAverage Complex.exp z - (m ! : ℂ)⁻¹‖ ≤ R / (m ! : ℝ) := by
  have hsub : simplexAverage Complex.exp z - (m ! : ℂ)⁻¹ =
      simplexAverage (fun w : ℂ ↦ Complex.exp w - 1) z := by
    rw [simplexAverage_apply, simplexAverage_apply,
      integral_sub
        (integrableOn_comp_simplexBarycenter (x := z) Complex.continuous_exp.continuousOn)
        (integrableOn_comp_simplexBarycenter (x := z) continuous_const.continuousOn)]
    have hconst : ∫ _ in TauCeti.fullSimplex m, (1 : ℂ) = (m ! : ℂ)⁻¹ := by
      simpa only [simplexAverage_apply, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast, mul_one] using simplexAverage_const (m := m) (1 : ℂ) z
    rw [hconst]
  rw [hsub]
  refine norm_simplexAverage_le fun y hy ↦ ?_
  have hconv : Convex ℝ ({w : ℂ | w.re ≤ 0} ∩ Metric.closedBall 0 R) :=
    (convex_halfSpace_le (IsLinearMap.mk Complex.add_re Complex.smul_re) 0).inter
      (convex_closedBall 0 R)
  have hsub_hull : convexHull ℝ (Set.range z) ⊆ {w : ℂ | w.re ≤ 0} ∩ Metric.closedBall 0 R :=
    hconv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr fun i ↦
      ⟨hz_re i, mem_closedBall_zero_iff.mpr (hz_norm i)⟩)
  have hy_mem := hsub_hull hy
  exact (norm_exp_sub_one_le_of_re_nonpos hy_mem.1).trans (mem_closedBall_zero_iff.mp hy_mem.2)

end RegularityAndBounds

section BakerGravesMorris

/-- The `(n + 1) × n` confluent exponential Hankel-type matrix `H_w` of `Lagrange.simplexAverage`
values associated with `2n + 1` complex nodes `w : Fin (2 * n + 1) → ℂ`. -/
noncomputable def bgHankel (n : ℕ) (w : Fin (2 * n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin n) ℂ :=
  fun l j ↦ simplexAverage Complex.exp (fun i : Fin (l.1 + j.1 + 2) ↦ w ⟨n - l.1 + i.1, by omega⟩)

theorem bgHankel_def (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    bgHankel n w = fun l j ↦
      simplexAverage Complex.exp (fun i : Fin (l.1 + j.1 + 2) ↦ w ⟨n - l.1 + i.1, by omega⟩) :=
  rfl

/-- At `w = 0`, `(bgHankel n 0)_{l, j} = ((l + j + 1)!)⁻¹`. -/
@[simp]
theorem bgHankel_zero (n : ℕ) (l : Fin (n + 1)) (j : Fin n) :
    bgHankel n 0 l j = ((l.1 + j.1 + 1)! : ℂ)⁻¹ := by
  simp [bgHankel]

/-- Continuity of `w ↦ bgHankel n w l j` across coalescent nodes. -/
theorem continuous_bgHankel (n : ℕ) (l : Fin (n + 1)) (j : Fin n) :
    Continuous fun w : Fin (2 * n + 1) → ℂ ↦ bgHankel n w l j :=
  (continuous_simplexAverage_exp (l.1 + j.1 + 1)).comp
    (continuous_pi fun _ ↦ continuous_apply _)

/-- Polynomial matrix `Θ_w(X) = [H_w | θ_w(X)]` of size `(n + 1) × (n + 1)` whose determinant is
the confluent rational interpolation denominator polynomial. -/
noncomputable def bgThetaPoly (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X] :=
  fun l j ↦
    if hj : j.1 < n then
      Polynomial.C (bgHankel n w l ⟨j.1, hj⟩)
    else
      ∏ r : Fin (n - l.1), (Polynomial.X - Polynomial.C (w ⟨r.1, by omega⟩))

theorem bgThetaPoly_def (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    bgThetaPoly n w = fun l j ↦
      if hj : j.1 < n then
        Polynomial.C (bgHankel n w l ⟨j.1, hj⟩)
      else
        ∏ r : Fin (n - l.1), (Polynomial.X - Polynomial.C (w ⟨r.1, by omega⟩)) :=
  rfl

/-- Polynomial matrix `P_w(X)` obtained from `bgThetaPoly n w` by replacing the last column with the
Newton-truncated exponential polynomial column. -/
noncomputable def bgNumPoly (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X] :=
  fun l j ↦
    if hj : j.1 < n then
      Polynomial.C (bgHankel n w l ⟨j.1, hj⟩)
    else
      ∑ m : Fin (l.1 + 1),
        Polynomial.C (simplexAverage Complex.exp
          (fun i : Fin (m.1 + 1) ↦ w ⟨n - l.1 + i.1, by
            have := l.isLt; have := m.isLt; have := i.isLt; omega⟩)) *
          ∏ r : Fin (n - l.1 + m.1), (Polynomial.X - Polynomial.C (w ⟨r.1, by
            have := l.isLt; have := m.isLt; have := r.isLt; omega⟩))

theorem bgNumPoly_def (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    bgNumPoly n w = fun l j ↦
      if hj : j.1 < n then
        Polynomial.C (bgHankel n w l ⟨j.1, hj⟩)
      else
        ∑ m : Fin (l.1 + 1),
          Polynomial.C (simplexAverage Complex.exp
            (fun i : Fin (m.1 + 1) ↦ w ⟨n - l.1 + i.1, by
              have := l.isLt; have := m.isLt; have := i.isLt; omega⟩)) *
            ∏ r : Fin (n - l.1 + m.1), (Polynomial.X - Polynomial.C (w ⟨r.1, by
              have := l.isLt; have := m.isLt; have := r.isLt; omega⟩)) :=
  rfl

/-- Analytic remainder matrix `Γ_w(z) = [H_w | γ_w(z)]` of size `(n + 1) × (n + 1)` with last
column `(exp[w_{n-l}, …, w_{2n}, z])`. -/
noncomputable def bgGammaMat (n : ℕ) (w : Fin (2 * n + 1) → ℂ) (z : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun l j ↦
    if hj : j.1 < n then
      bgHankel n w l ⟨j.1, hj⟩
    else
      simplexAverage Complex.exp
        (Fin.snoc (fun i : Fin (n + l.1 + 1) ↦ w ⟨n - l.1 + i.1, by omega⟩) z)

theorem bgGammaMat_def (n : ℕ) (w : Fin (2 * n + 1) → ℂ) (z : ℂ) :
    bgGammaMat n w z = fun l j ↦
      if hj : j.1 < n then
        bgHankel n w l ⟨j.1, hj⟩
      else
        simplexAverage Complex.exp
          (Fin.snoc (fun i : Fin (n + l.1 + 1) ↦ w ⟨n - l.1 + i.1, by omega⟩) z) :=
  rfl

/-- At `w = 0`, the last column of `bgThetaPoly n 0` consists of monomials `X^{n - l}`. -/
@[simp]
theorem bgThetaPoly_zero_last (n : ℕ) (l : Fin (n + 1)) :
    bgThetaPoly n 0 l (Fin.last n) = Polynomial.X ^ (n - l.1) := by
  simp [bgThetaPoly]

/-- At `w = 0` and `z = 0`, `bgGammaMat n 0 0` has entries `((l + j + 1)!)⁻¹` for `j < n` and
`((n + l + 1)!)⁻¹` in the last column. -/
@[simp]
theorem bgGammaMat_zero_zero (n : ℕ) (l : Fin (n + 1)) (j : Fin (n + 1)) :
    bgGammaMat n 0 0 l j =
      if _ : j.1 < n then ((l.1 + j.1 + 1)! : ℂ)⁻¹ else ((n + l.1 + 1)! : ℂ)⁻¹ := by
  dsimp only [bgGammaMat]
  split_ifs with hj
  · exact bgHankel_zero n l ⟨j.1, hj⟩
  · have hfn : (Fin.snoc (fun i : Fin (n + l.1 + 1) ↦ (0 : Fin (2 * n + 1) → ℂ)
        ⟨n - l.1 + i.1, by omega⟩) 0) = fun _ : Fin (n + l.1 + 2) ↦ (0 : ℂ) := by
      ext i; cases i using Fin.lastCases <;> simp
    rw [hfn, simplexAverage_exp_const_zero]

private lemma natDegree_det_le_of_col_natDegree_le {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X])
    (h0 : ∀ l : Fin (n + 1), ∀ j : Fin (n + 1), j.1 < n → (M l j).natDegree = 0)
    (hlast : ∀ l : Fin (n + 1), (M l (Fin.last n)).natDegree ≤ n) :
    M.det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  have hprod : (∏ i : Fin (n + 1), M (σ i) i).natDegree ≤
      ∑ i : Fin (n + 1), (M (σ i) i).natDegree :=
    Polynomial.natDegree_prod_le _ _
  refine hprod.trans ?_
  rw [Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin n, (M (σ i.castSucc) i.castSucc).natDegree = 0 :=
    Finset.sum_eq_zero fun i _ ↦ h0 (σ i.castSucc) i.castSucc i.isLt
  rw [hzero, zero_add]
  exact hlast (σ (Fin.last n))

/-- The Baker--Graves-Morris denominator polynomial `(bgThetaPoly n w).det` has degree at most `n`.
-/
theorem natDegree_det_bgThetaPoly_le (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    (bgThetaPoly n w).det.natDegree ≤ n := by
  refine natDegree_det_le_of_col_natDegree_le _ (fun l j hj ↦ ?_) (fun l ↦ ?_)
  · simp [bgThetaPoly, hj]
  · simp only [bgThetaPoly, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    refine (Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin (n - l.1)))
      (fun r ↦ Polynomial.X - Polynomial.C (w ⟨r.1, by omega⟩))).trans ?_
    refine (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      Polynomial.natDegree_X_sub_C_le (w ⟨r.1, by omega⟩)).trans ?_
    simp

/-- The Baker--Graves-Morris numerator polynomial `(bgNumPoly n w).det` has degree at most `n`. -/
theorem natDegree_det_bgNumPoly_le (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    (bgNumPoly n w).det.natDegree ≤ n := by
  refine natDegree_det_le_of_col_natDegree_le _ (fun l j hj ↦ ?_) (fun l ↦ ?_)
  · simp [bgNumPoly, hj]
  · simp only [bgNumPoly, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_
    have hl : l.1 ≤ n := Fin.is_le l
    have hm : m.1 ≤ l.1 := Nat.lt_succ_iff.mp m.isLt
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin (n - l.1 + m.1)))
      (fun r ↦ Polynomial.X - Polynomial.C (w ⟨r.1, by
        have := l.isLt; have := m.isLt; have := r.isLt; omega⟩))).trans ?_
    refine (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      Polynomial.natDegree_X_sub_C_le (w ⟨r.1, by
        have := l.isLt; have := m.isLt; have := r.isLt; omega⟩)).trans ?_
    simp; omega

/-- Entire holomorphicity of `z ↦ (bgGammaMat n w z).det`. -/
theorem differentiable_det_bgGammaMat (n : ℕ) (w : Fin (2 * n + 1) → ℂ) :
    Differentiable ℂ fun z : ℂ ↦ (bgGammaMat n w z).det := by
  simp_rw [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ ↦
    (Differentiable.fun_finsetProd fun j _ ↦ ?_).const_smul _
  by_cases hj : j.1 < n
  · simp only [bgGammaMat, hj, ↓reduceDIte]; exact differentiable_const _
  · simp only [bgGammaMat, hj, ↓reduceDIte]
    exact differentiable_simplexAverage_exp_snoc _

/-- Joint continuity of `(w, z) ↦ (bgGammaMat n w z).det`. -/
theorem continuous_det_bgGammaMat_joint (n : ℕ) :
    Continuous fun p : (Fin (2 * n + 1) → ℂ) × ℂ ↦ (bgGammaMat n p.1 p.2).det := by
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦
    Continuous.const_smul (continuous_finsetProd _ fun j _ ↦ ?_) _
  by_cases hj : j.1 < n
  · simp only [bgGammaMat, hj, ↓reduceDIte]
    exact (continuous_bgHankel n (σ j) ⟨j.1, hj⟩).comp continuous_fst
  · simp only [bgGammaMat, hj, ↓reduceDIte]
    refine (continuous_simplexAverage_exp (n + (σ j).1 + 1)).comp (continuous_pi fun i ↦ ?_)
    cases i using Fin.lastCases with
    | last => simpa using continuous_snd
    | cast r =>
      simpa [Function.comp_def] using (continuous_apply
        (⟨n - (σ j).1 + r.1, by omega⟩ : Fin (2 * n + 1))).comp continuous_fst

private lemma det_updateCol_sub_finset {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c : Fin n → ℂ) (s : Finset (Fin n)) :
    (M.updateCol (Fin.last n) (fun l ↦ M l (Fin.last n) - ∑ j ∈ s, c j * M l j.castSucc)).det =
      M.det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.updateCol_eq_self]
  | insert k s hk ih =>
    let M' := M.updateCol (Fin.last n) (fun l ↦ M l (Fin.last n) - ∑ j ∈ s, c j * M l j.castSucc)
    have hkne : Fin.last n ≠ k.castSucc := Fin.ne_of_val_ne (by simp; omega)
    have hadd := Matrix.det_updateCol_add_smul_self M' hkne (-c k)
    rw [ih] at hadd
    rw [← hadd]
    congr 1; ext l j
    by_cases hj : j = Fin.last n
    · subst hj
      have hcol : M' l k.castSucc = M l k.castSucc := by simp [M', hkne.symm]
      simp only [Matrix.updateCol_self, smul_eq_mul, hcol]
      simp only [M', Matrix.updateCol_self, Finset.sum_insert hk]
      ring
    · simp [M', hj]

/-- **Confluent Baker--Graves-Morris Remainder Formula**: for every `n : ℕ`, every node tuple
`w : Fin (2 * n + 1) → ℂ`, and every `z : ℂ`,
`(bgThetaPoly n w).det.eval z * exp z - (bgNumPoly n w).det.eval z =
  (∏ k, (z - w k)) * (bgGammaMat n w z).det`. -/
theorem det_bgThetaPoly_mul_exp_sub_det_bgNumPoly (n : ℕ) (w : Fin (2 * n + 1) → ℂ) (z : ℂ) :
    (bgThetaPoly n w).det.eval z * Complex.exp z - (bgNumPoly n w).det.eval z =
      (∏ k : Fin (2 * n + 1), (z - w k)) * (bgGammaMat n w z).det := by
  let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom z
  have hT_det : (bgThetaPoly n w).det.eval z = ((bgThetaPoly n w).map ev).det := by
    change ev (bgThetaPoly n w).det = ((bgThetaPoly n w).map ev).det
    exact RingHom.map_det ev (bgThetaPoly n w)
  have hP_det : (bgNumPoly n w).det.eval z = ((bgNumPoly n w).map ev).det := by
    change ev (bgNumPoly n w).det = ((bgNumPoly n w).map ev).det
    exact RingHom.map_det ev (bgNumPoly n w)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (bgThetaPoly n w).map ev
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (bgNumPoly n w).map ev
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := bgGammaMat n w z
  let u : Fin (n + 1) → ℂ := fun l ↦
    A l (Fin.last n) * Complex.exp z - B l (Fin.last n)
  let v : Fin (n + 1) → ℂ := fun l ↦
    (∏ k : Fin (2 * n + 1), (z - w k)) * C l (Fin.last n)
  have hAB : (bgThetaPoly n w).det.eval z * Complex.exp z - (bgNumPoly n w).det.eval z =
      (B.updateCol (Fin.last n) u).det := by
    rw [hT_det, hP_det]
    have hA_upd : A.det * Complex.exp z =
        (B.updateCol (Fin.last n) (fun l ↦ Complex.exp z * A l (Fin.last n))).det := by
      have hAB_eq : A = B.updateCol (Fin.last n) (fun l ↦ A l (Fin.last n)) := by
        ext l j
        by_cases hj : j = Fin.last n
        · subst hj; simp
        · have hj_lt : j.1 < n := lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hj (Fin.ext h))
          simp [hj, hj_lt, A, B, bgThetaPoly, bgNumPoly]
      calc A.det * Complex.exp z
          = Complex.exp z * (B.updateCol (Fin.last n) (fun l ↦ A l (Fin.last n))).det := by
            rw [mul_comm, ← hAB_eq]
        _ = (B.updateCol (Fin.last n) (Complex.exp z • fun l ↦ A l (Fin.last n))).det :=
            (Matrix.det_updateCol_smul B (Fin.last n) (Complex.exp z)
              (fun l ↦ A l (Fin.last n))).symm
        _ = (B.updateCol (Fin.last n) (fun l ↦ Complex.exp z * A l (Fin.last n))).det := rfl
    have hB_upd : B.det = (B.updateCol (Fin.last n) (fun l ↦ B l (Fin.last n))).det := by
      rw [Matrix.updateCol_eq_self]
    rw [hA_upd, hB_upd]
    have hsub : (B.updateCol (Fin.last n) (fun l ↦ Complex.exp z * A l (Fin.last n))).det -
        (B.updateCol (Fin.last n) (fun l ↦ B l (Fin.last n))).det =
        (B.updateCol (Fin.last n) u).det := by
      have hneg : -(B.updateCol (Fin.last n) (fun l ↦ B l (Fin.last n))).det =
          (B.updateCol (Fin.last n) (fun l ↦ -(B l (Fin.last n)))).det := by
        have hs := Matrix.det_updateCol_smul B (Fin.last n) (-1 : ℂ) (fun l ↦ B l (Fin.last n))
        have hcol : B.updateCol (Fin.last n) (fun l ↦ -(B l (Fin.last n))) =
            B.updateCol (Fin.last n) ((-1 : ℂ) • fun l ↦ B l (Fin.last n)) := by
          ext l j; by_cases hj : j = Fin.last n <;> simp [hj]
        rw [hcol, hs]; ring
      have hadd := Matrix.det_updateCol_add B (Fin.last n)
        (fun l ↦ Complex.exp z * A l (Fin.last n)) (fun l ↦ -(B l (Fin.last n)))
      have hu_eq :
          (fun l ↦ Complex.exp z * A l (Fin.last n)) + (fun l ↦ -(B l (Fin.last n))) = u := by
        ext l; simp [u]; ring
      rw [sub_eq_add_neg, hneg, ← hadd, hu_eq]
    exact hsub
  have hC_upd : (∏ k : Fin (2 * n + 1), (z - w k)) * C.det =
      (B.updateCol (Fin.last n) v).det := by
    have hBC_eq : C = B.updateCol (Fin.last n) (fun l ↦ C l (Fin.last n)) := by
      ext l j
      by_cases hj : j = Fin.last n
      · subst hj; simp
      · have hj_lt : j.1 < n := lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hj (Fin.ext h))
        simp [hj, hj_lt, B, C, ev, bgNumPoly, bgGammaMat]
    calc (∏ k : Fin (2 * n + 1), (z - w k)) * C.det
        = (∏ k : Fin (2 * n + 1), (z - w k)) *
            (B.updateCol (Fin.last n) (fun l ↦ C l (Fin.last n))).det := by rw [← hBC_eq]
      _ = (B.updateCol (Fin.last n)
            ((∏ k : Fin (2 * n + 1), (z - w k)) • fun l ↦ C l (Fin.last n))).det :=
          (Matrix.det_updateCol_smul B (Fin.last n) _ _).symm
      _ = (B.updateCol (Fin.last n) v).det := rfl
  rw [hAB, hC_upd]
  let c : Fin n → ℂ := fun j ↦ ∏ r : Fin (n + 1 + j.1), (z - w ⟨r.1, by omega⟩)
  have hsimplex_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f₁ : Fin (m₁ + 1) → ℂ}
      {f₂ : Fin (m₂ + 1) → ℂ}, (∀ i : Fin (m₁ + 1), f₁ i = f₂ ⟨i.1, hm ▸ i.2⟩) →
      simplexAverage Complex.exp f₁ = simplexAverage Complex.exp f₂ := by
    intro m₁ m₂ hm f₁ f₂ hf
    subst hm; congr 1; ext i; exact hf i
  have hprod_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f₁ : Fin m₁ → ℂ} {f₂ : Fin m₂ → ℂ},
      (∀ i : Fin m₁, f₁ i = f₂ ⟨i.1, hm ▸ i.2⟩) →
      (∏ i : Fin m₁, f₁ i) = ∏ i : Fin m₂, f₂ i := by
    intro m₁ m₂ hm f₁ f₂ hf
    subst hm; exact Finset.prod_congr rfl fun i _ ↦ hf i
  have hsum_split : ∀ {M₁ M₂ M : ℕ} (hm : M = M₁ + M₂) (f : ℕ → ℂ),
      (∑ k : Fin M, f k.1) = (∑ k : Fin M₁, f k.1) + ∑ j : Fin M₂, f (M₁ + j.1) := by
    intro M₁ M₂ M hm f; subst hm
    have hs := Fin.sum_univ_add (fun k : Fin (M₁ + M₂) ↦ f k.1)
    simpa only [Fin.val_castAdd, Fin.val_natAdd] using hs
  have hcol_id : ∀ l : Fin (n + 1),
      u l - ∑ j : Fin n, c j * B l j.castSucc = v l := fun l ↦ by
    have hl_le : l.1 ≤ n := Fin.is_le l
    let v' : Fin (n + l.1 + 1) → ℂ := fun i ↦ w ⟨n - l.1 + i.1, by omega⟩
    have hexp := exp_eq_newton_remainder (n + l.1 + 1) v' z
    let p_l : ℂ := ∏ r : Fin (n - l.1), (z - w ⟨r.1, by omega⟩)
    have hmul := congrArg (p_l * ·) hexp
    have hA_val : A l (Fin.last n) = p_l := by
      simp [A, ev, bgThetaPoly, p_l, Polynomial.eval_prod]
    have hprod_split : ∀ (m : ℕ) (hm : m ≤ n + l.1 + 1),
        p_l * (∏ i : Fin m, (z - v' ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)) =
          ∏ r : Fin (n - l.1 + m), (z - w ⟨r.1, by omega⟩) := fun m hm ↦ by
      symm
      rw [Fin.prod_univ_add (fun r : Fin (n - l.1 + m) ↦ z - w ⟨r.1, by omega⟩)]
      congr 1
    have hprod_rem : p_l * (∏ r : Fin (n + l.1 + 1), (z - v' r)) =
        ∏ k : Fin (2 * n + 1), (z - w k) := by
      rw [hprod_split (n + l.1 + 1) le_rfl]
      exact hprod_congr (by omega) fun _ ↦ rfl
    let term : ℕ → ℂ := fun m ↦
      if hm : m < n + l.1 + 1 then
        (∏ r : Fin (n - l.1 + m), (z - w ⟨r.1, by omega⟩)) *
          simplexAverage Complex.exp (fun i : Fin (m + 1) ↦ w ⟨n - l.1 + i.1, by omega⟩)
      else 0
    have hmul_sum : p_l * (∑ k : Fin (n + l.1 + 1),
        (∏ r : Fin k.1, (z - v' ⟨r.1, Nat.lt_trans r.2 k.2⟩)) *
          simplexAverage Complex.exp (fun i : Fin (k.1 + 1) ↦
            v' ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)) = ∑ k : Fin (n + l.1 + 1), term k.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [term, k.isLt, ↓reduceDIte]
      rw [← mul_assoc, hprod_split k.1 k.isLt.le]
    have hB_last : B l (Fin.last n) = ∑ m : Fin (l.1 + 1),
        simplexAverage Complex.exp
          (fun i : Fin (m.1 + 1) ↦ w ⟨n - l.1 + i.1, by
            have := l.isLt; have := m.isLt; have := i.isLt; omega⟩) *
          ∏ r : Fin (n - l.1 + m.1), (z - w ⟨r.1, by
            have := l.isLt; have := m.isLt; have := r.isLt; omega⟩) := by
      dsimp only [B, ev]
      rw [Matrix.map_apply, Polynomial.coe_evalRingHom]
      dsimp only [bgNumPoly]
      simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]
    have hB_cast : ∀ j : Fin n, B l j.castSucc = bgHankel n w l j := fun j ↦ by
      dsimp only [B, ev]
      rw [Matrix.map_apply, Polynomial.coe_evalRingHom]
      simp [bgNumPoly, j.isLt]
    have hfirst_sum : (∑ m : Fin (l.1 + 1), term m.1) = B l (Fin.last n) := by
      rw [hB_last]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_lt : m.1 < n + l.1 + 1 := by have := m.isLt; omega
      simp only [term, hm_lt, ↓reduceDIte]
      rw [mul_comm]
    have htail_sum : (∑ j : Fin n, term (l.1 + 1 + j.1)) = ∑ j : Fin n, c j * B l j.castSucc := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_lt : l.1 + 1 + j.1 < n + l.1 + 1 := by have := j.isLt; omega
      simp only [term, hj_lt, ↓reduceDIte, hB_cast j, bgHankel]
      congr 1
      · exact hprod_congr (by omega) fun _ ↦ rfl
      · exact hsimplex_congr (by omega) fun _ ↦ rfl
    have hsum_all : (∑ k : Fin (n + l.1 + 1), term k.1) =
        B l (Fin.last n) + ∑ j : Fin n, c j * B l j.castSucc := by
      rw [hsum_split (by omega : n + l.1 + 1 = l.1 + 1 + n) term, hfirst_sum, htail_sum]
    have hC_val : C l (Fin.last n) = simplexAverage Complex.exp (Fin.snoc v' z) := by
      simp [C, bgGammaMat, v']
    rw [mul_add, hmul_sum, hsum_all, ← mul_assoc, hprod_rem, ← hC_val, ← hA_val] at hmul
    dsimp only [u, v]
    linear_combination hmul
  have hupd_eq : B.updateCol (Fin.last n) v = (B.updateCol (Fin.last n) u).updateCol (Fin.last n)
      (fun l ↦ (B.updateCol (Fin.last n) u) l (Fin.last n) -
        ∑ j ∈ Finset.univ, c j * (B.updateCol (Fin.last n) u) l j.castSucc) := by
    ext l j
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [Matrix.updateCol_self]
      rw [← hcol_id l]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : k.castSucc ≠ Fin.last n := Fin.ne_of_val_ne (by simp; omega)
      simp [hne]
    · simp [hj]
  rw [hupd_eq]
  exact (det_updateCol_sub_finset (B.updateCol (Fin.last n) u) c Finset.univ).symm

private lemma iterate_add_derivative_natDegree_ne_zero {P : ℚ[X]} (hP : P ≠ 0) :
    ∀ k : ℕ,
      ((fun R : ℚ[X] ↦ R + R.derivative)^[k] P) ≠ 0 ∧
        ((fun R : ℚ[X] ↦ R + R.derivative)^[k] P).natDegree = P.natDegree
  | 0 => ⟨hP, rfl⟩
  | k + 1 => by
    obtain ⟨hk_ne, hk_deg⟩ := iterate_add_derivative_natDegree_ne_zero hP k
    rw [Function.iterate_succ_apply']
    have hlt : ((fun R : ℚ[X] ↦ R + R.derivative)^[k] P).derivative.degree <
        ((fun R : ℚ[X] ↦ R + R.derivative)^[k] P).degree :=
      Polynomial.degree_derivative_lt hk_ne
    have hdeg_eq := Polynomial.degree_add_eq_left_of_degree_lt hlt
    refine ⟨fun h0 ↦ ?_, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hk_deg]⟩
    rw [h0, Polynomial.degree_zero] at hdeg_eq
    exact hk_ne (Polynomial.degree_eq_bot.mp hdeg_eq.symm)

private lemma iterate_derivative_coe_mul_exp (P : ℚ[X]) :
    ∀ k : ℕ,
      (PowerSeries.derivative^[k]) ((P : PowerSeries ℚ) * PowerSeries.exp ℚ) =
        (((fun R : ℚ[X] ↦ R + R.derivative)^[k] P : ℚ[X]) : PowerSeries ℚ) * PowerSeries.exp ℚ
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_derivative_coe_mul_exp P k, Derivation.leibniz, PowerSeries.derivative_coe,
      PowerSeries.derivative_exp, Polynomial.coe_add, smul_eq_mul, smul_eq_mul]
    ring

private lemma coeff_eq_zero_of_mul_exp_coeff_eq_zero {R : ℚ[X]} {n : ℕ}
    (hR : ∀ j < n, PowerSeries.coeff j ((R : PowerSeries ℚ) * PowerSeries.exp ℚ) = 0) :
    ∀ j < n, R.coeff j = 0 := fun j hj ↦ by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hmul := hR j hj
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (R : PowerSeries ℚ) *
        PowerSeries.coeff b (PowerSeries.exp ℚ)), Finset.sum_range_succ] at hmul
    have htail : ∑ i ∈ Finset.range j, PowerSeries.coeff i (R : PowerSeries ℚ) *
        PowerSeries.coeff (j - i) (PowerSeries.exp ℚ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Polynomial.coeff_coe, ih i (Finset.mem_range.mp hi)
          ((Finset.mem_range.mp hi).trans hj), zero_mul]
    rw [htail, zero_add] at hmul
    simpa using hmul

/-- Nonvanishing of the confluent Padé Baker--Graves-Morris determinant `(bgThetaPoly n 0).det` at
the origin `z = 0`. -/
theorem det_bgThetaPoly_zero_eval_zero_ne_zero (n : ℕ) :
    (bgThetaPoly n 0).det.eval 0 ≠ 0 := by
  let Aℚ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun l j ↦
    if _ : j.1 < n then ((l.1 + j.1 + 1)! : ℚ)⁻¹ else if l.1 = n then 1 else 0
  let ev0 : ℂ[X] →+* ℂ := Polynomial.evalRingHom 0
  have hmat_eq : ev0.mapMatrix (bgThetaPoly n 0) = (algebraMap ℚ ℂ).mapMatrix Aℚ := by
    ext l j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ev0, Polynomial.coe_evalRingHom,
      bgThetaPoly]
    by_cases hj : j.1 < n
    · simp [Aℚ, hj]
    · by_cases hl : l.1 = n
      · simp [Aℚ, hj, hl]
      · have hl_lt : l.1 < n := lt_of_le_of_ne (Fin.is_le l) hl
        have hpos : 0 < n - l.1 := by omega
        simp [Aℚ, hj, hl, zero_pow hpos.ne']
  have hev_eq : (bgThetaPoly n 0).det.eval 0 = algebraMap ℚ ℂ Aℚ.det := by
    change ev0 (bgThetaPoly n 0).det = algebraMap ℚ ℂ Aℚ.det
    rw [RingHom.map_det ev0, hmat_eq, RingHom.map_det (algebraMap ℚ ℂ)]
  rw [hev_eq]
  refine (map_ne_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mpr fun hdet ↦ ?_
  obtain ⟨v, hv0, hvm⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hv_last : v (Fin.last n) = 0 := by
    have h0 := congrFun hvm (Fin.last n)
    change ∑ l : Fin (n + 1), v l * Aℚ l (Fin.last n) = 0 at h0
    rw [Fin.sum_univ_castSucc] at h0
    have hhead : ∑ l : Fin n, v l.castSucc * Aℚ l.castSucc (Fin.last n) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [Aℚ, l.isLt.ne]
    rw [hhead, zero_add] at h0
    simpa [Aℚ] using h0
  let Q : ℚ[X] := ∑ l : Fin n, Polynomial.C (v l.castSucc) * Polynomial.X ^ (n - 1 - l.1)
  have hQ_coeff : ∀ l : Fin n, Q.coeff (n - 1 - l.1) = v l.castSucc := fun l ↦ by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hne
      have hne_exp : n - 1 - l.1 ≠ n - 1 - l'.1 := by
        have h1 := l.isLt; have h2 := l'.isLt
        intro h; exact hne (Fin.ext (by omega))
      simp [hne_exp]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hv0 (funext fun l ↦ by
    cases l using Fin.lastCases with
    | last => exact hv_last
    | cast i => simpa [hQ0] using (hQ_coeff i).symm)
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.le_zero.mp hn0
    subst hn_eq
    exact hQ_ne (by simp [Q])
  have hQ_deg : Q.natDegree < n := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hn_pos, fun l _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)⟩
  have hQ_exp_zero : ∀ j < n,
      PowerSeries.coeff (n + j) ((Q : PowerSeries ℚ) * PowerSeries.exp ℚ) = 0 := by
    intro j hj
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (Q : PowerSeries ℚ) *
        PowerSeries.coeff b (PowerSeries.exp ℚ))]
    have hsplit : ∑ i ∈ Finset.range (n + j + 1), PowerSeries.coeff i (Q : PowerSeries ℚ) *
        PowerSeries.coeff (n + j - i) (PowerSeries.exp ℚ) =
        ∑ i ∈ Finset.range n, Q.coeff i * (((n + j - i)! : ℚ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n ≤ n + j + 1)) fun i hi hnot ↦ by
        rw [Finset.mem_range] at hnot
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PowerSeries.coeff_exp]
    rw [hsplit, ← Fin.sum_univ_eq_sum_range]
    let e : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨n - 1 - i.1, by have := i.isLt; omega⟩
        invFun := fun i ↦ ⟨n - 1 - i.1, by have := i.isLt; omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; have := i.isLt; omega)
        right_inv := fun i ↦ Fin.ext (by dsimp; have := i.isLt; omega) }
    have hsum_rev : (∑ i : Fin n, Q.coeff i.1 * (((n + j - i.1)! : ℚ)⁻¹)) =
        ∑ l : Fin n, v l.castSucc * Aℚ l.castSucc (⟨j, hj⟩ : Fin n).castSucc := by
      rw [← Equiv.sum_comp e (fun i : Fin n ↦ Q.coeff i.1 * (((n + j - i.1)! : ℚ)⁻¹))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have heval : (e l).1 = n - 1 - l.1 := rfl
      have hidx : n + j - (n - 1 - l.1) = l.1 + j + 1 := by
        have hl := l.isLt; omega
      rw [heval, hQ_coeff l, hidx]
      simp [Aℚ, hj]
    rw [hsum_rev]
    have hm := congrFun hvm (⟨j, hj⟩ : Fin n).castSucc
    change ∑ l : Fin (n + 1), v l * Aℚ l (⟨j, hj⟩ : Fin n).castSucc = 0 at hm
    rwa [Fin.sum_univ_castSucc, hv_last, zero_mul, add_zero] at hm
  let R : ℚ[X] := (fun P : ℚ[X] ↦ P + P.derivative)^[n] Q
  have hR_exp : ∀ j < n, PowerSeries.coeff j ((R : PowerSeries ℚ) * PowerSeries.exp ℚ) = 0 := by
    intro j hj
    have hid := congrArg (PowerSeries.coeff j) (iterate_derivative_coe_mul_exp Q n)
    rw [← hid, PowerSeries.coeff_iterate_derivative, add_comm j n, hQ_exp_zero j hj, mul_zero]
  have hR_coeff : ∀ j < n, R.coeff j = 0 := coeff_eq_zero_of_mul_exp_coeff_eq_zero hR_exp
  obtain ⟨hR_ne, hR_deg⟩ := iterate_add_derivative_natDegree_ne_zero hQ_ne n
  exact hR_ne (by
    ext m
    by_cases hm : m < n
    · simpa only [Polynomial.coeff_zero] using hR_coeff m hm
    · simpa only [Polynomial.coeff_zero] using
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

end BakerGravesMorris

end Lagrange
