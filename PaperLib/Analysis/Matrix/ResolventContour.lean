module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Resolvent Contour Integrals and Root Stability

Contour-integral identities and perturbation expansions for the matrix resolvent
`ζ ↦ (ζ • 1 - A)⁻¹` over `ℂ`, together with open-set stability of characteristic roots and
eigenvalue identification for complex Hermitian matrices.

## Main results

* `PaperLib.Matrix.charpoly_eq_prod_roots`
* `PaperLib.Matrix.charpoly_eval_eq_det_smul_sub`
* `PaperLib.Matrix.notMem_charpoly_roots_iff_isUnit_det`
* `PaperLib.Matrix.continuousAt_inv_smul_sub`
* `PaperLib.Matrix.circleIntegral_mul_trace_inv_smul_sub`
* `PaperLib.Matrix.circleIntegral_pow_mul_trace_resolvent_ibp`
* `PaperLib.Matrix.exists_hasSum_circleIntegral_resolvent_trace`
* `PaperLib.Matrix.exists_ball_roots_subset_of_isOpen`
* `PaperLib.Matrix.IsHermitian.charpoly_roots_eq_map_eigenvalues`

## References

* T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer, 1995, Ch. II, §§1–2.
-/

public section

noncomputable section

open scoped Matrix ComplexConjugate Real
open Complex Filter Matrix MeasureTheory Metric Polynomial Set Topology

namespace PaperLib.Matrix

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Part 1: Characteristic polynomial roots, Jacobi trace identity, and contour projection -/

/-- Factorization of the characteristic polynomial of a complex matrix into linear factors
over its multiset of roots. -/
theorem charpoly_eq_prod_roots (A : Matrix ι ι ℂ) :
    A.charpoly = (A.charpoly.roots.map (fun η ↦ X - C η)).prod := by
  have hcard : A.charpoly.roots.card = A.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)
  simpa using (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    A.charpoly_monic hcard).symm

/-- Evaluation of `A.charpoly` at `ζ : ℂ` equals `det (ζ • 1 - A)`. -/
theorem charpoly_eval_eq_det_smul_sub (A : Matrix ι ι ℂ) (ζ : ℂ) :
    A.charpoly.eval ζ = (ζ • (1 : Matrix ι ι ℂ) - A).det := by
  rw [Matrix.charpoly, Matrix.det_apply', Matrix.det_apply']
  change Polynomial.evalRingHom ζ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Matrix.charmatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
    Polynomial.eval_sub, Polynomial.eval_C]
  by_cases h : σ i = i <;> simp [h]

/-- `ζ : ℂ` is not a root of `A.charpoly` if and only if `det (ζ • 1 - A)` is a unit. -/
theorem notMem_charpoly_roots_iff_isUnit_det (A : Matrix ι ι ℂ) (ζ : ℂ) :
    ζ ∉ A.charpoly.roots ↔ IsUnit (ζ • (1 : Matrix ι ι ℂ) - A).det := by
  rw [isUnit_iff_ne_zero, ← charpoly_eval_eq_det_smul_sub,
    Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot.def]

private lemma logDeriv_prod_X_sub_C (s : Multiset ℂ) (ζ : ℂ) (hζ : ∀ η ∈ s, ζ ≠ η) :
    ((s.map (fun η ↦ X - C η)).prod.derivative.eval ζ) /
      ((s.map (fun η ↦ X - C η)).prod.eval ζ) =
      (s.map (fun η ↦ (ζ - η)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ζ - a ≠ 0 := sub_ne_zero.mpr (hζ a (Multiset.mem_cons_self a s))
    have hs : ∀ η ∈ s, ζ ≠ η := fun η hη ↦ hζ η (Multiset.mem_cons_of_mem hη)
    have hprod_ne : ((s.map (fun η ↦ X - C η)).prod.eval ζ) ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      refine Multiset.prod_ne_zero fun hzero ↦ ?_
      rcases Multiset.mem_map.mp hzero with ⟨p, hp, hp0⟩
      rcases Multiset.mem_map.mp hp with ⟨η, hη, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
      exact sub_ne_zero.mpr (hs η hη) hp0
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Multiset.sum_cons]
    rw [add_div, div_mul_eq_div_div_swap, div_self hprod_ne, one_div, mul_div_mul_left _ _ ha,
      ih hs]

private lemma trace_inv_smul_sub_eq_sum_roots (A : Matrix ι ι ℂ) {ζ : ℂ}
    (hζ : ζ ∉ A.charpoly.roots) :
    ((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹).trace =
      (A.charpoly.roots.map (fun η ↦ (ζ - η)⁻¹)).sum := by
  have hunit : IsUnit (ζ • (1 : Matrix ι ι ℂ) - A).det :=
    (notMem_charpoly_roots_iff_isUnit_det A ζ).mp hζ
  set B : Matrix ι ι ℂ := ζ • (1 : Matrix ι ι ℂ) - A
  have hpoly : A.charpoly.comp (X + C ζ) = C B.det * (1 + (X : ℂ[X]) • B⁻¹.map C).det := by
    have hmat : ((X + C ζ) • (1 : Matrix ι ι ℂ[X]) - A.map C) =
        B.map C * (1 + (X : ℂ[X]) • B⁻¹.map C) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv B hunit, Matrix.map_one C (map_zero C) (map_one C)]
      refine Matrix.ext fun i j ↦ ?_
      simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply, smul_eq_mul, map_sub, map_mul]
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    have hLHS : A.charpoly.comp (X + C ζ) =
        ((X + C ζ) • (1 : Matrix ι ι ℂ[X]) - A.map C).det := by
      rw [Matrix.charpoly, Matrix.det_apply', Matrix.det_apply', Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Polynomial.mul_comp, Polynomial.intCast_comp, Polynomial.prod_comp]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.map_apply, smul_eq_mul, Polynomial.sub_comp,
        Polynomial.C_comp]
      by_cases h : σ i = i <;> simp [h]
    rw [hLHS, hmat, Matrix.det_mul, show (B.map C).det = C B.det by simpa using (C.map_det B).symm]
  have hderiv : A.charpoly.derivative.eval ζ = B.det * B⁻¹.trace := by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.derivative.eval 0) hpoly
    simpa [Polynomial.derivative_comp, Polynomial.eval_comp,
      Matrix.derivative_det_one_add_X_smul] using h1
  have hlog : A.charpoly.derivative.eval ζ / A.charpoly.eval ζ =
      (A.charpoly.roots.map (fun η ↦ (ζ - η)⁻¹)).sum := by
    conv_lhs => rw [charpoly_eq_prod_roots A]
    exact logDeriv_prod_X_sub_C A.charpoly.roots ζ (fun η hη hEq ↦ hζ (hEq ▸ hη))
  rw [← hlog, hderiv, charpoly_eval_eq_det_smul_sub, mul_div_cancel_left₀ _ hunit.ne_zero]

/-- Contour projection of the resolvent trace: for any complex matrix `A` whose characteristic
roots avoid the circle `sphere c r` (`0 < r`) and any `f` holomorphic on `closedBall c r`, the
normalized circle integral `(2πi)⁻¹ ∮ f(ζ) tr((ζ • 1 - A)⁻¹) dζ` equals the sum of `f(η)` over
the roots `η` of `A.charpoly` (counted with algebraic multiplicity) lying inside `ball c r`. -/
theorem circleIntegral_mul_trace_inv_smul_sub
    (A : Matrix ι ι ℂ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ Metric.ball c r)]
    (havoid : ∀ η ∈ A.charpoly.roots, η ∉ Metric.sphere c r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall c r)) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(c, r), f ζ * ((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹).trace =
      ((A.charpoly.roots.filter (· ∈ Metric.ball c r)).map f).sum := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcongr : EqOn (fun ζ ↦ f ζ * ((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹).trace)
      (fun ζ ↦ (A.charpoly.roots.map (fun η ↦ (ζ - η)⁻¹ * f ζ)).sum) (Metric.sphere c r) := by
    intro ζ hζ
    dsimp only
    rw [trace_inv_smul_sub_eq_sum_roots A (fun hm ↦ havoid ζ hm hζ), ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun η _ ↦ mul_comm _ _)
  rw [circleIntegral.integral_congr hr.le hcongr]
  have hcont_f : ContinuousOn f (Metric.sphere c r) :=
    hf.continuousOn.mono Metric.sphere_subset_closedBall
  have hcont_one : ∀ η ∉ Metric.sphere c r,
      ContinuousOn (fun ζ ↦ (ζ - η)⁻¹ * f ζ) (Metric.sphere c r) := fun η hη ↦
    ((continuousOn_id.sub continuousOn_const).inv₀
      (fun ζ hζ ↦ sub_ne_zero.mpr fun hEq ↦ by dsimp at hEq; exact hη (hEq ▸ hζ))).mul hcont_f
  have hcont_sum : ∀ t : Multiset ℂ, (∀ y ∈ t, y ∉ Metric.sphere c r) →
      ContinuousOn (fun ζ ↦ (t.map (fun x ↦ (ζ - x)⁻¹ * f ζ)).sum) (Metric.sphere c r) := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simpa using continuousOn_const
    | cons x t iht =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hcont_one x (ht x (Multiset.mem_cons_self x t))).add
        (iht fun y hy ↦ ht y (Multiset.mem_cons_of_mem hy))
  have hterm : ∀ s : Multiset ℂ, (∀ η ∈ s, η ∉ Metric.sphere c r) →
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(c, r), (s.map (fun η ↦ (ζ - η)⁻¹ * f ζ)).sum =
        ((s.filter (· ∈ Metric.ball c r)).map f).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [circleIntegral]
    | cons η s ih =>
      have hη_sph : η ∉ Metric.sphere c r := hs η (Multiset.mem_cons_self η s)
      have hs' : ∀ x ∈ s, x ∉ Metric.sphere c r := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [circleIntegral.integral_add ((hcont_one η hη_sph).circleIntegrable hr.le)
        ((hcont_sum s hs').circleIntegrable hr.le), mul_add, ih hs']
      by_cases hmem : η ∈ Metric.ball c r
      · rw [Multiset.filter_cons_of_pos _ hmem, Multiset.map_cons, Multiset.sum_cons]
        congr 1
        have hcif := hf.circleIntegral_sub_inv_smul hmem
        simp only [smul_eq_mul] at hcif
        rw [hcif, inv_mul_cancel_left₀ hpi]
      · rw [Multiset.filter_cons_of_neg _ hmem]
        have hnotcl : η ∉ Metric.closedBall c r := fun hcl ↦
          (lt_or_eq_of_le (Metric.mem_closedBall.mp hcl)).elim
            (fun hlt ↦ hmem (Metric.mem_ball.mpr hlt))
            (fun heq ↦ hη_sph (Metric.mem_sphere.mpr heq))
        have hdiff : DifferentiableOn ℂ (fun ζ ↦ (ζ - η)⁻¹ * f ζ) (Metric.closedBall c r) :=
          ((differentiableOn_id.sub (differentiableOn_const η)).inv
            (fun ζ hζ ↦ sub_ne_zero.mpr fun hEq ↦ by dsimp at hEq; exact hnotcl (hEq ▸ hζ))).mul hf
        rw [(hdiff.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr.le, mul_zero, zero_add]
  exact hterm A.charpoly.roots havoid

/-! ### Part 2: Resolvent derivative, integration by parts, Neumann series, and root perturbation -/

section L2Op

open scoped Matrix.Norms.L2Operator

/-- Continuity of the matrix resolvent `ζ ↦ (ζ • 1 - A)⁻¹` away from the spectrum of `A`. -/
theorem continuousAt_inv_smul_sub (A : Matrix ι ι ℂ) {ζ₀ : ℂ}
    (hζ₀ : IsUnit (ζ₀ • (1 : Matrix ι ι ℂ) - A).det) :
    ContinuousAt (fun ζ : ℂ ↦ (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹) ζ₀ :=
  ContinuousAt.comp (g := Inv.inv) (f := fun ζ : ℂ ↦ ζ • (1 : Matrix ι ι ℂ) - A)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hζ₀.unit))
    ((continuous_id.smul continuous_const).sub continuous_const).continuousAt

private lemma hasDerivAt_inv_smul_sub (A : Matrix ι ι ℂ) {ζ₀ : ℂ}
    (hζ₀ : IsUnit (ζ₀ • (1 : Matrix ι ι ℂ) - A).det) :
    HasDerivAt (fun ζ : ℂ ↦ (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹)
      (-((ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹ * (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹)) ζ₀ := by
  have hopen : IsOpen {ζ : ℂ | IsUnit (ζ • (1 : Matrix ι ι ℂ) - A).det} := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne.preimage ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto
      (fun ζ : ℂ ↦ -((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ * (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹))
      (𝓝[≠] ζ₀)
      (𝓝 (-((ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹ * (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹))) :=
    (((continuousAt_inv_smul_sub A hζ₀).mul continuousAt_const).neg).tendsto.mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hζ₀), self_mem_nhdsWithin] with ζ hζ hne
  have hdiff : (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ - (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹ =
      -(ζ - ζ₀) • ((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ * (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹) := by
    rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hζ)
      ((Matrix.isUnit_iff_isUnit_det _).mpr hζ₀)),
      show (ζ₀ • (1 : Matrix ι ι ℂ) - A) - (ζ • (1 : Matrix ι ι ℂ) - A) =
        -(ζ - ζ₀) • (1 : Matrix ι ι ℂ) by rw [sub_sub_sub_cancel_right, ← sub_smul, neg_sub],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  symm
  rw [slope_def_module, hdiff, smul_smul, inv_mul_eq_div, neg_div, div_self (sub_ne_zero.mpr hne),
    neg_one_smul]

private lemma hasDerivAt_pow_inv_smul_sub_mul (A B : Matrix ι ι ℂ) {ζ₀ : ℂ}
    (hζ₀ : IsUnit (ζ₀ • (1 : Matrix ι ι ℂ) - A).det) (m : ℕ) :
    HasDerivAt (fun ζ : ℂ ↦ (((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ * B) ^ m).trace)
      (-(m : ℂ) *
        ((((ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹ * B) ^ m * (ζ₀ • (1 : Matrix ι ι ℂ) - A)⁻¹).trace))
      ζ₀ := by
  set R : ℂ → Matrix ι ι ℂ := fun ζ ↦ (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹
  have hRB : HasDerivAt (fun ζ ↦ R ζ * B) (-(R ζ₀ * (R ζ₀ * B))) ζ₀ := by
    simpa [Matrix.neg_mul, Matrix.mul_assoc] using (hasDerivAt_inv_smul_sub A hζ₀).mul_const B
  have hpow : ∀ n : ℕ, HasDerivAt (fun ζ ↦ (R ζ * B) ^ n)
      (- ∑ j ∈ Finset.range n, (R ζ₀ * B) ^ j * (R ζ₀ * (R ζ₀ * B)) *
        (R ζ₀ * B) ^ (n - 1 - j)) ζ₀ := by
    intro n
    induction n with
    | zero => simp [hasDerivAt_const]
    | succ n ih =>
      convert ih.mul hRB using 1
      · funext ζ; exact pow_succ _ _
      · rw [Finset.sum_range_succ, neg_add, Matrix.neg_mul, Matrix.mul_neg, Finset.sum_mul]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j < n := Finset.mem_range.mp hj
          simp only [Nat.add_sub_cancel, Matrix.mul_assoc, ← pow_succ,
            show n - 1 - j + 1 = n - j by omega]
        · simp
  have htr_clm : HasDerivAt (fun ζ ↦ ((R ζ * B) ^ m).trace)
      ((- ∑ j ∈ Finset.range m, (R ζ₀ * B) ^ j * (R ζ₀ * (R ζ₀ * B)) *
          (R ζ₀ * B) ^ (m - 1 - j)).trace) ζ₀ :=
    (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ζ₀ (hpow m)
  convert htr_clm using 1
  rw [Matrix.trace_neg, Matrix.trace_sum]
  have hterm : ∀ j ∈ Finset.range m,
      ((R ζ₀ * B) ^ j * (R ζ₀ * (R ζ₀ * B)) * (R ζ₀ * B) ^ (m - 1 - j)).trace =
        ((R ζ₀ * B) ^ m * R ζ₀).trace := by
    intro j hj
    have hlt : j < m := Finset.mem_range.mp hj
    calc
      ((R ζ₀ * B) ^ j * (R ζ₀ * (R ζ₀ * B)) * (R ζ₀ * B) ^ (m - 1 - j)).trace
          = (((R ζ₀ * B) ^ j * R ζ₀) * (R ζ₀ * B) ^ (m - j)).trace := by
              simp only [Matrix.mul_assoc, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
      _ = ((R ζ₀ * B) ^ (m - j) * ((R ζ₀ * B) ^ j * R ζ₀)).trace := Matrix.trace_mul_comm _ _
      _ = ((R ζ₀ * B) ^ m * R ζ₀).trace := by
            simp only [← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, neg_mul]

private lemma continuous_deriv_circleMap (c : ℂ) (r : ℝ) :
    Continuous (fun θ : ℝ ↦ deriv (circleMap c r) θ) := by
  simp only [deriv_circleMap]; fun_prop

private lemma circleIntegral_deriv_eq_zero {c : ℂ} {r : ℝ} {F F' : ℂ → ℂ}
    (hF : ∀ ζ ∈ Metric.sphere c |r|, HasDerivAt F (F' ζ) ζ)
    (hF' : ContinuousOn F' (Metric.sphere c |r|)) :
    (∮ ζ in C(c, r), F' ζ) = 0 := by
  rw [circleIntegral]
  have hmem : ∀ θ : ℝ, circleMap c r θ ∈ Metric.sphere c |r| := fun θ ↦ by simp [circleMap]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ F (circleMap c r t))
        (deriv (circleMap c r) θ • F' (circleMap c r θ)) θ := fun θ _ ↦ by
    have h1 := ((hF (circleMap c r θ) (hmem θ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      θ (hasDerivAt_circleMap c r θ)
    simpa [deriv_circleMap, smul_eq_mul, mul_comm, Function.comp_def] using h1
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap c r) θ • F' (circleMap c r θ)) volume 0 (2 * Real.pi) :=
    ((continuous_deriv_circleMap c r).smul
      (hF'.comp_continuous (continuous_circleMap c r) hmem)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Integration by parts for matrix resolvent trace circle integrals: if `ζ • 1 - A` is invertible
on `sphere c r` (`0 < r`), then
`m * ∮ ζ^p tr(((ζ • 1 - A)⁻¹ * B)^m * (ζ • 1 - A)⁻¹) dζ` equals
`p * ∮ ζ^(p - 1) tr(((ζ • 1 - A)⁻¹ * B)^m) dζ`. -/
theorem circleIntegral_pow_mul_trace_resolvent_ibp
    (A B : Matrix ι ι ℂ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hunit : ∀ ζ ∈ Metric.sphere c r, IsUnit (ζ • (1 : Matrix ι ι ℂ) - A).det)
    {p m : ℕ} :
    (m : ℂ) * (∮ ζ in C(c, r),
        ζ ^ p * ((((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ * B) ^ m *
          (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹).trace)) =
      (p : ℂ) * (∮ ζ in C(c, r),
        ζ ^ (p - 1) * ((((ζ • (1 : Matrix ι ι ℂ) - A)⁻¹ * B) ^ m).trace)) := by
  have habs : |r| = r := abs_of_pos hr
  set R : ℂ → Matrix ι ι ℂ := fun ζ ↦ (ζ • (1 : Matrix ι ι ℂ) - A)⁻¹
  set g : ℂ → ℂ := fun ζ ↦ ((R ζ * B) ^ m).trace
  set h : ℂ → ℂ := fun ζ ↦ ((R ζ * B) ^ m * R ζ).trace
  have htr : Continuous (fun M : Matrix ι ι ℂ ↦ M.trace) :=
    (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.continuous
  have hcontR : ContinuousOn R (Metric.sphere c r) :=
    fun ζ hζ ↦ (continuousAt_inv_smul_sub A (hunit ζ hζ)).continuousWithinAt
  have hcont_g : ContinuousOn g (Metric.sphere c r) :=
    htr.comp_continuousOn ((hcontR.mul continuousOn_const).pow m)
  have hcont_h : ContinuousOn h (Metric.sphere c r) :=
    htr.comp_continuousOn (((hcontR.mul continuousOn_const).pow m).mul hcontR)
  have hF : ∀ ζ ∈ Metric.sphere c |r|,
      HasDerivAt (fun z ↦ z ^ p * g z)
        ((p : ℂ) * ζ ^ (p - 1) * g ζ - (m : ℂ) * (ζ ^ p * h ζ)) ζ := by
    intro ζ hζ
    rw [habs] at hζ
    convert (hasDerivAt_pow p ζ).mul (hasDerivAt_pow_inv_smul_sub_mul A B (hunit ζ hζ) m) using 1
    ring
  have hcont1 : ContinuousOn (fun ζ ↦ (p : ℂ) * ζ ^ (p - 1) * g ζ) (Metric.sphere c r) :=
    (continuousOn_const.mul (continuousOn_id.pow (p - 1))).mul hcont_g
  have hcont2 : ContinuousOn (fun ζ ↦ (m : ℂ) * (ζ ^ p * h ζ)) (Metric.sphere c r) :=
    continuousOn_const.mul ((continuousOn_id.pow p).mul hcont_h)
  have hzero := circleIntegral_deriv_eq_zero hF (by rw [habs]; exact hcont1.sub hcont2)
  rw [circleIntegral.integral_sub (hcont1.circleIntegrable hr.le) (hcont2.circleIntegrable hr.le),
    show (∮ ζ in C(c, r), (p : ℂ) * ζ ^ (p - 1) * g ζ) =
      (p : ℂ) * (∮ ζ in C(c, r), ζ ^ (p - 1) * g ζ) by
      simp_rw [mul_assoc]; exact circleIntegral.integral_const_mul _ _ _ _,
    circleIntegral.integral_const_mul] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- Neumann power-series expansion of a perturbed resolvent trace contour integral: if
`ζ • 1 - A₀` is invertible on `sphere c r` (`0 < r`) and `f` is continuous on `sphere c r`, then
for small `w` the normalized contour integral `(2πi)⁻¹ ∮ f(ζ) tr((ζ • 1 - (A₀ + w • B))⁻¹) dζ`
admits a convergent power series in `w`. -/
theorem exists_hasSum_circleIntegral_resolvent_trace
    (A₀ B : Matrix ι ι ℂ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hunit : ∀ ζ ∈ Metric.sphere c r, IsUnit (ζ • (1 : Matrix ι ι ℂ) - A₀).det)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere c r)) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ∀ ζ ∈ Metric.sphere c r,
        IsUnit (ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B)).det) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun m : ℕ ↦
          w ^ m * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ ζ in C(c, r), f ζ *
              ((((ζ • (1 : Matrix ι ι ℂ) - A₀)⁻¹ * B) ^ m *
                (ζ • (1 : Matrix ι ι ℂ) - A₀)⁻¹).trace)))
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ ζ in C(c, r), f ζ *
              ((ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B))⁻¹).trace)) := by
  set R : ℂ → Matrix ι ι ℂ := fun ζ ↦ (ζ • (1 : Matrix ι ι ℂ) - A₀)⁻¹
  have hcontR : ContinuousOn R (Metric.sphere c r) :=
    fun ζ hζ ↦ (continuousAt_inv_smul_sub A₀ (hunit ζ hζ)).continuousWithinAt
  obtain ⟨M_R, hM_R⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hcontR
  obtain ⟨M_f, hM_f⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hf
  set K : ℝ := max M_R 0 + 1
  have hK_pos : 0 < K := by positivity
  have hR_le : ∀ ζ ∈ Metric.sphere c r, ‖R ζ‖ ≤ K := fun ζ hζ ↦
    (hM_R ζ hζ).trans (by linarith [le_max_left M_R 0])
  set ε : ℝ := (2 * K * (‖B‖ + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hq_bound : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) ε → ‖w‖ * (K * (‖B‖ + 1)) < 1 := by
    intro w hw
    have hw_lt : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
    calc
      ‖w‖ * (K * (‖B‖ + 1)) < ε * (K * (‖B‖ + 1)) := mul_lt_mul_of_pos_right hw_lt (by positivity)
      _ = 1 / 2 := by dsimp [ε]; field_simp
      _ < 1 := by norm_num
  have hsmul_le : ∀ (w : ℂ) {ζ : ℂ}, ζ ∈ Metric.sphere c r →
      ‖w • (R ζ * B)‖ ≤ ‖w‖ * (K * (‖B‖ + 1)) := by
    intro w ζ hζ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hR_le _ hζ) (by linarith) (norm_nonneg B) hK_pos.le)) (norm_nonneg w)
  have hfac : ∀ (w : ℂ) {ζ : ℂ}, ζ ∈ Metric.sphere c r →
      ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B) =
        (ζ • (1 : Matrix ι ι ℂ) - A₀) * (1 - w • (R ζ * B)) := by
    intro w ζ hζ
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hunit _ hζ), Matrix.one_mul, sub_add_eq_sub_sub]
  refine ⟨ε, hε_pos, fun w hw ζ hζ ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, hfac w hζ]
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (hunit ζ hζ)).mul
      (isUnit_one_sub_of_norm_lt_one ((hsmul_le w hζ).trans_lt (hq_bound hw)))
  · set q : ℝ := ‖w‖ * (K * (‖B‖ + 1))
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt : q < 1 := hq_bound hw
    have hpoint : ∀ ζ ∈ Metric.sphere c r,
        HasSum (fun m : ℕ ↦ w ^ m * (f ζ * (((R ζ * B) ^ m * R ζ).trace)))
          (f ζ * ((ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B))⁻¹).trace) := by
      intro ζ hζ
      have hnorm_lt : ‖w • (R ζ * B)‖ < 1 := (hsmul_le w hζ).trans_lt hq_lt
      have hgeom : HasSum (fun m : ℕ ↦ (w • (R ζ * B)) ^ m) (1 - w • (R ζ * B))⁻¹ := by
        have hsumm : Summable (fun m : ℕ ↦ (w • (R ζ * B)) ^ m) :=
          Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hnorm_lt) fun m ↦
            match m with
            | 0 => by simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)
            | m + 1 => norm_pow_le' _ (Nat.succ_pos m)
        simpa [Matrix.inv_eq_left_inv (geom_series_mul_neg _ hnorm_lt)] using hsumm.hasSum
      have hinv_eq : (ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B))⁻¹ =
          (1 - w • (R ζ * B))⁻¹ * R ζ := by
        refine Matrix.inv_eq_left_inv ?_
        rw [hfac w hζ, Matrix.mul_assoc, ← Matrix.mul_assoc (R ζ),
          Matrix.nonsing_inv_mul _ (hunit ζ hζ), Matrix.one_mul,
          Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hnorm_lt))]
      have htr : HasSum (fun m : ℕ ↦ ((w • (R ζ * B)) ^ m * R ζ).trace)
          ((ζ • (1 : Matrix ι ι ℂ) - (A₀ + w • B))⁻¹).trace :=
        (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.hasSum
          (hinv_eq ▸ hgeom.mul_right (R ζ))
      refine (htr.mul_left (f ζ)).congr_fun fun m ↦ ?_
      rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    have hmem : ∀ θ : ℝ, circleMap c r θ ∈ Metric.sphere c r := fun θ ↦ by
      simp [circleMap, abs_of_pos hr]
    set F : ℕ → ℝ → ℂ := fun m θ ↦ deriv (circleMap c r) θ •
      (w ^ m * (f (circleMap c r θ) *
        (((R (circleMap c r θ) * B) ^ m * R (circleMap c r θ)).trace)))
    set G : ℝ → ℂ := fun θ ↦ deriv (circleMap c r) θ •
      (f (circleMap c r θ) * ((circleMap c r θ • (1 : Matrix ι ι ℂ) - (A₀ + w • B))⁻¹).trace)
    set C₀ : ℝ := r * (max M_f 0) * ((Fintype.card ι : ℝ) * K)
    set bnd : ℕ → ℝ → ℝ := fun m _ ↦ C₀ * q ^ m
    have hF_cont : ∀ m : ℕ, Continuous (F m) := fun m ↦ by
      have hcR := hcontR.comp_continuous (continuous_circleMap c r) hmem
      have htr := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.continuous
      exact (continuous_deriv_circleMap c r).smul
        (continuous_const.mul ((hf.comp_continuous (continuous_circleMap c r) hmem).mul
          (htr.comp (((hcR.mul continuous_const).pow m).mul hcR))))
    have hbound : ∀ m : ℕ, ∀ θ : ℝ, ‖F m θ‖ ≤ bnd m θ := fun m θ ↦ by
      have hζ := hmem θ
      have hd : ‖deriv (circleMap c r) θ‖ = r := by simp [deriv_circleMap, abs_of_pos hr]
      have hpow_le : ‖w‖ ^ m * ‖(R (circleMap c r θ) * B) ^ m‖ ≤ q ^ m := by
        cases m with
        | zero => simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)
        | succ m =>
          calc
            ‖w‖ ^ (m + 1) * ‖(R (circleMap c r θ) * B) ^ (m + 1)‖
                ≤ (‖w‖ * ‖R (circleMap c r θ) * B‖) ^ (m + 1) := by
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos m)) (by positivity)
            _ ≤ q ^ (m + 1) := pow_le_pow_left₀ (by positivity)
                (by simpa [norm_smul] using hsmul_le w hζ) (m + 1)
      have htr_le : ‖((R (circleMap c r θ) * B) ^ m * R (circleMap c r θ)).trace‖ ≤
          (Fintype.card ι : ℝ) * (‖(R (circleMap c r θ) * B) ^ m‖ * K) :=
        (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hR_le _ hζ) (norm_nonneg _)))
          (Nat.cast_nonneg _))
      calc
        ‖F m θ‖ = r * (‖w‖ ^ m * (‖f (circleMap c r θ)‖ *
            ‖((R (circleMap c r θ) * B) ^ m * R (circleMap c r θ)).trace‖)) := by
              simp only [F, smul_eq_mul, norm_mul, norm_pow, hd]
        _ ≤ C₀ * (‖w‖ ^ m * ‖(R (circleMap c r θ) * B) ^ m‖) := by
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul ((hM_f _ hζ).trans (le_max_left _ _)) htr_le
                  (norm_nonneg _) (le_max_right _ _)) (pow_nonneg (norm_nonneg w) m)) hr.le
              dsimp [C₀]; linarith
        _ ≤ C₀ * q ^ m := mul_le_mul_of_nonneg_left hpow_le (by dsimp [C₀]; positivity)
    have hdom : HasSum (fun m : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F m θ)
        (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G θ) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence bnd
        (fun m ↦ (hF_cont m).aestronglyMeasurable) (fun m ↦ ae_of_all _ fun θ ↦ hbound m θ)
        (ae_of_all _ fun _ ↦ (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left C₀) ?_
        (ae_of_all _ fun θ ↦ by
          simpa [F, G, smul_eq_mul] using (hpoint _ (hmem θ)).mul_left (deriv (circleMap c r) θ))
      simp only [bnd, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
      exact integrableOn_const (by simp [Real.volume_Ioc, ENNReal.mul_ne_top])
    have hconv : HasSum (fun m : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F m θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) := by
      simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        using hdom
    refine (hconv.mul_left (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [circleIntegral, F, smul_eq_mul]
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c r) θ *
        (w ^ m * (f (circleMap c r θ) *
          (((R (circleMap c r θ) * B) ^ m * R (circleMap c r θ)).trace)))) =
        w ^ m * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c r) θ *
          (f (circleMap c r θ) *
            (((R (circleMap c r θ) * B) ^ m * R (circleMap c r θ)).trace))) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring]
    ring

private lemma norm_le_l2_opNorm_of_mem_charpoly_roots (A : Matrix ι ι ℂ) {η : ℂ}
    (hη : η ∈ A.charpoly.roots) : ‖η‖ ≤ ‖A‖ := by
  have hdet : (η • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    rw [← charpoly_eval_eq_det_smul_sub]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hη
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = η • v := by
    have h1 : (η • (1 : Matrix ι ι ℂ)) *ᵥ v - A *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using (sub_eq_zero.mp h1).symm
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (funext fun i ↦ by
    simpa [x] using congrArg (fun y : EuclideanSpace ℂ ι ↦ y i) hx0)
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hAx : L x = η • x := by
    ext i
    simpa [L, x, Matrix.toEuclideanLin] using congrArg (fun w : ι → ℂ ↦ w i) hAv
  have hle := ContinuousLinearMap.le_opNorm L x
  rw [hAx, norm_smul, show ‖L‖ = ‖A‖ from (Matrix.l2_opNorm_def A).symm] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx_ne)

/-- Open-set stability of characteristic polynomial roots: if every root of `A₀.charpoly` lies in
an open set `U ⊆ ℂ`, then for all sufficiently small `w : ℂ`, every root of `(A₀ + w • B).charpoly`
also lies in `U`. -/
theorem exists_ball_roots_subset_of_isOpen
    (A₀ B : Matrix ι ι ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hroots : ∀ η ∈ A₀.charpoly.roots, η ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball (0 : ℂ) δ,
      ∀ η ∈ (A₀ + w • B).charpoly.roots, η ∈ U := by
  set M : ℝ := ‖A₀‖ + ‖B‖ + 1
  set K : Set ℂ := Metric.closedBall (0 : ℂ) M \ U
  have hopen : IsOpen {p : ℂ × ℂ | (p.2 • (1 : Matrix ι ι ℂ) - (A₀ + p.1 • B)).det ≠ 0} :=
    isOpen_ne.preimage (((continuous_snd.smul continuous_const).sub
      (continuous_const.add (continuous_fst.smul continuous_const))).matrix_det)
  have hsub : ({(0 : ℂ)} ×ˢ K) ⊆
      {p : ℂ × ℂ | (p.2 • (1 : Matrix ι ι ℂ) - (A₀ + p.1 • B)).det ≠ 0} := by
    rintro ⟨w, ζ⟩ ⟨hw, hζK⟩
    simp only [Set.mem_singleton_iff] at hw; subst hw
    simp only [Set.mem_ofPred_eq, zero_smul, add_zero, ← charpoly_eval_eq_det_smul_sub]
    intro hzero
    exact hζK.2 (hroots ζ ((Polynomial.mem_roots A₀.charpoly_monic.ne_zero).mpr hzero))
  obtain ⟨V, W, hV_open, _, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma (s := {(0 : ℂ)}) isCompact_singleton
      ((isCompact_closedBall (0 : ℂ) M).diff hU) hopen hsub
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun w hw η hη ↦ ?_⟩
  have hw_lt1 : ‖w‖ ≤ 1 :=
    ((by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < min δ₀ 1).trans_le
      (min_le_right _ _)).le
  have hη_norm : ‖η‖ ≤ M := calc
    ‖η‖ ≤ ‖A₀ + w • B‖ := norm_le_l2_opNorm_of_mem_charpoly_roots _ hη
    _ ≤ ‖A₀‖ + ‖w‖ * ‖B‖ := by simpa [norm_smul] using norm_add_le A₀ (w • B)
    _ ≤ M := by dsimp [M]; nlinarith [norm_nonneg B]
  by_contra hnotU
  have hne := hVW (Set.mk_mem_prod (hball (Metric.ball_subset_ball (min_le_left _ _) hw))
    (hKW ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hη_norm, hnotU⟩))
  simp only [Set.mem_ofPred_eq, ← charpoly_eval_eq_det_smul_sub] at hne
  exact hne ((Polynomial.mem_roots (A₀ + w • B).charpoly_monic.ne_zero).mp hη)

end L2Op

/-- The multiset of characteristic polynomial roots of a complex Hermitian matrix equals the
multiset of its real eigenvalues coerced to `ℂ`. -/
theorem IsHermitian.charpoly_roots_eq_map_eigenvalues
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots = Finset.univ.val.map (fun i ↦ (hA.eigenvalues i : ℂ)) := by
  have hchar : A.charpoly = (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))).charpoly := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul]
    rfl
  rw [hchar, Matrix.charpoly_diagonal,
    show (∏ i : ι, (X - C (hA.eigenvalues i : ℂ))) =
      ((Finset.univ.val.map (fun i ↦ (hA.eigenvalues i : ℂ))).map (fun α ↦ X - C α)).prod by
      rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]


end Helpers

end PaperLib.Matrix

end
