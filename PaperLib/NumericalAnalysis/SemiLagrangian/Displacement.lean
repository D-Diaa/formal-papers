module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Implicit Diffusive Displacements and Two-Point Taylor Consistency Tools

This module develops the one-dimensional fixed-point, continuity, bisection, and Taylor-expansion
toolkit for implicit diffusive displacements
$\delta^\pm = \sqrt{2 \Delta t \, \nu(x \pm \delta^\pm)}$
in semi-Lagrangian discretizations of divergence-form parabolic equations.

## Main declarations

* `TauCeti.taylorWithinEval_univ_three`: exact cubic Taylor polynomial formula on `Set.univ`
  expressed using `deriv` and `iteratedDeriv`.
* `NumericalAnalysis.weightedTwoPointCombination`, `NumericalAnalysis.weightedTwoPointTaylor3`,
  `NumericalAnalysis.weightedTwoPointTaylor3_eq`,
  `NumericalAnalysis.abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le`,
  `NumericalAnalysis.abs_weightedTwoPointCombination_sub_taylor_le`,
  `NumericalAnalysis.abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le_of_abs_le`:
  weighted two-point combination, its cubic Taylor approximation, exact moment splitting, and
  $O(\delta^4)$ remainder bounds.
* `NumericalAnalysis.abs_sub_quadraticTaylor_le`,
  `NumericalAnalysis.abs_two_mul_dt_sub_quadratic_le`,
  `NumericalAnalysis.abs_sq_sub_quadratic_of_isFixedPt`: quadratic Taylor remainder bounds for
  the diffusivity coefficient and squared implicit displacements.
* `NumericalAnalysis.half_sub_eq_sq_sub_sq_div`, `NumericalAnalysis.half_cube_sub_cube_eq`,
  `NumericalAnalysis.pow_four_le_four_mul_sq_of_sq_le`: algebraic cancellation and quartic
  scaling helpers for semi-Lagrangian consistency analysis.
* `NumericalAnalysis.diffusiveDisplacementOp`, `NumericalAnalysis.diffusiveDisplacementOpPlus`,
  `NumericalAnalysis.diffusiveDisplacementOpMinus`,
  `NumericalAnalysis.diffusiveDisplacementOp_nonneg`,
  `NumericalAnalysis.sq_eq_of_isFixedPt_diffusiveDisplacementOp`,
  `NumericalAnalysis.isFixedPt_diffusiveDisplacementOp_iff`: the diffusive displacement fixed-point
  operator, signed specializations, nonnegativity, and squared fixed-point characterization.
* `NumericalAnalysis.hasDerivAt_diffusiveDisplacementOp`,
  `NumericalAnalysis.abs_deriv_diffusiveDisplacementOp_le`,
  `NumericalAnalysis.abs_diffusiveDisplacementOp_sub_le`,
  `NumericalAnalysis.abs_deriv_diffusiveDisplacementOp_le_literal_of_le_one`,
  `NumericalAnalysis.abs_diffusiveDisplacementOp_sub_le_literal_of_le_one`,
  `NumericalAnalysis.deriv_diffusiveDisplacementOp_counterexample_four_add_sin`: chain-rule
  derivative, sharp Lipschitz constant $\sqrt{\Delta t / 2} \, |s| M_\nu / \sqrt{\nu_{\min}}$,
  literal bound under $\nu_{\min} \le 1$, and concrete counterexample when $\nu_{\min} > 1$.
* `NumericalAnalysis.contractingWith_diffusiveDisplacementOp`,
  `NumericalAnalysis.existsUnique_isFixedPt_diffusiveDisplacementOp`,
  `NumericalAnalysis.existsUnique_isFixedPt_diffusiveDisplacementOp_mem_Icc`,
  `NumericalAnalysis.abs_iterate_sub_le_of_isFixedPt`,
  `NumericalAnalysis.abs_iterate_diffusiveDisplacementOp_zero_sub_le_of_isFixedPt`,
  `NumericalAnalysis.abs_iterate_diffusiveDisplacementOp_fixedPoint_sub_le`: Banach contraction
  existence/uniqueness on `ℝ`, geometric fixed-point iteration error, and the
  $O(\Delta t^{(k+1)/2})$ estimate from $\delta_0 = \sqrt{2 \Delta t \, \nu(x)}$.
* `NumericalAnalysis.exists_mem_Icc_isFixedPt_diffusiveDisplacementOp`,
  `NumericalAnalysis.exists_mem_Icc_isFixedPt_and_sq_eq_diffusiveDisplacementOp`,
  `NumericalAnalysis.bisectionInterval`, `NumericalAnalysis.bisectionMidpoint`,
  `NumericalAnalysis.bisectionInterval_length`,
  `NumericalAnalysis.exists_isFixedPt_mem_bisectionInterval`,
  `NumericalAnalysis.abs_sub_bisectionMidpoint_le`: non-contractive intermediate-value existence
  and unconditional recursive bisection convergence on `[0, √(2 Δt ν_max)]`.
* `NumericalAnalysis.abs_sub_implicitDisplacement_le`,
  `NumericalAnalysis.abs_half_sub_implicitDisplacement_sub_deriv_le`,
  `NumericalAnalysis.abs_quarter_sq_add_sq_sub_le`,
  `NumericalAnalysis.abs_twelfth_cube_sub_cube_le`,
  `NumericalAnalysis.abs_twoPointAverage_sub_divDiff_le`,
  `NumericalAnalysis.abs_twoPointAverage_approx_sub_divDiff_le`: $\nu_{\min}$-free first-order
  parabolic consistency bounds for exact and perturbed implicit diffusive displacements.
* `NumericalAnalysis.IsImplicitDiffusiveDisplacement`,
  `NumericalAnalysis.isImplicitDiffusiveDisplacement_iff`,
  `NumericalAnalysis.isImplicitDiffusiveDisplacement_iff_isFixedPt`: implicit displacement
  predicate with totalized-square-root guards and positive/negative separation witnesses.
-/

@[expose] public section

noncomputable section

namespace TauCeti

/-- The cubic Taylor polynomial on `Set.univ`, expressed using `deriv` and `iteratedDeriv`.
No regularity hypothesis is needed for this algebraic identity. -/
theorem taylorWithinEval_univ_three (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 3 Set.univ x y =
      f x + deriv f x * (y - x) + 1 / 2 * iteratedDeriv 2 f x * (y - x) ^ 2 +
        1 / 6 * iteratedDeriv 3 f x * (y - x) ^ 3 := by
  rw [taylorWithinEval_succ, taylorWithinEval_univ_two, iteratedDerivWithin_univ,
    ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]
  norm_num [Nat.factorial, smul_eq_mul]
  ring

end TauCeti

namespace NumericalAnalysis

/-! ### Two-Point Taylor Expansions and Remainder Bounds -/

section TwoPointTaylor

/-- Weighted two-point evaluation `wPlus * f (x + δPlus) + wMinus * f (x - δMinus)` around `x`. -/
def weightedTwoPointCombination (wPlus wMinus : ℝ) (f : ℝ → ℝ) (x δPlus δMinus : ℝ) : ℝ :=
  wPlus * f (x + δPlus) + wMinus * f (x - δMinus)

lemma weightedTwoPointCombination_def (wPlus wMinus : ℝ) (f : ℝ → ℝ) :
    weightedTwoPointCombination wPlus wMinus f =
      fun x δPlus δMinus ↦ wPlus * f (x + δPlus) + wMinus * f (x - δMinus) := rfl

@[simp, grind =] lemma weightedTwoPointCombination_apply (wPlus wMinus : ℝ) (f : ℝ → ℝ)
    (x δPlus δMinus : ℝ) :
    weightedTwoPointCombination wPlus wMinus f x δPlus δMinus =
      wPlus * f (x + δPlus) + wMinus * f (x - δMinus) := rfl

/-- Weighted two-point cubic Taylor approximation around `x`, built from `taylorWithinEval` of
order `3` at `x + δPlus` and `x - δMinus`. -/
def weightedTwoPointTaylor3 (wPlus wMinus : ℝ) (f : ℝ → ℝ) (x δPlus δMinus : ℝ) : ℝ :=
  wPlus * taylorWithinEval f 3 Set.univ x (x + δPlus) +
    wMinus * taylorWithinEval f 3 Set.univ x (x - δMinus)

lemma weightedTwoPointTaylor3_def (wPlus wMinus : ℝ) (f : ℝ → ℝ) :
    weightedTwoPointTaylor3 wPlus wMinus f = fun x δPlus δMinus ↦
      wPlus * taylorWithinEval f 3 Set.univ x (x + δPlus) +
        wMinus * taylorWithinEval f 3 Set.univ x (x - δMinus) := rfl

@[simp, grind =] lemma weightedTwoPointTaylor3_apply (wPlus wMinus : ℝ) (f : ℝ → ℝ)
    (x δPlus δMinus : ℝ) :
    weightedTwoPointTaylor3 wPlus wMinus f x δPlus δMinus =
      wPlus * taylorWithinEval f 3 Set.univ x (x + δPlus) +
        wMinus * taylorWithinEval f 3 Set.univ x (x - δMinus) := rfl

/-- Exact algebraic moment splitting of `weightedTwoPointTaylor3` into the zeroth, first, second,
and third derivative moments at `x`. -/
theorem weightedTwoPointTaylor3_eq (wPlus wMinus : ℝ) (f : ℝ → ℝ) (x δPlus δMinus : ℝ) :
    weightedTwoPointTaylor3 wPlus wMinus f x δPlus δMinus =
      (wPlus + wMinus) * f x +
        (wPlus * δPlus - wMinus * δMinus) * deriv f x +
        (1 / 2 * (wPlus * δPlus ^ 2 + wMinus * δMinus ^ 2)) * iteratedDeriv 2 f x +
        (1 / 6 * (wPlus * δPlus ^ 3 - wMinus * δMinus ^ 3)) * iteratedDeriv 3 f x := by
  rw [weightedTwoPointTaylor3_apply, TauCeti.taylorWithinEval_univ_three,
    TauCeti.taylorWithinEval_univ_three]; ring

/-- Quantitative `O(δ^4)` remainder bound for `weightedTwoPointCombination` relative to
`weightedTwoPointTaylor3` when `f` is `C^4` on the unordered segments `[x, x + δPlus]` and
`[x, x - δMinus]` with `|iteratedDeriv 4 f| ≤ M` on their open interiors. -/
theorem abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le
    {wPlus wMinus : ℝ} {f : ℝ → ℝ} {x δPlus δMinus M : ℝ}
    (hfPlus : ∀ t ∈ Set.uIcc x (x + δPlus), ContDiffAt ℝ 4 f t)
    (hfMinus : ∀ t ∈ Set.uIcc x (x - δMinus), ContDiffAt ℝ 4 f t)
    (hMPlus : ∀ t ∈ Set.uIoo x (x + δPlus), |iteratedDeriv 4 f t| ≤ M)
    (hMMinus : ∀ t ∈ Set.uIoo x (x - δMinus), |iteratedDeriv 4 f t| ≤ M) :
    |weightedTwoPointCombination wPlus wMinus f x δPlus δMinus -
      weightedTwoPointTaylor3 wPlus wMinus f x δPlus δMinus| ≤
      M * (|wPlus| * |δPlus| ^ 4 + |wMinus| * |δMinus| ^ 4) / 24 := by
  have hPlus := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 3) (M := M)
    (x₀ := x) (x := x + δPlus) hfPlus hMPlus
  have hMinus := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 3) (M := M)
    (x₀ := x) (x := x - δMinus) hfMinus hMMinus
  rw [show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num [Nat.factorial],
    show (x + δPlus) - x = δPlus by ring] at hPlus
  rw [show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num [Nat.factorial],
    show (x - δMinus) - x = -δMinus by ring, abs_neg] at hMinus
  have hdiff : weightedTwoPointCombination wPlus wMinus f x δPlus δMinus -
      weightedTwoPointTaylor3 wPlus wMinus f x δPlus δMinus =
      wPlus * (f (x + δPlus) - taylorWithinEval f 3 Set.univ x (x + δPlus)) +
        wMinus * (f (x - δMinus) - taylorWithinEval f 3 Set.univ x (x - δMinus)) := by
    simp only [weightedTwoPointCombination_apply, weightedTwoPointTaylor3_apply]; ring
  rw [hdiff]
  calc
    |wPlus * (f (x + δPlus) - taylorWithinEval f 3 Set.univ x (x + δPlus)) +
        wMinus * (f (x - δMinus) - taylorWithinEval f 3 Set.univ x (x - δMinus))|
        ≤ |wPlus * (f (x + δPlus) - taylorWithinEval f 3 Set.univ x (x + δPlus))| +
          |wMinus * (f (x - δMinus) - taylorWithinEval f 3 Set.univ x (x - δMinus))| :=
          abs_add_le _ _
    _ = |wPlus| * |f (x + δPlus) - taylorWithinEval f 3 Set.univ x (x + δPlus)| +
        |wMinus| * |f (x - δMinus) - taylorWithinEval f 3 Set.univ x (x - δMinus)| := by
          rw [abs_mul, abs_mul]
    _ ≤ |wPlus| * (M * |δPlus| ^ 4 / 24) + |wMinus| * (M * |δMinus| ^ 4 / 24) :=
          add_le_add (mul_le_mul_of_nonneg_left hPlus (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hMinus (abs_nonneg _))
    _ = M * (|wPlus| * |δPlus| ^ 4 + |wMinus| * |δMinus| ^ 4) / 24 := by ring

/-- Moment-expanded `O(δ^4)` Taylor remainder bound for `weightedTwoPointCombination`. -/
theorem abs_weightedTwoPointCombination_sub_taylor_le
    {wPlus wMinus : ℝ} {f : ℝ → ℝ} {x δPlus δMinus M : ℝ}
    (hfPlus : ∀ t ∈ Set.uIcc x (x + δPlus), ContDiffAt ℝ 4 f t)
    (hfMinus : ∀ t ∈ Set.uIcc x (x - δMinus), ContDiffAt ℝ 4 f t)
    (hMPlus : ∀ t ∈ Set.uIoo x (x + δPlus), |iteratedDeriv 4 f t| ≤ M)
    (hMMinus : ∀ t ∈ Set.uIoo x (x - δMinus), |iteratedDeriv 4 f t| ≤ M) :
    |weightedTwoPointCombination wPlus wMinus f x δPlus δMinus -
      ((wPlus + wMinus) * f x +
        (wPlus * δPlus - wMinus * δMinus) * deriv f x +
        (1 / 2 * (wPlus * δPlus ^ 2 + wMinus * δMinus ^ 2)) * iteratedDeriv 2 f x +
        (1 / 6 * (wPlus * δPlus ^ 3 - wMinus * δMinus ^ 3)) * iteratedDeriv 3 f x)| ≤
      M * (|wPlus| * |δPlus| ^ 4 + |wMinus| * |δMinus| ^ 4) / 24 := by
  rw [← weightedTwoPointTaylor3_eq]
  exact abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le
    hfPlus hfMinus hMPlus hMMinus

/-- Uniform compact-interval form of the cubic two-point Taylor remainder bound when both
displacements satisfy `|δPlus| ≤ R` and `|δMinus| ≤ R`. -/
theorem abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le_of_abs_le
    {wPlus wMinus : ℝ} {f : ℝ → ℝ} {x δPlus δMinus R M : ℝ}
    (hδPlus : |δPlus| ≤ R) (hδMinus : |δMinus| ≤ R)
    (hf : ∀ t ∈ Set.Icc (x - R) (x + R), ContDiffAt ℝ 4 f t)
    (hM : ∀ t ∈ Set.Ioo (x - R) (x + R), |iteratedDeriv 4 f t| ≤ M) :
    |weightedTwoPointCombination wPlus wMinus f x δPlus δMinus -
      weightedTwoPointTaylor3 wPlus wMinus f x δPlus δMinus| ≤
      M * (|wPlus| + |wMinus|) * R ^ 4 / 24 := by
  have hR : 0 ≤ R := (abs_nonneg δPlus).trans hδPlus
  have hδPlus_bounds : -R ≤ δPlus ∧ δPlus ≤ R := abs_le.mp hδPlus
  have hδMinus_bounds : -R ≤ δMinus ∧ δMinus ≤ R := abs_le.mp hδMinus
  have hSubPlus : Set.uIcc x (x + δPlus) ⊆ Set.Icc (x - R) (x + R) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hSubMinus : Set.uIcc x (x - δMinus) ⊆ Set.Icc (x - R) (x + R) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hOPlus : Set.uIoo x (x + δPlus) ⊆ Set.Ioo (x - R) (x + R) := fun t ht ↦
    ⟨(le_inf (by linarith) (by linarith)).trans_lt ht.1,
      ht.2.trans_le (sup_le (by linarith) (by linarith))⟩
  have hOMinus : Set.uIoo x (x - δMinus) ⊆ Set.Ioo (x - R) (x + R) := fun t ht ↦
    ⟨(le_inf (by linarith) (by linarith)).trans_lt ht.1,
      ht.2.trans_le (sup_le (by linarith) (by linarith))⟩
  have hbase := abs_weightedTwoPointCombination_sub_weightedTwoPointTaylor3_le
    (wPlus := wPlus) (wMinus := wMinus)
    (fun t ht ↦ hf t (hSubPlus ht)) (fun t ht ↦ hf t (hSubMinus ht))
    (fun t ht ↦ hM t (hOPlus ht)) (fun t ht ↦ hM t (hOMinus ht))
  rcases hR.eq_or_lt with rfl | hR_pos
  · have h0 : δPlus = 0 := abs_nonpos_iff.mp hδPlus
    have h0' : δMinus = 0 := abs_nonpos_iff.mp hδMinus
    subst h0 h0'; simp
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨by linarith, by linarith⟩)
    refine hbase.trans ?_
    have hpow1 : |δPlus| ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hδPlus 4
    have hpow2 : |δMinus| ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hδMinus 4
    have hsum : |wPlus| * |δPlus| ^ 4 + |wMinus| * |δMinus| ^ 4 ≤
        (|wPlus| + |wMinus|) * R ^ 4 :=
      (add_le_add (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _))).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hM0)
      (by norm_num)).trans_eq (by ring)

/-- Quadratic Taylor remainder bound `|ν y - (ν x + ν'(x)(y - x) + 1/2 ν''(x)(y - x)^2)| ≤
M3 * |y - x|^3 / 6` via `TauCeti.abs_sub_taylorWithinEval_le`. -/
theorem abs_sub_quadraticTaylor_le {ν : ℝ → ℝ} {x y M3 : ℝ}
    (hν : ∀ t ∈ Set.uIcc x y, ContDiffAt ℝ 3 ν t)
    (hM : ∀ t ∈ Set.uIoo x y, |iteratedDeriv 3 ν t| ≤ M3) :
    |ν y - (ν x + deriv ν x * (y - x) + 1 / 2 * deriv (deriv ν) x * (y - x) ^ 2)| ≤
      M3 * |y - x| ^ 3 / 6 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := ν) (n := 2) (M := M3)
    (x₀ := x) (x := y) hν hM
  rw [TauCeti.taylorWithinEval_univ_two] at h; norm_num [Nat.factorial] at h; exact h

/-- Scaled quadratic Taylor remainder bound for `2 * dt * ν (x + s * δ)` when `0 ≤ dt`. -/
theorem abs_two_mul_dt_sub_quadratic_le {dt : ℝ} {ν : ℝ → ℝ} {x s δ M3 : ℝ}
    (hdt : 0 ≤ dt) (hν : ∀ t ∈ Set.uIcc x (x + s * δ), ContDiffAt ℝ 3 ν t)
    (hM : ∀ t ∈ Set.uIoo x (x + s * δ), |iteratedDeriv 3 ν t| ≤ M3) :
    |2 * dt * ν (x + s * δ) - 2 * dt *
        (ν x + deriv ν x * (s * δ) + 1 / 2 * deriv (deriv ν) x * (s * δ) ^ 2)| ≤
      dt * M3 * |s * δ| ^ 3 / 3 := by
  have h := abs_sub_quadraticTaylor_le (ν := ν) (x := x) (y := x + s * δ) (M3 := M3) hν hM
  simp only [add_sub_cancel_left] at h
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hdt)]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hdt)).trans_eq (by ring)

/-- Algebraic identity `(a - b) / 2 = (a^2 - b^2) / (2 * (a + b))` when `a + b ≠ 0`, used to
cancel the `O(Δt^{1/2})` denominator in the first-derivative consistency moment. -/
theorem half_sub_eq_sq_sub_sq_div {a b : ℝ} (hab : a + b ≠ 0) :
    1 / 2 * (a - b) = (a ^ 2 - b ^ 2) / (2 * (a + b)) := by field_simp; ring

/-- Algebraic factorization `1 / 2 * (a^3 - b^3) = (1 / 2 * (a - b)) * (a^2 + a * b + b^2)` for
the third-derivative consistency moment. -/
theorem half_cube_sub_cube_eq (a b : ℝ) :
    1 / 2 * (a ^ 3 - b ^ 3) = (1 / 2 * (a - b)) * (a ^ 2 + a * b + b ^ 2) := by ring

/-- Quartic bound `x ^ 4 ≤ 4 * a ^ 2` from `x ^ 2 ≤ 2 * a`, used to conclude `δ^4 = O(Δt^2)`
from `δ^2 ≤ 2 Δt νMax`. -/
theorem pow_four_le_four_mul_sq_of_sq_le {x a : ℝ} (hx : x ^ 2 ≤ 2 * a) :
    x ^ 4 ≤ 4 * a ^ 2 := by
  calc
    x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx 2
    _ = 4 * a ^ 2 := by ring

end TwoPointTaylor

/-! ### Diffusive Displacement Operator, Derivatives, and Sharp Lipschitz Bounds -/

section DisplacementOperator

/-- The implicit diffusive displacement operator
`T_{dt, ν, x, s}(δ) = √(2 * dt * ν(x + s * δ))`, typically used with `s = 1` or `s = -1`. -/
def diffusiveDisplacementOp (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) : ℝ :=
  Real.sqrt (2 * dt * ν (x + s * δ))

lemma diffusiveDisplacementOp_def (dt : ℝ) (ν : ℝ → ℝ) (x s : ℝ) :
    diffusiveDisplacementOp dt ν x s = fun δ ↦ Real.sqrt (2 * dt * ν (x + s * δ)) := rfl

@[simp, grind =] lemma diffusiveDisplacementOp_apply (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) :
    diffusiveDisplacementOp dt ν x s δ = Real.sqrt (2 * dt * ν (x + s * δ)) := rfl

/-- Forward (`s = 1`) diffusive displacement operator `δ ↦ √(2 * dt * ν(x + δ))`. -/
def diffusiveDisplacementOpPlus (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) : ℝ :=
  diffusiveDisplacementOp dt ν x 1 δ

lemma diffusiveDisplacementOpPlus_def (dt : ℝ) (ν : ℝ → ℝ) (x : ℝ) :
    diffusiveDisplacementOpPlus dt ν x = diffusiveDisplacementOp dt ν x 1 := rfl

lemma diffusiveDisplacementOpPlus_eq_diffusiveDisplacementOp (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) :
    diffusiveDisplacementOpPlus dt ν x δ = diffusiveDisplacementOp dt ν x 1 δ := rfl

@[simp, grind =] lemma diffusiveDisplacementOpPlus_apply (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) :
    diffusiveDisplacementOpPlus dt ν x δ = Real.sqrt (2 * dt * ν (x + δ)) := by
  simp [diffusiveDisplacementOpPlus_eq_diffusiveDisplacementOp]

/-- Backward (`s = -1`) diffusive displacement operator `δ ↦ √(2 * dt * ν(x - δ))`. -/
def diffusiveDisplacementOpMinus (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) : ℝ :=
  diffusiveDisplacementOp dt ν x (-1) δ

lemma diffusiveDisplacementOpMinus_def (dt : ℝ) (ν : ℝ → ℝ) (x : ℝ) :
    diffusiveDisplacementOpMinus dt ν x = diffusiveDisplacementOp dt ν x (-1) := rfl

lemma diffusiveDisplacementOpMinus_eq_diffusiveDisplacementOp (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) :
    diffusiveDisplacementOpMinus dt ν x δ = diffusiveDisplacementOp dt ν x (-1) δ := rfl

@[simp, grind =] lemma diffusiveDisplacementOpMinus_apply (dt : ℝ) (ν : ℝ → ℝ) (x δ : ℝ) :
    diffusiveDisplacementOpMinus dt ν x δ = Real.sqrt (2 * dt * ν (x - δ)) := by
  simp [diffusiveDisplacementOpMinus_eq_diffusiveDisplacementOp, sub_eq_add_neg]

/-- The diffusive displacement operator is always nonnegative. -/
theorem diffusiveDisplacementOp_nonneg (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) :
    0 ≤ diffusiveDisplacementOp dt ν x s δ := Real.sqrt_nonneg _

/-- At zero time step `dt = 0`, `diffusiveDisplacementOp` vanishes identically. -/
theorem diffusiveDisplacementOp_zero_dt (ν : ℝ → ℝ) (x s δ : ℝ) :
    diffusiveDisplacementOp 0 ν x s δ = 0 := by simp [diffusiveDisplacementOp]

/-- Evaluating `diffusiveDisplacementOp` at `δ = 0` yields the initial guess
`√(2 * dt * ν x)`. -/
theorem diffusiveDisplacementOp_zero_arg (dt : ℝ) (ν : ℝ → ℝ) (x s : ℝ) :
    diffusiveDisplacementOp dt ν x s 0 = Real.sqrt (2 * dt * ν x) := by
  simp [diffusiveDisplacementOp]

/-- Uniform enclosure of `diffusiveDisplacementOp dt ν x s δ` in
`[√(2 * dt * νMin), √(2 * dt * νMax)]` whenever `0 ≤ dt` and
`νMin ≤ ν (x + s * δ) ≤ νMax`. -/
theorem diffusiveDisplacementOp_mem_Icc {dt : ℝ} {ν : ℝ → ℝ} {x s δ νMin νMax : ℝ}
    (hdt : 0 ≤ dt) (hν : νMin ≤ ν (x + s * δ) ∧ ν (x + s * δ) ≤ νMax) :
    diffusiveDisplacementOp dt ν x s δ ∈
      Set.Icc (Real.sqrt (2 * dt * νMin)) (Real.sqrt (2 * dt * νMax)) :=
  ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν.1 (mul_nonneg zero_le_two hdt)),
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν.2 (mul_nonneg zero_le_two hdt))⟩

/-- Every fixed point of `diffusiveDisplacementOp` is nonnegative. -/
theorem nonneg_of_isFixedPt_diffusiveDisplacementOp {dt : ℝ} {ν : ℝ → ℝ} {x s δ : ℝ}
    (hfix : Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ) : 0 ≤ δ := by
  rw [← hfix.eq]; exact diffusiveDisplacementOp_nonneg dt ν x s δ

/-- If `0 < dt` and `0 < ν x`, every fixed point of `diffusiveDisplacementOp dt ν x s` is
strictly positive. -/
theorem pos_of_isFixedPt_diffusiveDisplacementOp {dt : ℝ} {ν : ℝ → ℝ} {x s δ : ℝ}
    (hdt : 0 < dt) (hνx : 0 < ν x)
    (hfix : Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ) : 0 < δ := by
  refine lt_of_le_of_ne (nonneg_of_isFixedPt_diffusiveDisplacementOp hfix) fun h0 ↦ ?_
  have h := hfix.eq
  rw [← h0, diffusiveDisplacementOp_zero_arg] at h
  exact (Real.sqrt_pos.mpr (by positivity)).ne' h

/-- Squaring a fixed point of `diffusiveDisplacementOp dt ν x s` yields
`δ ^ 2 = 2 * dt * ν (x + s * δ)` provided the radicand `2 * dt * ν (x + s * δ)` is
nonnegative. -/
theorem sq_eq_of_isFixedPt_diffusiveDisplacementOp {dt : ℝ} {ν : ℝ → ℝ} {x s δ : ℝ}
    (hfix : Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ)
    (hnonneg : 0 ≤ 2 * dt * ν (x + s * δ)) : δ ^ 2 = 2 * dt * ν (x + s * δ) := by
  nth_rw 1 [← hfix.eq]; rw [diffusiveDisplacementOp_apply, Real.sq_sqrt hnonneg]

/-- Characterization of fixed points of `diffusiveDisplacementOp` under a nonnegative radicand. -/
theorem isFixedPt_diffusiveDisplacementOp_iff {dt : ℝ} {ν : ℝ → ℝ} {x s δ : ℝ}
    (hnonneg : 0 ≤ 2 * dt * ν (x + s * δ)) :
    Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ ↔
      0 ≤ δ ∧ δ ^ 2 = 2 * dt * ν (x + s * δ) := by
  refine ⟨fun hfix ↦ ⟨nonneg_of_isFixedPt_diffusiveDisplacementOp hfix,
      sq_eq_of_isFixedPt_diffusiveDisplacementOp hfix hnonneg⟩, fun ⟨hδ, hsq⟩ ↦ ?_⟩
  rw [Function.IsFixedPt, diffusiveDisplacementOp_apply, ← hsq, Real.sqrt_sq hδ]

/-- Quadratic Taylor approximation for the square of a fixed point of `diffusiveDisplacementOp`. -/
theorem abs_sq_sub_quadratic_of_isFixedPt {dt : ℝ} {ν : ℝ → ℝ} {x s δ M3 : ℝ}
    (hdt : 0 ≤ dt) (hν_nonneg : 0 ≤ ν (x + s * δ))
    (hfix : Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ)
    (hν : ∀ t ∈ Set.uIcc x (x + s * δ), ContDiffAt ℝ 3 ν t)
    (hM : ∀ t ∈ Set.uIoo x (x + s * δ), |iteratedDeriv 3 ν t| ≤ M3) :
    |δ ^ 2 - 2 * dt *
        (ν x + deriv ν x * (s * δ) + 1 / 2 * deriv (deriv ν) x * (s * δ) ^ 2)| ≤
      dt * M3 * |s * δ| ^ 3 / 3 := by
  rw [sq_eq_of_isFixedPt_diffusiveDisplacementOp hfix (mul_nonneg (mul_nonneg zero_le_two hdt)
    hν_nonneg)]
  exact abs_two_mul_dt_sub_quadratic_le hdt hν hM

/-- Chain-rule derivative of `δ ↦ diffusiveDisplacementOp dt ν x s δ` when `0 < dt`,
`0 < ν (x + s * δ)`, and `HasDerivAt ν ν' (x + s * δ)`. -/
theorem hasDerivAt_diffusiveDisplacementOp {dt : ℝ} {ν : ℝ → ℝ} {x s δ ν' : ℝ}
    (hdt : 0 < dt) (hν_pos : 0 < ν (x + s * δ)) (hν_deriv : HasDerivAt ν ν' (x + s * δ)) :
    HasDerivAt (diffusiveDisplacementOp dt ν x s)
      (s * Real.sqrt (dt / 2) * ν' / Real.sqrt (ν (x + s * δ))) δ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + s * t) s δ := by
    simpa only [mul_one] using ((hasDerivAt_id' δ).const_mul s).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ 2 * dt * ν (x + s * t)) (2 * dt * (ν' * s)) δ :=
    (hν_deriv.comp δ hlin).const_mul (2 * dt)
  have hne : 2 * dt * ν (x + s * δ) ≠ 0 := by positivity
  have hsqrt : HasDerivAt (diffusiveDisplacementOp dt ν x s)
      (2 * dt * (ν' * s) / (2 * Real.sqrt (2 * dt * ν (x + s * δ)))) δ := by
    simpa only [diffusiveDisplacementOp_def] using hcomp.sqrt hne
  refine hsqrt.congr_deriv ?_
  have hsqrt_div : Real.sqrt (dt / 2) = Real.sqrt dt / Real.sqrt 2 := Real.sqrt_div hdt.le 2
  have hsqrt_prod : Real.sqrt (2 * dt * ν (x + s * δ)) =
      Real.sqrt 2 * Real.sqrt dt * Real.sqrt (ν (x + s * δ)) := by
    rw [Real.sqrt_mul (mul_nonneg zero_le_two hdt.le), Real.sqrt_mul zero_le_two dt]
  have hrt_dt_ne : Real.sqrt dt ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  have hrt_two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrt_ν_ne : Real.sqrt (ν (x + s * δ)) ≠ 0 := (Real.sqrt_pos.mpr hν_pos).ne'
  rw [hsqrt_div, hsqrt_prod]; field_simp [hrt_dt_ne, hrt_two_ne, hrt_ν_ne]
  rw [Real.sq_sqrt hdt.le]; ring

/-- Sharp pointwise derivative bound
`|deriv (diffusiveDisplacementOp dt ν x s) δ| ≤ √(dt / 2) * |s| * Mν / √νMin`
assuming `0 ≤ dt`, `0 < νMin ≤ ν (x + s * δ)`, differentiability of `ν` at `x + s * δ`, and
`|deriv ν (x + s * δ)| ≤ Mν`. -/
theorem abs_deriv_diffusiveDisplacementOp_le {dt : ℝ} {ν : ℝ → ℝ} {x s δ νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin : νMin ≤ ν (x + s * δ))
    (hν_diff : DifferentiableAt ℝ ν (x + s * δ)) (hM : |deriv ν (x + s * δ)| ≤ Mν) :
    |deriv (diffusiveDisplacementOp dt ν x s) δ| ≤
      Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp [diffusiveDisplacementOp_def]
  · have hν_pos : 0 < ν (x + s * δ) := hνMin_pos.trans_le hνMin
    have hderiv := (hasDerivAt_diffusiveDisplacementOp hdt_pos hν_pos hν_diff.hasDerivAt).deriv
    rw [hderiv, abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_le : Real.sqrt νMin ≤ Real.sqrt (ν (x + s * δ)) := Real.sqrt_le_sqrt hνMin
    have hsqrt_pos : 0 < Real.sqrt νMin := Real.sqrt_pos.mpr hνMin_pos
    have hM0 : 0 ≤ Mν := (abs_nonneg _).trans hM
    calc
      |s| * Real.sqrt (dt / 2) * |deriv ν (x + s * δ)| / Real.sqrt (ν (x + s * δ))
          = Real.sqrt (dt / 2) * |s| * |deriv ν (x + s * δ)| / Real.sqrt (ν (x + s * δ)) := by
            ring
      _ ≤ Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin := by gcongr

/-- Sharp global Lipschitz bound for `diffusiveDisplacementOp dt ν x s` on `ℝ`:
`|T δ₁ - T δ₂| ≤ (Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin) * |δ₁ - δ₂|`. -/
theorem abs_diffusiveDisplacementOp_sub_le {dt : ℝ} {ν : ℝ → ℝ} {x s νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin : ∀ y, νMin ≤ ν y)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν) (δ₁ δ₂ : ℝ) :
    |diffusiveDisplacementOp dt ν x s δ₁ - diffusiveDisplacementOp dt ν x s δ₂| ≤
      Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin * |δ₁ - δ₂| := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp
  · have hdiff_T : ∀ δ : ℝ, DifferentiableAt ℝ (diffusiveDisplacementOp dt ν x s) δ :=
      fun δ ↦ (hasDerivAt_diffusiveDisplacementOp hdt_pos (hνMin_pos.trans_le (hνMin _))
        (hν_diff _).hasDerivAt).differentiableAt
    have hbound : ∀ δ ∈ (Set.univ : Set ℝ),
        ‖deriv (diffusiveDisplacementOp dt ν x s) δ‖ ≤
          Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin := fun δ _ ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_deriv_diffusiveDisplacementOp_le hdt_pos.le hνMin_pos (hνMin _) (hν_diff _) (hM _)
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun δ _ ↦ hdiff_T δ) hbound (Set.mem_univ δ₂) (Set.mem_univ δ₁)

/-- Weakened derivative bound with `νMin` in place of `√νMin` in the denominator, valid under
the additional regime hypothesis `νMin ≤ 1`. -/
theorem abs_deriv_diffusiveDisplacementOp_le_literal_of_le_one
    {dt : ℝ} {ν : ℝ → ℝ} {x s δ νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin_le_one : νMin ≤ 1)
    (hνMin : νMin ≤ ν (x + s * δ)) (hν_diff : DifferentiableAt ℝ ν (x + s * δ))
    (hM : |deriv ν (x + s * δ)| ≤ Mν) :
    |deriv (diffusiveDisplacementOp dt ν x s) δ| ≤ Real.sqrt (dt / 2) * |s| * Mν / νMin := by
  have hsharp := abs_deriv_diffusiveDisplacementOp_le hdt hνMin_pos hνMin hν_diff hM
  have hle_sqrt : νMin ≤ Real.sqrt νMin := Real.le_sqrt_of_sq_le (by nlinarith)
  have hM0 : 0 ≤ Mν := (abs_nonneg _).trans hM
  refine hsharp.trans ?_; gcongr

/-- Weakened global Lipschitz bound with `νMin` in place of `√νMin` in the denominator, valid
under the additional regime hypothesis `νMin ≤ 1`. -/
theorem abs_diffusiveDisplacementOp_sub_le_literal_of_le_one
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin_le_one : νMin ≤ 1)
    (hνMin : ∀ y, νMin ≤ ν y) (hν_diff : Differentiable ℝ ν)
    (hM : ∀ y, |deriv ν y| ≤ Mν) (δ₁ δ₂ : ℝ) :
    |diffusiveDisplacementOp dt ν x s δ₁ - diffusiveDisplacementOp dt ν x s δ₂| ≤
      Real.sqrt (dt / 2) * |s| * Mν / νMin * |δ₁ - δ₂| := by
  have hsharp := abs_diffusiveDisplacementOp_sub_le (x := x) (s := s)
    hdt hνMin_pos hνMin hν_diff hM δ₁ δ₂
  have hle_sqrt : νMin ≤ Real.sqrt νMin := Real.le_sqrt_of_sq_le (by nlinarith)
  have hM0 : 0 ≤ Mν := (abs_nonneg _).trans (hM 0)
  refine hsharp.trans ?_; gcongr

/-- Sharpness counterexample showing that replacing `√νMin` by `νMin` in the derivative bound
fails when `νMin > 1`: for `ν y = 4 + Real.sin y`, `νMin = 3`, `Mν = 1`, `dt = 2`, `x = 0`,
`s = 1`, `δ = 0`, the bounds `3 ≤ ν y`, `Differentiable ℝ ν`, and `|deriv ν y| ≤ 1` hold,
yet `|deriv (diffusiveDisplacementOp 2 ν 0 1) 0| = 1 / 2 > Real.sqrt (2 / 2) * 1 / 3`. -/
theorem deriv_diffusiveDisplacementOp_counterexample_four_add_sin :
    let ν : ℝ → ℝ := fun y ↦ 4 + Real.sin y
    (∀ y : ℝ, (3 : ℝ) ≤ ν y) ∧ Differentiable ℝ ν ∧ (∀ y : ℝ, |deriv ν y| ≤ 1) ∧
      |deriv (diffusiveDisplacementOp 2 ν 0 1) 0| = 1 / 2 ∧
      Real.sqrt (2 / 2) * 1 / 3 < 1 / 2 := by
  intro ν
  have hν_ge : ∀ y : ℝ, (3 : ℝ) ≤ ν y := fun y ↦ by dsimp only [ν]; linarith [Real.neg_one_le_sin y]
  have hν_hasDeriv : ∀ y : ℝ, HasDerivAt ν (Real.cos y) y := fun y ↦
    (Real.hasDerivAt_sin y).const_add 4
  have hν_diff : Differentiable ℝ ν := fun y ↦ (hν_hasDeriv y).differentiableAt
  have hν_deriv_le : ∀ y : ℝ, |deriv ν y| ≤ 1 := fun y ↦ by
    rw [(hν_hasDeriv y).deriv]; exact Real.abs_cos_le_one y
  have hT_deriv : HasDerivAt (diffusiveDisplacementOp 2 ν 0 1)
      (1 * Real.sqrt (2 / 2) * Real.cos (0 + 1 * 0) / Real.sqrt (ν (0 + 1 * 0))) 0 :=
    hasDerivAt_diffusiveDisplacementOp (by norm_num)
      (by linarith [hν_ge (0 + 1 * 0)]) (hν_hasDeriv (0 + 1 * 0))
  have hval : |deriv (diffusiveDisplacementOp 2 ν 0 1) 0| = 1 / 2 := by
    rw [hT_deriv.deriv, show ν (0 + 1 * 0) = 4 by simp [ν]]
    norm_num [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact ⟨hν_ge, hν_diff, hν_deriv_le, hval, by norm_num⟩

end DisplacementOperator

/-! ### Contraction Fixed-Point Existence and Geometric Iteration Convergence -/

section ContractionAndIteration

/-- Under the sharp contraction condition `Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin < 1`,
`diffusiveDisplacementOp dt ν x s` is a contraction on `ℝ`. -/
theorem contractingWith_diffusiveDisplacementOp {dt : ℝ} {ν : ℝ → ℝ} {x s νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin : ∀ y, νMin ≤ ν y)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν)
    (hL : Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin < 1) :
    ContractingWith
      (Real.toNNReal (Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin))
      (diffusiveDisplacementOp dt ν x s) := by
  have hM0 : 0 ≤ Mν := (abs_nonneg _).trans (hM 0)
  have hL_nonneg : 0 ≤ Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin := by positivity
  refine ⟨Real.toNNReal_lt_one.mpr hL, LipschitzWith.of_dist_le_mul fun δ₁ δ₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hL_nonneg, Real.dist_eq, Real.dist_eq]
  exact abs_diffusiveDisplacementOp_sub_le hdt hνMin_pos hνMin hν_diff hM δ₁ δ₂

/-- Existence and uniqueness of the fixed point of `diffusiveDisplacementOp dt ν x s` on `ℝ`
under the sharp contraction condition. -/
theorem existsUnique_isFixedPt_diffusiveDisplacementOp
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMin Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin) (hνMin : ∀ y, νMin ≤ ν y)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν)
    (hL : Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin < 1) :
    ∃! δ : ℝ, Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ := by
  have hc := contractingWith_diffusiveDisplacementOp (x := x) (s := s)
    hdt hνMin_pos hνMin hν_diff hM hL
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hδ ↦ hc.fixedPoint_unique hδ⟩

/-- Existence and uniqueness of the fixed point of `diffusiveDisplacementOp dt ν x s`, together
with its uniform enclosure in `[√(2 * dt * νMin), √(2 * dt * νMax)]`. -/
theorem existsUnique_isFixedPt_diffusiveDisplacementOp_mem_Icc
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMin νMax Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin)
    (hν_bounds : ∀ y, νMin ≤ ν y ∧ ν y ≤ νMax)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν)
    (hL : Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin < 1) :
    ∃! δ : ℝ, Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ ∧
      δ ∈ Set.Icc (Real.sqrt (2 * dt * νMin)) (Real.sqrt (2 * dt * νMax)) := by
  obtain ⟨δStar, hfix, huniq⟩ := existsUnique_isFixedPt_diffusiveDisplacementOp
    (x := x) (s := s) hdt hνMin_pos (fun y ↦ (hν_bounds y).1) hν_diff hM hL
  refine ⟨δStar, ⟨hfix, ?_⟩, fun δ ⟨hδ, _⟩ ↦ huniq δ hδ⟩
  rw [← hfix.eq]
  exact diffusiveDisplacementOp_mem_Icc hdt (hν_bounds (x + s * δStar))

/-- Geometric error bound `|T^[k] δ₀ - δStar| ≤ L ^ k * |δ₀ - δStar|` for any globally
`L`-Lipschitz operator `T : ℝ → ℝ` and fixed point `δStar`. -/
theorem abs_iterate_sub_le_of_isFixedPt {T : ℝ → ℝ} {L δ₀ δStar : ℝ}
    (hLip : ∀ a b : ℝ, |T a - T b| ≤ L * |a - b|)
    (hfix : Function.IsFixedPt T δStar) (k : ℕ) :
    |T^[k] δ₀ - δStar| ≤ L ^ k * |δ₀ - δStar| := by
  have hL0 : 0 ≤ L := by
    have h01 := hLip 1 0
    simp only [sub_zero, abs_one, mul_one] at h01
    exact (abs_nonneg _).trans h01
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    nth_rw 1 [← hfix.eq]
    rw [pow_succ']
    calc
      |T (T^[m] δ₀) - T δStar| ≤ L * |T^[m] δ₀ - δStar| := hLip _ _
      _ ≤ L * (L ^ m * |δ₀ - δStar|) := mul_le_mul_of_nonneg_left ih hL0
      _ = L * L ^ m * |δ₀ - δStar| := by ring

/-- A priori `O(dt ^ ((k + 1) / 2))` fixed-point iteration error estimate starting from the
zeroth-order guess `δ₀ = diffusiveDisplacementOp dt ν x s 0 = √(2 * dt * ν x)` relative to
any fixed point `δStar` of `diffusiveDisplacementOp dt ν x s`. -/
theorem abs_iterate_diffusiveDisplacementOp_zero_sub_le_of_isFixedPt
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMin νMax Mν δStar : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin)
    (hν_bounds : ∀ y, νMin ≤ ν y ∧ ν y ≤ νMax)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν)
    (hfix : Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δStar) (k : ℕ) :
    |(diffusiveDisplacementOp dt ν x s)^[k] (diffusiveDisplacementOp dt ν x s 0) - δStar| ≤
      (|s| * Mν / Real.sqrt (2 * νMin)) ^ k * Real.sqrt (2 * νMax) *
        dt ^ (((k : ℝ) + 1) / 2) := by
  have hLip : ∀ a b : ℝ,
      |diffusiveDisplacementOp dt ν x s a - diffusiveDisplacementOp dt ν x s b| ≤
        (Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin) * |a - b| :=
    abs_diffusiveDisplacementOp_sub_le hdt hνMin_pos (fun y ↦ (hν_bounds y).1) hν_diff hM
  have hgeom := abs_iterate_sub_le_of_isFixedPt
    (δ₀ := diffusiveDisplacementOp dt ν x s 0) hLip hfix k
  have hνMax_pos : 0 < νMax := hνMin_pos.trans_le ((hν_bounds 0).1.trans (hν_bounds 0).2)
  have hM0 : 0 ≤ Mν := (abs_nonneg _).trans (hM 0)
  have h0_mem : diffusiveDisplacementOp dt ν x s 0 ∈
      Set.Icc 0 (Real.sqrt (2 * dt * νMax)) :=
    ⟨diffusiveDisplacementOp_nonneg _ _ _ _ _,
      (diffusiveDisplacementOp_mem_Icc hdt (hν_bounds (x + s * 0))).2⟩
  have hStar_mem : δStar ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)) := by
    refine ⟨nonneg_of_isFixedPt_diffusiveDisplacementOp hfix, ?_⟩
    rw [← hfix.eq]
    exact (diffusiveDisplacementOp_mem_Icc hdt (hν_bounds (x + s * δStar))).2
  have hinit : |diffusiveDisplacementOp dt ν x s 0 - δStar| ≤
      Real.sqrt (2 * νMax) * Real.sqrt dt := by
    have habs : |diffusiveDisplacementOp dt ν x s 0 - δStar| ≤
        Real.sqrt (2 * dt * νMax) :=
      abs_sub_le_of_nonneg_of_le h0_mem.1 h0_mem.2 hStar_mem.1 hStar_mem.2
    refine habs.trans_eq ?_
    rw [show 2 * dt * νMax = (2 * νMax) * dt by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two hνMax_pos.le)]
  have hL_eq : Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin =
      (|s| * Mν / Real.sqrt (2 * νMin)) * Real.sqrt dt := by
    rw [Real.sqrt_div hdt, Real.sqrt_mul zero_le_two νMin]
    ring
  have hrpow : Real.sqrt dt ^ (k + 1) = dt ^ (((k : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdt]
    congr 1
    push_cast
    ring
  calc
    |(diffusiveDisplacementOp dt ν x s)^[k] (diffusiveDisplacementOp dt ν x s 0) - δStar|
        ≤ (Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin) ^ k *
            |diffusiveDisplacementOp dt ν x s 0 - δStar| := hgeom
    _ ≤ ((|s| * Mν / Real.sqrt (2 * νMin)) * Real.sqrt dt) ^ k *
          (Real.sqrt (2 * νMax) * Real.sqrt dt) := by
          rw [hL_eq]
          exact mul_le_mul_of_nonneg_left hinit (by positivity)
    _ = (|s| * Mν / Real.sqrt (2 * νMin)) ^ k * Real.sqrt (2 * νMax) *
          Real.sqrt dt ^ (k + 1) := by ring
    _ = (|s| * Mν / Real.sqrt (2 * νMin)) ^ k * Real.sqrt (2 * νMax) *
          dt ^ (((k : ℝ) + 1) / 2) := by rw [hrpow]

/-- Contraction fixed-point specialization of the `O(dt ^ ((k + 1) / 2))` iteration error bound
to `(contractingWith_diffusiveDisplacementOp ...).fixedPoint`. -/
theorem abs_iterate_diffusiveDisplacementOp_fixedPoint_sub_le
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMin νMax Mν : ℝ}
    (hdt : 0 ≤ dt) (hνMin_pos : 0 < νMin)
    (hν_bounds : ∀ y, νMin ≤ ν y ∧ ν y ≤ νMax)
    (hν_diff : Differentiable ℝ ν) (hM : ∀ y, |deriv ν y| ≤ Mν)
    (hL : Real.sqrt (dt / 2) * |s| * Mν / Real.sqrt νMin < 1) (k : ℕ) :
    |(diffusiveDisplacementOp dt ν x s)^[k] (diffusiveDisplacementOp dt ν x s 0) -
      (contractingWith_diffusiveDisplacementOp (x := x) (s := s)
        hdt hνMin_pos (fun y ↦ (hν_bounds y).1) hν_diff hM hL).fixedPoint
        (diffusiveDisplacementOp dt ν x s)| ≤
      (|s| * Mν / Real.sqrt (2 * νMin)) ^ k * Real.sqrt (2 * νMax) *
        dt ^ (((k : ℝ) + 1) / 2) :=
  abs_iterate_diffusiveDisplacementOp_zero_sub_le_of_isFixedPt
    hdt hνMin_pos hν_bounds hν_diff hM
    (contractingWith_diffusiveDisplacementOp (x := x) (s := s)
      hdt hνMin_pos (fun y ↦ (hν_bounds y).1) hν_diff hM hL).fixedPoint_isFixedPt k

end ContractionAndIteration

/-! ### Non-Contractive Intermediate-Value Existence -/

section IntermediateValue

/-- Non-contractive existence of an implicit diffusive displacement in
`Set.Icc 0 (Real.sqrt (2 * dt * νMax))` via the intermediate value theorem, assuming only
nonnegativity of `dt` and continuity and boundedness `0 ≤ ν (x + s * δ) ≤ νMax` along the
search interval. -/
theorem exists_mem_Icc_isFixedPt_diffusiveDisplacementOp
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMax : ℝ} (hdt : 0 ≤ dt)
    (hν_cont : ContinuousOn (fun δ ↦ ν (x + s * δ))
      (Set.Icc 0 (Real.sqrt (2 * dt * νMax))))
    (hν_bounds : ∀ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      0 ≤ ν (x + s * δ) ∧ ν (x + s * δ) ≤ νMax) :
    ∃ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ := by
  let R : ℝ := Real.sqrt (2 * dt * νMax)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let g : ℝ → ℝ := fun δ ↦ δ - diffusiveDisplacementOp dt ν x s δ
  have hg_cont : ContinuousOn g (Set.Icc 0 R) :=
    continuousOn_id.sub (hν_cont.const_mul (2 * dt)).sqrt
  have hg0 : g 0 ≤ 0 := by
    simp only [g, zero_sub]
    exact neg_nonpos.mpr (diffusiveDisplacementOp_nonneg _ _ _ _ _)
  have hgR : 0 ≤ g R := by
    simp only [g, sub_nonneg, diffusiveDisplacementOp_apply]
    have hR_le : ν (x + s * R) ≤ νMax := (hν_bounds R (Set.right_mem_Icc.mpr hR)).2
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR_le (mul_nonneg zero_le_two hdt))
  obtain ⟨δ, hδ_mem, hδ_root⟩ :=
    intermediate_value_Icc hR hg_cont ⟨hg0, hgR⟩
  refine ⟨δ, hδ_mem, ?_⟩
  rw [Function.IsFixedPt]
  linarith [hδ_root]

/-- Non-contractive intermediate-value existence together with the squared fixed-point equation
`δ ^ 2 = 2 * dt * ν (x + s * δ)`. -/
theorem exists_mem_Icc_isFixedPt_and_sq_eq_diffusiveDisplacementOp
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMax : ℝ} (hdt : 0 ≤ dt)
    (hν_cont : ContinuousOn (fun δ ↦ ν (x + s * δ))
      (Set.Icc 0 (Real.sqrt (2 * dt * νMax))))
    (hν_bounds : ∀ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      0 ≤ ν (x + s * δ) ∧ ν (x + s * δ) ≤ νMax) :
    ∃ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ ∧
        δ ^ 2 = 2 * dt * ν (x + s * δ) := by
  obtain ⟨δ, hδ_mem, hfix⟩ :=
    exists_mem_Icc_isFixedPt_diffusiveDisplacementOp hdt hν_cont hν_bounds
  have hnonneg : 0 ≤ 2 * dt * ν (x + s * δ) :=
    mul_nonneg (mul_nonneg zero_le_two hdt) (hν_bounds δ hδ_mem).1
  exact ⟨δ, hδ_mem, hfix, sq_eq_of_isFixedPt_diffusiveDisplacementOp hfix hnonneg⟩

/-- Recursive bisection bracket `(a_k, b_k)` for a scalar function `g : ℝ → ℝ` starting from
`[a₀, b₀]`: at each step with midpoint `m = (a + b) / 2`, keep `[m, b]` if `0 ≤ g m` and `[a, m]`
otherwise. -/
def bisectionInterval (g : ℝ → ℝ) (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | k + 1 =>
    let ab := bisectionInterval g a₀ b₀ k
    let m := (ab.1 + ab.2) / 2
    if 0 ≤ g m then (m, ab.2) else (ab.1, m)

@[simp, grind =] lemma bisectionInterval_zero (g : ℝ → ℝ) (a₀ b₀ : ℝ) :
    bisectionInterval g a₀ b₀ 0 = (a₀, b₀) := rfl

lemma bisectionInterval_succ (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    bisectionInterval g a₀ b₀ (k + 1) =
      let ab := bisectionInterval g a₀ b₀ k
      let m := (ab.1 + ab.2) / 2
      if 0 ≤ g m then (m, ab.2) else (ab.1, m) := rfl

/-- Midpoint `m_k = (a_k + b_k) / 2` of the `k`-th bisection bracket. -/
def bisectionMidpoint (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) : ℝ :=
  ((bisectionInterval g a₀ b₀ k).1 + (bisectionInterval g a₀ b₀ k).2) / 2

lemma bisectionMidpoint_def (g : ℝ → ℝ) (a₀ b₀ : ℝ) :
    bisectionMidpoint g a₀ b₀ =
      fun k ↦ ((bisectionInterval g a₀ b₀ k).1 + (bisectionInterval g a₀ b₀ k).2) / 2 := rfl

@[simp, grind =] lemma bisectionMidpoint_apply (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    bisectionMidpoint g a₀ b₀ k =
      ((bisectionInterval g a₀ b₀ k).1 + (bisectionInterval g a₀ b₀ k).2) / 2 := rfl

/-- Exact bisection bracket length `b_k - a_k = (b₀ - a₀) / 2 ^ k`. -/
theorem bisectionInterval_length (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    (bisectionInterval g a₀ b₀ k).2 - (bisectionInterval g a₀ b₀ k).1 =
      (b₀ - a₀) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bisectionInterval_succ, pow_succ, ← div_div, ← ih]
    dsimp only; split_ifs <;> ring

private lemma bisectionInterval_invariants {g : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (ha₀ : 0 ≤ g a₀) (hb₀ : g b₀ ≤ 0) (k : ℕ) :
    a₀ ≤ (bisectionInterval g a₀ b₀ k).1 ∧
      (bisectionInterval g a₀ b₀ k).1 ≤ (bisectionInterval g a₀ b₀ k).2 ∧
      (bisectionInterval g a₀ b₀ k).2 ≤ b₀ ∧
      0 ≤ g (bisectionInterval g a₀ b₀ k).1 ∧ g (bisectionInterval g a₀ b₀ k).2 ≤ 0 := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl, ha₀, hb₀⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [bisectionInterval_succ]; dsimp only
    split_ifs with hm
    · exact ⟨by linarith, by linarith, h3, hm, h5⟩
    · exact ⟨h1, by linarith, by linarith, h4, le_of_not_ge hm⟩

/-- Unconditional bisection bracket containment: for continuous bounded `0 ≤ ν ≤ νMax` on
`[0, M]` (`M = √(2 dt νMax)`), every bisection interval `bisectionInterval g 0 M k` for
`g δ = T δ - δ` contains a fixed point `δ` of `diffusiveDisplacementOp dt ν x s`. -/
theorem exists_isFixedPt_mem_bisectionInterval
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMax : ℝ} (hdt : 0 ≤ dt)
    (hν_cont : ContinuousOn (fun δ ↦ ν (x + s * δ)) (Set.Icc 0 (Real.sqrt (2 * dt * νMax))))
    (hν_bounds : ∀ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      0 ≤ ν (x + s * δ) ∧ ν (x + s * δ) ≤ νMax) (k : ℕ) :
    let M := Real.sqrt (2 * dt * νMax)
    let g := fun δ ↦ diffusiveDisplacementOp dt ν x s δ - δ
    let ab := bisectionInterval g 0 M k
    ab.1 ≤ ab.2 ∧ ab.2 - ab.1 = M / (2 : ℝ) ^ k ∧ 0 ≤ g ab.1 ∧ g ab.2 ≤ 0 ∧
      ∃ δ ∈ Set.Icc ab.1 ab.2, Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ := by
  intro M g ab
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g 0 := by
    simp only [g, sub_zero]; exact diffusiveDisplacementOp_nonneg _ _ _ _ _
  have hgM : g M ≤ 0 := by
    simp only [g, sub_nonpos, diffusiveDisplacementOp_apply]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (hν_bounds M (Set.right_mem_Icc.mpr hM)).2 (mul_nonneg zero_le_two hdt))
  obtain ⟨ha0, hab, hbM, hga, hgb⟩ := bisectionInterval_invariants hM hg0 hgM k
  have hlen : ab.2 - ab.1 = M / (2 : ℝ) ^ k := by
    simpa only [sub_zero] using bisectionInterval_length g 0 M k
  have hg_cont : ContinuousOn g (Set.Icc ab.1 ab.2) :=
    (((hν_cont.const_mul (2 * dt)).sqrt).sub continuousOn_id).mono (Set.Icc_subset_Icc ha0 hbM)
  obtain ⟨δ, hδ_mem, hδ_root⟩ := intermediate_value_Icc' hab hg_cont ⟨hgb, hga⟩
  exact ⟨hab, hlen, hga, hgb, δ, hδ_mem, by rw [Function.IsFixedPt]; linarith [hδ_root]⟩

/-- Unconditional geometric bisection convergence: for continuous bounded `0 ≤ ν ≤ νMax` on
`[0, M]` (`M = √(2 dt νMax)`), at every step `k` there exists a fixed point `δ` of
`diffusiveDisplacementOp dt ν x s` within `M / 2 ^ (k + 1)` of `bisectionMidpoint g 0 M k`. -/
theorem abs_sub_bisectionMidpoint_le
    {dt : ℝ} {ν : ℝ → ℝ} {x s νMax : ℝ} (hdt : 0 ≤ dt)
    (hν_cont : ContinuousOn (fun δ ↦ ν (x + s * δ)) (Set.Icc 0 (Real.sqrt (2 * dt * νMax))))
    (hν_bounds : ∀ δ ∈ Set.Icc 0 (Real.sqrt (2 * dt * νMax)),
      0 ≤ ν (x + s * δ) ∧ ν (x + s * δ) ≤ νMax) (k : ℕ) :
    let M := Real.sqrt (2 * dt * νMax)
    let g := fun δ ↦ diffusiveDisplacementOp dt ν x s δ - δ
    ∃ δ ∈ Set.Icc 0 M, Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ ∧
      |δ - bisectionMidpoint g 0 M k| ≤ M / (2 : ℝ) ^ (k + 1) := by
  intro M g
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g 0 := by
    simp only [g, sub_zero]; exact diffusiveDisplacementOp_nonneg _ _ _ _ _
  have hgM : g M ≤ 0 := by
    simp only [g, sub_nonpos, diffusiveDisplacementOp_apply]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (hν_bounds M (Set.right_mem_Icc.mpr hM)).2 (mul_nonneg zero_le_two hdt))
  obtain ⟨ha0, _, hbM, _, _⟩ := bisectionInterval_invariants hM hg0 hgM k
  obtain ⟨_, hlen, _, _, δ, hδ_mem, hfix⟩ :=
    exists_isFixedPt_mem_bisectionInterval hdt hν_cont hν_bounds k
  refine ⟨δ, Set.Icc_subset_Icc ha0 hbM hδ_mem, hfix, ?_⟩
  rw [bisectionMidpoint_apply, abs_le, pow_succ]
  have hhalf : ((bisectionInterval g 0 M k).2 - (bisectionInterval g 0 M k).1) / 2 =
      M / ((2 : ℝ) ^ k * 2) := by rw [hlen, div_div]
  constructor <;> linarith [hδ_mem.1, hδ_mem.2, hhalf]

end IntermediateValue

/-! ### Implicit Diffusive Displacement Predicate and Separation Witnesses -/

section ImplicitDisplacementPredicate

/-- `IsImplicitDiffusiveDisplacement dt ν x s δ` holds when `dt ≥ 0`, `ν (x + s * δ) ≥ 0`,
and `δ` is a fixed point of `diffusiveDisplacementOp dt ν x s` (guarding against totalized
`Real.sqrt` clamping on negative inputs). -/
def IsImplicitDiffusiveDisplacement (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) : Prop :=
  0 ≤ dt ∧ 0 ≤ ν (x + s * δ) ∧ Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ

/-- Definitional unfolding of `IsImplicitDiffusiveDisplacement`. -/
lemma isImplicitDiffusiveDisplacement_def (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) :
    IsImplicitDiffusiveDisplacement dt ν x s δ =
      (0 ≤ dt ∧ 0 ≤ ν (x + s * δ) ∧
        Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ) := rfl

/-- Fixed-point equivalence for `IsImplicitDiffusiveDisplacement`. -/
theorem isImplicitDiffusiveDisplacement_iff_isFixedPt (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) :
    IsImplicitDiffusiveDisplacement dt ν x s δ ↔
      0 ≤ dt ∧ 0 ≤ ν (x + s * δ) ∧
        Function.IsFixedPt (diffusiveDisplacementOp dt ν x s) δ := Iff.rfl

/-- Algebraic characterization of `IsImplicitDiffusiveDisplacement` without `Real.sqrt`:
`0 ≤ dt`, `0 ≤ ν (x + s * δ)`, `0 ≤ δ`, and `δ ^ 2 = 2 * dt * ν (x + s * δ)`. -/
@[simp, grind =]
theorem isImplicitDiffusiveDisplacement_iff (dt : ℝ) (ν : ℝ → ℝ) (x s δ : ℝ) :
    IsImplicitDiffusiveDisplacement dt ν x s δ ↔
      0 ≤ dt ∧ 0 ≤ ν (x + s * δ) ∧ 0 ≤ δ ∧ δ ^ 2 = 2 * dt * ν (x + s * δ) := by
  constructor
  · rintro ⟨hdt, hν, hfix⟩
    exact ⟨hdt, hν, (isFixedPt_diffusiveDisplacementOp_iff
      (mul_nonneg (mul_nonneg zero_le_two hdt) hν)).mp hfix⟩
  · rintro ⟨hdt, hν, hδ, hsq⟩
    exact ⟨hdt, hν, (isFixedPt_diffusiveDisplacementOp_iff
      (mul_nonneg (mul_nonneg zero_le_two hdt) hν)).mpr ⟨hδ, hsq⟩⟩

/-- Non-degenerate positive witness for `IsImplicitDiffusiveDisplacement` with variable
diffusivity `ν y = 1 + (y - 1) ^ 2` at `dt = 1 / 2`, `x = 0`, `s = 1`, `δ = 1`. -/
theorem isImplicitDiffusiveDisplacement_witness_pos :
    IsImplicitDiffusiveDisplacement (1 / 2) (fun y : ℝ ↦ 1 + (y - 1) ^ 2) 0 1 1 := by
  rw [isImplicitDiffusiveDisplacement_iff]; norm_num

/-- Non-degenerate negative witness: `δ = 2` fails `IsImplicitDiffusiveDisplacement` at
`dt = 1 / 2`, `ν = fun _ ↦ 1`, `x = 0`, `s = 1`. -/
theorem not_isImplicitDiffusiveDisplacement_witness_ne :
    ¬ IsImplicitDiffusiveDisplacement (1 / 2) (fun _ : ℝ ↦ 1) 0 1 2 := by
  rw [isImplicitDiffusiveDisplacement_iff]; norm_num

/-- Domain-guard negative witness: `ν = fun _ ↦ -1` at `δ = 0` satisfies
`Real.sqrt (2 * 1 * (-1)) = 0 = δ`, yet fails `IsImplicitDiffusiveDisplacement`. -/
theorem not_isImplicitDiffusiveDisplacement_witness_neg_diffusivity :
    ¬ IsImplicitDiffusiveDisplacement 1 (fun _ : ℝ ↦ -1) 0 1 0 := by
  rw [isImplicitDiffusiveDisplacement_iff]; norm_num

/-- Non-uniqueness witness when contraction fails (`L ≥ 1`): for `ν y = 2 * y` and `dt = 1 / 2`,
both `δ = 0` and `δ = 2` satisfy `IsImplicitDiffusiveDisplacement`. -/
theorem isImplicitDiffusiveDisplacement_nonunique_witness :
    IsImplicitDiffusiveDisplacement (1 / 2) (fun y : ℝ ↦ 2 * y) 0 1 0 ∧
      IsImplicitDiffusiveDisplacement (1 / 2) (fun y : ℝ ↦ 2 * y) 0 1 2 := by
  rw [isImplicitDiffusiveDisplacement_iff, isImplicitDiffusiveDisplacement_iff]; norm_num

/-- Combined nontrivial positive and negative separation witness for
`IsImplicitDiffusiveDisplacement` on `ℝ`. -/
theorem exists_isImplicitDiffusiveDisplacement_and_not :
    (∃ dt ν x s δ, IsImplicitDiffusiveDisplacement dt ν x s δ) ∧
      (∃ dt ν x s δ, ¬ IsImplicitDiffusiveDisplacement dt ν x s δ) :=
  ⟨⟨_, _, _, _, _, isImplicitDiffusiveDisplacement_witness_pos⟩,
    ⟨_, _, _, _, _, not_isImplicitDiffusiveDisplacement_witness_ne⟩⟩

end ImplicitDisplacementPredicate

/-! ### Degeneracy-Free Two-Point Parabolic Consistency Bounds -/

section TwoPointConsistency

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (hM : ∀ y : ℝ, |deriv f y| ≤ M) (a b : ℝ) :
    |f a - f b| ≤ M * |a - b| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hf y) (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hM y)
    (Set.mem_univ b) (Set.mem_univ a)

private lemma abs_sub_linearTaylor_le {ν : ℝ → ℝ} {x y M2 : ℝ}
    (hν : ∀ t ∈ Set.uIcc x y, ContDiffAt ℝ 2 ν t)
    (hM : ∀ t ∈ Set.uIoo x y, |iteratedDeriv 2 ν t| ≤ M2) :
    |ν y - (ν x + deriv ν x * (y - x))| ≤ M2 * (y - x) ^ 2 / 2 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := ν) (n := 1) (M := M2) (x₀ := x) (x := y) hν hM
  have htay : taylorWithinEval ν 1 Set.univ x y = ν x + deriv ν x * (y - x) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      Nat.factorial_zero, Nat.cast_one, smul_eq_mul, show (0 + 1 : ℕ) = 1 from rfl,
      iteratedDeriv_one]; ring
  rw [htay] at h; norm_num [Nat.factorial] at h; exact h

/-- Degeneracy-free displacement difference bound `|δPlus - δMinus| ≤ 2 * M1 * dt` for nonnegative
solutions of `(δPlus)^2 = 2 dt ν(x + δPlus)` and `(δMinus)^2 = 2 dt ν(x - δMinus)` without
requiring a positive lower bound `νMin > 0`. -/
theorem abs_sub_implicitDisplacement_le {dt : ℝ} {ν : ℝ → ℝ} {x δPlus δMinus M1 : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (hν_diff : Differentiable ℝ ν) (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1) :
    |δPlus - δMinus| ≤ 2 * M1 * dt := by
  have hM1_nonneg : 0 ≤ M1 := (abs_nonneg _).trans (hM1 x)
  rcases (add_nonneg hδPlus hδMinus).eq_or_lt with hsum0 | hsum_pos
  · rw [show δPlus = 0 by linarith, show δMinus = 0 by linarith, sub_self, abs_zero]; positivity
  · have hdiff : (δPlus - δMinus) * (δPlus + δMinus) =
        2 * dt * (ν (x + δPlus) - ν (x - δMinus)) := by nlinarith [hsqPlus, hsqMinus]
    have hlip := abs_sub_le_of_abs_deriv_le hν_diff hM1 (x + δPlus) (x - δMinus)
    rw [show x + δPlus - (x - δMinus) = δPlus + δMinus by ring, abs_of_pos hsum_pos] at hlip
    have habs : |δPlus - δMinus| * (δPlus + δMinus) ≤ (2 * M1 * dt) * (δPlus + δMinus) := by
      calc
        |δPlus - δMinus| * (δPlus + δMinus) = |(δPlus - δMinus) * (δPlus + δMinus)| := by
              rw [abs_mul, abs_of_pos hsum_pos]
        _ = 2 * dt * |ν (x + δPlus) - ν (x - δMinus)| := by
              rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hdt)]
        _ ≤ 2 * dt * (M1 * (δPlus + δMinus)) :=
              mul_le_mul_of_nonneg_left hlip (mul_nonneg zero_le_two hdt)
        _ = (2 * M1 * dt) * (δPlus + δMinus) := by ring
    exact le_of_mul_le_mul_right habs hsum_pos

/-- Degeneracy-free first-order drift moment bound
`|1/2 * (δPlus - δMinus) - dt * deriv ν x| ≤ (M1 * M2 + M3 * νMax / 3) * dt^2`, valid for all
nonnegative `ν ∈ C^3(ℝ)` with `0 ≤ ν ≤ νMax` without requiring `0 < νMin`. -/
theorem abs_half_sub_implicitDisplacement_sub_deriv_le
    {dt : ℝ} {ν : ℝ → ℝ} {x δPlus δMinus νMax M1 M2 M3 : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (hν_c3 : ContDiff ℝ 3 ν) (hν_bounds : ∀ y : ℝ, 0 ≤ ν y ∧ ν y ≤ νMax)
    (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 ν y| ≤ M2)
    (hM3 : ∀ y : ℝ, |iteratedDeriv 3 ν y| ≤ M3) :
    |1 / 2 * (δPlus - δMinus) - dt * deriv ν x| ≤ (M1 * M2 + M3 * νMax / 3) * dt ^ 2 := by
  have hνMax_nonneg : 0 ≤ νMax := (hν_bounds x).1.trans (hν_bounds x).2
  have hM1_nonneg : 0 ≤ M1 := (abs_nonneg _).trans (hM1 x)
  have hM2_nonneg : 0 ≤ M2 := (abs_nonneg _).trans (hM2 x)
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 x)
  have hν_diff : Differentiable ℝ ν := hν_c3.differentiable (by norm_num)
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp [show δPlus = 0 by nlinarith [hsqPlus], show δMinus = 0 by nlinarith [hsqMinus]]
  · rcases (add_nonneg hδPlus hδMinus).eq_or_lt with hsum0 | hsum_pos
    · have hP0 : δPlus = 0 := by linarith
      have hM0 : δMinus = 0 := by linarith
      have hνx0 : ν x = 0 :=
        (mul_eq_zero.mp (by simpa [hP0] using hsqPlus.symm : 2 * dt * ν x = 0)).resolve_left
          (by positivity)
      have hmin : IsLocalMin ν x :=
        Filter.Eventually.of_forall fun y ↦ by rw [hνx0]; exact (hν_bounds y).1
      rw [hP0, hM0, hmin.deriv_eq_zero]; simp only [sub_self, mul_zero, abs_zero]; positivity
    · have hdiff_le := abs_sub_implicitDisplacement_le hdt hδPlus hδMinus hsqPlus hsqMinus
        hν_diff hM1
      have hP_sq_le : δPlus ^ 2 ≤ 2 * νMax * dt := by
        nlinarith [hsqPlus, (hν_bounds (x + δPlus)).2]
      have hM_sq_le : δMinus ^ 2 ≤ 2 * νMax * dt := by
        nlinarith [hsqMinus, (hν_bounds (x - δMinus)).2]
      have hρPlus := abs_sub_quadraticTaylor_le (ν := ν) (x := x) (y := x + δPlus) (M3 := M3)
        (fun _ _ ↦ hν_c3.contDiffAt) (fun t _ ↦ hM3 t)
      have hρMinus := abs_sub_quadraticTaylor_le (ν := ν) (x := x) (y := x - δMinus) (M3 := M3)
        (fun _ _ ↦ hν_c3.contDiffAt) (fun t _ ↦ hM3 t)
      rw [show x + δPlus - x = δPlus by ring, abs_of_nonneg hδPlus] at hρPlus
      rw [show x - δMinus - x = -δMinus by ring, abs_neg, abs_of_nonneg hδMinus] at hρMinus
      let ρPlus := ν (x + δPlus) -
        (ν x + deriv ν x * δPlus + 1 / 2 * deriv (deriv ν) x * δPlus ^ 2)
      let ρMinus := ν (x - δMinus) -
        (ν x + deriv ν x * (-δMinus) + 1 / 2 * deriv (deriv ν) x * (-δMinus) ^ 2)
      have hsplit : 1 / 2 * (δPlus - δMinus) - dt * deriv ν x =
          dt * deriv (deriv ν) x / 2 * (δPlus - δMinus) +
            dt * (ρPlus - ρMinus) / (δPlus + δMinus) := by
        have hsum_ne : δPlus + δMinus ≠ 0 := hsum_pos.ne'
        have hsq_sub : δPlus ^ 2 - δMinus ^ 2 =
            2 * dt * deriv ν x * (δPlus + δMinus) +
              dt * deriv (deriv ν) x * (δPlus ^ 2 - δMinus ^ 2) +
              2 * dt * (ρPlus - ρMinus) := by
          dsimp only [ρPlus, ρMinus]; linarith [hsqPlus, hsqMinus]
        field_simp [hsum_ne]; nlinarith [hsq_sub]
      have hcube_div : (δPlus ^ 3 + δMinus ^ 3) / (δPlus + δMinus) ≤ 2 * νMax * dt := by
        have hfact : (δPlus ^ 3 + δMinus ^ 3) / (δPlus + δMinus) =
            δPlus ^ 2 - δPlus * δMinus + δMinus ^ 2 := by
          have hsum_ne : δPlus + δMinus ≠ 0 := hsum_pos.ne'; field_simp [hsum_ne]; ring
        rw [hfact]; rcases le_total δPlus δMinus with hle | hle <;>
          nlinarith [mul_nonneg hδPlus hδMinus]
      have hν2_le : |deriv (deriv ν) x| ≤ M2 := by
        have h2 := hM2 x
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
      have hρ_sub : |ρPlus - ρMinus| ≤ M3 * (δPlus ^ 3 + δMinus ^ 3) / 6 :=
        ((abs_sub _ _).trans (add_le_add hρPlus hρMinus)).trans_eq (by ring)
      rw [hsplit]
      calc
        |dt * deriv (deriv ν) x / 2 * (δPlus - δMinus) +
            dt * (ρPlus - ρMinus) / (δPlus + δMinus)|
            ≤ |dt * deriv (deriv ν) x / 2 * (δPlus - δMinus)| +
              |dt * (ρPlus - ρMinus) / (δPlus + δMinus)| := abs_add_le _ _
        _ = dt * |deriv (deriv ν) x| / 2 * |δPlus - δMinus| +
              dt * |ρPlus - ρMinus| / (δPlus + δMinus) := by
              rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hdt,
                abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_div, abs_mul, abs_of_nonneg hdt, abs_of_pos hsum_pos]
        _ ≤ dt * M2 / 2 * (2 * M1 * dt) +
              dt * (M3 * (δPlus ^ 3 + δMinus ^ 3) / 6) / (δPlus + δMinus) := by
              refine add_le_add (mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hν2_le hdt) zero_le_two) hdiff_le (abs_nonneg _)
                (by positivity))
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_sub hdt) hsum_pos.le)
        _ = M1 * M2 * dt ^ 2 + dt * M3 / 6 * ((δPlus ^ 3 + δMinus ^ 3) / (δPlus + δMinus)) := by
              ring
        _ ≤ M1 * M2 * dt ^ 2 + dt * M3 / 6 * (2 * νMax * dt) := by gcongr
        _ = (M1 * M2 + M3 * νMax / 3) * dt ^ 2 := by ring

/-- Degeneracy-free second-order diffusion moment bound
`|1/4 * (δPlus^2 + δMinus^2) - dt * ν x| ≤ (M1^2 + M2 * νMax) * dt^2`. -/
theorem abs_quarter_sq_add_sq_sub_le
    {dt : ℝ} {ν : ℝ → ℝ} {x δPlus δMinus νMax M1 M2 : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (hν_c2 : ContDiff ℝ 2 ν) (hν_bounds : ∀ y : ℝ, 0 ≤ ν y ∧ ν y ≤ νMax)
    (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 ν y| ≤ M2) :
    |1 / 4 * (δPlus ^ 2 + δMinus ^ 2) - dt * ν x| ≤ (M1 ^ 2 + M2 * νMax) * dt ^ 2 := by
  have hM1_nonneg : 0 ≤ M1 := (abs_nonneg _).trans (hM1 x)
  have hM2_nonneg : 0 ≤ M2 := (abs_nonneg _).trans (hM2 x)
  have hdiff_le := abs_sub_implicitDisplacement_le hdt hδPlus hδMinus hsqPlus hsqMinus
    (hν_c2.differentiable (by norm_num)) hM1
  have hP_sq_le : δPlus ^ 2 ≤ 2 * νMax * dt := by nlinarith [hsqPlus, (hν_bounds (x + δPlus)).2]
  have hM_sq_le : δMinus ^ 2 ≤ 2 * νMax * dt := by nlinarith [hsqMinus, (hν_bounds (x - δMinus)).2]
  have hRPlus := abs_sub_linearTaylor_le (ν := ν) (x := x) (y := x + δPlus) (M2 := M2)
    (fun _ _ ↦ hν_c2.contDiffAt) (fun t _ ↦ hM2 t)
  have hRMinus := abs_sub_linearTaylor_le (ν := ν) (x := x) (y := x - δMinus) (M2 := M2)
    (fun _ _ ↦ hν_c2.contDiffAt) (fun t _ ↦ hM2 t)
  rw [show x + δPlus - x = δPlus by ring] at hRPlus
  rw [show x - δMinus - x = -δMinus by ring, neg_sq] at hRMinus
  let rPlus := ν (x + δPlus) - (ν x + deriv ν x * δPlus)
  let rMinus := ν (x - δMinus) - (ν x + deriv ν x * (-δMinus))
  have hsplit : 1 / 4 * (δPlus ^ 2 + δMinus ^ 2) - dt * ν x =
      dt / 2 * deriv ν x * (δPlus - δMinus) + dt / 2 * (rPlus + rMinus) := by
    dsimp only [rPlus, rMinus]; linarith [hsqPlus, hsqMinus]
  rw [hsplit]
  calc
    |dt / 2 * deriv ν x * (δPlus - δMinus) + dt / 2 * (rPlus + rMinus)|
        ≤ |dt / 2 * deriv ν x * (δPlus - δMinus)| + |dt / 2 * (rPlus + rMinus)| := abs_add_le _ _
    _ = dt / 2 * |deriv ν x| * |δPlus - δMinus| + dt / 2 * |rPlus + rMinus| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ dt / 2 * M1 * (2 * M1 * dt) + dt / 2 * (M2 * δPlus ^ 2 / 2 + M2 * δMinus ^ 2 / 2) := by
          refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hM1 x) (by linarith))
            hdiff_le (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hRPlus hRMinus))
              (by linarith))
    _ ≤ dt / 2 * M1 * (2 * M1 * dt) +
          dt / 2 * (M2 * (2 * νMax * dt) / 2 + M2 * (2 * νMax * dt) / 2) := by gcongr
    _ = (M1 ^ 2 + M2 * νMax) * dt ^ 2 := by ring

/-- Degeneracy-free asymmetric cubic cancellation bound
`|1/12 * (δPlus^3 - δMinus^3)| ≤ M1 * νMax * dt^2`. -/
theorem abs_twelfth_cube_sub_cube_le
    {dt : ℝ} {ν : ℝ → ℝ} {x δPlus δMinus νMax M1 : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (hν_diff : Differentiable ℝ ν) (hν_bounds : ∀ y : ℝ, 0 ≤ ν y ∧ ν y ≤ νMax)
    (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1) :
    |1 / 12 * (δPlus ^ 3 - δMinus ^ 3)| ≤ M1 * νMax * dt ^ 2 := by
  have hM1_nonneg : 0 ≤ M1 := (abs_nonneg _).trans (hM1 x)
  have hdiff_le := abs_sub_implicitDisplacement_le hdt hδPlus hδMinus hsqPlus hsqMinus hν_diff hM1
  have hP_sq_le : δPlus ^ 2 ≤ 2 * νMax * dt := by nlinarith [hsqPlus, (hν_bounds (x + δPlus)).2]
  have hM_sq_le : δMinus ^ 2 ≤ 2 * νMax * dt := by nlinarith [hsqMinus, (hν_bounds (x - δMinus)).2]
  have hquad_nonneg : 0 ≤ δPlus ^ 2 + δPlus * δMinus + δMinus ^ 2 := by positivity
  have hquad_le : δPlus ^ 2 + δPlus * δMinus + δMinus ^ 2 ≤ 6 * νMax * dt := by
    nlinarith [sq_nonneg (δPlus - δMinus)]
  have hfact : 1 / 12 * (δPlus ^ 3 - δMinus ^ 3) =
      1 / 12 * (δPlus - δMinus) * (δPlus ^ 2 + δPlus * δMinus + δMinus ^ 2) := by ring
  rw [hfact, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12),
    abs_of_nonneg hquad_nonneg]
  calc
    1 / 12 * |δPlus - δMinus| * (δPlus ^ 2 + δPlus * δMinus + δMinus ^ 2)
        ≤ 1 / 12 * (2 * M1 * dt) * (6 * νMax * dt) := by gcongr
    _ = M1 * νMax * dt ^ 2 := by ring

/-- **Degeneracy-free first-order parabolic consistency of the two-point average**: for `u ∈ C^4(ℝ)`
with `|u^{(4)}| ≤ U4` and `ν ∈ C^3(ℝ)` with `0 ≤ ν ≤ νMax`, `|ν'| ≤ M1`, `|ν''| ≤ M2`, `|ν'''| ≤ M3`
(no lower positivity `νMin > 0` required), exact implicit displacements satisfy
`|1/2 u(x + δPlus) + 1/2 u(x - δMinus) - u x - dt * (ν x * u'' x + ν' x * u' x)| ≤ C_SL * dt^2`. -/
theorem abs_twoPointAverage_sub_divDiff_le
    {dt : ℝ} {u ν : ℝ → ℝ} {x δPlus δMinus νMax M1 M2 M3 U4 : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (hu_c4 : ContDiff ℝ 4 u) (hU4 : ∀ y : ℝ, |iteratedDeriv 4 u y| ≤ U4)
    (hν_c3 : ContDiff ℝ 3 ν) (hν_bounds : ∀ y : ℝ, 0 ≤ ν y ∧ ν y ≤ νMax)
    (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 ν y| ≤ M2)
    (hM3 : ∀ y : ℝ, |iteratedDeriv 3 ν y| ≤ M3) :
    |weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - u x -
        dt * (ν x * iteratedDeriv 2 u x + deriv ν x * deriv u x)| ≤
      ((M1 * M2 + M3 * νMax / 3) * |deriv u x| +
        (M1 ^ 2 + M2 * νMax) * |iteratedDeriv 2 u x| +
        M1 * νMax * |iteratedDeriv 3 u x| + U4 * νMax ^ 2 / 6) * dt ^ 2 := by
  have hU4_nonneg : 0 ≤ U4 := (abs_nonneg _).trans (hU4 x)
  have hνMax_nonneg : 0 ≤ νMax := (hν_bounds x).1.trans (hν_bounds x).2
  have htay := abs_weightedTwoPointCombination_sub_taylor_le
    (wPlus := 1 / 2) (wMinus := 1 / 2) (f := u) (x := x) (δPlus := δPlus) (δMinus := δMinus)
    (M := U4) (fun _ _ ↦ hu_c4.contDiffAt) (fun _ _ ↦ hu_c4.contDiffAt)
    (fun t _ ↦ hU4 t) (fun t _ ↦ hU4 t)
  have h1 := abs_half_sub_implicitDisplacement_sub_deriv_le
    hdt hδPlus hδMinus hsqPlus hsqMinus hν_c3 hν_bounds hM1 hM2 hM3
  have h2 := abs_quarter_sq_add_sq_sub_le
    hdt hδPlus hδMinus hsqPlus hsqMinus (hν_c3.of_le (by norm_num)) hν_bounds hM1 hM2
  have h3 := abs_twelfth_cube_sub_cube_le
    hdt hδPlus hδMinus hsqPlus hsqMinus (hν_c3.differentiable (by norm_num)) hν_bounds hM1
  have hP_pow4 : |δPlus| ^ 4 ≤ 4 * (νMax * dt) ^ 2 := by
    rw [abs_of_nonneg hδPlus]
    exact pow_four_le_four_mul_sq_of_sq_le (by nlinarith [hsqPlus, (hν_bounds (x + δPlus)).2])
  have hM_pow4 : |δMinus| ^ 4 ≤ 4 * (νMax * dt) ^ 2 := by
    rw [abs_of_nonneg hδMinus]
    exact pow_four_le_four_mul_sq_of_sq_le (by nlinarith [hsqMinus, (hν_bounds (x - δMinus)).2])
  have hrem : U4 * (|(1 / 2 : ℝ)| * |δPlus| ^ 4 + |(1 / 2 : ℝ)| * |δMinus| ^ 4) / 24 ≤
      U4 * νMax ^ 2 / 6 * dt ^ 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc
      U4 * (1 / 2 * |δPlus| ^ 4 + 1 / 2 * |δMinus| ^ 4) / 24
          ≤ U4 * (1 / 2 * (4 * (νMax * dt) ^ 2) + 1 / 2 * (4 * (νMax * dt) ^ 2)) / 24 := by gcongr
      _ = U4 * νMax ^ 2 / 6 * dt ^ 2 := by ring
  let T3 := (1 / 2 + 1 / 2 : ℝ) * u x + (1 / 2 * δPlus - 1 / 2 * δMinus) * deriv u x +
    1 / 2 * (1 / 2 * δPlus ^ 2 + 1 / 2 * δMinus ^ 2) * iteratedDeriv 2 u x +
    1 / 6 * (1 / 2 * δPlus ^ 3 - 1 / 2 * δMinus ^ 3) * iteratedDeriv 3 u x
  have hsplit : weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - u x -
        dt * (ν x * iteratedDeriv 2 u x + deriv ν x * deriv u x) =
      (weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - T3) +
        ((1 / 2 * (δPlus - δMinus) - dt * deriv ν x) * deriv u x +
          ((1 / 4 * (δPlus ^ 2 + δMinus ^ 2) - dt * ν x) * iteratedDeriv 2 u x +
            (1 / 12 * (δPlus ^ 3 - δMinus ^ 3)) * iteratedDeriv 3 u x)) := by dsimp only [T3]; ring
  rw [hsplit]
  have htri :
      |(weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - T3) +
          ((1 / 2 * (δPlus - δMinus) - dt * deriv ν x) * deriv u x +
            ((1 / 4 * (δPlus ^ 2 + δMinus ^ 2) - dt * ν x) * iteratedDeriv 2 u x +
              (1 / 12 * (δPlus ^ 3 - δMinus ^ 3)) * iteratedDeriv 3 u x))| ≤
        |weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - T3| +
          (|1 / 2 * (δPlus - δMinus) - dt * deriv ν x| * |deriv u x| +
            (|1 / 4 * (δPlus ^ 2 + δMinus ^ 2) - dt * ν x| * |iteratedDeriv 2 u x| +
              |1 / 12 * (δPlus ^ 3 - δMinus ^ 3)| * |iteratedDeriv 3 u x|)) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
  calc
    _ ≤ _ := htri
    _ ≤ U4 * νMax ^ 2 / 6 * dt ^ 2 +
          ((M1 * M2 + M3 * νMax / 3) * dt ^ 2 * |deriv u x| +
            ((M1 ^ 2 + M2 * νMax) * dt ^ 2 * |iteratedDeriv 2 u x| +
              M1 * νMax * dt ^ 2 * |iteratedDeriv 3 u x|)) :=
          add_le_add (htay.trans hrem)
            (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (add_le_add (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))))
    _ = ((M1 * M2 + M3 * νMax / 3) * |deriv u x| +
          (M1 ^ 2 + M2 * νMax) * |iteratedDeriv 2 u x| +
          M1 * νMax * |iteratedDeriv 3 u x| + U4 * νMax ^ 2 / 6) * dt ^ 2 := by ring

/-- Preservation of first-order parabolic consistency under `O(dt^2)` displacement approximations
`δPlusApprox`, `δMinusApprox` (such as `k ≥ 3` Picard iterates): adds at most `Cδ * U1 * dt^2`
to the constant of `abs_twoPointAverage_sub_divDiff_le`. -/
theorem abs_twoPointAverage_approx_sub_divDiff_le
    {dt : ℝ} {u ν : ℝ → ℝ} {x δPlus δMinus δPlusApprox δMinusApprox νMax M1 M2 M3 U1 U4 Cδ : ℝ}
    (hdt : 0 ≤ dt) (hδPlus : 0 ≤ δPlus) (hδMinus : 0 ≤ δMinus)
    (hsqPlus : δPlus ^ 2 = 2 * dt * ν (x + δPlus))
    (hsqMinus : δMinus ^ 2 = 2 * dt * ν (x - δMinus))
    (happroxPlus : |δPlusApprox - δPlus| ≤ Cδ * dt ^ 2)
    (happroxMinus : |δMinusApprox - δMinus| ≤ Cδ * dt ^ 2)
    (hu_c4 : ContDiff ℝ 4 u) (hU1 : ∀ y : ℝ, |deriv u y| ≤ U1)
    (hU4 : ∀ y : ℝ, |iteratedDeriv 4 u y| ≤ U4) (hν_c3 : ContDiff ℝ 3 ν)
    (hν_bounds : ∀ y : ℝ, 0 ≤ ν y ∧ ν y ≤ νMax) (hM1 : ∀ y : ℝ, |deriv ν y| ≤ M1)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 ν y| ≤ M2) (hM3 : ∀ y : ℝ, |iteratedDeriv 3 ν y| ≤ M3) :
    |weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlusApprox δMinusApprox - u x -
        dt * (ν x * iteratedDeriv 2 u x + deriv ν x * deriv u x)| ≤
      ((M1 * M2 + M3 * νMax / 3) * |deriv u x| +
        (M1 ^ 2 + M2 * νMax) * |iteratedDeriv 2 u x| +
        M1 * νMax * |iteratedDeriv 3 u x| + U4 * νMax ^ 2 / 6 + Cδ * U1) * dt ^ 2 := by
  have hU1_nonneg : 0 ≤ U1 := (abs_nonneg _).trans (hU1 x)
  have hu_diff : Differentiable ℝ u := hu_c4.differentiable (by norm_num)
  have hexact := abs_twoPointAverage_sub_divDiff_le
    hdt hδPlus hδMinus hsqPlus hsqMinus hu_c4 hU4 hν_c3 hν_bounds hM1 hM2 hM3
  have hlipPlus := abs_sub_le_of_abs_deriv_le hu_diff hU1 (x + δPlusApprox) (x + δPlus)
  have hlipMinus := abs_sub_le_of_abs_deriv_le hu_diff hU1 (x - δMinusApprox) (x - δMinus)
  rw [show x + δPlusApprox - (x + δPlus) = δPlusApprox - δPlus by ring] at hlipPlus
  rw [show x - δMinusApprox - (x - δMinus) = -(δMinusApprox - δMinus) by ring, abs_neg]
    at hlipMinus
  have hpert :
      |weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlusApprox δMinusApprox -
        weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus| ≤ Cδ * U1 * dt ^ 2 := by
    rw [weightedTwoPointCombination_apply, weightedTwoPointCombination_apply,
      show 1 / 2 * u (x + δPlusApprox) + 1 / 2 * u (x - δMinusApprox) -
          (1 / 2 * u (x + δPlus) + 1 / 2 * u (x - δMinus)) =
        1 / 2 * (u (x + δPlusApprox) - u (x + δPlus)) +
          1 / 2 * (u (x - δMinusApprox) - u (x - δMinus)) by ring]
    calc
      |1 / 2 * (u (x + δPlusApprox) - u (x + δPlus)) +
          1 / 2 * (u (x - δMinusApprox) - u (x - δMinus))|
          ≤ 1 / 2 * |u (x + δPlusApprox) - u (x + δPlus)| +
            1 / 2 * |u (x - δMinusApprox) - u (x - δMinus)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 / 2 * (U1 * (Cδ * dt ^ 2)) + 1 / 2 * (U1 * (Cδ * dt ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hlipPlus.trans
              (mul_le_mul_of_nonneg_left happroxPlus hU1_nonneg)) (by norm_num))
              (mul_le_mul_of_nonneg_left (hlipMinus.trans
                (mul_le_mul_of_nonneg_left happroxMinus hU1_nonneg)) (by norm_num))
      _ = Cδ * U1 * dt ^ 2 := by ring
  rw [show weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlusApprox δMinusApprox - u x -
        dt * (ν x * iteratedDeriv 2 u x + deriv ν x * deriv u x) =
      (weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlusApprox δMinusApprox -
        weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus) +
      (weightedTwoPointCombination (1 / 2) (1 / 2) u x δPlus δMinus - u x -
        dt * (ν x * iteratedDeriv 2 u x + deriv ν x * deriv u x)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hpert hexact)).trans_eq (by ring)

end TwoPointConsistency

end NumericalAnalysis

end
