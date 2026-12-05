module

public import PaperLib.Optimization.TrustRegion.Composite.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exact $\ell_1$ Penalization, Active-Count Equality, and Linearized Sharp Growth

Connection between smooth constrained nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ (`Optimization.NonlinearProgram`) and the
exact $\ell_1$-penalized composite objective `exactPenaltyPsi c ∘ exactPenaltyG P`:

- **Exact $\ell_1$ composite decomposition (`exactPenaltyG`, `exactPenaltyPsi`)**: agrees pointwise
  with `Optimization.l1Merit P.obj P.eqCon (fun j x ↦ -P.ineqCon j x) c`, coincides with
  `P.obj` on `P.feasibleSet`, and for `0 ≤ c` makes `exactPenaltyPsi c` convex and globally
  Lipschitz on the finite-index product codomain (for arbitrary real normed spaces `E`).
- **LICQ active-constraint counting and lower bound**: in finite dimension, `P.HasLICQ x` implies
  `Fintype.card ιEq + Set.ncard (P.activeSet x) ≤ Module.finrank ℝ E`; when the reverse inequality
  also holds, equality holds and the active derivative operator is a linear isomorphism yielding a
  uniform bound `m * ‖d‖ ≤ ∑ i, |D h_i x d| + ∑ j ∈ active, |D g_j x d|`.
- **Linearized sharp growth and sharp minima from KKT + LICQ + strict complementarity + full
  active count**: derives `PaperLib.CompositeTrustRegion.HasLinearizedGrowth` and
  `PaperLib.CompositeTrustRegion.HasSharpMinOn` for the exact $\ell_1$-penalized composite problem
  whenever penalty parameter `c > 0` exceeds `|μ i|` and `lam j`.
- **Han–Mangasarian exact penalty equivalence (Banach spaces)**: `IsLocalMin` of
  `exactPenaltyPsi c ∘ exactPenaltyG P` at a feasible point implies
  `IsLocalMinOn P.obj P.feasibleSet`, and conversely under strict differentiability, `HasLICQ`,
  unique KKT multipliers `(μ, lam)`, and `|μ i| < c`, `lam j < c`, any local minimizer on
  `P.feasibleSet` is a local minimizer of the exact $\ell_1$ penalty function.

## Main definitions

- `PaperLib.CompositeTrustRegion.exactPenaltyG`: smooth inner mapping
  `z ↦ (P.obj z, (P.eqCon · z), (P.ineqCon · z))`.
- `PaperLib.CompositeTrustRegion.exactPenaltyPsi`: outer convex exact $\ell_1$ penalty map.

## Main results

- `PaperLib.CompositeTrustRegion.exactPenaltyPsi_comp_exactPenaltyG`,
  `PaperLib.CompositeTrustRegion.exactPenaltyPsi_eq_obj_of_isFeasible`,
  `PaperLib.CompositeTrustRegion.exactPenaltyPsi_ge_obj`,
  `PaperLib.CompositeTrustRegion.convexOn_exactPenaltyPsi`,
  `PaperLib.CompositeTrustRegion.lipschitzWith_exactPenaltyPsi`,
  `PaperLib.CompositeTrustRegion.isLocallyLipschitzAt_exactPenaltyPsi`,
  `PaperLib.CompositeTrustRegion.hasFDerivAt_exactPenaltyG`,
  `PaperLib.CompositeTrustRegion.hasStrictFDerivAt_exactPenaltyG`,
  `PaperLib.CompositeTrustRegion.fderiv_exactPenaltyG`.
- `PaperLib.CompositeTrustRegion.card_eq_add_ncard_activeSet_le_finrank`,
  `PaperLib.CompositeTrustRegion.card_eq_add_ncard_activeSet_eq_finrank`,
  `PaperLib.CompositeTrustRegion.exists_pos_le_sum_abs_active_fderiv_of_hasLICQ`.
- `PaperLib.CompositeTrustRegion.hasLinearizedGrowth_exactPenalty_of_isKKTPoint`,
  `PaperLib.CompositeTrustRegion.hasSharpMinOn_exactPenalty_of_isKKTPoint`,
  `PaperLib.CompositeTrustRegion.hasSharpMinOn_l1Merit_of_isKKTPoint`.
- `PaperLib.CompositeTrustRegion.isLocalMinOn_of_isLocalMin_exactPenalty`,
  `PaperLib.CompositeTrustRegion.isLocalMin_exactPenalty_of_isLocalMinOn_hasLICQ`,
  `PaperLib.CompositeTrustRegion.isLocalMin_exactPenalty_of_isLocalMinOn_unique_kkt`.
- `PaperLib.CompositeTrustRegion.exists_exactPenalty_linearizedGrowth_fin2`,
  `PaperLib.CompositeTrustRegion.exists_not_hasLinearizedGrowth_deficit_active_fin2`,
  `PaperLib.CompositeTrustRegion.exists_exactPenalty_threshold_sharpness_real`.

## References

- S.-P. Han and O. L. Mangasarian, *Exact penalty functions in nonlinear programming*,
  Mathematical Programming 17 (1979), DOI: 10.1007/bf01588250.
- J. V. Burke, *Descent methods for composite nondifferentiable optimization problems*,
  Mathematical Programming 33 (1985), DOI: 10.1007/bf01584377.
- J. V. Burke, *An Exact Penalization Viewpoint of Constrained Optimization*,
  SIAM Journal on Control and Optimization 29 (1991), DOI: 10.1137/0329054.
- A. R. Conn, N. I. M. Gould, and P. L. Toint, *Trust Region Methods*, SIAM (2000),
  DOI: 10.1137/1.9780898719857.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer (2006),
  DOI: 10.1007/978-0-387-40065-5.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators NNReal

namespace PaperLib.CompositeTrustRegion

/-! ### Exact $\ell_1$ composite decomposition -/

section Decomposition

variable {E ιEq ιIneq : Type*}

/-- Smooth inner mapping `z ↦ (P.obj z, (P.eqCon · z), (P.ineqCon · z))` for exact $\ell_1$
penalization of `P : NonlinearProgram E ιEq ιIneq`. -/
@[expose] def exactPenaltyG (P : NonlinearProgram E ιEq ιIneq) (z : E) :
    ℝ × (ιEq → ℝ) × (ιIneq → ℝ) :=
  (P.obj z, fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z)

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.exactPenaltyG`. -/
theorem exactPenaltyG_def (P : NonlinearProgram E ιEq ιIneq) (z : E) :
    exactPenaltyG P z = (P.obj z, fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z) := rfl

@[simp, grind =]
lemma exactPenaltyG_apply (P : NonlinearProgram E ιEq ιIneq) (z : E) :
    exactPenaltyG P z = (P.obj z, fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z) := rfl

section Psi

variable [Fintype ιEq] [Fintype ιIneq]

/-- Outer convex exact $\ell_1$ penalty map
`(y₀, yEq, yIneq) ↦ y₀ + c * (∑ i, |yEq i| + ∑ j, max (-yIneq j) 0)`. -/
@[expose] def exactPenaltyPsi (c : ℝ) (y : ℝ × (ιEq → ℝ) × (ιIneq → ℝ)) : ℝ :=
  y.1 + c * ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0)

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.exactPenaltyPsi`. -/
theorem exactPenaltyPsi_def (c : ℝ) (y : ℝ × (ιEq → ℝ) × (ιIneq → ℝ)) :
    exactPenaltyPsi (ιEq := ιEq) (ιIneq := ιIneq) c y =
      y.1 + c * ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0) := rfl

@[simp, grind =]
lemma exactPenaltyPsi_apply (c : ℝ) (y : ℝ × (ιEq → ℝ) × (ιIneq → ℝ)) :
    exactPenaltyPsi (ιEq := ιEq) (ιIneq := ιIneq) c y =
      y.1 + c * ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0) := rfl

/-- Composition `exactPenaltyPsi c ∘ exactPenaltyG P` recovers `Optimization.l1Merit` with
inequality sign convention `c_j(x) = -P.ineqCon j x`. -/
theorem exactPenaltyPsi_comp_exactPenaltyG (P : NonlinearProgram E ιEq ιIneq) (c : ℝ) (z : E) :
    exactPenaltyPsi c (exactPenaltyG P z) =
      l1Merit P.obj P.eqCon (fun j x ↦ -P.ineqCon j x) c z := by
  rw [exactPenaltyPsi_apply, exactPenaltyG_apply, l1Merit_apply, l1Violation_apply]

/-- At any feasible point of `P`, the exact $\ell_1$ penalty objective equals `P.obj`. -/
theorem exactPenaltyPsi_eq_obj_of_isFeasible {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) (c : ℝ) :
    exactPenaltyPsi c (exactPenaltyG P x) = P.obj x := by
  rw [exactPenaltyPsi_comp_exactPenaltyG]
  exact l1Merit_eq_obj_of_feasible P.obj c (fun i ↦ ((P.isFeasible_iff x).1 hx).1 i)
    fun j ↦ neg_nonpos.2 (((P.isFeasible_iff x).1 hx).2 j)

/-- For nonnegative penalty `c ≥ 0`, `P.obj x ≤ exactPenaltyPsi c (exactPenaltyG P x)` holds
everywhere. -/
theorem exactPenaltyPsi_ge_obj (P : NonlinearProgram E ιEq ιIneq) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    P.obj x ≤ exactPenaltyPsi c (exactPenaltyG P x) := by
  rw [exactPenaltyPsi_comp_exactPenaltyG, l1Merit_apply]
  exact le_add_of_nonneg_right (mul_nonneg hc (l1Violation_nonneg _ _ x))

/-- For `c ≥ 0`, `exactPenaltyPsi c` is convex on `Set.univ`. -/
theorem convexOn_exactPenaltyPsi {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (exactPenaltyPsi (ιEq := ιEq) (ιIneq := ιIneq) c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [exactPenaltyPsi_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  have h1 : ∀ i, |a * x.2.1 i + b * y.2.1 i| ≤ a * |x.2.1 i| + b * |y.2.1 i| := fun i ↦ by
    calc |a * x.2.1 i + b * y.2.1 i|
        ≤ |a * x.2.1 i| + |b * y.2.1 i| := abs_add_le _ _
      _ = a * |x.2.1 i| + b * |y.2.1 i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : ∀ j, max (-(a * x.2.2 j + b * y.2.2 j)) 0 ≤
      a * max (-x.2.2 j) 0 + b * max (-y.2.2 j) 0 := fun j ↦ by
    have hnn : 0 ≤ a * max (-x.2.2 j) 0 + b * max (-y.2.2 j) 0 :=
      add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    have hx_le : -x.2.2 j ≤ max (-x.2.2 j) 0 := le_max_left _ _
    have hy_le : -y.2.2 j ≤ max (-y.2.2 j) 0 := le_max_left _ _
    refine max_le ?_ hnn
    calc -(a * x.2.2 j + b * y.2.2 j)
        = a * (-x.2.2 j) + b * (-y.2.2 j) := by ring
      _ ≤ a * max (-x.2.2 j) 0 + b * max (-y.2.2 j) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
  have hsum1 : ∑ i, |a * x.2.1 i + b * y.2.1 i| ≤
      a * (∑ i, |x.2.1 i|) + b * (∑ i, |y.2.1 i|) := by
    calc ∑ i, |a * x.2.1 i + b * y.2.1 i|
        ≤ ∑ i, (a * |x.2.1 i| + b * |y.2.1 i|) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = a * (∑ i, |x.2.1 i|) + b * (∑ i, |y.2.1 i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum2 : ∑ j, max (-(a * x.2.2 j + b * y.2.2 j)) 0 ≤
      a * (∑ j, max (-x.2.2 j) 0) + b * (∑ j, max (-y.2.2 j) 0) := by
    calc ∑ j, max (-(a * x.2.2 j + b * y.2.2 j)) 0
        ≤ ∑ j, (a * max (-x.2.2 j) 0 + b * max (-y.2.2 j) 0) := Finset.sum_le_sum fun j _ ↦ h2 j
      _ = a * (∑ j, max (-x.2.2 j) 0) + b * (∑ j, max (-y.2.2 j) 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpen := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hc
  linarith

/-- For `c ≥ 0`, `exactPenaltyPsi c` is globally Lipschitz with constant
`1 + c * (Fintype.card ιEq + Fintype.card ιIneq)`. -/
theorem lipschitzWith_exactPenaltyPsi {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith (NNReal.mk (1 + c * ((Fintype.card ιEq : ℝ) + (Fintype.card ιIneq : ℝ)))
        (by positivity))
      (exactPenaltyPsi (ιEq := ιEq) (ιIneq := ιIneq) c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, exactPenaltyPsi_apply, exactPenaltyPsi_apply, dist_eq_norm]
  have h0 : |x.1 - y.1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (x - y)
  have h1 : |((∑ i : ιEq, |x.2.1 i|) - ∑ i : ιEq, |y.2.1 i|)| ≤
      (Fintype.card ιEq : ℝ) * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : ιEq, (|x.2.1 i| - |y.2.1 i|)|
        ≤ ∑ i : ιEq, |(|x.2.1 i| - |y.2.1 i|)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ιEq, |x.2.1 i - y.2.1 i| :=
          Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ ∑ _i : ιEq, ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖(x.2.1 - y.2.1) i‖ ≤ ‖x.2.1 - y.2.1‖ := norm_le_pi_norm (x.2.1 - y.2.1) i
          have h21 : ‖x.2.1 - y.2.1‖ ≤ ‖x.2 - y.2‖ := norm_fst_le (x.2 - y.2)
          have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
          simpa [Real.norm_eq_abs] using hi.trans (h21.trans h2)
      _ = (Fintype.card ιEq : ℝ) * ‖x - y‖ := by simp
  have h2 : |((∑ j : ιIneq, max (-x.2.2 j) 0) - ∑ j : ιIneq, max (-y.2.2 j) 0)| ≤
      (Fintype.card ιIneq : ℝ) * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    have hmax : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := fun u v ↦ by
      rw [abs_le]
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
        constructor <;> linarith [max_eq_left hu, max_eq_right hu,
          max_eq_left hv, max_eq_right hv, le_abs_self (u - v), neg_le_abs (u - v)]
    calc |∑ j : ιIneq, (max (-x.2.2 j) 0 - max (-y.2.2 j) 0)|
        ≤ ∑ j : ιIneq, |max (-x.2.2 j) 0 - max (-y.2.2 j) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ιIneq, |(-x.2.2 j) - (-y.2.2 j)| :=
          Finset.sum_le_sum fun j _ ↦ hmax _ _
      _ ≤ ∑ _j : ιIneq, ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
          have hj : ‖(x.2.2 - y.2.2) j‖ ≤ ‖x.2.2 - y.2.2‖ := norm_le_pi_norm (x.2.2 - y.2.2) j
          have h22 : ‖x.2.2 - y.2.2‖ ≤ ‖x.2 - y.2‖ := norm_snd_le (x.2 - y.2)
          have h2' : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
          have heq : |(-x.2.2 j) - (-y.2.2 j)| = |x.2.2 j - y.2.2 j| := by
            rw [← abs_neg]; ring_nf
          rw [heq]
          simpa [Real.norm_eq_abs] using hj.trans (h22.trans h2')
      _ = (Fintype.card ιIneq : ℝ) * ‖x - y‖ := by simp
  have hpen : |c * (((∑ i, |x.2.1 i|) + ∑ j, max (-x.2.2 j) 0) -
      ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0))| ≤
      c * ((Fintype.card ιEq : ℝ) + (Fintype.card ιIneq : ℝ)) * ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg hc]
    calc c * |((∑ i, |x.2.1 i|) + ∑ j, max (-x.2.2 j) 0) -
            ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0)|
        = c * |((∑ i, |x.2.1 i|) - ∑ i, |y.2.1 i|) +
            ((∑ j, max (-x.2.2 j) 0) - ∑ j, max (-y.2.2 j) 0)| := by congr 2; ring
      _ ≤ c * (|((∑ i, |x.2.1 i|) - ∑ i, |y.2.1 i|)| +
            |((∑ j, max (-x.2.2 j) 0) - ∑ j, max (-y.2.2 j) 0)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
      _ ≤ c * ((Fintype.card ιEq : ℝ) * ‖x - y‖ + (Fintype.card ιIneq : ℝ) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
      _ = c * ((Fintype.card ιEq : ℝ) + (Fintype.card ιIneq : ℝ)) * ‖x - y‖ := by ring
  calc |x.1 + c * ((∑ i, |x.2.1 i|) + ∑ j, max (-x.2.2 j) 0) -
          (y.1 + c * ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0))|
      = |(x.1 - y.1) + c * (((∑ i, |x.2.1 i|) + ∑ j, max (-x.2.2 j) 0) -
          ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0))| := by congr 1; ring
    _ ≤ |x.1 - y.1| + |c * (((∑ i, |x.2.1 i|) + ∑ j, max (-x.2.2 j) 0) -
          ((∑ i, |y.2.1 i|) + ∑ j, max (-y.2.2 j) 0))| := abs_add_le _ _
    _ ≤ ‖x - y‖ + c * ((Fintype.card ιEq : ℝ) + (Fintype.card ιIneq : ℝ)) * ‖x - y‖ :=
          add_le_add h0 hpen
    _ = (1 + c * ((Fintype.card ιEq : ℝ) + (Fintype.card ιIneq : ℝ))) * ‖x - y‖ := by ring

/-- For `c ≥ 0`, `exactPenaltyPsi c` is locally Lipschitz at every point `y`. -/
theorem isLocallyLipschitzAt_exactPenaltyPsi {c : ℝ} (hc : 0 ≤ c)
    (y : ℝ × (ιEq → ℝ) × (ιIneq → ℝ)) :
    VariationalAnalysis.IsLocallyLipschitzAt (exactPenaltyPsi (ιEq := ιEq) (ιIneq := ιIneq) c) y :=
  VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    (lipschitzWith_exactPenaltyPsi hc).locallyLipschitz y

end Psi

section ExactPenaltyDeriv

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Finite ιEq] [Finite ιIneq]

/-- Fréchet derivative of `exactPenaltyG P` at `x`. -/
theorem hasFDerivAt_exactPenaltyG (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x) :
    HasFDerivAt (exactPenaltyG P)
      (f'.prod ((ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g'))) x := by
  have : Fintype ιEq := Fintype.ofFinite ιEq
  have : Fintype ιIneq := Fintype.ofFinite ιIneq
  change HasFDerivAt (fun z ↦ (P.obj z, fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z)) _ x
  have hcon : HasFDerivAt (fun z ↦ (fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z))
      ((ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g')) x :=
    ((hasFDerivAt_pi (φ := P.eqCon)).2 hEq).prodMk ((hasFDerivAt_pi (φ := P.ineqCon)).2 hIneq)
  exact hf.prodMk hcon

/-- Strict Fréchet derivative of `exactPenaltyG P` at `x`. -/
theorem hasStrictFDerivAt_exactPenaltyG (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasStrictFDerivAt P.obj f' x) (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (g' j) x) :
    HasStrictFDerivAt (exactPenaltyG P)
      (f'.prod ((ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g'))) x := by
  have : Fintype ιEq := Fintype.ofFinite ιEq
  have : Fintype ιIneq := Fintype.ofFinite ιIneq
  change HasStrictFDerivAt (fun z ↦ (P.obj z, fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z)) _ x
  have hcon : HasStrictFDerivAt (fun z ↦ (fun i ↦ P.eqCon i z, fun j ↦ P.ineqCon j z))
      ((ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g')) x :=
    ((hasStrictFDerivAt_pi (φ := P.eqCon)).2 hEq).prodMk
      ((hasStrictFDerivAt_pi (φ := P.ineqCon)).2 hIneq)
  exact hf.prodMk hcon

/-- Evaluation of `fderiv ℝ (exactPenaltyG P) x d` when `P.obj`, `P.eqCon`, and `P.ineqCon` are
differentiable at `x`. -/
theorem fderiv_exactPenaltyG (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hf : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (d : E) :
    fderiv ℝ (exactPenaltyG P) x d =
      (fderiv ℝ P.obj x d, fun i ↦ fderiv ℝ (P.eqCon i) x d,
        fun j ↦ fderiv ℝ (P.ineqCon j) x d) := by
  rw [(hasFDerivAt_exactPenaltyG P hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv]
  rfl

end ExactPenaltyDeriv

end Decomposition

/-! ### LICQ active-constraint counting and linearized sharp growth -/

section ActiveCountingAndGrowth

private def activeSetEquivSubtype {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (x : E) : {j : ιIneq // P.ineqCon j x = 0} ≃ ↥(P.activeSet x) :=
  Equiv.subtypeEquivRight fun _ ↦ (P.mem_activeSet_iff).symm

section ActiveCountingCard

private lemma card_sum_active_eq {E ιEq ιIneq : Type*} [Fintype ιEq]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) [Fintype {j : ιIneq // P.ineqCon j x = 0}] :
    Fintype.card (ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0}) =
      Fintype.card ιEq + Set.ncard (P.activeSet x) := by
  rw [Fintype.card_sum, ← Nat.card_coe_set_eq (P.activeSet x),
    ← Nat.card_eq_fintype_card (α := {j : ιIneq // P.ineqCon j x = 0}),
    Nat.card_congr (activeSetEquivSubtype P x)]

end ActiveCountingCard

section ActiveCounting

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ιEq] [Finite ιIneq]

private noncomputable def activeDerivMap (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    E →L[ℝ] (ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
    (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x))

/-- Under `HasLICQ` in finite dimension, the total count of equality constraints and active
inequality constraints cannot exceed `Module.finrank ℝ E`. -/
theorem card_eq_add_ncard_activeSet_le_finrank (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (hlicq : P.HasLICQ x) :
    Fintype.card ιEq + Set.ncard (P.activeSet x) ≤ Module.finrank ℝ E := by
  classical
  have : Fintype {j : ιIneq // P.ineqCon j x = 0} := Fintype.ofFinite _
  have hsurj : Function.Surjective (activeDerivMap P x).toLinearMap :=
    LinearMap.range_eq_top.1 ((P.hasLICQ_iff_range_eq_top x).1 hlicq)
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card, card_sum_active_eq P x] at hle
  exact hle

/-- If `P.HasLICQ x` holds and `Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x)`,
then equality holds: `Fintype.card ιEq + Set.ncard (P.activeSet x) = Module.finrank ℝ E`. -/
theorem card_eq_add_ncard_activeSet_eq_finrank (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (hlicq : P.HasLICQ x)
    (hge : Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x)) :
    Fintype.card ιEq + Set.ncard (P.activeSet x) = Module.finrank ℝ E :=
  le_antisymm (card_eq_add_ncard_activeSet_le_finrank P x hlicq) hge

end ActiveCounting

section ActiveGrowth

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ιEq] [Fintype ιIneq]

/-- Under `HasLICQ` and full active count (`dim E ≤ |ιEq| + |A(x)|`) in finite dimension, the
active constraint derivative map is a bijection and bounds `m * ‖d‖` by the $\ell_1$ norm of active
linearized constraint residuals (`m > 0`). -/
theorem exists_pos_le_sum_abs_active_fderiv_of_hasLICQ
    (P : NonlinearProgram E ιEq ιIneq) (x : E)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x] (hlicq : P.HasLICQ x)
    (hge : Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x)) :
    ∃ m > 0, ∀ d : E,
      m * ‖d‖ ≤ (∑ i : ιEq, |fderiv ℝ (P.eqCon i) x d|) +
        ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x),
          |fderiv ℝ (P.ineqCon j) x d| := by
  classical
  have : Fintype {j : ιIneq // P.ineqCon j x = 0} := Fintype.ofFinite _
  let T := activeDerivMap P x
  have hsurj : Function.Surjective T.toLinearMap :=
    LinearMap.range_eq_top.1 ((P.hasLICQ_iff_range_eq_top x).1 hlicq)
  have hfin : Module.finrank ℝ E =
      Module.finrank ℝ (ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, card_sum_active_eq P x]
    exact (card_eq_add_ncard_activeSet_eq_finrank P x hlicq hge).symm
  have hinj : Function.Injective T.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj
  let e : E ≃ₗ[ℝ] (ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝ) :=
    LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let Linv : (ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ℝ) →L[ℝ] E :=
    e.symm.toLinearMap.toContinuousLinearMap
  let m : ℝ := 1 / (‖Linv‖ + 1)
  refine ⟨m, by positivity, fun d ↦ ?_⟩
  have hinv_d : Linv (T d) = d := e.symm_apply_apply d
  have hnorm_d : ‖d‖ ≤ (‖Linv‖ + 1) * ‖T d‖ := by
    calc ‖d‖ = ‖Linv (T d)‖ := by rw [hinv_d]
      _ ≤ ‖Linv‖ * ‖T d‖ := Linv.le_opNorm (T d)
      _ ≤ (‖Linv‖ + 1) * ‖T d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hTd_le : ‖T d‖ ≤ (∑ i : ιEq, |fderiv ℝ (P.eqCon i) x d|) +
      ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x),
        |fderiv ℝ (P.ineqCon j) x d| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rintro (i | j)
    · have hi : ‖T d (Sum.inl i)‖ ≤ ∑ i' : ιEq, |fderiv ℝ (P.eqCon i') x d| := by
        simpa [T, activeDerivMap, Real.norm_eq_abs] using Finset.single_le_sum
          (fun i' _ ↦ abs_nonneg (fderiv ℝ (P.eqCon i') x d)) (Finset.mem_univ i)
      exact hi.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have hj_mem : j.1 ∈ Finset.univ.filter (fun j' : ιIneq ↦ j' ∈ P.activeSet x) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.mem_activeSet_iff).2 j.2⟩
      have hj : ‖T d (Sum.inr j)‖ ≤
          ∑ j' ∈ Finset.univ.filter (fun j' : ιIneq ↦ j' ∈ P.activeSet x),
            |fderiv ℝ (P.ineqCon j') x d| := by
        simpa [T, activeDerivMap, Real.norm_eq_abs] using Finset.single_le_sum
          (fun j' _ ↦ abs_nonneg (fderiv ℝ (P.ineqCon j') x d)) hj_mem
      exact hj.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hm_mul : m * ‖d‖ ≤ ‖T d‖ := by
    dsimp [m]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hnorm_d
  exact hm_mul.trans hTd_le

/-- **Exact-penalty linearized sharp growth**: at a differentiable feasible KKT point
`(x, μ, lam)` satisfying LICQ, strict complementarity, full active count
`Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x)`, and penalty bounds
`|μ i| < c` and `lam j < c` (`0 < c`), `(exactPenaltyPsi c, exactPenaltyG P)` has linearized sharp
growth at `x`. -/
theorem hasLinearizedGrowth_exactPenalty_of_isKKTPoint (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hObj : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    (hfull : Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x))
    (c : ℝ) (hc_pos : 0 < c) (hμ_lt : ∀ i, |μ i| < c) (hlam_lt : ∀ j, lam j < c) :
    ∃ γ > 0, HasLinearizedGrowth (exactPenaltyPsi c) (exactPenaltyG P) x γ := by
  classical
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_le_sum_abs_active_fderiv_of_hasLICQ P x hlicq hfull
  let sEq : Finset ℝ := Finset.univ.image fun i : ιEq ↦ c - |μ i|
  let sIneq : Finset ℝ :=
    (Finset.univ.filter fun j : ιIneq ↦ j ∈ P.activeSet x).image
      fun j : ιIneq ↦ min (lam j) (c - lam j)
  let S : Finset ℝ := insert 1 (sEq ∪ sIneq)
  let α : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hα_pos : 0 < α := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.1 hr' with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
        linarith [hμ_lt i]
      · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
        exact lt_min (hstrict.pos (Finset.mem_filter.1 hj).2) (by linarith [hlam_lt j])
  have hα_eq : ∀ i : ιEq, α ≤ c - |μ i| := fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hα_ineq : ∀ j : ιIneq, j ∈ P.activeSet x → α ≤ min (lam j) (c - lam j) := fun j hj ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))))
  refine ⟨α * m, mul_pos hα_pos hm_pos, mul_pos hα_pos hm_pos, fun d ↦ ?_⟩
  have hfeas := (P.isFeasible_iff x).1 ((P.isKKTPoint_iff x μ lam).1 hkkt).1
  have hpsi_x : exactPenaltyPsi c (exactPenaltyG P x) = P.obj x :=
    exactPenaltyPsi_eq_obj_of_isFeasible ((P.isKKTPoint_iff x μ lam).1 hkkt).1 c
  have hstat_d : fderiv ℝ P.obj x d =
      (∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x d) +
        ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x d := by
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L d) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at h0
    linarith
  have hmodel : compLinearModel (exactPenaltyPsi c) (exactPenaltyG P) x d =
      P.obj x + fderiv ℝ P.obj x d +
        c * ((∑ i : ιEq, |fderiv ℝ (P.eqCon i) x d|) +
          ∑ j : ιIneq, max (-(P.ineqCon j x + fderiv ℝ (P.ineqCon j) x d)) 0) := by
    rw [compLinearModel_apply, fderiv_exactPenaltyG P hObj hEq hIneq d, exactPenaltyG_apply]
    simp only [Prod.fst_add, Prod.snd_add, exactPenaltyPsi_apply, Pi.add_apply]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfeas.1 i, zero_add]
  have heq_bd : ∀ i : ιEq,
      α * |fderiv ℝ (P.eqCon i) x d| ≤
        c * |fderiv ℝ (P.eqCon i) x d| + μ i * fderiv ℝ (P.eqCon i) x d := fun i ↦ by
    have hneg : -(|μ i| * |fderiv ℝ (P.eqCon i) x d|) ≤ μ i * fderiv ℝ (P.eqCon i) x d := by
      rw [← abs_mul]
      exact neg_abs_le _
    calc α * |fderiv ℝ (P.eqCon i) x d|
        ≤ (c - |μ i|) * |fderiv ℝ (P.eqCon i) x d| :=
          mul_le_mul_of_nonneg_right (hα_eq i) (abs_nonneg _)
      _ = c * |fderiv ℝ (P.eqCon i) x d| - |μ i| * |fderiv ℝ (P.eqCon i) x d| := by ring
      _ ≤ c * |fderiv ℝ (P.eqCon i) x d| + μ i * fderiv ℝ (P.eqCon i) x d := by linarith
  have hineq_bd : ∀ j : ιIneq,
      (if j ∈ P.activeSet x then α * |fderiv ℝ (P.ineqCon j) x d| else 0) ≤
        c * max (-(P.ineqCon j x + fderiv ℝ (P.ineqCon j) x d)) 0 +
          lam j * fderiv ℝ (P.ineqCon j) x d := fun j ↦ by
    by_cases hj : j ∈ P.activeSet x
    · simp only [hj, ↓reduceIte]
      rw [(P.mem_activeSet_iff).1 hj, zero_add]
      have hαj := hα_ineq j hj
      rcases le_total 0 (fderiv ℝ (P.ineqCon j) x d) with hd | hd
      · have hmax : max (-fderiv ℝ (P.ineqCon j) x d) 0 = 0 := max_eq_right (neg_nonpos.2 hd)
        rw [hmax, mul_zero, zero_add, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (hαj.trans (min_le_left _ _)) hd
      · have hmax : max (-fderiv ℝ (P.ineqCon j) x d) 0 = -fderiv ℝ (P.ineqCon j) x d :=
          max_eq_left (neg_nonneg.2 hd)
        rw [hmax, abs_of_nonpos hd]
        calc α * (-fderiv ℝ (P.ineqCon j) x d)
            ≤ (c - lam j) * (-fderiv ℝ (P.ineqCon j) x d) :=
              mul_le_mul_of_nonneg_right (hαj.trans (min_le_right _ _)) (neg_nonneg.2 hd)
          _ = c * (-fderiv ℝ (P.ineqCon j) x d) + lam j * fderiv ℝ (P.ineqCon j) x d := by ring
    · simp only [hj, ↓reduceIte]
      rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul, add_zero]
      exact mul_nonneg hc_pos.le (le_max_right _ _)
  have hsum_eq : α * (∑ i : ιEq, |fderiv ℝ (P.eqCon i) x d|) ≤
      c * (∑ i : ιEq, |fderiv ℝ (P.eqCon i) x d|) +
        ∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x d := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ heq_bd i
  have hsum_ineq : α * (∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x),
        |fderiv ℝ (P.ineqCon j) x d|) ≤
      c * (∑ j : ιIneq, max (-(P.ineqCon j x + fderiv ℝ (P.ineqCon j) x d)) 0) +
        ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x d := by
    have hfilt : α * (∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x),
          |fderiv ℝ (P.ineqCon j) x d|) =
        ∑ j : ιIneq, if j ∈ P.activeSet x then α * |fderiv ℝ (P.ineqCon j) x d| else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hfilt, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hineq_bd j
  have htot := add_le_add hsum_eq hsum_ineq
  have hm_bd := mul_le_mul_of_nonneg_left (hm d) hα_pos.le
  rw [hpsi_x, hmodel, hstat_d]
  linarith [htot, hm_bd]

/-- **Local sharp minimum of the exact $\ell_1$ penalty**: under the assumptions of
`hasLinearizedGrowth_exactPenalty_of_isKKTPoint`, `exactPenaltyPsi c ∘ exactPenaltyG P` has a local
sharp minimum at `x`. -/
theorem hasSharpMinOn_exactPenalty_of_isKKTPoint (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hObj : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    (hfull : Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x))
    (c : ℝ) (hc_pos : 0 < c) (hμ_lt : ∀ i, |μ i| < c) (hlam_lt : ∀ j, lam j < c) :
    ∃ β δ, HasSharpMinOn (fun z ↦ exactPenaltyPsi c (exactPenaltyG P z)) x β δ := by
  obtain ⟨γ, -, hgrow⟩ := hasLinearizedGrowth_exactPenalty_of_isKKTPoint P hObj hEq hIneq
    hlicq hkkt hstrict hfull c hc_pos hμ_lt hlam_lt
  have hG : HasFDerivAt (exactPenaltyG P) (fderiv ℝ (exactPenaltyG P) x) x := by
    have h := hasFDerivAt_exactPenaltyG P hObj.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
      (fun j ↦ (hIneq j).hasFDerivAt)
    exact h.fderiv ▸ h
  obtain ⟨δ, -, hsharp⟩ := hasSharpMinOn_of_hasLinearizedGrowth hgrow hG
    (isLocallyLipschitzAt_exactPenaltyPsi hc_pos.le _)
  exact ⟨γ / 2, δ, hsharp⟩

/-- Equivalent `Optimization.l1Merit` phrasing of `hasSharpMinOn_exactPenalty_of_isKKTPoint`. -/
theorem hasSharpMinOn_l1Merit_of_isKKTPoint (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hObj : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam)
    (hfull : Module.finrank ℝ E ≤ Fintype.card ιEq + Set.ncard (P.activeSet x))
    (c : ℝ) (hc_pos : 0 < c) (hμ_lt : ∀ i, |μ i| < c) (hlam_lt : ∀ j, lam j < c) :
    ∃ β δ, HasSharpMinOn (l1Merit P.obj P.eqCon (fun j z ↦ -P.ineqCon j z) c) x β δ := by
  obtain ⟨β, δ, hsharp⟩ := hasSharpMinOn_exactPenalty_of_isKKTPoint P hObj hEq hIneq hlicq hkkt
    hstrict hfull c hc_pos hμ_lt hlam_lt
  have hfun : (fun z ↦ exactPenaltyPsi c (exactPenaltyG P z)) =
      l1Merit P.obj P.eqCon (fun j z ↦ -P.ineqCon j z) c :=
    funext (exactPenaltyPsi_comp_exactPenaltyG P c)
  exact ⟨β, δ, hfun ▸ hsharp⟩

end ActiveGrowth

end ActiveCountingAndGrowth

/-! ### Han–Mangasarian exact penalty equivalence in Banach spaces -/

section HanMangasarian

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- **Han–Mangasarian exact penalty (minimizer-to-feasible direction)**: any feasible local
minimizer of the exact $\ell_1$ penalty objective `exactPenaltyPsi c ∘ exactPenaltyG P` is a local
minimizer of `P.obj` on `P.feasibleSet`. -/
theorem isLocalMinOn_of_isLocalMin_exactPenalty [TopologicalSpace E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {c : ℝ} (hx : P.IsFeasible x)
    (hmin : IsLocalMin (fun z ↦ exactPenaltyPsi c (exactPenaltyG P z)) x) :
    IsLocalMinOn P.obj P.feasibleSet x := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hmin] with z hz hz_feas
  rw [← exactPenaltyPsi_eq_obj_of_isFeasible hx c,
    ← exactPenaltyPsi_eq_obj_of_isFeasible ((P.mem_feasibleSet_iff).1 hz_feas) c]
  exact hz

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Han–Mangasarian exact penalty theorem under LICQ (Banach spaces)**:
if `x` is a local minimizer of `P.obj` on `P.feasibleSet` with strictly Fréchet differentiable
objective and constraints, satisfies `P.HasLICQ x` with KKT multipliers `(μ, lam)`, and
`|μ i| < c`, `lam j < c` (`0 < c`), then `x` is an unconstrained local minimizer of
`exactPenaltyPsi c ∘ exactPenaltyG P`. -/
theorem isLocalMin_exactPenalty_of_isLocalMinOn_hasLICQ (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {c : ℝ}
    (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : HasStrictFDerivAt P.obj (fderiv ℝ P.obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hc_pos : 0 < c) (hμ_lt : ∀ i, |μ i| < c) (hlam_lt : ∀ j, lam j < c) :
    IsLocalMin (fun z ↦ exactPenaltyPsi c (exactPenaltyG P z)) x := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let Φ : E → (ιEq ⊕ A → ℝ) := fun u k ↦
    match k with | Sum.inl i => P.eqCon i u | Sum.inr j => P.ineqCon j.1 u
  let DF : E →L[ℝ] (ιEq ⊕ A → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) (fun j : A ↦ fderiv ℝ (P.ineqCon j.1) x))
  have hΦ : HasStrictFDerivAt Φ DF x :=
    hasStrictFDerivAt_pi.2 fun k ↦ match k with | Sum.inl i => hEq i | Sum.inr j => hIneq j.1
  have hfeas := (P.isFeasible_iff x).1 ((P.isKKTPoint_iff x μ lam).1 hkkt).1
  have hFx : Φ x = 0 := by funext k; cases k with | inl i => exact hfeas.1 i | inr j => exact j.2
  obtain ⟨Pker, hPker⟩ := DF.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] (ιEq ⊕ A → ℝ) × DF.ker := DF.equivProdOfSurjectiveOfIsCompl Pker
    ((P.hasLICQ_iff_range_eq_top x).1 hlicq) (LinearMap.range_eq_of_proj hPker)
    (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → (ιEq ⊕ A → ℝ) × DF.ker := fun u ↦ (Φ u, Pker (u - x))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] (ιEq ⊕ A → ℝ) × DF.ker) x :=
    hΦ.prodMk (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let proj : E → (ιEq ⊕ A → ℝ) := fun z k ↦
    match k with | Sum.inl _ => 0 | Sum.inr j => max (P.ineqCon j.1 z) 0
  let wTarget : E → (ιEq ⊕ A → ℝ) × DF.ker := fun z ↦ (proj z, Pker (z - x))
  let zTilde : E → E := fun z ↦ inv (wTarget z)
  have hproj_cont : ContinuousAt proj x :=
    continuousAt_pi.2 fun k ↦ match k with
      | Sum.inl _ => continuousAt_const
      | Sum.inr j => ((hIneq j.1).continuousAt.max continuousAt_const)
  have hproj_x : proj x = 0 := by
    funext k
    cases k with
    | inl _ => rfl
    | inr j => simp [proj, j.2]
  have hw_tend : Tendsto wTarget (𝓝 x) (𝓝 (prodFun x)) := by
    have hp0 : wTarget x = prodFun x := by simp [wTarget, prodFun, hFx, hproj_x]
    rw [← hp0]
    exact (hproj_cont.prodMk (Pker.continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const))).tendsto
  have hzTilde_tend : Tendsto zTilde (𝓝 x) (𝓝 x) := by
    have hinv_x : hProd.localInverse prodFun L x (prodFun x) = x := hProd.localInverse_apply_image
    have ht : Tendsto (hProd.localInverse prodFun L x) (𝓝 (prodFun x)) (𝓝 x) := by
      have ht0 := hProd.to_localInverse.continuousAt.tendsto
      rwa [hinv_x] at ht0
    exact ht.comp hw_tend
  have hprod_tend : Tendsto prodFun (𝓝 x) (𝓝 (prodFun x)) :=
    hProd.continuousAt.tendsto
  let M : ℝ := ‖(L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E)‖ + 1
  have hM_pos : 0 < M := by positivity
  have hinv_lip : ∀ᶠ z in 𝓝 x, ‖zTilde z - z‖ ≤ M * ‖wTarget z - prodFun z‖ := by
    have hpair : Tendsto (fun z ↦ (wTarget z, prodFun z)) (𝓝 x) (𝓝 (prodFun x, prodFun x)) :=
      hw_tend.prodMk_nhds hprod_tend
    filter_upwards [hProd.eventually_left_inverse,
      hpair.eventually (hProd.to_localInverse.isLittleO.bound zero_lt_one)] with z hleft hlip
    have h1 : ‖inv (wTarget z) - inv (prodFun z) -
        (L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E) (wTarget z - prodFun z)‖ ≤
        1 * ‖wTarget z - prodFun z‖ := hlip
    have hL : ‖(L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E) (wTarget z - prodFun z)‖ ≤
        ‖(L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E)‖ * ‖wTarget z - prodFun z‖ :=
      (L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E).le_opNorm _
    calc ‖zTilde z - z‖
        = ‖inv (wTarget z) - inv (prodFun z)‖ := by dsimp [zTilde, inv]; rw [hleft]
      _ = ‖(inv (wTarget z) - inv (prodFun z) -
            (L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E) (wTarget z - prodFun z)) +
            (L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E) (wTarget z - prodFun z)‖ := by
              congr 1; abel
      _ ≤ 1 * ‖wTarget z - prodFun z‖ +
            ‖(L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E)‖ * ‖wTarget z - prodFun z‖ :=
            (norm_add_le _ _).trans (add_le_add h1 hL)
      _ = M * ‖wTarget z - prodFun z‖ := by dsimp [M]; ring
  have hright_ev : ∀ᶠ z in 𝓝 x, prodFun (zTilde z) = wTarget z :=
    hw_tend.eventually hProd.eventually_right_inverse
  have hinact_ev : ∀ᶠ z in 𝓝 x, ∀ j : ιIneq, j ∉ P.activeSet x → 0 ≤ P.ineqCon j (zTilde z) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hpos := ((P.isKKTPoint_iff x μ lam).1 hkkt).1.ineqCon_pos_of_not_mem_activeSet hj
        have htend := (hIneq j).continuousAt.tendsto.comp hzTilde_tend
        filter_upwards [htend.eventually (Ioi_mem_nhds hpos)] with z hz_pos _ using hz_pos.le
  have hfeas_ev : ∀ᶠ z in 𝓝 x, zTilde z ∈ P.feasibleSet := by
    filter_upwards [hright_ev, hinact_ev] with z hrt hin
    refine (P.mem_feasibleSet_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · exact congr_fun (congr_arg Prod.fst hrt) (Sum.inl i)
    · by_cases hj : j ∈ P.activeSet x
      · have heq := congr_fun (congr_arg Prod.fst hrt) (Sum.inr ⟨j, (P.mem_activeSet_iff).1 hj⟩)
        dsimp [prodFun, Φ, wTarget, proj] at heq
        rw [heq]
        exact le_max_right _ _
      · exact hin j hj
  have hobj_ev : ∀ᶠ z in 𝓝 x, P.obj x ≤ P.obj (zTilde z) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    filter_upwards [hzTilde_tend.eventually hmin, hfeas_ev] with z hz hz_f using hz hz_f
  let sEq : Finset ℝ := Finset.univ.image fun i : ιEq ↦ c - |μ i|
  let sIneq : Finset ℝ := Finset.univ.image fun j : ιIneq ↦ c - lam j
  let S : Finset ℝ := insert 1 (sEq ∪ sIneq)
  let α : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hα_pos : 0 < α := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.1 hr' with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; linarith [hμ_lt i]
      · rcases Finset.mem_image.1 h2 with ⟨j, _, rfl⟩; linarith [hlam_lt j]
  have hα_eq : ∀ i, α ≤ c - |μ i| := fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hα_ineq : ∀ j, α ≤ c - lam j := fun j ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let Lag : E → ℝ := fun u ↦ P.lagrangian u μ lam
  have hLag : HasStrictFDerivAt Lag (0 : StrongDual ℝ E) x := by
    have hst := hkkt.stationarity
    have hstr : HasStrictFDerivAt Lag
        (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) x :=
      (hObj.fun_sub (HasStrictFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (μ i))).fun_sub
        (HasStrictFDerivAt.fun_sum fun j _ ↦ (hIneq j).const_mul (lam j))
    simpa [Lag, hst] using hstr
  have hLag_ev : ∀ᶠ z in 𝓝 x, |Lag z - Lag (zTilde z)| ≤ (α / (2 * M)) * ‖z - zTilde z‖ := by
    have hpair : Tendsto (fun z ↦ (z, zTilde z)) (𝓝 x) (𝓝 (x, x)) :=
      tendsto_id.prodMk_nhds hzTilde_tend
    filter_upwards [hpair.eventually (hLag.isLittleO.bound (by positivity : 0 < α / (2 * M)))]
      with z hz
    simpa using hz
  filter_upwards [hinv_lip, hright_ev, hobj_ev, hLag_ev] with z hlip_z hrt_z hobj_z hlag_z
  let V : ℝ := (∑ i : ιEq, |P.eqCon i z|) + ∑ j : A, max (-P.ineqCon j.1 z) 0
  have hV_nn : 0 ≤ V :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hw_norm : ‖wTarget z - prodFun z‖ ≤ V := by
    have heq_snd : (wTarget z - prodFun z).2 = 0 := by
      simp [wTarget, prodFun, sub_self]
    have heq_fst : ‖(wTarget z - prodFun z).1‖ ≤ V := by
      rw [pi_norm_le_iff_of_nonneg hV_nn]
      rintro (i | j)
      · have hi : |0 - P.eqCon i z| ≤ ∑ i' : ιEq, |P.eqCon i' z| := by
          rw [zero_sub, abs_neg]
          exact Finset.single_le_sum (fun i' _ ↦ abs_nonneg (P.eqCon i' z)) (Finset.mem_univ i)
        exact hi.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
      · have hj_eq : |max (P.ineqCon j.1 z) 0 - P.ineqCon j.1 z| = max (-P.ineqCon j.1 z) 0 := by
          rcases le_total 0 (P.ineqCon j.1 z) with h | h
          · rw [max_eq_left h, sub_self, abs_zero, max_eq_right (neg_nonpos.2 h)]
          · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonpos h, max_eq_left (neg_nonneg.2 h)]
        have hj : |max (P.ineqCon j.1 z) 0 - P.ineqCon j.1 z| ≤
            ∑ j' : A, max (-P.ineqCon j'.1 z) 0 := by
          rw [hj_eq]
          exact Finset.single_le_sum (fun (j' : A) _ ↦ le_max_right (-P.ineqCon j'.1 z) (0 : ℝ))
            (Finset.mem_univ j)
        exact hj.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    calc ‖wTarget z - prodFun z‖
        = max ‖(wTarget z - prodFun z).1‖ ‖(wTarget z - prodFun z).2‖ := rfl
      _ = ‖(wTarget z - prodFun z).1‖ := by rw [heq_snd, norm_zero, max_eq_left (norm_nonneg _)]
      _ ≤ V := heq_fst
  have hlag_bd : |Lag z - Lag (zTilde z)| ≤ (α / 2) * V := by
    calc |Lag z - Lag (zTilde z)|
        ≤ (α / (2 * M)) * ‖z - zTilde z‖ := hlag_z
      _ = (α / (2 * M)) * ‖zTilde z - z‖ := by rw [norm_sub_rev]
      _ ≤ (α / (2 * M)) * (M * V) :=
          mul_le_mul_of_nonneg_left (hlip_z.trans (mul_le_mul_of_nonneg_left hw_norm hM_pos.le))
            (by positivity)
      _ = (α / 2) * V := by field_simp
  have hlag_tilde : Lag (zTilde z) = P.obj (zTilde z) -
      ∑ j : A, lam j.1 * max (P.ineqCon j.1 z) 0 := by
    change P.lagrangian (zTilde z) μ lam = _
    rw [P.lagrangian_apply]
    have h1 : ∑ i : ιEq, μ i * P.eqCon i (zTilde z) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show P.eqCon i (zTilde z) = 0 from congr_fun (congr_arg Prod.fst hrt_z) (Sum.inl i),
          mul_zero]
    have h2 : ∑ j : ιIneq, lam j * P.ineqCon j (zTilde z) =
        ∑ j : A, lam j.1 * max (P.ineqCon j.1 z) 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
      have hnot : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ j ∈ P.activeSet x),
          lam j * P.ineqCon j (zTilde z) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [hkkt.lam_eq_zero_of_not_mem_activeSet (Finset.mem_filter.1 hj).2, zero_mul]
      rw [hnot, add_zero]
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (P.mem_activeSet_iff).1 (Finset.mem_filter.1 hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congr_arg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.mem_activeSet_iff).2 j.2⟩, rfl⟩)
        fun j hj ↦ ?_
      have heq := congr_fun (congr_arg Prod.fst hrt_z)
        (Sum.inr ⟨j, (P.mem_activeSet_iff).1 (Finset.mem_filter.1 hj).2⟩)
      dsimp [prodFun, Φ, wTarget, proj] at heq
      rw [heq]
    rw [h1, h2, sub_zero]
  have hlag_z_eq : Lag z = P.obj z - (∑ i : ιEq, μ i * P.eqCon i z) -
      ∑ j : A, lam j.1 * P.ineqCon j.1 z := by
    change P.lagrangian z μ lam = _
    rw [P.lagrangian_apply]
    have h2 : ∑ j : ιIneq, lam j * P.ineqCon j z = ∑ j : A, lam j.1 * P.ineqCon j.1 z := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
      have hnot : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ j ∈ P.activeSet x),
          lam j * P.ineqCon j z = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [hkkt.lam_eq_zero_of_not_mem_activeSet (Finset.mem_filter.1 hj).2, zero_mul]
      rw [hnot, add_zero]
      exact Finset.sum_bij (fun j hj ↦ ⟨j, (P.mem_activeSet_iff).1 (Finset.mem_filter.1 hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congr_arg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.mem_activeSet_iff).2 j.2⟩, rfl⟩)
        fun _ _ ↦ rfl
    rw [h2]
  have hineq_sum_le : ∑ j : A, max (-P.ineqCon j.1 z) 0 ≤ ∑ j : ιIneq, max (-P.ineqCon j z) 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
    have h1 : ∑ j : A, max (-P.ineqCon j.1 z) 0 =
        ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x), max (-P.ineqCon j z) 0 := by
      symm
      exact Finset.sum_bij (fun j hj ↦ ⟨j, (P.mem_activeSet_iff).1 (Finset.mem_filter.1 hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congr_arg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.mem_activeSet_iff).2 j.2⟩, rfl⟩)
        fun _ _ ↦ rfl
    rw [h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have heq_terms : α * (∑ i : ιEq, |P.eqCon i z|) ≤
      c * (∑ i : ιEq, |P.eqCon i z|) + ∑ i : ιEq, μ i * P.eqCon i z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hneg : -(|μ i| * |P.eqCon i z|) ≤ μ i * P.eqCon i z := by
      rw [← abs_mul]; exact neg_abs_le _
    calc α * |P.eqCon i z|
        ≤ (c - |μ i|) * |P.eqCon i z| := mul_le_mul_of_nonneg_right (hα_eq i) (abs_nonneg _)
      _ ≤ c * |P.eqCon i z| + μ i * P.eqCon i z := by linarith
  have hineq_terms : α * (∑ j : A, max (-P.ineqCon j.1 z) 0) ≤
      c * (∑ j : A, max (-P.ineqCon j.1 z) 0) +
        ∑ j : A, lam j.1 * (P.ineqCon j.1 z - max (P.ineqCon j.1 z) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hid : P.ineqCon j.1 z - max (P.ineqCon j.1 z) 0 = -max (-P.ineqCon j.1 z) 0 := by
      rcases le_total 0 (P.ineqCon j.1 z) with h | h
      · rw [max_eq_left h, sub_self, max_eq_right (neg_nonpos.2 h), neg_zero]
      · rw [max_eq_right h, sub_zero, max_eq_left (neg_nonneg.2 h), neg_neg]
    rw [hid]
    calc α * max (-P.ineqCon j.1 z) 0
        ≤ (c - lam j.1) * max (-P.ineqCon j.1 z) 0 :=
          mul_le_mul_of_nonneg_right (hα_ineq j.1) (le_max_right _ _)
      _ = c * max (-P.ineqCon j.1 z) 0 + lam j.1 * (-max (-P.ineqCon j.1 z) 0) := by ring
  have hV_bd : α * V ≤ c * V + (∑ i : ιEq, μ i * P.eqCon i z) +
      ∑ j : A, lam j.1 * (P.ineqCon j.1 z - max (P.ineqCon j.1 z) 0) := by
    dsimp [V]
    linarith [add_le_add heq_terms hineq_terms]
  have hlhs : exactPenaltyPsi c (exactPenaltyG P x) = P.obj x :=
    exactPenaltyPsi_eq_obj_of_isFeasible hfeas c
  have hrhs : exactPenaltyPsi c (exactPenaltyG P z) ≥
      P.obj z + c * V := by
    rw [exactPenaltyPsi_apply, exactPenaltyG_apply]
    dsimp [V]
    gcongr
  have hdiff : P.obj z + c * V - P.obj (zTilde z) ≥ (α / 2) * V := by
    have hsplit : P.obj z + c * V - P.obj (zTilde z) =
        (Lag z - Lag (zTilde z)) + (c * V + (∑ i : ιEq, μ i * P.eqCon i z) +
          ∑ j : A, lam j.1 * (P.ineqCon j.1 z - max (P.ineqCon j.1 z) 0)) := by
      rw [hlag_z_eq, hlag_tilde]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    linarith [(abs_le.1 hlag_bd).1, hV_bd]
  linarith [mul_nonneg (half_pos hα_pos).le hV_nn]

/-- Unique-KKT-multiplier formulation of `isLocalMin_exactPenalty_of_isLocalMinOn_hasLICQ`
that extracts the unique KKT multipliers `(μ, lam)` automatically from
`existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ`. -/
theorem isLocalMin_exactPenalty_of_isLocalMinOn_unique_kkt (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {c : ℝ} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : HasStrictFDerivAt P.obj (fderiv ℝ P.obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) (hc_pos : 0 < c)
    (hbound : ∀ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam →
      (∀ i, |μ i| < c) ∧ (∀ j, lam j < c)) :
    IsLocalMin (fun z ↦ exactPenaltyPsi c (exactPenaltyG P z)) x := by
  obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hx hmin
    hObj.differentiableAt hEq hIneq hlicq
  obtain ⟨hμ, hlam⟩ := hbound μ lam hkkt
  exact isLocalMin_exactPenalty_of_isLocalMinOn_hasLICQ P hmin hObj hEq hIneq hlicq hkkt hc_pos
    hμ hlam

end HanMangasarian

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_proj2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive exact-penalty linearized growth witness on `EuclideanSpace ℝ (Fin 2)`:
for $\min \{2 x_0 + x_1 \mid x_0 + x_1 = 1,\ x_0 \ge 0\}$ at $x^* = (0, 1)$, LICQ, KKT
($\mu_0 = 1$, $\lambda_0 = 1$), strict complementarity, and full active count
$|\iota_{\mathrm{eq}}| + |A(x^*)| = 2 = \dim \mathbb{R}^2$ hold, so for $c = 2$ the exact $\ell_1$
composite model has linearized sharp growth and a local sharp minimum at $(0, 1)$. -/
theorem exists_exactPenalty_linearizedGrowth_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ) (γ β δ : ℝ),
      P.HasLICQ x ∧ P.IsKKTPoint x μ lam ∧ P.HasStrictComplementarity x lam ∧
      Fintype.card (Fin 1) + Set.ncard (P.activeSet x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      HasLinearizedGrowth (exactPenaltyPsi 2) (exactPenaltyG P) x γ ∧
      HasSharpMinOn (fun z ↦ exactPenaltyPsi 2 (exactPenaltyG P z)) x β δ := by
  let P : NonlinearProgram R2 (Fin 1) (Fin 1) :=
    ⟨fun y ↦ 2 * y 0 + y 1, fun _ y ↦ y 0 + y 1 - 1, fun _ y ↦ y 0⟩
  let x : R2 := WithLp.toLp 2 ![0, 1]
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 := rfl
  have hfeas : P.IsFeasible x := (P.isFeasible_iff x).2
    ⟨fun _ ↦ by change x 0 + x 1 - 1 = 0; rw [hx0, hx1]; norm_num,
     fun _ ↦ by change 0 ≤ x 0; rw [hx0]⟩
  have hact : (0 : Fin 1) ∈ P.activeSet x := (P.mem_activeSet_iff).2 hx0
  have hobj_d : fderiv ℝ P.obj x = (2 : ℝ) • proj2 0 + proj2 1 :=
    ((HasFDerivAt.const_mul (proj2 0).hasFDerivAt (2 : ℝ)).add (proj2 1).hasFDerivAt).fderiv
  have heq_d : ∀ i : Fin 1, fderiv ℝ (P.eqCon i) x = proj2 0 + proj2 1 := fun _ ↦
    (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).sub_const (1 : ℝ)).fderiv
  have hineq_d : ∀ j : Fin 1, fderiv ℝ (P.ineqCon j) x = proj2 0 := fun _ ↦ fderiv_proj2 0 x
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro a b _ hsum
    have hsum' : a 0 • (proj2 0 + proj2 1) + b 0 • proj2 0 = 0 := by
      simpa [heq_d, hineq_d] using hsum
    have ha0 : a 0 = 0 := by
      simpa [proj2_apply, hx0, hx1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L x) hsum'
    have hb0 : b 0 = 0 := by
      let e0 : R2 := WithLp.toLp 2 ![1, 0]
      have he0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
      simp only [add_apply, smul_apply, proj2_apply, smul_eq_mul, zero_apply] at he0
      have h1 : e0 0 = 1 := rfl
      have h2 : e0 1 = 0 := rfl
      rw [h1, h2, ha0] at he0
      linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact ha0, funext fun j ↦ by fin_cases j; exact hb0⟩
  have hkkt : P.IsKKTPoint x μ lam := (P.isKKTPoint_iff x μ lam).2
    ⟨hfeas, fun _ ↦ zero_le_one, fun _ ↦ by change 1 * x 0 = 0; rw [hx0, mul_zero],
      by ext v; simp [hobj_d, heq_d, hineq_d, μ, lam]; ring⟩
  have hsc : P.HasStrictComplementarity x lam := fun _ _ ↦ zero_lt_one
  have hcard : Fintype.card (Fin 1) + Set.ncard (P.activeSet x) = Module.finrank ℝ R2 := by
    have hact_univ : P.activeSet x = Set.univ := Set.eq_univ_of_forall fun j ↦ by
      fin_cases j; exact hact
    rw [hact_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have hObj_diff : DifferentiableAt ℝ P.obj x :=
    ((HasFDerivAt.const_mul (proj2 0).hasFDerivAt (2 : ℝ)).add
      (proj2 1).hasFDerivAt).differentiableAt
  have hEq_diff : ∀ i : Fin 1, DifferentiableAt ℝ (P.eqCon i) x := fun _ ↦
    (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).sub_const (1 : ℝ)).differentiableAt
  have hIneq_diff : ∀ j : Fin 1, DifferentiableAt ℝ (P.ineqCon j) x := fun _ ↦
    (proj2 0).hasFDerivAt.differentiableAt
  obtain ⟨γ, -, hgrow⟩ := hasLinearizedGrowth_exactPenalty_of_isKKTPoint P hObj_diff hEq_diff
    hIneq_diff hlicq hkkt hsc hcard.symm.le 2 (by norm_num) (fun _ ↦ by norm_num [μ])
    (fun _ ↦ by norm_num [lam])
  obtain ⟨β, δ, hsharp⟩ := hasSharpMinOn_exactPenalty_of_isKKTPoint P hObj_diff hEq_diff
    hIneq_diff hlicq hkkt hsc hcard.symm.le 2 (by norm_num) (fun _ ↦ by norm_num [μ])
    (fun _ ↦ by norm_num [lam])
  exact ⟨P, x, μ, lam, γ, β, δ, hlicq, hkkt, hsc, hcard, hgrow, hsharp⟩

/-- Sharpness witness for full active-count assumption: for $\min \{x_0^2 + x_1 \mid x_1 \ge 0\}$
on `EuclideanSpace ℝ (Fin 2)` at $(0, 0)$ with $\lambda_0 = 1$ and $c = 2$, LICQ, KKT, strict
complementarity, and multiplier bounds hold, yet $|\iota_{\mathrm{eq}}| + |A(0)| = 1 < 2$, and
linearized sharp growth fails identically along the tangential null direction $(1, 0)$. -/
theorem exists_not_hasLinearizedGrowth_deficit_active_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧ P.HasStrictComplementarity x lam ∧
      (∀ j, lam j < 2) ∧
      Fintype.card Empty + Set.ncard (P.activeSet x) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ ∃ γ : ℝ, HasLinearizedGrowth (exactPenaltyPsi 2) (exactPenaltyG P) x γ := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ (y 0) ^ 2 + y 1, isEmptyElim, fun _ y ↦ y 1⟩
  let x : R2 := 0
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_d : fderiv ℝ P.obj x = proj2 1 := by
    have hsq : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
      simpa [pow_one, mul_comm] using HasFDerivAt.pow (proj2 0).hasFDerivAt 2
    have hx0 : x 0 = 0 := rfl
    have hsq0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) (0 : StrongDual ℝ R2) x := by
      simpa [hx0] using hsq
    simpa [P] using (hsq0.fun_add (proj2 1).hasFDerivAt).fderiv
  have hfeas : P.IsFeasible x := (P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro _ b _ hsum
    have hsum' : b 0 • proj2 1 = 0 := by simpa [P, fderiv_proj2] using hsum
    let e1 : R2 := WithLp.toLp 2 ![0, 1]
    have hb0 : b 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact hb0⟩
  have hkkt : P.IsKKTPoint x isEmptyElim lam := (P.isKKTPoint_iff x isEmptyElim lam).2
    ⟨hfeas, fun _ ↦ zero_le_one, fun _ ↦ by simp [P, x],
      by simp [P, hobj_d, fderiv_proj2, lam]⟩
  have hact : (0 : Fin 1) ∈ P.activeSet x := (P.mem_activeSet_iff).2 rfl
  have hlt : Fintype.card Empty + Set.ncard (P.activeSet x) < Module.finrank ℝ R2 := by
    have hact_univ : P.activeSet x = Set.univ := Set.eq_univ_of_forall fun j ↦ by
      fin_cases j; exact hact
    rw [hact_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_empty,
      Fintype.card_fin, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨P, x, lam, hlicq, hkkt, fun _ _ ↦ zero_lt_one, fun _ ↦ by norm_num [lam], hlt, ?_⟩
  rintro ⟨γ, hgrow⟩
  let e0 : R2 := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have hObj_diff : DifferentiableAt ℝ P.obj x :=
    ((HasFDerivAt.pow (proj2 0).hasFDerivAt 2).fun_add (proj2 1).hasFDerivAt).differentiableAt
  have hIneq_diff : ∀ j : Fin 1, DifferentiableAt ℝ (P.ineqCon j) x := fun _ ↦
    (proj2 1).hasFDerivAt.differentiableAt
  have hle := hgrow.le e0
  rw [compLinearModel_apply, fderiv_exactPenaltyG P hObj_diff isEmptyElim hIneq_diff e0] at hle
  have h0_G : exactPenaltyG P x = (0, isEmptyElim, fun _ ↦ 0) := by
    rw [exactPenaltyG_apply]
    exact Prod.ext (by simp [P, x]) (Prod.ext (funext isEmptyElim) (funext fun _ ↦ rfl))
  have h0_obj : fderiv ℝ P.obj x e0 = 0 := by rw [hobj_d]; rfl
  have h0_eq : (fun i : Empty ↦ fderiv ℝ (P.eqCon i) x e0) = isEmptyElim :=
    funext isEmptyElim
  have h0_ineq : ∀ j : Fin 1, fderiv ℝ (P.ineqCon j) x e0 = 0 := fun _ ↦ by
    rw [fderiv_proj2]; rfl
  rw [h0_G, h0_obj, h0_eq] at hle
  simp only [Prod.fst_add, Prod.snd_add, exactPenaltyPsi_apply, Pi.add_apply, h0_ineq,
    add_zero, neg_zero, max_self, Finset.sum_const_zero, mul_zero,
    Finset.univ_eq_empty, Finset.sum_empty, he0_norm, mul_one] at hle
  linarith [hgrow.pos]

/-- Penalty-threshold sharpness witness on `ℝ`: for $\min \{z \mid z \ge 0\}$ at $z = 0$ with
unique multiplier $\lambda_0 = 1$, linearized sharp growth fails when $c = \lambda_0 = 1$ (since
$\psi_1(0 + D G(0)(-1)) = 0 = \psi_1(G(0))$), and when $c = 1 / 2 < \lambda_0$, $0$ fails to be a
local minimizer of the exact $\ell_1$ penalty objective. -/
theorem exists_exactPenalty_threshold_sharpness_real :
    ∃ (P : NonlinearProgram ℝ Empty (Fin 1)) (lam : Fin 1 → ℝ),
      P.HasLICQ (0 : ℝ) ∧ P.IsKKTPoint (0 : ℝ) isEmptyElim lam ∧
      P.HasStrictComplementarity (0 : ℝ) lam ∧ lam 0 = 1 ∧
      (¬ ∃ γ : ℝ, HasLinearizedGrowth (exactPenaltyPsi 1) (exactPenaltyG P) (0 : ℝ) γ) ∧
      ¬ IsLocalMin (fun z ↦ exactPenaltyPsi (1 / 2) (exactPenaltyG P z)) (0 : ℝ) := by
  let P : NonlinearProgram ℝ Empty (Fin 1) := ⟨id, isEmptyElim, fun _ z ↦ z⟩
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hid : fderiv ℝ (id : ℝ → ℝ) (0 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
    (hasDerivAt_id (0 : ℝ)).hasFDerivAt.fderiv.trans (by ext; simp)
  have hfeas : P.IsFeasible (0 : ℝ) := (P.isFeasible_iff 0).2 ⟨isEmptyElim, fun _ ↦ le_rfl⟩
  have hlicq : P.HasLICQ (0 : ℝ) := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero 0]
    intro _ b _ hsum
    have hsum' : b 0 • ContinuousLinearMap.id ℝ ℝ = 0 := by simpa [P, hid] using hsum
    have hb0 : b 0 = 0 := by simpa using congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) hsum'
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact hb0⟩
  have hkkt : P.IsKKTPoint (0 : ℝ) isEmptyElim lam := (P.isKKTPoint_iff 0 isEmptyElim lam).2
    ⟨hfeas, fun _ ↦ zero_le_one, fun _ ↦ mul_zero _, by simp [P, hid, lam]⟩
  refine ⟨P, lam, hlicq, hkkt, fun _ _ ↦ zero_lt_one, rfl, ?_, ?_⟩
  · rintro ⟨γ, hgrow⟩
    have hle := hgrow.le (-1 : ℝ)
    rw [compLinearModel_apply, fderiv_exactPenaltyG P differentiableAt_id isEmptyElim
      (fun _ ↦ differentiableAt_id) (-1)] at hle
    have h0_eq : (fun i : Empty ↦ fderiv ℝ (P.eqCon i) 0 (-1)) = isEmptyElim :=
      funext isEmptyElim
    have hval0 : exactPenaltyPsi 1 (exactPenaltyG P 0) = 0 := by
      simp [exactPenaltyPsi_apply, exactPenaltyG_apply, P]
    have hvalm1 : exactPenaltyPsi 1
        (exactPenaltyG P 0 + (fderiv ℝ P.obj 0 (-1), isEmptyElim,
          fun j ↦ fderiv ℝ (P.ineqCon j) 0 (-1))) = 0 := by
      simp [exactPenaltyPsi_apply, exactPenaltyG_apply, P, hid]
    rw [h0_eq, hval0, hvalm1, Real.norm_eq_abs, abs_neg, abs_one, mul_one, zero_add] at hle
    linarith [hgrow.pos]
  · intro hmin
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hmin
    let z : ℝ := -(r / 2)
    have hdist : dist z (0 : ℝ) < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hle := hball hdist
    change exactPenaltyPsi (1 / 2) (exactPenaltyG P 0) ≤
      exactPenaltyPsi (1 / 2) (exactPenaltyG P z) at hle
    have h0 : exactPenaltyPsi (1 / 2) (exactPenaltyG P 0) = 0 := by
      simp [exactPenaltyPsi_apply, exactPenaltyG_apply, P]
    have hz : exactPenaltyPsi (1 / 2) (exactPenaltyG P z) = -(r / 4) := by
      simp [exactPenaltyPsi_apply, exactPenaltyG_apply, P, z, max_eq_left (half_pos hr).le]
      ring
    rw [h0, hz] at hle
    linarith [half_pos hr]

end Witnesses

end PaperLib.CompositeTrustRegion
