module

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.FirstInstability
public import PaperLib.Analysis.ODE.HopfBifurcation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Coupled Rössler Systems: Period Averages, Stability, and Hopf Bifurcation

This module develops the general theory of three-dimensional coupled Rössler ordinary differential
equations on `Fin 3 → ℝ`:

$$\dot{x} = -y - z, \qquad \dot{y} = a x + b y, \qquad \dot{z} = c + f(x, z) - d z,$$

parametrized by real constants `(a, b, c, d)` and a bivariate coupling `f : ℝ → ℝ → ℝ`:

1. **Vector field and solution predicates**: `ODE.rosslerCoupledField`, its definitional and
   coordinate evaluation API (`_def`, `_apply`, `_zero`, `_one`, `_two`), equilibrium
   characterization `ODE.rosslerCoupledField_eq_zero_iff`, and global/on-set ODE solution
   predicates `ODE.IsRosslerCoupledSol` and `ODE.IsRosslerCoupledSolOn`.
2. **Exact period-average laws**: along any `T`-periodic global trajectory `γ`, exact vanishing
   of the period averages of `y + z` (`ODE.periodAverage_rosslerCoupled_y_add_z`) and
   `a * x + b * y` (`ODE.periodAverage_rosslerCoupled_a_x_add_b_y`), and for jointly continuous
   `f` and `T ≠ 0`, the exact coupling period-average identity
   `ODE.periodAverage_rosslerCoupled_coupling`.
3. **Linearization, smoothness, and cubic Routh–Hurwitz stability**: the Jacobian matrix
   `ODE.rosslerCoupledJacobian`, Fréchet differentiability `ODE.hasFDerivAt_rosslerCoupledField`,
   state and parameter smoothness (`ODE.contDiff_rosslerCoupledField`,
   `ODE.contDiff_rosslerCoupledField_param`, `ODE.contDiffOn_rosslerCoupledField_param`),
   and the exact Hurwitz stability equivalence `ODE.isHurwitzStable_rosslerCoupledJacobian_iff`
   with its local asymptotic stability corollary.
4. **Poincaré–Andronov–Hopf bifurcation**: characteristic polynomial factorization at a Hopf
   point (`ODE.rosslerCoupledJacobian_charpoly_hopf`) and existence of a `C^k` (`1 ≤ k`) branch of
   genuinely non-constant periodic orbits bifurcating from `0` as `b` crosses `b₀`
   (`ODE.exists_hopf_periodicOrbit_branch_rosslerCoupled`).
5. **Non-vacuity and sharpness witnesses**: linear Hurwitz stability and local asymptotic stability
   (`ODE.rosslerCoupledField_linear_stable_witness`), Hopf bifurcation of non-constant periodic
   orbits in the classical Rössler system (`ODE.rosslerCoupledField_hopf_periodic_witness`), and
   Routh–Hurwitz cross-inequality instability sharpness
   (`ODE.rosslerCoupledField_instability_sharpness_witness`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff

namespace ODE

/-! ### 1. Coupled Rössler Vector Field and Solution Predicates -/

section FieldAndSolutions

/-- Three-dimensional coupled Rössler vector field on `Fin 3 → ℝ`:
`p ↦ ![-p 1 - p 2, a * p 0 + b * p 1, c + f (p 0) (p 2) - d * p 2]`. -/
def rosslerCoupledField (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-p 1 - p 2, a * p 0 + b * p 1, c + f (p 0) (p 2) - d * p 2]

/-- Definitional equality for `ODE.rosslerCoupledField`. -/
theorem rosslerCoupledField_def (a b c d : ℝ) (f : ℝ → ℝ → ℝ) :
    rosslerCoupledField a b c d f =
      fun p ↦ ![-p 1 - p 2, a * p 0 + b * p 1, c + f (p 0) (p 2) - d * p 2] := by
  rfl

/-- Pointwise evaluation of `ODE.rosslerCoupledField`. -/
theorem rosslerCoupledField_apply (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) :
    rosslerCoupledField a b c d f p =
      ![-p 1 - p 2, a * p 0 + b * p 1, c + f (p 0) (p 2) - d * p 2] := by
  rfl

/-- Coordinate `0` of `ODE.rosslerCoupledField`. -/
@[simp, grind =]
theorem rosslerCoupledField_zero (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) :
    rosslerCoupledField a b c d f p 0 = -p 1 - p 2 := by
  rfl

/-- Coordinate `1` of `ODE.rosslerCoupledField`. -/
@[simp, grind =]
theorem rosslerCoupledField_one (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) :
    rosslerCoupledField a b c d f p 1 = a * p 0 + b * p 1 := by
  rfl

/-- Coordinate `2` of `ODE.rosslerCoupledField`. -/
@[simp, grind =]
theorem rosslerCoupledField_two (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) :
    rosslerCoupledField a b c d f p 2 = c + f (p 0) (p 2) - d * p 2 := by
  rfl

/-- Characterization of equilibria of `ODE.rosslerCoupledField`. -/
theorem rosslerCoupledField_eq_zero_iff (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) :
    rosslerCoupledField a b c d f p = 0 ↔
      p 1 + p 2 = 0 ∧ a * p 0 + b * p 1 = 0 ∧ c + f (p 0) (p 2) - d * p 2 = 0 := by
  constructor
  · intro h
    have h0 : -p 1 - p 2 = 0 := by simpa using congrFun h 0
    have h1 : a * p 0 + b * p 1 = 0 := by simpa using congrFun h 1
    have h2 : c + f (p 0) (p 2) - d * p 2 = 0 := by simpa using congrFun h 2
    exact ⟨by linarith, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · change -p 1 - p 2 = 0
      linarith
    · exact h1
    · exact h2

/-- A curve `γ : ℝ → Fin 3 → ℝ` is a global solution of the coupled Rössler system on `ℝ` if
`HasDerivAt γ (rosslerCoupledField a b c d f (γ t)) t` holds for every `t : ℝ`. -/
def IsRosslerCoupledSol (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (rosslerCoupledField a b c d f (γ t)) t

/-- Definitional equality for `ODE.IsRosslerCoupledSol`. -/
theorem isRosslerCoupledSol_def (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) :
    IsRosslerCoupledSol a b c d f γ =
      (∀ t : ℝ, HasDerivAt γ (rosslerCoupledField a b c d f (γ t)) t) := by
  rfl

/-- Characterization of `ODE.IsRosslerCoupledSol`. -/
@[simp, grind =]
theorem isRosslerCoupledSol_iff (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) :
    IsRosslerCoupledSol a b c d f γ ↔
      ∀ t : ℝ, HasDerivAt γ (rosslerCoupledField a b c d f (γ t)) t := by
  rfl

/-- A curve `γ : ℝ → Fin 3 → ℝ` is a solution of the coupled Rössler system on `S ⊆ ℝ` if
`HasDerivWithinAt γ (rosslerCoupledField a b c d f (γ t)) S t` holds for all `t ∈ S`. -/
def IsRosslerCoupledSolOn (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (S : Set ℝ)
    (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt γ (rosslerCoupledField a b c d f (γ t)) S t

/-- Definitional equality for `ODE.IsRosslerCoupledSolOn`. -/
theorem isRosslerCoupledSolOn_def (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (S : Set ℝ)
    (γ : ℝ → Fin 3 → ℝ) :
    IsRosslerCoupledSolOn a b c d f S γ =
      (∀ t ∈ S, HasDerivWithinAt γ (rosslerCoupledField a b c d f (γ t)) S t) := by
  rfl

/-- Characterization of `ODE.IsRosslerCoupledSolOn`. -/
@[simp, grind =]
theorem isRosslerCoupledSolOn_iff (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (S : Set ℝ)
    (γ : ℝ → Fin 3 → ℝ) :
    IsRosslerCoupledSolOn a b c d f S γ ↔
      ∀ t ∈ S, HasDerivWithinAt γ (rosslerCoupledField a b c d f (γ t)) S t := by
  rfl

/-- Every global solution of the coupled Rössler system restricts to a solution on any subset
`S ⊆ ℝ`. -/
theorem IsRosslerCoupledSol.isRosslerCoupledSolOn {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ) (S : Set ℝ) :
    IsRosslerCoupledSolOn a b c d f S γ :=
  fun t _ ↦ (hγ t).hasDerivWithinAt

/-- Every global solution of the coupled Rössler system is continuous on `ℝ`. -/
theorem IsRosslerCoupledSol.continuous {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ) :
    Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt

end FieldAndSolutions

/-! ### 2. Exact Period-Average Laws Along Periodic Trajectories -/

section PeriodAverages

private lemma hasDerivAt_coord_of_isRosslerCoupledSol {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s ↦ γ s i) (rosslerCoupledField a b c d f (γ t) i) t :=
  (hasFDerivAt_apply i (γ t)).comp_hasDerivAt t (hγ t)

private lemma periodAverage_eq_zero_of_hasDerivAt_periodic {F F' : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (hper : Function.Periodic F T) :
    Dynamics.periodAverage T F' = 0 := by
  rw [Dynamics.periodAverage_def]
  have hint : IntervalIntegrable F' volume 0 T :=
    hF'.continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) hint]
  have hFT : F T = F 0 := by simpa using hper 0
  rw [hFT, sub_self, mul_zero]

/-- Along any `T`-periodic global solution `γ` of the coupled Rössler system, the period average
of `γ t 1 + γ t 2` vanishes identically. -/
theorem periodAverage_rosslerCoupled_y_add_z {a b c d T : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ)
    (hper : Function.Periodic γ T) :
    Dynamics.periodAverage T (fun t ↦ γ t 1 + γ t 2) = 0 := by
  have hcont : Continuous γ := hγ.continuous
  refine periodAverage_eq_zero_of_hasDerivAt_periodic (F := fun t ↦ -γ t 0) ?_ ?_ ?_
  · intro t
    have h0 := hasDerivAt_coord_of_isRosslerCoupledSol hγ 0 t
    rw [rosslerCoupledField_zero] at h0
    exact h0.neg.congr_deriv (by ring)
  · exact (continuous_apply 1).comp hcont |>.add ((continuous_apply 2).comp hcont)
  · intro t
    simp [hper t]

/-- Along any `T`-periodic global solution `γ` of the coupled Rössler system, the period average
of `a * γ t 0 + b * γ t 1` vanishes identically. -/
theorem periodAverage_rosslerCoupled_a_x_add_b_y {a b c d T : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ)
    (hper : Function.Periodic γ T) :
    Dynamics.periodAverage T (fun t ↦ a * γ t 0 + b * γ t 1) = 0 := by
  have hcont : Continuous γ := hγ.continuous
  refine periodAverage_eq_zero_of_hasDerivAt_periodic (F := fun t ↦ γ t 1) ?_ ?_ ?_
  · intro t
    have h1 := hasDerivAt_coord_of_isRosslerCoupledSol hγ 1 t
    rwa [rosslerCoupledField_one] at h1
  · exact (continuous_const.mul ((continuous_apply 0).comp hcont)).add
      (continuous_const.mul ((continuous_apply 1).comp hcont))
  · intro t
    simp [hper t]

/-- Along any `T`-periodic (`T ≠ 0`) global solution `γ` of the coupled Rössler system with
jointly continuous coupling `f`, the period average of `f (γ t 0) (γ t 2)` equals
`d * Dynamics.periodAverage T (fun t ↦ γ t 2) - c`. -/
theorem periodAverage_rosslerCoupled_coupling {a b c d T : ℝ} {f : ℝ → ℝ → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsRosslerCoupledSol a b c d f γ)
    (hper : Function.Periodic γ T) (hf : Continuous (Function.uncurry f))
    (hT : T ≠ 0) :
    Dynamics.periodAverage T (fun t ↦ f (γ t 0) (γ t 2)) =
      d * Dynamics.periodAverage T (fun t ↦ γ t 2) - c := by
  have hcont : Continuous γ := hγ.continuous
  have hcont0 : Continuous (fun t ↦ γ t 0) := (continuous_apply 0).comp hcont
  have hcont2 : Continuous (fun t ↦ γ t 2) := (continuous_apply 2).comp hcont
  have hcont_f : Continuous (fun t ↦ f (γ t 0) (γ t 2)) :=
    hf.comp (hcont0.prodMk hcont2)
  have havg_dz :
      Dynamics.periodAverage T (fun t ↦ c + f (γ t 0) (γ t 2) - d * γ t 2) = 0 := by
    refine periodAverage_eq_zero_of_hasDerivAt_periodic (F := fun t ↦ γ t 2) ?_ ?_ ?_
    · intro t
      have h2 := hasDerivAt_coord_of_isRosslerCoupledSol hγ 2 t
      rwa [rosslerCoupledField_two] at h2
    · exact (continuous_const.add hcont_f).sub (continuous_const.mul hcont2)
    · intro t
      simp [hper t]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 T :=
    continuousOn_const.intervalIntegrable
  have hint_f : IntervalIntegrable (fun t ↦ f (γ t 0) (γ t 2)) volume 0 T :=
    hcont_f.continuousOn.intervalIntegrable
  have hint_cf : IntervalIntegrable (fun t ↦ c + f (γ t 0) (γ t 2)) volume 0 T :=
    hint_c.add hint_f
  have hint_dz : IntervalIntegrable (fun t ↦ d * γ t 2) volume 0 T :=
    (continuous_const.mul hcont2).continuousOn.intervalIntegrable
  rw [Dynamics.periodAverage_sub hint_cf hint_dz,
    Dynamics.periodAverage_add hint_c hint_f,
    Dynamics.periodAverage_const hT c,
    Dynamics.periodAverage_smul] at havg_dz
  linarith

end PeriodAverages

/-! ### 3. Linearization, Regularity, and Cubic Routh–Hurwitz Stability -/

section JacobianAndStability

/-- Jacobian matrix of `ODE.rosslerCoupledField a b c d f` at an equilibrium with partial
derivatives `(gx, gz) = (∂ₓf, ∂_zf)`:
`![![0, -1, -1], ![a, b, 0], ![gx, 0, gz - d]]`. -/
def rosslerCoupledJacobian (a b d gx gz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, -1], ![a, b, 0], ![gx, 0, gz - d]]

/-- Definitional equality for `ODE.rosslerCoupledJacobian`. -/
theorem rosslerCoupledJacobian_def (a b d gx gz : ℝ) :
    rosslerCoupledJacobian a b d gx gz =
      Matrix.of ![![0, -1, -1], ![a, b, 0], ![gx, 0, gz - d]] := by
  rfl

/-- Entrywise evaluation of `ODE.rosslerCoupledJacobian`. -/
@[simp, grind =]
theorem rosslerCoupledJacobian_apply (a b d gx gz : ℝ) (i j : Fin 3) :
    rosslerCoupledJacobian a b d gx gz i j =
      ![![0, -1, -1], ![a, b, 0], ![gx, 0, gz - d]] i j := by
  rfl

/-- Trace of `ODE.rosslerCoupledJacobian a b d gx gz`. -/
theorem rosslerCoupledJacobian_trace (a b d gx gz : ℝ) :
    (rosslerCoupledJacobian a b d gx gz).trace = b + gz - d := by
  rw [Matrix.trace_fin_three]
  change (0 : ℝ) + b + (gz - d) = b + gz - d
  ring

/-- Order-`2` principal minor sum of `ODE.rosslerCoupledJacobian a b d gx gz`. -/
theorem rosslerCoupledJacobian_principalMinorSum_two (a b d gx gz : ℝ) :
    (rosslerCoupledJacobian a b d gx gz).principalMinorSum 2 = a + gx + b * (gz - d) := by
  rw [Matrix.principalMinorSum_two_fin_three]
  change ((0 : ℝ) * b - (-1) * a) + ((0 : ℝ) * (gz - d) - (-1) * gx) +
    (b * (gz - d) - 0 * 0) = a + gx + b * (gz - d)
  ring

/-- Determinant of `ODE.rosslerCoupledJacobian a b d gx gz`. -/
theorem rosslerCoupledJacobian_det (a b d gx gz : ℝ) :
    (rosslerCoupledJacobian a b d gx gz).det = b * gx - a * (d - gz) := by
  rw [Matrix.det_fin_three]
  simp [rosslerCoupledJacobian_apply]
  ring

/-- Fréchet differentiability of `ODE.rosslerCoupledField a b c d f` at `p : Fin 3 → ℝ`
whenever `(x, z) ↦ f x z` has Fréchet derivative `gx • fst + gz • snd` at `(p 0, p 2)`. -/
theorem hasFDerivAt_rosslerCoupledField (a b c d gx gz : ℝ) {f : ℝ → ℝ → ℝ}
    (p : Fin 3 → ℝ)
    (hf : HasFDerivAt (Function.uncurry f)
      (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p 0, p 2)) :
    HasFDerivAt (rosslerCoupledField a b c d f)
      (LinearMap.toContinuousLinearMap (rosslerCoupledJacobian a b d gx gz).mulVecLin) p := by
  let e : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
  have he (k : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y k) (e k) p :=
    hasFDerivAt_apply k p
  have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 0)
      (-e 1 - e 2) p := by
    have hfun : (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 0) =
        fun y : Fin 3 → ℝ ↦ -y 1 - y 2 := by
      ext y; simp
    rw [hfun]
    exact (he 1).neg.sub (he 2)
  have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 1)
      (a • e 0 + b • e 1) p := by
    have hfun : (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 1) =
        fun y : Fin 3 → ℝ ↦ a * y 0 + b * y 1 := by
      ext y; simp
    rw [hfun]
    exact ((he 0).const_mul a).add ((he 1).const_mul b)
  have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 2)
      (gx • e 0 + (gz - d) • e 2) p := by
    have hcomp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ f (y 0) (y 2)) (gx • e 0 + gz • e 2) p := by
      simpa [Function.comp_def] using HasFDerivAt.comp p hf ((he 0).prodMk (he 2))
    have hlin : (gx • e 0 + gz • e 2) - d • e 2 = gx • e 0 + (gz - d) • e 2 := by
      ext v
      simp [sub_smul]
      ring
    have hsub := (hcomp.const_add c).sub ((he 2).const_mul d)
    rw [hlin] at hsub
    have hfun : (fun y : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f y 2) =
        (fun x : Fin 3 → ℝ ↦ c + f (x 0) (x 2)) - fun y : Fin 3 → ℝ ↦ d * y 2 := by
      ext y; simp
    rw [hfun]
    exact hsub
  have hpi : HasFDerivAt (rosslerCoupledField a b c d f)
      (ContinuousLinearMap.pi ![-e 1 - e 2, a • e 0 + b • e 1, gx • e 0 + (gz - d) • e 2]) p :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- State-space `C^n` smoothness of `ODE.rosslerCoupledField a b c d f` for any `C^n` bivariate
coupling `f`. -/
theorem contDiff_rosslerCoupledField {n : WithTop ℕ∞} (a b c d : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) :
    ContDiff ℝ n (rosslerCoupledField a b c d f) := by
  have hc0 : ContDiff ℝ n (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 0) := by
    have hfun : (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 0) =
        fun p : Fin 3 → ℝ ↦ -p 1 - p 2 := by
      ext p; simp
    rw [hfun]
    exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).neg.sub
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  have hc1 : ContDiff ℝ n (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 1) := by
    have hfun : (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 1) =
        fun p : Fin 3 → ℝ ↦ a * p 0 + b * p 1 := by
      ext p; simp
    rw [hfun]
    exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))
  have hc2 : ContDiff ℝ n (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 2) := by
    have hfun : (fun p : Fin 3 → ℝ ↦ rosslerCoupledField a b c d f p 2) =
        fun p : Fin 3 → ℝ ↦ c + f (p 0) (p 2) - d * p 2 := by
      ext p; simp
    rw [hfun]
    exact (contDiff_const.add
      (hf.comp ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).prodMk
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)))).sub
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))
  exact contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2

/-- Joint `(b, p)` `C^n` smoothness of `ODE.rosslerCoupledField a b c d f` for any globally
`C^n` coupling `f`. -/
theorem contDiff_rosslerCoupledField_param {n : WithTop ℕ∞} (a c d : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) :
    ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2) := by
  have h0 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd
  have h1 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd
  have h2 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd
  have hc0 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 0) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 0) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ -q.2 1 - q.2 2 := by
      ext q; simp
    rw [hfun]
    exact h1.neg.sub h2
  have hc1 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 1) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 1) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ a * q.2 0 + q.1 * q.2 1 := by
      ext q; simp
    rw [hfun]
    exact (contDiff_const.mul h0).add (contDiff_fst.mul h1)
  have hc2 : ContDiff ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 2) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 2) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ c + f (q.2 0) (q.2 2) - d * q.2 2 := by
      ext q; simp
    rw [hfun]
    exact (contDiff_const.add (hf.comp (h0.prodMk h2))).sub (contDiff_const.mul h2)
  exact contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2

/-- Joint `(b, p)` `C^n` smoothness of `ODE.rosslerCoupledField a b c d f` on `U ×ˢ Ω` whenever
`f` is `C^n` on `W` and `(p 0, p 2) ∈ W` for all `p ∈ Ω`. -/
theorem contDiffOn_rosslerCoupledField_param {n : WithTop ℕ∞} (a c d : ℝ)
    {f : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {U : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hf : ContDiffOn ℝ n (Function.uncurry f) W)
    (hΩ : Set.MapsTo (fun p : Fin 3 → ℝ ↦ (p 0, p 2)) Ω W) :
    ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2)
      (U ×ˢ Ω) := by
  have h0 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) (U ×ˢ Ω) :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd).contDiffOn
  have h1 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) (U ×ˢ Ω) :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) (U ×ˢ Ω) :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd).contDiffOn
  have hc0 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 0)
      (U ×ˢ Ω) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 0) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ -q.2 1 - q.2 2 := by
      ext q; simp
    rw [hfun]
    exact h1.neg.sub h2
  have hc1 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 1)
      (U ×ˢ Ω) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 1) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ a * q.2 0 + q.1 * q.2 1 := by
      ext q; simp
    rw [hfun]
    exact (contDiffOn_const.mul h0).add (contDiff_fst.contDiffOn.mul h1)
  have hc2 : ContDiffOn ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 2)
      (U ×ˢ Ω) := by
    have hmaps : Set.MapsTo (fun q : ℝ × (Fin 3 → ℝ) ↦ (q.2 0, q.2 2)) (U ×ˢ Ω) W :=
      fun q hq ↦ hΩ hq.2
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ rosslerCoupledField a q.1 c d f q.2 2) =
        fun q : ℝ × (Fin 3 → ℝ) ↦ c + f (q.2 0) (q.2 2) - d * q.2 2 := by
      ext q; simp
    rw [hfun]
    exact (contDiffOn_const.add (hf.comp (h0.prodMk h2) hmaps)).sub (contDiffOn_const.mul h2)
  exact contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2

/-- Exact cubic Routh–Hurwitz stability criterion for `ODE.rosslerCoupledJacobian a b d gx gz`. -/
theorem isHurwitzStable_rosslerCoupledJacobian_iff (a b d gx gz : ℝ) :
    (rosslerCoupledJacobian a b d gx gz).IsHurwitzStable ↔
      b + gz < d ∧
      0 < a + gx + b * (gz - d) ∧
      b * gx < a * (d - gz) ∧
      a * (d - gz) - b * gx < (d - b - gz) * (a + gx + b * (gz - d)) := by
  rw [Matrix.isHurwitzStable_fin_three_iff,
    rosslerCoupledJacobian_trace,
    rosslerCoupledJacobian_principalMinorSum_two,
    rosslerCoupledJacobian_det]
  have hcross :
      (b + gz - d) * (a + gx + b * (gz - d)) < b * gx - a * (d - gz) ↔
        a * (d - gz) - b * gx < (d - b - gz) * (a + gx + b * (gz - d)) := by
    have hid :
        (d - b - gz) * (a + gx + b * (gz - d)) =
          -((b + gz - d) * (a + gx + b * (gz - d))) := by
      ring
    rw [hid]
    constructor <;> intro h <;> linarith
  rw [hcross]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, h2, by linarith, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, h2, by linarith, h4⟩⟩

/-- Local asymptotic stability of the origin `0` for `ODE.rosslerCoupledField a b 0 d f`
whenever `f 0 0 = 0` and its Jacobian at `0` satisfies the cubic Routh–Hurwitz inequalities. -/
theorem isLocallyAsymptoticallyStable_rosslerCoupled_of_hurwitz {a b d gx gz : ℝ}
    {f : ℝ → ℝ → ℝ} (hf00 : f 0 0 = 0)
    (hfderiv : HasFDerivAt (Function.uncurry f)
      (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gz • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (htr : b + gz < d) (hm2 : 0 < a + gx + b * (gz - d))
    (hdet : b * gx < a * (d - gz))
    (hrh : a * (d - gz) - b * gx < (d - b - gz) * (a + gx + b * (gz - d))) :
    IsLocallyAsymptoticallyStable (rosslerCoupledField a b 0 d f) 0 := by
  have h0 : rosslerCoupledField a b 0 d f 0 = 0 := by
    ext i
    fin_cases i <;> simp [hf00]
  have hfd : HasFDerivAt (rosslerCoupledField a b 0 d f)
      (LinearMap.toContinuousLinearMap (rosslerCoupledJacobian a b d gx gz).mulVecLin) 0 :=
    hasFDerivAt_rosslerCoupledField a b 0 d gx gz 0 (by simpa using hfderiv)
  have hhur : (rosslerCoupledJacobian a b d gx gz).IsHurwitzStable :=
    (isHurwitzStable_rosslerCoupledJacobian_iff a b d gx gz).mpr ⟨htr, hm2, hdet, hrh⟩
  exact PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    h0 hfd hhur

end JacobianAndStability

/-! ### 4. Poincaré–Andronov–Hopf Bifurcation for Coupled Rössler Systems -/

section HopfBifurcation

/-- Explicit characteristic polynomial of `ODE.rosslerCoupledJacobian a b d gx gz`. -/
theorem rosslerCoupledJacobian_charpoly (a b d gx gz : ℝ) :
    (rosslerCoupledJacobian a b d gx gz).charpoly =
      X ^ 3 + C (d - b - gz) * X ^ 2 + C (a + gx + b * (gz - d)) * X +
        C (a * (d - gz) - b * gx) := by
  rw [Matrix.charpoly_fin_three,
    rosslerCoupledJacobian_trace,
    rosslerCoupledJacobian_principalMinorSum_two,
    rosslerCoupledJacobian_det]
  have h1 : -C (b + gz - d) = C (d - b - gz) := by
    rw [← map_neg]; congr 1; ring
  have h3 : -C (b * gx - a * (d - gz)) = C (a * (d - gz) - b * gx) := by
    rw [← map_neg]; congr 1; ring
  calc X ^ 3 - C (b + gz - d) * X ^ 2 + C (a + gx + b * (gz - d)) * X -
        C (b * gx - a * (d - gz))
      = X ^ 3 + -C (b + gz - d) * X ^ 2 + C (a + gx + b * (gz - d)) * X +
          -C (b * gx - a * (d - gz)) := by ring
    _ = X ^ 3 + C (d - b - gz) * X ^ 2 + C (a + gx + b * (gz - d)) * X +
          C (a * (d - gz) - b * gx) := by rw [h1, h3]

/-- Factorization of the characteristic polynomial of `ODE.rosslerCoupledJacobian` at a Hopf
parameter value `b₀` into `(X + C (d - b₀ - gz)) * (X ^ 2 + C (ω₀ ^ 2))`. -/
theorem rosslerCoupledJacobian_charpoly_hopf {a b₀ d gx gz ω₀ : ℝ}
    (hω_sq : ω₀ ^ 2 = a + gx + b₀ * (gz - d))
    (hdet_eq : (d - b₀ - gz) * ω₀ ^ 2 = a * (d - gz) - b₀ * gx) :
    (rosslerCoupledJacobian a b₀ d gx gz).charpoly =
      (X + C (d - b₀ - gz)) * (X ^ 2 + C (ω₀ ^ 2)) := by
  rw [rosslerCoupledJacobian_charpoly, ← hω_sq, ← hdet_eq]
  simp only [map_mul]
  ring

private lemma aeval_rosslerCoupledJacobian_charpoly_at_imag (a b d gx gz ω₀ : ℝ) :
    Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (rosslerCoupledJacobian a b d gx gz).charpoly =
      (b : ℂ) * (((ω₀ ^ 2 - gx : ℝ) : ℂ) + ((gz - d) * ω₀ : ℝ) * Complex.I) +
        ((-(d - gz) * ω₀ ^ 2 + a * (d - gz) : ℝ) : ℂ) +
        (((-ω₀ ^ 3 + (a + gx) * ω₀ : ℝ) : ℂ) * Complex.I) := by
  rw [rosslerCoupledJacobian_charpoly]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg]
  have hI2 : (Complex.I * (ω₀ : ℂ)) ^ 2 = -((ω₀ : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  have hI3 : (Complex.I * (ω₀ : ℂ)) ^ 3 = -((ω₀ : ℂ) ^ 2) * (Complex.I * (ω₀ : ℂ)) := by
    rw [pow_succ, hI2]
  rw [hI3, hI2]
  ring

private lemma deriv_aeval_rosslerCoupledJacobian_charpoly (a b₀ d gx gz ω₀ : ℝ) :
    deriv (fun b : ℝ ↦
      Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (rosslerCoupledJacobian a b d gx gz).charpoly) b₀ =
      ((ω₀ ^ 2 - gx : ℝ) : ℂ) + ((gz - d) * ω₀ : ℝ) * Complex.I := by
  let c₁ : ℂ := ((ω₀ ^ 2 - gx : ℝ) : ℂ) + ((gz - d) * ω₀ : ℝ) * Complex.I
  let c₀ : ℂ := ((-(d - gz) * ω₀ ^ 2 + a * (d - gz) : ℝ) : ℂ) +
    (((-ω₀ ^ 3 + (a + gx) * ω₀ : ℝ) : ℂ) * Complex.I)
  have hfun :
      (fun b : ℝ ↦
        Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (rosslerCoupledJacobian a b d gx gz).charpoly) =
      fun b : ℝ ↦ (b : ℂ) * c₁ + c₀ := by
    ext b
    simpa [c₁, c₀, add_assoc] using aeval_rosslerCoupledJacobian_charpoly_at_imag a b d gx gz ω₀
  have hid : HasDerivAt (fun b : ℝ ↦ (b : ℂ)) 1 b₀ := (hasDerivAt_id b₀).ofReal_comp
  have hd : HasDerivAt (fun b : ℝ ↦ (b : ℂ) * c₁ + c₀) c₁ b₀ := by
    simpa using (hid.mul_const c₁).add_const c₀
  rw [hfun, hd.deriv]

/-- **Poincaré–Andronov–Hopf Bifurcation for Coupled Rössler Systems**:
for `c = 0`, any `C^(k+1)` (`1 ≤ k`) bivariate coupling `f : ℝ → ℝ → ℝ` with `f 0 0 = 0` and
Fréchet derivative `gx • fst + gz • snd` at `(0, 0)`, and any Hopf point `(a, b₀, d, ω₀)`
satisfying `0 < ω₀`, `d - b₀ - gz ≠ 0`, `ω₀ ^ 2 = a + gx + b₀ * (gz - d)`,
`(d - b₀ - gz) * ω₀ ^ 2 = a * (d - gz) - b₀ * gx`, and
`(ω₀ ^ 2 - gx) + (d - b₀ - gz) * (d - gz) ≠ 0`, there exists a `C^k` branch of genuinely
non-constant periodic orbits `(bBranch ε, TBranch ε, orb ε)` solving
`ODE.IsRosslerCoupledSol a (bBranch ε) 0 d f (orb ε)`. -/
theorem exists_hopf_periodicOrbit_branch_rosslerCoupled
    {a b₀ d gx gz ω₀ : ℝ} {k : ℕ∞} (hk : 1 ≤ k) (hω₀ : 0 < ω₀)
    {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ (k + 1) (Function.uncurry f))
    (hf00 : f 0 0 = 0)
    (hfderiv : HasFDerivAt (Function.uncurry f)
      (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gz • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hr : d - b₀ - gz ≠ 0)
    (hω_sq : ω₀ ^ 2 = a + gx + b₀ * (gz - d))
    (hdet_eq : (d - b₀ - gz) * ω₀ ^ 2 = a * (d - gz) - b₀ * gx)
    (htrans : (ω₀ ^ 2 - gx) + (d - b₀ - gz) * (d - gz) ≠ 0) :
    ∃ (ε₀ : ℝ) (u₀ : Fin 3 → ℝ) (bBranch TBranch : ℝ → ℝ) (wBranch : ℝ → Fin 3 → ℝ)
        (orb : ℝ → ℝ → Fin 3 → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k bBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      bBranch 0 = b₀ ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = ε • (u₀ + wBranch ε) ∧
        IsRosslerCoupledSol a (bBranch ε) 0 d f (orb ε) ∧
        (ε ≠ 0 → orb ε 0 ≠ 0 ∧ rosslerCoupledField a (bBranch ε) 0 d f (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  let r : ℝ := d - b₀ - gz
  let J : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun b ↦ rosslerCoupledJacobian a b d gx gz
  have hF_cd : ContDiffOn ℝ (k + 1)
      (Function.uncurry fun b p ↦ rosslerCoupledField a b 0 d f p) (Set.univ ×ˢ Set.univ) :=
    (contDiff_rosslerCoupledField_param a 0 d hf).contDiffOn
  have hF_eq : ∀ b ∈ (Set.univ : Set ℝ), rosslerCoupledField a b 0 d f 0 = 0 := by
    intro b _
    ext i
    fin_cases i <;> simp [hf00]
  have hJ : ∀ b ∈ (Set.univ : Set ℝ), HasFDerivAt (rosslerCoupledField a b 0 d f)
      (LinearMap.toContinuousLinearMap (J b).mulVecLin) 0 := by
    intro b _
    exact hasFDerivAt_rosslerCoupledField a b 0 d gx gz 0 (by simpa using hfderiv)
  have hcp0 : (J b₀).charpoly = (X + C r) * (X ^ 2 + C (ω₀ ^ 2)) :=
    rosslerCoupledJacobian_charpoly_hopf hω_sq hdet_eq
  have hquad0 : Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (X ^ 2 + C (ω₀ ^ 2)) = 0 := by
    simp only [map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap, mul_pow, Complex.I_sq]
    ring
  have hroot : Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (J b₀).charpoly = 0 := by
    rw [hcp0, map_mul, hquad0, mul_zero]
  have hderiv_poly :
      Polynomial.derivative ((X + C r) * (X ^ 2 + C (ω₀ ^ 2))) =
        (X ^ 2 + C (ω₀ ^ 2)) + (X + C r) * (2 * X) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, add_zero, one_mul]
    simp [map_ofNat]
  have hderiv_val :
      Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (Polynomial.derivative (J b₀).charpoly) =
        (Complex.I * (ω₀ : ℂ) + (r : ℂ)) * (2 * (Complex.I * (ω₀ : ℂ))) := by
    rw [hcp0, hderiv_poly, map_add, hquad0, zero_add, map_mul, map_add, aeval_X, aeval_C,
      map_mul, map_ofNat, aeval_X]
    rfl
  have hir_ne : Complex.I * (ω₀ : ℂ) + (r : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, Complex.zero_re] at hre
    exact hr hre
  have hsimple :
      Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (Polynomial.derivative (J b₀).charpoly) ≠ 0 := by
    rw [hderiv_val]
    exact mul_ne_zero hir_ne
      (mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω₀.ne')))
  have hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * (ω₀ : ℂ)) (J b₀).charpoly ≠ 0 := by
    intro m hm1 hm_1 h0
    rw [hcp0, map_mul, mul_eq_zero] at h0
    rcases h0 with hlin | hquad
    · have hre := congrArg Complex.re hlin
      simp only [map_add, aeval_X, aeval_C, Complex.coe_algebraMap, Complex.add_re,
        Complex.mul_re, Complex.I_re, Complex.intCast_re, zero_mul, Complex.I_im,
        Complex.intCast_im, mul_zero, sub_self, Complex.ofReal_re, zero_add,
        Complex.ofReal_im, Complex.zero_re] at hre
      exact hr hre
    · have hfac :
          Polynomial.aeval (Complex.I * (m : ℂ) * (ω₀ : ℂ)) (X ^ 2 + C (ω₀ ^ 2)) =
            ((1 - m ^ 2 : ℤ) : ℂ) * (ω₀ : ℂ) ^ 2 := by
        simp only [map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
          Int.cast_sub, Int.cast_one, Int.cast_pow]
        have hsq : (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 2 =
            -((m : ℂ) ^ 2) * (ω₀ : ℂ) ^ 2 := by
          calc (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 2
              = Complex.I ^ 2 * (m : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 := by ring
            _ = -((m : ℂ) ^ 2) * (ω₀ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        rw [hsq]
        ring
      rw [hfac, mul_eq_zero] at hquad
      rcases hquad with hm_sq | hω_zero
      · have hint : (1 - m ^ 2 : ℤ) = 0 := Int.cast_eq_zero.mp hm_sq
        rcases sq_eq_one_iff.mp (by omega : m ^ 2 = 1) with rfl | rfl <;> contradiction
      · exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω₀.ne')) hω_zero
  have htrans_cx :
      (-(deriv (fun b : ℝ ↦ Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (J b).charpoly) b₀) /
        Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (Polynomial.derivative (J b₀).charpoly)).re ≠
          0 := by
    let num : ℂ := -(((ω₀ ^ 2 - gx : ℝ) : ℂ) + ((gz - d) * ω₀ : ℝ) * Complex.I)
    let den : ℂ := ((-2 * ω₀ ^ 2 : ℝ) : ℂ) + ((2 * r * ω₀ : ℝ) : ℂ) * Complex.I
    have hnum_eq :
        -(deriv (fun b : ℝ ↦ Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (J b).charpoly) b₀) = num := by
      rw [deriv_aeval_rosslerCoupledJacobian_charpoly]
    have hden_eq :
        Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (Polynomial.derivative (J b₀).charpoly) = den := by
      rw [hderiv_val]
      dsimp [den]
      push_cast
      linear_combination 2 * (ω₀ : ℂ) ^ 2 * Complex.I_sq
    have hden_ne : den ≠ 0 := by
      rw [← hden_eq]
      exact hsimple
    have hns_pos : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden_ne
    rw [hnum_eq, hden_eq, Complex.div_re, ← add_div]
    have hnum_re : num.re = -(ω₀ ^ 2 - gx) := by
      dsimp [num]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hnum_im : num.im = -((gz - d) * ω₀) := by
      dsimp [num]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hden_re : den.re = -2 * ω₀ ^ 2 := by
      dsimp [den]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hden_im : den.im = 2 * r * ω₀ := by
      dsimp [den]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hdot : num.re * den.re + num.im * den.im =
        2 * ω₀ ^ 2 * ((ω₀ ^ 2 - gx) + r * (d - gz)) := by
      rw [hnum_re, hnum_im, hden_re, hden_im]
      ring
    rw [hdot]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω₀.ne')) htrans)
      hns_pos.ne'
  obtain ⟨ε₀, u₀, bB, TB, wB, orb, hε₀, hu₀, hb_cd, hT_cd, hw_cd, hb0, hT0, hw0, horb⟩ :=
    exists_hopf_periodicOrbit_branch_matrix (U := Set.univ) (Ω := Set.univ)
      (f := fun b p ↦ rosslerCoupledField a b 0 d f p) (xStar := fun _ ↦ 0) (J := J)
      (μ₀ := b₀) (ω₀ := ω₀) isOpen_univ isOpen_univ (mem_univ b₀) (mem_univ 0) hk hω₀
      hF_cd contDiff_const.contDiffOn hF_eq hJ hroot hsimple hnonres htrans_cx
  refine ⟨ε₀, u₀, bB, TB, wB, orb, hε₀, hu₀, hb_cd, hT_cd, hw_cd, hb0, hT0, hw0,
    fun ε hε ↦ ?_⟩
  obtain ⟨-, hTp, hper, horb0, hode, hne⟩ := horb ε hε
  refine ⟨hTp, hper, by simpa using horb0, fun t ↦ (hode t).2, fun hε0 ↦ ?_⟩
  simpa using hne hε0

end HopfBifurcation

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for linear Hurwitz stability and local asymptotic stability of the
uncoupled Rössler system (`f = fun _ _ ↦ 0`, `a = 1`, `b = -1`, `c = 0`, `d = 1`): the Jacobian
has trace `-2`, order-`2` principal minor sum `2`, and determinant `-1`, satisfying all cubic
Routh–Hurwitz inequalities and making `0` locally asymptotically stable. -/
theorem rosslerCoupledField_linear_stable_witness :
    (rosslerCoupledJacobian 1 (-1) 1 0 0).IsHurwitzStable ∧
      IsLocallyAsymptoticallyStable (rosslerCoupledField 1 (-1) 0 1 fun _ _ ↦ 0) 0 := by
  have hhur : (rosslerCoupledJacobian 1 (-1) 1 0 0).IsHurwitzStable := by
    rw [isHurwitzStable_rosslerCoupledJacobian_iff]
    norm_num
  have hfderiv : HasFDerivAt (Function.uncurry fun _ _ : ℝ ↦ (0 : ℝ))
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) ((0 : ℝ), (0 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp)
  have hstab : IsLocallyAsymptoticallyStable (rosslerCoupledField 1 (-1) 0 1 fun _ _ ↦ 0) 0 :=
    isLocallyAsymptoticallyStable_rosslerCoupled_of_hurwitz rfl hfderiv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hhur, hstab⟩

/-- Active Hopf periodic-orbit witness for the classical Rössler system at `c = 0`
(`f(x, z) = x * z`, `a = 1`, `b₀ = 0`, `d = 1`, `ω₀ = 1`): produces a `C^∞` branch of genuinely
non-constant periodic orbits solving
`ODE.IsRosslerCoupledSol 1 (bBranch ε) 0 1 (fun x z ↦ x * z) (orb ε)`. -/
theorem rosslerCoupledField_hopf_periodic_witness :
    ∃ (ε₀ : ℝ) (u₀ : Fin 3 → ℝ) (bBranch TBranch : ℝ → ℝ) (wBranch : ℝ → Fin 3 → ℝ)
        (orb : ℝ → ℝ → Fin 3 → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ ∞ bBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ ∞ TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ ∞ wBranch (Ioo (-ε₀) ε₀) ∧
      bBranch 0 = 0 ∧ TBranch 0 = 2 * Real.pi ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = ε • (u₀ + wBranch ε) ∧
        IsRosslerCoupledSol 1 (bBranch ε) 0 1 (fun x z ↦ x * z) (orb ε) ∧
        (ε ≠ 0 → orb ε 0 ≠ 0 ∧
          rosslerCoupledField 1 (bBranch ε) 0 1 (fun x z ↦ x * z) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  let f : ℝ → ℝ → ℝ := fun x z ↦ x * z
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) (Function.uncurry f) :=
    contDiff_fst.mul contDiff_snd
  have hfderiv : HasFDerivAt (Function.uncurry f)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    have hmul := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ)))).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ))))
    exact hmul.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp)
  obtain ⟨ε₀, u₀, bB, TB, wB, orb, hε₀, hu₀, hb_cd, hT_cd, hw_cd, hb0, hT0, hw0, horb⟩ :=
    exists_hopf_periodicOrbit_branch_rosslerCoupled (a := 1) (b₀ := 0) (d := 1)
      (gx := 0) (gz := 0) (ω₀ := 1) (k := ⊤) le_top zero_lt_one hf_cd (mul_zero 0) hfderiv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ε₀, u₀, bB, TB, wB, orb, hε₀, hu₀, hb_cd, hT_cd, hw_cd, hb0, by simpa using hT0, hw0,
    horb⟩

/-- Sharpness witness for the cubic Routh–Hurwitz cross-inequality on the classical Rössler
system (`f(x, z) = x * z`, `a = 1`, `b = 1 / 2`, `c = 0`, `d = 1`): all three coefficient sign
conditions hold (`trace = -1 / 2 < 0`, `principalMinorSum 2 = 1 / 2 > 0`, `det = -1 < 0`), while
`a * (d - gz) - b * gx = 1 > 1 / 4 = (d - b - gz) * (a + gx + b * (gz - d))`, so the Jacobian is
not Hurwitz stable and `0` is not Lyapunov stable. -/
theorem rosslerCoupledField_instability_sharpness_witness :
    let J := rosslerCoupledJacobian 1 (1 / 2) 1 0 0
    J.trace < 0 ∧ 0 < J.principalMinorSum 2 ∧ J.det < 0 ∧
    J.det < J.trace * J.principalMinorSum 2 ∧
    ¬ J.IsHurwitzStable ∧
    ¬ IsLyapunovStable (rosslerCoupledField 1 (1 / 2) 0 1 (fun x z ↦ x * z)) 0 := by
  dsimp only
  set J := rosslerCoupledJacobian 1 (1 / 2) 1 0 0
  have htr : J.trace = -(1 / 2 : ℝ) := by
    rw [rosslerCoupledJacobian_trace]; norm_num
  have hm2 : J.principalMinorSum 2 = (1 / 2 : ℝ) := by
    rw [rosslerCoupledJacobian_principalMinorSum_two]; norm_num
  have hdet : J.det = -1 := by
    rw [rosslerCoupledJacobian_det]; norm_num
  have hnot_hur : ¬ J.IsHurwitzStable := by
    rw [isHurwitzStable_rosslerCoupledJacobian_iff]
    norm_num
  have h0_eq : rosslerCoupledField 1 (1 / 2) 0 1 (fun x z ↦ x * z) 0 = 0 := by
    ext i
    fin_cases i <;> simp
  have hf_cd : ContDiffAt ℝ 1 (rosslerCoupledField 1 (1 / 2) 0 1 (fun x z ↦ x * z)) 0 :=
    ((contDiff_rosslerCoupledField (n := ⊤) 1 (1 / 2) 0 1
      (contDiff_fst.mul contDiff_snd)).of_le le_top).contDiffAt
  have hfderiv : HasFDerivAt (rosslerCoupledField 1 (1 / 2) 0 1 (fun x z ↦ x * z))
      (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    have hmul := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ)))).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ))))
    exact hasFDerivAt_rosslerCoupledField 1 (1 / 2) 0 1 0 0 0
      (hmul.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp))
  have hnot_stab :
      ¬ IsLyapunovStable (rosslerCoupledField 1 (1 / 2) 0 1 (fun x z ↦ x * z)) 0 :=
    PaperLib.ODE.not_isLyapunovStable_fin_three_of_contDiffAt_violation h0_eq hf_cd hfderiv
      (Or.inr (Or.inr (Or.inl ⟨by rw [hdet]; norm_num, by rw [htr, hm2, hdet]; norm_num⟩)))
  exact ⟨by rw [htr]; norm_num, by rw [hm2]; norm_num, by rw [hdet]; norm_num,
    by rw [htr, hm2, hdet]; norm_num, hnot_hur, hnot_stab⟩

end Witnesses

end ODE

end
