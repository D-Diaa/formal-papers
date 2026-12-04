module

public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Circle.MapLift
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# $C^1$ Expanding Circle Endomorphisms, Transfer Operator, and Topological Conjugacy

$C^1$ circle endomorphism lifts, inverse-branch Ruelle transfer operators, Lebesgue-preserving
derivative expansion (`1 < deriv F`), topological conjugacy to `circleMulMap p` via Banach
contraction on $C(\mathbb{S}, \mathbb{R})$, and concrete non-vacuity and sharpness witnesses on
`UnitAddCircle`.

## Main declarations

- `Dynamics.IsCircleC1Lift`, `Dynamics.IsCircleC1Endo`, `Dynamics.IsCircleExpanding`,
  `Dynamics.IsCircleHolder1Alpha`: predicates for $C^1$ lifts of degree $p$, $C^1$ endomorphisms,
  expanding $C^1$ endomorphisms, and $C^{1+\alpha}$ lifts, with `_def`/`_iff` APIs, derivative
  periodicity and continuity (`Dynamics.IsCircleC1Lift.periodic_deriv`,
  `Dynamics.IsCircleC1Lift.continuous_deriv`), and derivative positivity
  (`Dynamics.IsCircleExpanding.deriv_pos`).
- `Dynamics.liftSymm`, `Dynamics.circleTransferOp`, `Dynamics.periodic_circleTransferOp`,
  `Dynamics.continuous_circleTransferOp`, `Dynamics.intervalIntegral_circleTransferOp`,
  `Dynamics.volume_measurePreserving_iff_circleTransferOp_one`,
  `Dynamics.one_lt_deriv_of_measurePreserving`,
  `Dynamics.exists_one_lt_le_deriv_of_measurePreserving`: global inverse lifts, inverse-branch
  transfer operator change-of-variables on $[0, 1]$, Haar-measure preservation characterization, and
  uniform expansion (`1 < a ≤ deriv F`).
- `Dynamics.exists_homeomorph_semiconj_circleMulMap`,
  `Dynamics.exists_homeomorph_semiconj_circleMulMap_of_measurePreserving`: topological conjugacy
  of expanding circle endomorphisms (and measure-preserving $C^1$ lifts) to `circleMulMap p`.
- Concrete witnesses: `Dynamics.isCircleExpanding_circleMulMap_two`,
  `Dynamics.isCircleHolder1Alpha_circleMulMap_two`,
  `Dynamics.not_isCircleExpanding_circleMulMap_one`,
  `Dynamics.not_one_lt_deriv_circleMulMap_one`, and the nonlinear expanding witness
  `Dynamics.nonAffineExpandingCircleMap`.
-/

public section

namespace Dynamics

open Function MeasureTheory Set
open scoped ContDiff Topology

section Predicates

/-- $F : \mathbb{R} \to \mathbb{R}$ is a $C^1$ lift of degree $p \in \mathbb{N}$ of
$f : \mathbb{S} \to \mathbb{S}$ if $F$ lifts $f$ continuously, has lift degree $p$, and belongs
to $C^1(\mathbb{R})$. -/
@[expose] def IsCircleC1Lift (p : ℕ) (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  IsCircleMapLift F f ∧ circleLiftDegree F = (p : ℤ) ∧ ContDiff ℝ 1 F

/-- Definitional unfolding of `Dynamics.IsCircleC1Lift`. -/
lemma isCircleC1Lift_def (p : ℕ) (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleC1Lift p F f =
      (IsCircleMapLift F f ∧ circleLiftDegree F = (p : ℤ) ∧ ContDiff ℝ 1 F) := rfl

/-- Equivalence characterization of `Dynamics.IsCircleC1Lift`. -/
@[simp, grind =] lemma isCircleC1Lift_iff (p : ℕ) (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleC1Lift p F f ↔
      IsCircleMapLift F f ∧ circleLiftDegree F = (p : ℤ) ∧ ContDiff ℝ 1 F := Iff.rfl

/-- Underlying continuous lift property of a $C^1$ circle lift. -/
theorem IsCircleC1Lift.toIsCircleMapLift {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : IsCircleMapLift F f := hF.1

/-- Lift degree equality $\mathrm{circleLiftDegree}(F) = p$ of a $C^1$ lift. -/
theorem IsCircleC1Lift.circleLiftDegree_eq {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : circleLiftDegree F = (p : ℤ) := hF.2.1

/-- $C^1$ regularity of a $C^1$ circle lift $F : \mathbb{R} \to \mathbb{R}$. -/
theorem IsCircleC1Lift.contDiff {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : ContDiff ℝ 1 F := hF.2.2

/-- Continuity of a $C^1$ circle lift $F : \mathbb{R} \to \mathbb{R}$. -/
theorem IsCircleC1Lift.continuous_lift {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : Continuous F := hF.toIsCircleMapLift.continuous_lift

/-- Continuity of the projected circle map $f : \mathbb{S} \to \mathbb{S}$. -/
theorem IsCircleC1Lift.continuous_circleMap {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : Continuous f := hF.toIsCircleMapLift.continuous_circleMap

/-- Differentiability everywhere on $\mathbb{R}$ of a $C^1$ circle lift. -/
theorem IsCircleC1Lift.differentiable {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : Differentiable ℝ F :=
  hF.contDiff.differentiable one_ne_zero

/-- Pointwise derivative witness `HasDerivAt F (deriv F x) x` for a $C^1$ lift. -/
theorem IsCircleC1Lift.hasDerivAt {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (x : ℝ) : HasDerivAt F (deriv F x) x :=
  (hF.differentiable x).hasDerivAt

/-- Continuity of the derivative $F' : \mathbb{R} \to \mathbb{R}$ of a $C^1$ lift. -/
theorem IsCircleC1Lift.continuous_deriv {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : Continuous (deriv F) :=
  hF.contDiff.continuous_deriv_one

/-- Period-$1$ translation equivariance $F(x + 1) = F(x) + p$ for a degree-$p$ $C^1$ lift. -/
theorem IsCircleC1Lift.map_add_one {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (x : ℝ) : F (x + 1) = F x + (p : ℝ) := by
  have h := hF.toIsCircleMapLift.map_add_one_eq_add_degree x
  rw [hF.circleLiftDegree_eq, Int.cast_natCast] at h
  exact h

/-- Integer translation equivariance $F(x + k) = F(x) + k \cdot p$ for a degree-$p$ $C^1$ lift. -/
theorem IsCircleC1Lift.map_add_int {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (x : ℝ) (k : ℤ) : F (x + k) = F x + k * (p : ℝ) := by
  have h := hF.toIsCircleMapLift.map_add_int_eq_add_mul_degree x k
  rw [hF.circleLiftDegree_eq, Int.cast_natCast] at h
  exact h

/-- Periodicity `Periodic (deriv F) 1` of the derivative of a $C^1$ circle lift. -/
theorem IsCircleC1Lift.periodic_deriv {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : Periodic (deriv F) 1 := fun x ↦ by
  have hfun : (fun t : ℝ ↦ F (t + 1)) = fun t ↦ F t + (p : ℝ) := funext hF.map_add_one
  calc
    deriv F (x + 1) = deriv (fun t : ℝ ↦ F (t + 1)) x := (deriv_comp_add_const F 1 x).symm
    _ = deriv (fun t : ℝ ↦ F t + (p : ℝ)) x := by rw [hfun]
    _ = deriv F x := deriv_add_const (p : ℝ)

/-- Composition of $C^1$ circle lifts has degree equal to the product of the degrees. -/
theorem IsCircleC1Lift.comp {p q : ℕ} {F G : ℝ → ℝ} {f g : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hG : IsCircleC1Lift q G g) :
    IsCircleC1Lift (p * q) (F ∘ G) (f ∘ g) := by
  refine ⟨hF.toIsCircleMapLift.comp hG.toIsCircleMapLift, ?_, hF.contDiff.comp hG.contDiff⟩
  rw [hF.toIsCircleMapLift.circleLiftDegree_comp hG.toIsCircleMapLift,
    hF.circleLiftDegree_eq, hG.circleLiftDegree_eq]
  push_cast
  rfl

/-- Every iterate $F^{[n]}$ of a degree-$p$ $C^1$ lift is a degree-$p^n$ $C^1$ lift of $f^{[n]}$. -/
theorem IsCircleC1Lift.iterate {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (n : ℕ) : IsCircleC1Lift (p ^ n) (F^[n]) (f^[n]) := by
  refine ⟨hF.toIsCircleMapLift.iterate n, ?_, ?_⟩
  · rw [hF.toIsCircleMapLift.circleLiftDegree_iterate n, hF.circleLiftDegree_eq]
    push_cast
    rfl
  · induction n with
    | zero => simpa using contDiff_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact hF.contDiff.comp ih

/-- A $C^1$ circle lift with strictly positive derivative everywhere has degree $p \ge 1$. -/
theorem IsCircleC1Lift.one_le_of_deriv_pos {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) : 1 ≤ p := by
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope F (zero_lt_one' ℝ)
    hF.continuous_lift.continuousOn hF.differentiable.differentiableOn
  have hF1 : F 1 - F 0 = (p : ℝ) := by
    have h0 := hF.map_add_one 0
    rw [zero_add] at h0
    linarith
  have hcp : deriv F c = (p : ℝ) := by rw [hc, hF1, sub_zero, div_one]
  exact Nat.cast_pos (α := ℝ).mp (hcp ▸ hpos c)

/-- A circle map $f : \mathbb{S} \to \mathbb{S}$ is a $C^1$ endomorphism of degree $p$ if it
admits a $C^1$ lift $F$ of degree $p$. -/
@[expose] def IsCircleC1Endo (p : ℕ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ F : ℝ → ℝ, IsCircleC1Lift p F f

/-- Definitional unfolding of `Dynamics.IsCircleC1Endo`. -/
lemma isCircleC1Endo_def (p : ℕ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleC1Endo p f = ∃ F : ℝ → ℝ, IsCircleC1Lift p F f := rfl

/-- Equivalence characterization of `Dynamics.IsCircleC1Endo`. -/
@[simp, grind =] lemma isCircleC1Endo_iff (p : ℕ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleC1Endo p f ↔ ∃ F : ℝ → ℝ, IsCircleC1Lift p F f := Iff.rfl

/-- Every $C^1$ lift witnesses `IsCircleC1Endo`. -/
theorem IsCircleC1Lift.isCircleC1Endo {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) : IsCircleC1Endo p f := ⟨F, hF⟩

/-- Every $C^1$ circle endomorphism is continuous. -/
theorem IsCircleC1Endo.continuous {p : ℕ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleC1Endo p f) : Continuous f :=
  let ⟨_, hF⟩ := hf
  hF.continuous_circleMap

/-- $f : \mathbb{S} \to \mathbb{S}$ is a $C^1$ expanding circle endomorphism of degree $p$ if it
admits a degree-$p$ $C^1$ lift $F$ satisfying $|(F^{[n]})'(x)| \ge D \lambda^n$ uniformly for
some $D > 0$ and $\lambda > 1$. -/
@[expose] def IsCircleExpanding (p : ℕ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
    ∃ D lam : ℝ, 0 < D ∧ 1 < lam ∧ ∀ n : ℕ, ∀ x : ℝ, D * lam ^ n ≤ |deriv (F^[n]) x|

/-- Definitional unfolding of `Dynamics.IsCircleExpanding`. -/
lemma isCircleExpanding_def (p : ℕ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleExpanding p f =
      (∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
        ∃ D lam : ℝ, 0 < D ∧ 1 < lam ∧ ∀ n : ℕ, ∀ x : ℝ, D * lam ^ n ≤ |deriv (F^[n]) x|) := rfl

/-- Equivalence characterization of `Dynamics.IsCircleExpanding`. -/
@[simp, grind =] lemma isCircleExpanding_iff (p : ℕ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleExpanding p f ↔
      ∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
        ∃ D lam : ℝ, 0 < D ∧ 1 < lam ∧ ∀ n : ℕ, ∀ x : ℝ, D * lam ^ n ≤ |deriv (F^[n]) x| :=
  Iff.rfl

/-- Every expanding circle endomorphism is a $C^1$ circle endomorphism. -/
theorem IsCircleExpanding.isCircleC1Endo {p : ℕ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleExpanding p f) : IsCircleC1Endo p f :=
  let ⟨F, hF, _⟩ := hf
  ⟨F, hF⟩

/-- Every $C^1$ lift $F$ of an expanding circle endomorphism of degree $p \ge 2$ has strictly
positive derivative everywhere on $\mathbb{R}$. -/
theorem IsCircleExpanding.deriv_pos {p : ℕ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleExpanding p f) (hp : 2 ≤ p) {F : ℝ → ℝ} (hF : IsCircleC1Lift p F f) :
    ∀ x : ℝ, 0 < deriv F x := by
  obtain ⟨F', hF', D, lam, hD, hlam, hbound⟩ := (isCircleExpanding_iff p f).mp hf
  obtain ⟨k, hk⟩ := hF.toIsCircleMapLift.exists_int_sub_eq_of_isCircleMapLift hF'.toIsCircleMapLift
  have hfun : F = fun t : ℝ ↦ F' t + (k : ℝ) := funext hk
  have hderiv_eq : ∀ x : ℝ, deriv F x = deriv F' x := fun x ↦ by
    rw [hfun, deriv_add_const]
  have hne : ∀ x : ℝ, deriv F x ≠ 0 := fun x ↦ by
    have h1 := hbound 1 x
    rw [Function.iterate_one, pow_one, ← hderiv_eq x] at h1
    have hpos : 0 < D * lam := mul_pos hD (zero_lt_one.trans hlam)
    exact abs_pos.mp (hpos.trans_le h1)
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope F (zero_lt_one' ℝ)
    hF.continuous_lift.continuousOn hF.differentiable.differentiableOn
  have hF1 : F 1 - F 0 = (p : ℝ) := by
    have h0 := hF.map_add_one 0
    rw [zero_add] at h0
    linarith
  have hcp : 0 < deriv F c := by
    rw [hc, hF1, sub_zero, div_one]
    exact_mod_cast (lt_of_lt_of_le zero_lt_two hp)
  intro x
  by_contra! hle
  have hneg : deriv F x < 0 := lt_of_le_of_ne hle (hne x)
  have h0_mem : (0 : ℝ) ∈ uIcc (deriv F x) (deriv F c) := by
    rw [uIcc_of_le (hneg.le.trans hcp.le)]
    exact ⟨hneg.le, hcp.le⟩
  obtain ⟨z, -, hz⟩ :=
    intermediate_value_uIcc hF.continuous_deriv.continuousOn (a := x) (b := c) h0_mem
  exact hne z hz

/-- Every expanding circle endomorphism automatically has degree $p \ge 2$. -/
theorem IsCircleExpanding.two_le {p : ℕ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleExpanding p f) : 2 ≤ p := by
  obtain ⟨F, hF, D, lam, hD, hlam, hbound⟩ := (isCircleExpanding_iff p f).mp hf
  by_contra! hlt
  have hp1 : p ≤ 1 := Nat.lt_succ_iff.mp hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / D) hlam
  have hFn := hF.iterate n
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope (F^[n]) (zero_lt_one' ℝ)
    hFn.continuous_lift.continuousOn hFn.differentiable.differentiableOn
  have hdiff : F^[n] 1 - F^[n] 0 = ((p ^ n : ℕ) : ℝ) := by
    have h0 := hFn.map_add_one 0
    rw [zero_add] at h0
    linarith
  have hderiv_le : |deriv (F^[n]) c| ≤ 1 := by
    rw [hc, hdiff, sub_zero, div_one, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow]
    exact pow_le_one₀ (Nat.cast_nonneg p) (by exact_mod_cast hp1)
  have hlam_gt : 1 < D * lam ^ n := by
    have hmul := mul_lt_mul_of_pos_left hn hD
    rw [mul_one_div, div_self hD.ne'] at hmul
    exact hmul
  linarith [hbound n c]

/-- A degree-$p$ $C^1$ circle lift whose derivative is uniformly bounded below by $\lambda > 1$
induces an expanding circle endomorphism. -/
theorem IsCircleC1Lift.isCircleExpanding_of_le_deriv {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f) {lam : ℝ} (hlam : 1 < lam)
    (hbound : ∀ x : ℝ, lam ≤ deriv F x) : IsCircleExpanding p f := by
  refine ⟨F, hF, 1, lam, zero_lt_one, hlam, fun n x ↦ ?_⟩
  have hpow : ∀ m : ℕ, ∀ y : ℝ, lam ^ m ≤ deriv (F^[m]) y := fun m ↦ by
    induction m with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ', deriv_comp y (hF.differentiable _)
        ((hF.iterate k).differentiable _), pow_succ']
      exact mul_le_mul (hbound _) (ih y) (pow_nonneg (zero_le_one.trans hlam.le) k)
        (zero_le_one.trans (hlam.le.trans (hbound _)))
  rw [one_mul]
  exact (hpow n x).trans (le_abs_self _)

/-- A circle map $f : \mathbb{S} \to \mathbb{S}$ is of class $C^{1+\alpha}$ ($0 < \alpha \le 1$)
with degree $p$ if it admits a degree-$p$ $C^1$ lift $F$ whose derivative is locally
$\alpha$-Hölder on $\mathbb{R}$. -/
@[expose] def IsCircleHolder1Alpha (p : ℕ) (α : ℝ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
    ∃ d D : ℝ, 0 < d ∧ d < 1 ∧ 0 < D ∧
      ∀ x y : ℝ, |x - y| < d → |deriv F x - deriv F y| ≤ D * |x - y| ^ α

/-- Definitional unfolding of `Dynamics.IsCircleHolder1Alpha`. -/
lemma isCircleHolder1Alpha_def (p : ℕ) (α : ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleHolder1Alpha p α f =
      (0 < α ∧ α ≤ 1 ∧ ∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
        ∃ d D : ℝ, 0 < d ∧ d < 1 ∧ 0 < D ∧
          ∀ x y : ℝ, |x - y| < d → |deriv F x - deriv F y| ≤ D * |x - y| ^ α) := rfl

/-- Equivalence characterization of `Dynamics.IsCircleHolder1Alpha`. -/
@[simp, grind =] lemma isCircleHolder1Alpha_iff (p : ℕ) (α : ℝ)
    (f : UnitAddCircle → UnitAddCircle) :
    IsCircleHolder1Alpha p α f ↔
      0 < α ∧ α ≤ 1 ∧ ∃ F : ℝ → ℝ, IsCircleC1Lift p F f ∧
        ∃ d D : ℝ, 0 < d ∧ d < 1 ∧ 0 < D ∧
          ∀ x y : ℝ, |x - y| < d → |deriv F x - deriv F y| ≤ D * |x - y| ^ α := Iff.rfl

/-- Every $C^{1+\alpha}$ circle endomorphism is a $C^1$ circle endomorphism. -/
theorem IsCircleHolder1Alpha.isCircleC1Endo {p : ℕ} {α : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleHolder1Alpha p α f) : IsCircleC1Endo p f :=
  let ⟨_, _, F, hF, _⟩ := hf
  ⟨F, hF⟩

end Predicates

section InverseAndTransferOperator

private lemma surjective_of_continuous_of_map_add_nat {p : ℕ} {F : ℝ → ℝ}
    (hFc : Continuous F) (hp : 1 ≤ p) (hper : ∀ x : ℝ, F (x + 1) = F x + (p : ℝ)) :
    Surjective F := fun y ↦ by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hshift (k : ℤ) : F (k : ℝ) = F 0 + (k : ℝ) * (p : ℝ) := by
    simpa using AddCircle.lift_add_int_mul_of_degree (T := 1) hper 0 k
  let k₁ : ℤ := ⌊(y - F 0) / (p : ℝ)⌋
  let k₂ : ℤ := ⌈(y - F 0) / (p : ℝ)⌉
  have hk_le : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.floor_le_ceil ((y - F 0) / (p : ℝ))
  have hlow : F (k₁ : ℝ) ≤ y := by
    have hmul : (k₁ : ℝ) * (p : ℝ) ≤ (y - F 0) / (p : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) hp_pos.le
    rw [div_mul_cancel₀ _ hp_pos.ne'] at hmul
    rw [hshift k₁]
    linarith
  have hhigh : y ≤ F (k₂ : ℝ) := by
    have hmul : (y - F 0) / (p : ℝ) * (p : ℝ) ≤ (k₂ : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (Int.le_ceil _) hp_pos.le
    rw [div_mul_cancel₀ _ hp_pos.ne'] at hmul
    rw [hshift k₂]
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hk_le hFc.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩

private noncomputable def liftHomeomorph {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F) :
    ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective F hmono hsurj).toHomeomorph

/-- Global right/left inverse of a strictly monotone surjective real lift `F : ℝ → ℝ`. -/
@[expose] noncomputable def liftSymm (F : ℝ → ℝ) : ℝ → ℝ := Function.invFun F

/-- Definitional unfolding of `Dynamics.liftSymm`. -/
lemma liftSymm_def (F : ℝ → ℝ) : liftSymm F = Function.invFun F := rfl

private lemma liftHomeomorph_symm_eq {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F)
    (y : ℝ) : (liftHomeomorph hmono hsurj).symm y = liftSymm F y := by
  have heq : F ((liftHomeomorph hmono hsurj).symm y) = y :=
    (StrictMono.orderIsoOfSurjective F hmono hsurj).apply_symm_apply y
  conv_rhs => rw [← heq]
  exact (Function.leftInverse_invFun hmono.injective _).symm

/-- Left inverse property `liftSymm F (F x) = x` for a strictly monotone function `F`. -/
theorem liftSymm_apply_self {F : ℝ → ℝ} (hmono : StrictMono F) (x : ℝ) :
    liftSymm F (F x) = x :=
  Function.leftInverse_invFun hmono.injective x

/-- Right inverse property `F (liftSymm F y) = y` for a surjective function `F`. -/
theorem apply_liftSymm {F : ℝ → ℝ} (hsurj : Surjective F) (y : ℝ) :
    F (liftSymm F y) = y :=
  Function.rightInverse_invFun hsurj y

/-- Translation equivariance `liftSymm F (y + p) = liftSymm F y + 1` for a bijective lift
satisfying $F(x + 1) = F(x) + p$. -/
theorem liftSymm_add_nat {p : ℕ} {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + (p : ℝ)) (y : ℝ) :
    liftSymm F (y + (p : ℝ)) = liftSymm F y + 1 := by
  apply hmono.injective
  rw [apply_liftSymm hsurj, hper, apply_liftSymm hsurj]

/-- Strict monotonicity of the global inverse `liftSymm F`. -/
theorem strictMono_liftSymm {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F) :
    StrictMono (liftSymm F) := by
  intro y₁ y₂ hlt
  by_contra hle
  push Not at hle
  have h1 := hmono.monotone hle
  rw [apply_liftSymm hsurj y₁, apply_liftSymm hsurj y₂] at h1
  linarith

/-- Continuity of the global inverse `liftSymm F`. -/
theorem continuous_liftSymm {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F) :
    Continuous (liftSymm F) := by
  have heq : liftSymm F = ⇑(liftHomeomorph hmono hsurj).symm :=
    funext fun y ↦ (liftHomeomorph_symm_eq hmono hsurj y).symm
  rw [heq]
  exact (liftHomeomorph hmono hsurj).symm.continuous

/-- Strict monotonicity of a $C^1$ circle lift with strictly positive derivative everywhere. -/
theorem IsCircleC1Lift.strictMono {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) : StrictMono F :=
  strictMono_of_hasDerivAt_pos hF.hasDerivAt hpos

/-- Surjectivity of a $C^1$ circle lift with strictly positive derivative everywhere. -/
theorem IsCircleC1Lift.surjective {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) : Surjective F :=
  surjective_of_continuous_of_map_add_nat hF.continuous_lift
    (hF.one_le_of_deriv_pos hpos) hF.map_add_one

/-- Bijectivity of a $C^1$ circle lift with strictly positive derivative everywhere. -/
theorem IsCircleC1Lift.bijective {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) : Bijective F :=
  ⟨(hF.strictMono hpos).injective, hF.surjective hpos⟩

/-- Pointwise derivative `(deriv F (liftSymm F y))⁻¹` of the inverse lift `liftSymm F`. -/
theorem hasDerivAt_liftSymm {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) (y : ℝ) :
    HasDerivAt (liftSymm F) (deriv F (liftSymm F y))⁻¹ y := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  exact HasDerivAt.of_local_left_inverse (continuous_liftSymm hmono hsurj).continuousAt
    (hF.hasDerivAt (liftSymm F y)) (hpos _).ne'
    (Filter.Eventually.of_forall (apply_liftSymm hsurj))

/-- Continuous differentiability of class $C^1$ of the inverse lift `liftSymm F`. -/
theorem contDiff_liftSymm {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) :
    ContDiff ℝ 1 (liftSymm F) := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  let e := liftHomeomorph hmono hsurj
  have he_coe : (e : ℝ → ℝ) = F := by
    ext x
    change (StrictMono.orderIsoOfSurjective F hmono hsurj) x = F x
    simp
  have he_symm : (e.symm : ℝ → ℝ) = liftSymm F :=
    funext fun y ↦ liftHomeomorph_symm_eq hmono hsurj y
  rw [← he_symm]
  refine e.contDiff_symm_deriv (f' := deriv F) (fun x ↦ (hpos x).ne') (fun x ↦ ?_) ?_
  · rw [he_coe]; exact hF.hasDerivAt x
  · rw [he_coe]; exact hF.contDiff

/-- Inverse-branch Ruelle transfer operator associated with a lift $F$ of degree $p$:
$$\mathcal{L}_F \varphi(y) = \sum_{j=0}^{p-1} \frac{\varphi(F^{-1}(y + j))}{F'(F^{-1}(y + j))}.$$ -/
@[expose] noncomputable def circleTransferOp (p : ℕ) (F φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin p, φ (liftSymm F (y + (j : ℝ))) / deriv F (liftSymm F (y + (j : ℝ)))

/-- Definitional unfolding of `Dynamics.circleTransferOp`. -/
lemma circleTransferOp_def (p : ℕ) (F φ : ℝ → ℝ) (y : ℝ) :
    circleTransferOp p F φ y =
      ∑ j : Fin p, φ (liftSymm F (y + (j : ℝ))) / deriv F (liftSymm F (y + (j : ℝ))) := rfl

/-- If $\varphi$ is $1$-periodic, then `circleTransferOp p F φ` is $1$-periodic. -/
theorem periodic_circleTransferOp {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x)
    {φ : ℝ → ℝ} (hφ : Periodic φ 1) : Periodic (circleTransferOp p F φ) 1 := by
  have hp1 : 1 ≤ p := hF.one_le_of_deriv_pos hpos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  intro y
  rw [circleTransferOp_def, circleTransferOp_def, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    add_comm]
  congr 1
  · simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero]
    rw [show y + 1 + (m : ℝ) = y + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      liftSymm_add_nat hmono hsurj hF.map_add_one y, hφ, hF.periodic_deriv]
  · congr 1
    funext j
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [add_assoc y 1 (j : ℝ), add_comm 1 (j : ℝ)]

/-- If $\varphi$ is continuous on $\mathbb{R}$, then `circleTransferOp p F φ` is continuous. -/
theorem continuous_circleTransferOp {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (circleTransferOp p F φ) := by
  have hsymm := continuous_liftSymm (hF.strictMono hpos) (hF.surjective hpos)
  rw [show circleTransferOp p F φ = fun y ↦ ∑ j : Fin p,
      φ (liftSymm F (y + (j : ℝ))) / deriv F (liftSymm F (y + (j : ℝ))) from
    funext fun y ↦ circleTransferOp_def p F φ y]
  have hterm : ∀ j : Fin p, Continuous fun y : ℝ ↦
      φ (liftSymm F (y + (j : ℝ))) / deriv F (liftSymm F (y + (j : ℝ))) := fun j ↦ by
    have harg : Continuous (fun y : ℝ ↦ liftSymm F (y + (j : ℝ))) :=
      hsymm.comp (continuous_id.add continuous_const)
    exact (hφ.comp harg).div (hF.continuous_deriv.comp harg) fun y ↦ (hpos _).ne'
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hadd : Continuous fun y : ℝ ↦
        φ (liftSymm F (y + (a : ℝ))) / deriv F (liftSymm F (y + (a : ℝ))) +
          ∑ j ∈ s, φ (liftSymm F (y + (j : ℝ))) / deriv F (liftSymm F (y + (j : ℝ))) :=
      (hterm a).add ih
    simpa [Finset.sum_insert ha] using hadd

/-- Change-of-variables integral identity for the circle transfer operator: for any continuous
$1$-periodic function $\varphi : \mathbb{R} \to \mathbb{R}$,
$\int_0^1 \mathcal{L}_F \varphi(y)\,dy = \int_0^1 \varphi(x)\,dx$. -/
theorem intervalIntegral_circleTransferOp {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hper : Periodic φ 1) :
    ∫ y in (0 : ℝ)..1, circleTransferOp p F φ y = ∫ x in (0 : ℝ)..1, φ x := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  have hsymm_cont : Continuous (liftSymm F) := continuous_liftSymm hmono hsurj
  let g : ℝ → ℝ := fun u ↦ φ (liftSymm F u) / deriv F (liftSymm F u)
  have hg_cont : Continuous g :=
    (hφ.comp hsymm_cont).div (hF.continuous_deriv.comp hsymm_cont) fun u ↦ (hpos _).ne'
  have hgi : ∀ j : Fin p,
      IntervalIntegrable (fun y : ℝ ↦ g (y + (j : ℝ))) volume 0 1 := fun j ↦
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hsum_int : ∀ s : Finset (Fin p),
      ∫ y in (0 : ℝ)..1, ∑ j ∈ s, g (y + (j : ℝ)) =
        ∑ j ∈ s, ∫ y in (0 : ℝ)..1, g (y + (j : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_gi : IntervalIntegrable (fun y : ℝ ↦ ∑ j ∈ s', g (y + (j : ℝ))) volume 0 1 :=
        (IntervalIntegrable.sum (s := s') fun j _ ↦ hgi j).congr
          fun y _ ↦ Finset.sum_apply y s' fun j y ↦ g (y + (j : ℝ))
      rw [intervalIntegral.integral_add (hgi a) hsum_gi, ih]
  calc
    ∫ y in (0 : ℝ)..1, circleTransferOp p F φ y
        = ∫ y in (0 : ℝ)..1, ∑ j : Fin p, g (y + (j : ℝ)) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [circleTransferOp_def]
      _ = ∑ j : Fin p, ∫ y in (0 : ℝ)..1, g (y + (j : ℝ)) := hsum_int Finset.univ
      _ = ∑ j : Fin p, ∫ u in (j : ℝ)..(1 + (j : ℝ)), g u := by
          congr 1
          ext j
          simpa only [zero_add] using
            intervalIntegral.integral_comp_add_right g (j : ℝ) (a := 0) (b := 1)
      _ = ∑ k ∈ Finset.range p, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u)]
          congr 1
          ext j
          push_cast
          rw [add_comm (1 : ℝ) (j : ℝ)]
      _ = ∫ u in (0 : ℝ)..(p : ℝ), g u := by
          simpa using intervalIntegral.sum_integral_adjacent_intervals
            (a := fun k : ℕ ↦ (k : ℝ)) (n := p) fun k _ ↦ hg_cont.intervalIntegrable _ _
      _ = ∫ u in (0 : ℝ)..(p : ℝ), φ (liftSymm F u) * (deriv F (liftSymm F u))⁻¹ := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          simp only [g, div_eq_mul_inv]
      _ = ∫ x in liftSymm F 0..liftSymm F (p : ℝ), φ x :=
          intervalIntegral.integral_comp_mul_deriv
            (fun u _ ↦ hasDerivAt_liftSymm hF hpos u)
            ((hF.continuous_deriv.comp hsymm_cont).inv₀ fun u ↦ (hpos _).ne').continuousOn
            hφ
      _ = ∫ x in liftSymm F 0..liftSymm F 0 + 1, φ x := by
          rw [show liftSymm F (p : ℝ) = liftSymm F 0 + 1 by
            simpa using liftSymm_add_nat hmono hsurj hF.map_add_one 0]
      _ = ∫ x in (0 : ℝ)..1, φ x := by
          simpa using hper.intervalIntegral_add_eq (liftSymm F 0) 0

/-- Haar-measure preservation criterion on `UnitAddCircle`: for a $C^1$ circle lift $F$ of
degree $p$ with $F' > 0$, $f$ preserves Haar measure if and only if $\mathcal{L}_F 1 \equiv 1$. -/
theorem volume_measurePreserving_iff_circleTransferOp_one {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hpos : ∀ x : ℝ, 0 < deriv F x) :
    MeasurePreserving f volume volume ↔
      ∀ y : ℝ, circleTransferOp p F (fun _ ↦ 1) y = 1 := by
  let L₁ : ℝ → ℝ := circleTransferOp p F (fun _ ↦ 1)
  have hL₁_per : Periodic L₁ 1 :=
    periodic_circleTransferOp hF hpos fun _ ↦ rfl
  have hL₁_cont : Continuous L₁ := continuous_circleTransferOp hF hpos continuous_const
  let w : UnitAddCircle → ℝ := hL₁_per.lift
  have hw_cont : Continuous w := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    have hcomp : w ∘ ((↑) : ℝ → UnitAddCircle) = L₁ := funext fun x ↦ hL₁_per.lift_coe x
    rwa [hcomp]
  have hsurj := hF.surjective hpos
  have hf_meas : Measurable f := hF.continuous_circleMap.measurable
  have hint_eq : ∀ ψ : UnitAddCircle → ℝ, Continuous ψ →
      ∫ z : UnitAddCircle, ψ (f z) = ∫ z : UnitAddCircle, ψ z * w z := by
    intro ψ hψ
    let φ : ℝ → ℝ := fun x ↦ ψ (f (x : UnitAddCircle))
    have hφ_cont : Continuous φ :=
      hψ.comp (hF.continuous_circleMap.comp (AddCircle.continuous_mk' 1))
    have hφ_per : Periodic φ 1 := fun x ↦ by
      dsimp only [φ]
      rw [AddCircle.coe_add_period]
    have hLφ : ∀ y : ℝ, circleTransferOp p F φ y = ψ (y : UnitAddCircle) * w (y : UnitAddCircle) :=
      fun y ↦ by
        dsimp only [w]
        rw [hL₁_per.lift_coe y]
        dsimp only [L₁]
        rw [circleTransferOp_def, circleTransferOp_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : φ (liftSymm F (y + (j : ℝ))) = ψ (y : UnitAddCircle) := by
          dsimp only [φ]
          rw [← hF.toIsCircleMapLift.semiconj, apply_liftSymm hsurj (y + (j : ℝ)),
            ← Int.cast_natCast (R := ℝ) (j : ℕ), UnitAddCircle.coe_add_int]
        rw [harg, mul_one_div]
    calc
      ∫ z : UnitAddCircle, ψ (f z)
          = ∫ x in (0 : ℝ)..1, φ x := by
            simpa using (UnitAddCircle.intervalIntegral_preimage 0 (fun z ↦ ψ (f z))).symm
        _ = ∫ y in (0 : ℝ)..1, circleTransferOp p F φ y :=
            (intervalIntegral_circleTransferOp hF hpos hφ_cont hφ_per).symm
        _ = ∫ y in (0 : ℝ)..1, ψ (y : UnitAddCircle) * w (y : UnitAddCircle) :=
            intervalIntegral.integral_congr fun y _ ↦ hLφ y
        _ = ∫ z : UnitAddCircle, ψ z * w z := by
            simpa using UnitAddCircle.intervalIntegral_preimage 0 (fun z ↦ ψ z * w z)
  constructor
  · intro hmp y
    have hsq_zero : ∫ z : UnitAddCircle, (w z - 1) ^ 2 = 0 := by
      have hψ_cont : Continuous (fun z : UnitAddCircle ↦ w z - 1) := hw_cont.sub continuous_const
      have h1 : ∫ z : UnitAddCircle, (w z - 1) * w z = ∫ z : UnitAddCircle, (w (f z) - 1) :=
        (hint_eq _ hψ_cont).symm
      have h2 : ∫ z : UnitAddCircle, (w (f z) - 1) = ∫ z : UnitAddCircle, (w z - 1) := by
        rw [← integral_map hf_meas.aemeasurable hψ_cont.aestronglyMeasurable, hmp.map_eq]
      have hsub : ∫ z : UnitAddCircle, ((w z - 1) * w z - (w z - 1)) = 0 := by
        have hint1 : Integrable (fun z : UnitAddCircle ↦ (w z - 1) * w z) volume :=
          (hψ_cont.mul hw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun z : UnitAddCircle ↦ w z - 1) volume :=
          hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_sub hint1 hint2, h1, h2, sub_self]
      simpa only [show ∀ z : UnitAddCircle, (w z - 1) * w z - (w z - 1) = (w z - 1) ^ 2 from
        fun z ↦ by ring] using hsub
    have hw1 : ∀ z : UnitAddCircle, w z = 1 := fun z ↦ by
      by_contra hne
      have hne2 : (w z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      have hpos_int : 0 < ∫ z : UnitAddCircle, (w z - 1) ^ 2 :=
        integral_pos_of_integrable_nonneg_ne_zero ((hw_cont.sub continuous_const).pow 2)
          (((hw_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (fun _ ↦ sq_nonneg _) hne2
      linarith
    have hy : w (y : UnitAddCircle) = 1 := hw1 (y : UnitAddCircle)
    dsimp only [w] at hy
    rwa [hL₁_per.lift_coe y] at hy
  · intro hL₁_eq
    have hw1 : ∀ z : UnitAddCircle, w z = 1 := fun z ↦
      QuotientAddGroup.induction_on z fun y ↦ (hL₁_per.lift_coe y).trans (hL₁_eq y)
    have hmap : Measure.map f (volume : Measure UnitAddCircle) = volume := by
      refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
      rw [integral_map hf_meas.aemeasurable ψ.continuous.aestronglyMeasurable,
        hint_eq ψ ψ.continuous]
      simp only [hw1, mul_one]
    exact ⟨hf_meas, hmap⟩

/-- A Haar-measure-preserving degree-$p$ ($p \ge 2$) $C^1$ circle endomorphism with positive
derivative everywhere satisfies $1 < F'(x)$ at every point $x \in \mathbb{R}$. -/
theorem one_lt_deriv_of_measurePreserving {p : ℕ} (hp : 2 ≤ p) {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hpos : ∀ x : ℝ, 0 < deriv F x) (hmp : MeasurePreserving f volume volume) :
    ∀ x : ℝ, 1 < deriv F x := by
  have hL := (volume_measurePreserving_iff_circleTransferOp_one hF hpos).mp hmp
  have hmono := hF.strictMono hpos
  intro x
  have hsum := hL (F x)
  rw [circleTransferOp_def] at hsum
  let g : Fin p → ℝ := fun j ↦
    (1 : ℝ) / deriv F (liftSymm F (F x + (j : ℝ)))
  have hg_pos : ∀ j : Fin p, 0 < g j := fun j ↦ div_pos one_pos (hpos _)
  let j₀ : Fin p := ⟨0, by omega⟩
  let j₁ : Fin p := ⟨1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by simp [j₀, j₁] at h
  have hpair : g j₀ + g j₁ ≤ ∑ j : Fin p, g j := by
    have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase j₀) g
      (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩)
    have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase j₀).erase j₁, g j :=
      Finset.sum_nonneg fun j _ ↦ (hg_pos j).le
    linarith
  have hg0 : g j₀ = (deriv F x)⁻¹ := by
    dsimp only [g, j₀]
    rw [Nat.cast_zero, add_zero, liftSymm_apply_self hmono x, one_div]
  have hinv_lt : (deriv F x)⁻¹ < 1 := by
    have hsum' : ∑ j : Fin p, g j = 1 := hsum
    linarith [hg_pos j₁]
  exact (inv_lt_one_iff₀.mp hinv_lt).resolve_left (not_le_of_gt (hpos x))

/-- Every Haar-measure-preserving degree-$p$ ($p \ge 2$) $C^1$ circle endomorphism with positive
derivative is uniformly expanding: $1 < a \le F'(x) \le A$ everywhere on $\mathbb{R}$. -/
theorem exists_one_lt_le_deriv_of_measurePreserving {p : ℕ} (hp : 2 ≤ p) {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hpos : ∀ x : ℝ, 0 < deriv F x) (hmp : MeasurePreserving f volume volume) :
    ∃ a A : ℝ, 1 < a ∧ a ≤ A ∧ ∀ x : ℝ, a ≤ deriv F x ∧ deriv F x ≤ A := by
  have hgt : ∀ x : ℝ, 1 < deriv F x := one_lt_deriv_of_measurePreserving hp hF hpos hmp
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hF.continuous_deriv.continuousOn
  obtain ⟨x₁, -, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hF.continuous_deriv.continuousOn
  refine ⟨deriv F x₀, deriv F x₁, hgt x₀, hx₁_max hx₀_mem, fun x ↦ ?_⟩
  have hfract_mem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hper_eq : deriv F x = deriv F (Int.fract x) := by
    have hint := hF.periodic_deriv.int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, Int.fract_add_floor] at hint
    exact hint
  rw [hper_eq]
  exact ⟨hx₀_min hfract_mem, hx₁_max hfract_mem⟩

end InverseAndTransferOperator

section TopologicalConjugacy

/-- Every strictly monotone expanding circle lift $G$ of degree $p \ge 2$ satisfying
$a |x - y| \le |G(x) - G(y)|$ ($a > 1$) is semiconjugate via a circle homeomorphism
$h : \mathbb{S} \simeq_t \mathbb{S}$ (lifted to a strictly monotone homeomorphic lift
$H : \mathbb{R} \to \mathbb{R}$ with $H(x + 1) = H(x) + 1$ and $G \circ H = H \circ (p \cdot))$
to `circleMulMap p`, with $H(0) = 0$ and $h(0) = 0$ whenever $G(0) = 0$. -/
theorem exists_homeomorph_semiconj_circleMulMap {p : ℕ} (hp : 2 ≤ p)
    {G : ℝ → ℝ} {g : UnitAddCircle → UnitAddCircle}
    (hG_lift : IsCircleMapLift G g) (hG_per : ∀ x : ℝ, G (x + 1) = G x + (p : ℝ))
    (hG_mono : StrictMono G) (hG_exp : ∃ a : ℝ, 1 < a ∧ ∀ x y : ℝ, a * |x - y| ≤ |G x - G y|) :
    ∃ (h : UnitAddCircle ≃ₜ UnitAddCircle) (H : ℝ → ℝ),
      IsCircleMapLift H h ∧ StrictMono H ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
      (∀ x : ℝ, G (H x) = H ((p : ℝ) * x)) ∧
      g ∘ h = h ∘ circleMulMap p ∧ (G 0 = 0 → H 0 = 0 ∧ h 0 = 0) := by
  obtain ⟨a, ha, hexp⟩ := hG_exp
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp
  have hG_surj : Surjective G :=
    surjective_of_continuous_of_map_add_nat hG_lift.continuous_lift hp1 hG_per
  let G_inv : ℝ → ℝ := liftSymm G
  have hG_inv_cont : Continuous G_inv := continuous_liftSymm hG_mono hG_surj
  have hG_G_inv : ∀ y : ℝ, G (G_inv y) = y := apply_liftSymm hG_surj
  have hG_inv_add : ∀ y : ℝ, G_inv (y + (p : ℝ)) = G_inv y + 1 :=
    liftSymm_add_nat hG_mono hG_surj hG_per
  have hG_inv_lip : ∀ y₁ y₂ : ℝ, |G_inv y₁ - G_inv y₂| ≤ a⁻¹ * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h1 := hexp (G_inv y₁) (G_inv y₂)
    rw [hG_G_inv y₁, hG_G_inv y₂] at h1
    exact (le_inv_mul_iff₀ ha_pos).mpr h1
  let T_real : C(UnitAddCircle, ℝ) → ℝ → ℝ :=
    fun u x ↦ G_inv ((p : ℝ) * x + u (circleMulMap p (x : UnitAddCircle))) - x
  have hT_per : ∀ u : C(UnitAddCircle, ℝ), Periodic (T_real u) 1 := fun u x ↦ by
    dsimp only [T_real]
    have hcoe : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := AddCircle.coe_add_period 1 x
    rw [hcoe]
    have hmul : (p : ℝ) * (x + 1) + u (circleMulMap p (x : UnitAddCircle)) =
        ((p : ℝ) * x + u (circleMulMap p (x : UnitAddCircle))) + (p : ℝ) := by ring
    rw [hmul, hG_inv_add]
    ring
  have hT_cont : ∀ u : C(UnitAddCircle, ℝ), Continuous (T_real u) := fun u ↦
    (hG_inv_cont.comp ((continuous_const.mul continuous_id).add
      (u.continuous.comp ((continuous_circleMulMap p).comp (AddCircle.continuous_mk' 1))))).sub
      continuous_id
  let T : C(UnitAddCircle, ℝ) → C(UnitAddCircle, ℝ) := fun u ↦
    { toFun := (hT_per u).lift
      continuous_toFun := by
        rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
        have hcomp : (hT_per u).lift ∘ ((↑) : ℝ → UnitAddCircle) = T_real u :=
          funext fun x ↦ (hT_per u).lift_coe x
        rw [hcomp]
        exact hT_cont u }
  have hT_coe : ∀ u : C(UnitAddCircle, ℝ), ∀ x : ℝ, T u (x : UnitAddCircle) = T_real u x :=
    fun u x ↦ (hT_per u).lift_coe x
  let K : NNReal := ⟨a⁻¹, inv_nonneg.mpr ha_pos.le⟩
  have hK_lt : K < 1 := inv_lt_one_of_one_lt₀ ha
  have hT_lip : LipschitzWith K T := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)]
    intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [Real.dist_eq, hT_coe u x, hT_coe v x]
    dsimp only [T_real]
    rw [sub_sub_sub_cancel_right]
    have h1 := hG_inv_lip
      ((p : ℝ) * x + u (circleMulMap p (x : UnitAddCircle)))
      ((p : ℝ) * x + v (circleMulMap p (x : UnitAddCircle)))
    rw [add_sub_add_left_eq_sub] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg K))
    simpa only [Real.dist_eq] using
      ContinuousMap.dist_apply_le_dist (f := u) (g := v) (circleMulMap p (x : UnitAddCircle))
  have hT_contract : ContractingWith K T := ⟨hK_lt, hT_lip⟩
  let u₀ : C(UnitAddCircle, ℝ) := hT_contract.fixedPoint T
  have hu₀_fix : T u₀ = u₀ := hT_contract.fixedPoint_isFixedPt
  let H : ℝ → ℝ := fun x ↦ x + u₀ (x : UnitAddCircle)
  have hH_cont : Continuous H :=
    continuous_id.add (u₀.continuous.comp (AddCircle.continuous_mk' 1))
  have hH_per : ∀ x : ℝ, H (x + 1) = H x + 1 := fun x ↦ by
    dsimp only [H]
    rw [AddCircle.coe_add_period]
    ring
  have hH_conj : ∀ x : ℝ, G (H x) = H ((p : ℝ) * x) := fun x ↦ by
    have hfx : T u₀ (x : UnitAddCircle) = u₀ (x : UnitAddCircle) :=
      congrFun (congrArg DFunLike.coe hu₀_fix) (x : UnitAddCircle)
    rw [hT_coe u₀ x] at hfx
    dsimp only [T_real] at hfx
    have hHx : H x = G_inv ((p : ℝ) * x + u₀ (circleMulMap p (x : UnitAddCircle))) := by
      dsimp only [H]
      linarith
    have hG_eq := congrArg G hHx
    rw [hG_G_inv] at hG_eq
    simpa only [H, circleMulMap_coe] using hG_eq
  have hH_iter : ∀ n : ℕ, ∀ x : ℝ, G^[n] (H x) = H ((p : ℝ) ^ n * x) := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, hH_conj, pow_succ', mul_assoc]
  have hH_mono : StrictMono H := fun x₁ x₂ hlt ↦ by
    have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 * ‖u₀‖) / (x₂ - x₁)) hp_real
    have hmul : 2 * ‖u₀‖ < (p : ℝ) ^ n * (x₂ - x₁) := by
      have := mul_lt_mul_of_pos_right hn hdx
      rwa [div_mul_cancel₀ _ hdx.ne'] at this
    have hu1 : |u₀ (((p : ℝ) ^ n * x₁ : ℝ) : UnitAddCircle)| ≤ ‖u₀‖ := by
      simpa only [Real.norm_eq_abs] using u₀.norm_coe_le_norm _
    have hu2 : |u₀ (((p : ℝ) ^ n * x₂ : ℝ) : UnitAddCircle)| ≤ ‖u₀‖ := by
      simpa only [Real.norm_eq_abs] using u₀.norm_coe_le_norm _
    have hGn_lt : G^[n] (H x₁) < G^[n] (H x₂) := by
      rw [hH_iter n x₁, hH_iter n x₂]
      dsimp only [H]
      linarith [(abs_le.mp hu1).2, (abs_le.mp hu2).1]
    by_contra! hge
    exact hGn_lt.not_ge ((hG_mono.iterate n).monotone hge)
  have hH_coe_per : Periodic (fun x : ℝ ↦ (H x : UnitAddCircle)) 1 := fun x ↦ by
    dsimp only
    rw [hH_per x, AddCircle.coe_add_period]
  let h : UnitAddCircle ≃ₜ UnitAddCircle :=
    AddCircle.homeomorphOfLift hH_coe_per.lift hH_mono hH_cont hH_per
      (fun x ↦ hH_coe_per.lift_coe x)
  have hh_coe : ∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle) := fun x ↦ by
    dsimp only [h]
    rw [AddCircle.coe_homeomorphOfLift]
    exact hH_coe_per.lift_coe x
  have hh_lift : IsCircleMapLift H h := ⟨hH_cont, fun x ↦ (hh_coe x).symm⟩
  have hsemiconj : g ∘ h = h ∘ circleMulMap p := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    simp only [Function.comp_apply, hh_coe, circleMulMap_coe, ← hG_lift.2.eq, hH_conj]
  have hzero : G 0 = 0 → H 0 = 0 ∧ h 0 = 0 := fun hG0 ↦ by
    have hfix0 : G (H 0) = H 0 := by simpa only [mul_zero] using hH_conj 0
    have hbound0 := hexp (H 0) 0
    rw [hfix0, hG0, sub_zero] at hbound0
    have hH0 : H 0 = 0 := by
      by_contra hne
      have habs : 0 < |H 0| := abs_pos.mpr hne
      nlinarith
    refine ⟨hH0, ?_⟩
    rw [← AddCircle.coe_zero, hh_coe 0, hH0, AddCircle.coe_zero]
  exact ⟨h, H, hh_lift, hH_mono, hH_per, hH_conj, hsemiconj, hzero⟩

/-- Every Haar-measure-preserving degree-$p$ ($p \ge 2$) $C^1$ circle endomorphism with positive
derivative everywhere is topologically conjugate to `circleMulMap p`. -/
theorem exists_homeomorph_semiconj_circleMulMap_of_measurePreserving {p : ℕ} (hp : 2 ≤ p)
    {G : ℝ → ℝ} {g : UnitAddCircle → UnitAddCircle} (hG : IsCircleC1Lift p G g)
    (hpos : ∀ x : ℝ, 0 < deriv G x) (hmp : MeasurePreserving g volume volume) :
    ∃ (h : UnitAddCircle ≃ₜ UnitAddCircle) (H : ℝ → ℝ),
      IsCircleMapLift H h ∧ StrictMono H ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
      (∀ x : ℝ, G (H x) = H ((p : ℝ) * x)) ∧
      g ∘ h = h ∘ circleMulMap p ∧ (G 0 = 0 → H 0 = 0 ∧ h 0 = 0) := by
  obtain ⟨a, _, ha, _, hbound⟩ := exists_one_lt_le_deriv_of_measurePreserving hp hG hpos hmp
  have hexp : ∀ x y : ℝ, a * |x - y| ≤ |G x - G y| := fun x y ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope G hlt
        hG.continuous_lift.continuousOn hG.differentiable.differentiableOn
      have hpos_yx : 0 < y - x := sub_pos.mpr hlt
      have hmul : a * (y - x) ≤ G y - G x := by
        rw [← (eq_div_iff hpos_yx.ne').mp hc]
        exact mul_le_mul_of_nonneg_right (hbound c).1 hpos_yx.le
      rw [abs_sub_comm x y, abs_sub_comm (G x) (G y), abs_of_pos hpos_yx,
        abs_of_nonneg ((mul_pos (zero_lt_one.trans ha) hpos_yx).le.trans hmul)]
      exact hmul
    · simp
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope G hgt
        hG.continuous_lift.continuousOn hG.differentiable.differentiableOn
      have hpos_xy : 0 < x - y := sub_pos.mpr hgt
      have hmul : a * (x - y) ≤ G x - G y := by
        rw [← (eq_div_iff hpos_xy.ne').mp hc]
        exact mul_le_mul_of_nonneg_right (hbound c).1 hpos_xy.le
      rw [abs_of_pos hpos_xy,
        abs_of_nonneg ((mul_pos (zero_lt_one.trans ha) hpos_xy).le.trans hmul)]
      exact hmul
  exact exists_homeomorph_semiconj_circleMulMap hp hG.toIsCircleMapLift hG.map_add_one
    (hG.strictMono hpos) ⟨a, ha, hexp⟩

end TopologicalConjugacy

section Witnesses

/-- For every $p \in \mathbb{N}$, $x \mapsto p x$ is a degree-$p$ $C^1$ lift of
`circleMulMap p`. -/
theorem isCircleC1Lift_mul_nat (p : ℕ) :
    IsCircleC1Lift p (fun x : ℝ ↦ (p : ℝ) * x) (circleMulMap p) := by
  refine ⟨⟨by fun_prop, fun x ↦ ?_⟩, ?_, contDiff_const.mul contDiff_id⟩
  · exact (circleMulMap_coe p x).symm
  · simp [circleLiftDegree_apply]

/-- For every $p \in \mathbb{N}$, `circleMulMap p` is a degree-$p$ $C^1$ circle endomorphism. -/
theorem isCircleC1Endo_circleMulMap (p : ℕ) : IsCircleC1Endo p (circleMulMap p) :=
  (isCircleC1Lift_mul_nat p).isCircleC1Endo

/-- For every $p \ge 2$, `circleMulMap p` satisfies `IsCircleExpanding`. -/
theorem isCircleExpanding_circleMulMap {p : ℕ} (hp : 2 ≤ p) :
    IsCircleExpanding p (circleMulMap p) := by
  refine ⟨fun x : ℝ ↦ (p : ℝ) * x, isCircleC1Lift_mul_nat p, 1, (p : ℝ), zero_lt_one,
    by exact_mod_cast hp, fun n x ↦ ?_⟩
  have hiter : ∀ m : ℕ, (fun t : ℝ ↦ (p : ℝ) * t)^[m] = fun t : ℝ ↦ (p : ℝ) ^ m * t := by
    intro m
    induction m with
    | zero => ext t; simp
    | succ k ih =>
      ext t
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  rw [hiter n, one_mul, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) n)]

/-- Non-vacuity witness: `circleMulMap 2` satisfies `IsCircleExpanding 2`. -/
theorem isCircleExpanding_circleMulMap_two : IsCircleExpanding 2 (circleMulMap 2) :=
  isCircleExpanding_circleMulMap (le_refl 2)

/-- For every $p \in \mathbb{N}$ and $\alpha \in (0, 1]$, `circleMulMap p` satisfies
`IsCircleHolder1Alpha`. -/
theorem isCircleHolder1Alpha_circleMulMap (p : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsCircleHolder1Alpha p α (circleMulMap p) := by
  refine ⟨hα₀, hα₁, fun x : ℝ ↦ (p : ℝ) * x, isCircleC1Lift_mul_nat p, 1 / 2, 1,
    by norm_num, by norm_num, zero_lt_one, fun x y _ ↦ ?_⟩
  have hd : ∀ t : ℝ, deriv (fun u : ℝ ↦ (p : ℝ) * u) t = (p : ℝ) := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (p : ℝ) * u) ((p : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (p : ℝ)
    simpa only [mul_one] using h1.deriv
  rw [hd x, hd y, sub_self, abs_zero, one_mul]
  exact Real.rpow_nonneg (abs_nonneg _) α

/-- Non-vacuity witness: `circleMulMap 2` satisfies `IsCircleHolder1Alpha 2 1`. -/
theorem isCircleHolder1Alpha_circleMulMap_two : IsCircleHolder1Alpha 2 1 (circleMulMap 2) :=
  isCircleHolder1Alpha_circleMulMap 2 zero_lt_one le_rfl

/-- No circle map of degree $p \le 1$ satisfies `IsCircleExpanding`. -/
theorem not_isCircleExpanding_of_le_one {p : ℕ} (hp : p ≤ 1)
    (f : UnitAddCircle → UnitAddCircle) : ¬ IsCircleExpanding p f :=
  fun hf ↦ absurd hf.two_le (not_le_of_gt (Nat.lt_succ_of_le hp))

/-- Sharpness witness: `circleMulMap 1` (the identity on `UnitAddCircle`) is not expanding. -/
theorem not_isCircleExpanding_circleMulMap_one : ¬ IsCircleExpanding 1 (circleMulMap 1) :=
  not_isCircleExpanding_of_le_one (le_refl 1) (circleMulMap 1)

/-- Sharpness witness: `circleMulMap 0` is not expanding. -/
theorem not_isCircleExpanding_circleMulMap_zero : ¬ IsCircleExpanding 0 (circleMulMap 0) :=
  not_isCircleExpanding_of_le_one (Nat.zero_le 1) (circleMulMap 0)

/-- Sharpness of $2 \le p$ in `one_lt_deriv_of_measurePreserving`: `id` is a degree-$1$ $C^1$ lift
of the Haar-measure-preserving map `circleMulMap 1` with positive derivative, yet `1 < deriv id x`
fails everywhere. -/
theorem isCircleC1Lift_id_circleMulMap_one :
    IsCircleC1Lift 1 id (circleMulMap 1) := by
  simpa only [Nat.cast_one, one_mul, show (fun x : ℝ ↦ x) = id from rfl] using
    isCircleC1Lift_mul_nat 1

/-- Haar measure preservation for `circleMulMap 1` on `UnitAddCircle`. -/
theorem measurePreserving_circleMulMap_one :
    MeasurePreserving (circleMulMap 1) volume volume := by
  have hid : circleMulMap 1 = id := funext fun z ↦ by simp
  rw [hid]
  exact MeasurePreserving.id volume

/-- Sharpness witness: the conclusion `∀ x, 1 < deriv F x` of `one_lt_deriv_of_measurePreserving`
fails at degree $p = 1$ for `circleMulMap 1` and its $C^1$ lift `id`. -/
theorem not_one_lt_deriv_circleMulMap_one : ¬ ∀ x : ℝ, 1 < deriv id x := fun h ↦ by
  have h0 := h 0
  simp at h0

/-- Nonlinear expanding circle lift $G(x) = 2x + \frac{1}{4\pi}\sin(2\pi x)$. -/
@[expose] noncomputable def nonAffineExpandingLift (x : ℝ) : ℝ :=
  2 * x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `Dynamics.nonAffineExpandingLift`. -/
lemma nonAffineExpandingLift_def (x : ℝ) :
    nonAffineExpandingLift x = 2 * x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x) := rfl

/-- Period-$1$ translation equivariance
`nonAffineExpandingLift (x + 1) = nonAffineExpandingLift x + 2`. -/
lemma nonAffineExpandingLift_add_one (x : ℝ) :
    nonAffineExpandingLift (x + 1) = nonAffineExpandingLift x + 2 := by
  dsimp only [nonAffineExpandingLift]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.sin_add_two_pi]
  ring

/-- Periodicity of the circle-projected lift `x ↦ (nonAffineExpandingLift x : UnitAddCircle)`. -/
lemma periodic_coe_nonAffineExpandingLift :
    Periodic (fun x : ℝ ↦ (nonAffineExpandingLift x : UnitAddCircle)) 1 := fun x ↦ by
  dsimp only
  rw [nonAffineExpandingLift_add_one,
    show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, UnitAddCircle.coe_add_int]

/-- Nonlinear degree-$2$ expanding circle map induced by `nonAffineExpandingLift`. -/
@[expose] noncomputable def nonAffineExpandingCircleMap : UnitAddCircle → UnitAddCircle :=
  periodic_coe_nonAffineExpandingLift.lift

/-- Definitional unfolding of `Dynamics.nonAffineExpandingCircleMap`. -/
lemma nonAffineExpandingCircleMap_def :
    nonAffineExpandingCircleMap = periodic_coe_nonAffineExpandingLift.lift := rfl

private lemma deriv_nonAffineExpandingLift (x : ℝ) :
    deriv nonAffineExpandingLift x = 2 + (1 / 2) * Real.cos (2 * Real.pi * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t))
      ((1 / 2) * Real.cos (2 * Real.pi * x)) x := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hinner
    have hmul := hsin.const_mul (1 / (4 * Real.pi))
    have hval : (1 / (4 * Real.pi)) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) =
        (1 / 2) * Real.cos (2 * Real.pi * x) := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [hval] at hmul
  have hsum : HasDerivAt nonAffineExpandingLift (2 + (1 / 2) * Real.cos (2 * Real.pi * x)) x := by
    unfold nonAffineExpandingLift
    exact h1.add h2
  exact hsum.deriv

/-- `nonAffineExpandingLift` is a degree-$2$ $C^1$ lift of `nonAffineExpandingCircleMap`. -/
theorem isCircleC1Lift_nonAffineExpanding :
    IsCircleC1Lift 2 nonAffineExpandingLift nonAffineExpandingCircleMap := by
  refine ⟨⟨?_, fun x ↦ (periodic_coe_nonAffineExpandingLift.lift_coe x).symm⟩, ?_, ?_⟩
  · refine (continuous_const.mul continuous_id).add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  · have hdeg := eq_circleLiftDegree_of_map_add_one (d := 2) fun x ↦ by
      simpa using nonAffineExpandingLift_add_one x
    exact hdeg.symm
  · have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * t) := contDiff_const.mul contDiff_id
    have hc2 : ContDiff ℝ 1 (fun t : ℝ ↦ (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    unfold nonAffineExpandingLift
    exact hc1.add hc2

/-- Intended-domain nonlinear witness: `nonAffineExpandingCircleMap` satisfies
`IsCircleExpanding 2`. -/
theorem isCircleExpanding_nonAffineExpanding :
    IsCircleExpanding 2 nonAffineExpandingCircleMap :=
  isCircleC1Lift_nonAffineExpanding.isCircleExpanding_of_le_deriv (lam := 3 / 2)
    (by norm_num) fun x ↦ by
      rw [deriv_nonAffineExpandingLift]
      linarith [Real.neg_one_le_cos (2 * Real.pi * x)]

/-- Intended-domain nonlinear witness: `nonAffineExpandingCircleMap` satisfies
`IsCircleHolder1Alpha 2 1`. -/
theorem isCircleHolder1Alpha_nonAffineExpanding :
    IsCircleHolder1Alpha 2 1 nonAffineExpandingCircleMap := by
  refine ⟨zero_lt_one, le_rfl, nonAffineExpandingLift, isCircleC1Lift_nonAffineExpanding,
    1 / 2, Real.pi, by norm_num, by norm_num, Real.pi_pos, fun x y _ ↦ ?_⟩
  rw [deriv_nonAffineExpandingLift, deriv_nonAffineExpandingLift, Real.rpow_one]
  have hcos : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤
      |2 * Real.pi * x - 2 * Real.pi * y| := by
    rcases lt_trichotomy (2 * Real.pi * x) (2 * Real.pi * y) with hlt | heq | hgt
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope Real.cos hlt
        Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
      have hd : 0 < 2 * Real.pi * y - 2 * Real.pi * x := sub_pos.mpr hlt
      have hval : Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * x) =
          -Real.sin c * (2 * Real.pi * y - 2 * Real.pi * x) := by
        rw [Real.deriv_cos] at hc
        exact ((eq_div_iff hd.ne').mp hc).symm
      rw [abs_sub_comm (Real.cos _), abs_sub_comm (2 * Real.pi * x), hval, abs_mul, abs_neg,
        abs_of_pos hd]
      exact mul_le_of_le_one_left hd.le (Real.abs_sin_le_one c)
    · simp [heq]
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope Real.cos hgt
        Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
      have hd : 0 < 2 * Real.pi * x - 2 * Real.pi * y := sub_pos.mpr hgt
      have hval : Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) =
          -Real.sin c * (2 * Real.pi * x - 2 * Real.pi * y) := by
        rw [Real.deriv_cos] at hc
        exact ((eq_div_iff hd.ne').mp hc).symm
      rw [hval, abs_mul, abs_neg, abs_of_pos hd]
      exact mul_le_of_le_one_left hd.le (Real.abs_sin_le_one c)
  calc
    |(2 + (1 / 2) * Real.cos (2 * Real.pi * x)) - (2 + (1 / 2) * Real.cos (2 * Real.pi * y))|
        = (1 / 2) * |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| := by
          rw [show (2 + (1 / 2) * Real.cos (2 * Real.pi * x)) -
              (2 + (1 / 2) * Real.cos (2 * Real.pi * y)) =
              (1 / 2) * (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * |2 * Real.pi * x - 2 * Real.pi * y| :=
        mul_le_mul_of_nonneg_left hcos (by norm_num)
    _ = Real.pi * |x - y| := by
        rw [show 2 * Real.pi * x - 2 * Real.pi * y = (2 * Real.pi) * (x - y) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        ring

/-- Nonlinear negative witness: `nonAffineExpandingCircleMap` does not preserve Haar measure on
`UnitAddCircle` (detected via `volume_measurePreserving_iff_circleTransferOp_one` at $y = 0$). -/
theorem not_measurePreserving_nonAffineExpanding :
    ¬ MeasurePreserving nonAffineExpandingCircleMap volume volume := by
  intro hmp
  have hpos : ∀ x : ℝ, 0 < deriv nonAffineExpandingLift x := fun x ↦ by
    rw [deriv_nonAffineExpandingLift]
    linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  have h0 := (volume_measurePreserving_iff_circleTransferOp_one
    isCircleC1Lift_nonAffineExpanding hpos).mp hmp 0
  have hmono := isCircleC1Lift_nonAffineExpanding.strictMono hpos
  have hF0 : nonAffineExpandingLift 0 = 0 := by simp [nonAffineExpandingLift]
  have hFhalf : nonAffineExpandingLift (1 / 2) = 1 := by
    dsimp [nonAffineExpandingLift]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
    ring
  have hinv0 : liftSymm nonAffineExpandingLift 0 = 0 := by
    simpa [hF0] using liftSymm_apply_self hmono 0
  have hinv1 : liftSymm nonAffineExpandingLift 1 = 1 / 2 := by
    have h12 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
    rw [h12] at hFhalf
    simpa [hFhalf] using liftSymm_apply_self hmono (2⁻¹ : ℝ)
  have hd0 : deriv nonAffineExpandingLift 0 = 5 / 2 := by
    rw [deriv_nonAffineExpandingLift]
    norm_num
  have hdhalf : deriv nonAffineExpandingLift (1 / 2) = 3 / 2 := by
    rw [deriv_nonAffineExpandingLift, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  rw [circleTransferOp_def, Fin.sum_univ_two] at h0
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, hinv0, hinv1,
    hd0, hdhalf] at h0
  norm_num at h0

/-- Conjugacy witness: `nonAffineExpandingCircleMap` is topologically conjugate to `circleMulMap 2`
via a circle homeomorphism fixing $0$. -/
theorem exists_homeomorph_semiconj_nonAffineExpanding :
    ∃ (h : UnitAddCircle ≃ₜ UnitAddCircle) (H : ℝ → ℝ),
      IsCircleMapLift H h ∧ StrictMono H ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
      (∀ x : ℝ, nonAffineExpandingLift (H x) = H (2 * x)) ∧
      nonAffineExpandingCircleMap ∘ h = h ∘ circleMulMap 2 ∧ H 0 = 0 ∧ h 0 = 0 := by
  have hpos : ∀ x : ℝ, 0 < deriv nonAffineExpandingLift x := fun x ↦ by
    rw [deriv_nonAffineExpandingLift]
    linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  have hexp : ∀ x y : ℝ, (3 / 2 : ℝ) * |x - y| ≤
      |nonAffineExpandingLift x - nonAffineExpandingLift y| := fun x y ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope nonAffineExpandingLift hlt
        isCircleC1Lift_nonAffineExpanding.continuous_lift.continuousOn
        isCircleC1Lift_nonAffineExpanding.differentiable.differentiableOn
      have hdy : 0 < y - x := sub_pos.mpr hlt
      have hderiv_c : (3 / 2 : ℝ) ≤ deriv nonAffineExpandingLift c := by
        rw [deriv_nonAffineExpandingLift]; linarith [Real.neg_one_le_cos (2 * Real.pi * c)]
      have hmul : (3 / 2 : ℝ) * (y - x) ≤
          nonAffineExpandingLift y - nonAffineExpandingLift x := by
        rw [← (eq_div_iff hdy.ne').mp hc]
        exact mul_le_mul_of_nonneg_right hderiv_c hdy.le
      rw [abs_sub_comm x y, abs_sub_comm (nonAffineExpandingLift x) (nonAffineExpandingLift y),
        abs_of_pos hdy, abs_of_nonneg (by linarith)]
      exact hmul
    · simp
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope nonAffineExpandingLift hgt
        isCircleC1Lift_nonAffineExpanding.continuous_lift.continuousOn
        isCircleC1Lift_nonAffineExpanding.differentiable.differentiableOn
      have hdx : 0 < x - y := sub_pos.mpr hgt
      have hderiv_c : (3 / 2 : ℝ) ≤ deriv nonAffineExpandingLift c := by
        rw [deriv_nonAffineExpandingLift]; linarith [Real.neg_one_le_cos (2 * Real.pi * c)]
      have hmul : (3 / 2 : ℝ) * (x - y) ≤
          nonAffineExpandingLift x - nonAffineExpandingLift y := by
        rw [← (eq_div_iff hdx.ne').mp hc]
        exact mul_le_mul_of_nonneg_right hderiv_c hdx.le
      rw [abs_of_pos hdx, abs_of_nonneg (by linarith)]
      exact hmul
  obtain ⟨h, H, hh_lift, hH_mono, hH_per, hH_conj, hsemi, h0⟩ :=
    exists_homeomorph_semiconj_circleMulMap (le_refl 2)
      isCircleC1Lift_nonAffineExpanding.toIsCircleMapLift
      isCircleC1Lift_nonAffineExpanding.map_add_one
      (isCircleC1Lift_nonAffineExpanding.strictMono hpos) ⟨3 / 2, by norm_num, hexp⟩
  obtain ⟨hH0, hh0⟩ := h0 (by simp [nonAffineExpandingLift])
  exact ⟨h, H, hh_lift, hH_mono, hH_per, by simpa using hH_conj, hsemi, hH0, hh0⟩

end Witnesses

end Dynamics
