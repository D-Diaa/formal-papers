/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.Sobolev.SubcriticalTrace.Euclidean

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Subcritical Robin Trace Minimizer on the Unit Ball

On the open unit ball `unitBallOpen m = Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` for
`1 ≤ m`, `0 < lam`, and trace-subcritical boundary exponent `q > 1` (`q < (m + 1) / (m - 1)` when
`2 ≤ m`), this module constructs the symmetric Robin bilinear form `ballRobinForm m lam` on
`W^{1,2}(B_1^{m+1})`, proves its Peetre trace coercivity (`isCoercive_ballRobinForm`), establishes
nonlinear Lipschitz composition commutation with the `L^2` boundary trace (`ballTraceL2_comp_ae`),
and proves existence, nonnegativity, Rayleigh minimality, and the weak Euler–Lagrange equation of
a rescaled weak Robin minimizer (`exists_nonneg_ballRobin_minimizer`).

## Main declarations

* `PaperLib.Sobolev.unitBallOpen`: the open unit ball in `ℝ^{m+1}` bundled as an `Opens`.
* `PaperLib.Sobolev.isBoundedLipschitzDomain_unitBall`: bounded Lipschitz domain theorem for
  `unitBallOpen m`.
* `PaperLib.Sobolev.ballMarginExp`, `PaperLib.Sobolev.lt_ballMarginExp`,
  `PaperLib.Sobolev.subcritical_ballMarginExp`: strictly subcritical trace exponent `r₀ > q + 1`.
* `PaperLib.Sobolev.ballTraceL2`, `PaperLib.Sobolev.ballSubcriticalTraceL`: `L^2` and subcritical
  `L^{q+1}` boundary trace operators on `unitBallOpen m`.
* `PaperLib.Sobolev.ballTraceL2_comp_ae`,
  `PaperLib.Sobolev.continuous_contDiffComp`: nonlinear trace commutation and `C^1` composition
  continuity on `W^{1,2}(B_1^{m+1})`.
* `PaperLib.Sobolev.ballRobinForm`, `PaperLib.Sobolev.isCoercive_ballRobinForm`: symmetric Robin
  bilinear form and coercivity on `W^{1,2}(B_1^{m+1})`.
* `PaperLib.Sobolev.ballWeakTraceInf`, `PaperLib.Sobolev.exists_nonneg_ballRobin_minimizer`: weak
  trace Rayleigh infimum and rescaled nonnegative weak Robin minimizer.

## References

* P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The limit
  case. II*, Rev. Mat. Iberoamericana 1 (1985), no. 2, 45–121.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer-Verlag, Berlin, 1983, Chapter 8.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Sobolev

/-! ### 1. Unit Ball Geometry and Subcritical Boundary Trace Exponents -/

/-- The open unit ball `B_1^{m+1} ⊂ ℝ^{m+1}` bundled as an `Opens`. -/
@[irreducible] def unitBallOpen (m : ℕ) : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

@[simp] theorem coe_unitBallOpen (m : ℕ) :
    (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) = Metric.ball 0 1 := by
  unfold unitBallOpen; rfl

/-- The open unit ball in `ℝ^{m+1}` is a bounded Lipschitz domain for every `m : ℕ`. -/
theorem isBoundedLipschitzDomain_unitBall (m : ℕ) :
    IsBoundedLipschitzDomain (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [coe_unitBallOpen]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have _ : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
      ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0, fun h ↦
        (one_ne_zero (α := ℝ)) (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
    have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      exact (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0))).mp hsq
    refine isBoundedLipschitzDomain_iff.mpr ⟨isBounded_ball, 1 / 4, 1 / 4,
      hasLipschitzBoundary_iff.mpr ⟨Nat.one_pos, by norm_num, by norm_num, isOpen_ball,
        fun z hz ↦ ?_⟩⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, mem_sphere_zero_iff_norm,
      hnorm1 z] at hz
    let negE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ⟨LinearEquiv.neg ℝ, fun x ↦ norm_neg x⟩
    rcases eq_or_eq_neg_of_abs_eq hz with hz1 | hz1
    · let C : BoundaryGraphChart 1 := { center := z, rotation := negE, profile := fun _ ↦ 0 }
      refine ⟨C, rfl, rfl, fun _ _ ↦ by simp [C], ?_⟩
      rw [BoundaryGraphChart.matchesCylinder_iff,
        frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero]
      have hfrom : ∀ y : EuclideanSpace ℝ (Fin 1), ‖C.fromCoord y‖ = |1 - y 0| := fun y ↦ by
        rw [hnorm1, C.fromCoord_apply]
        have hrot : (C.rotation.symm y) 0 = -y 0 := rfl
        rw [PiLp.add_apply, hrot, show C.center 0 = 1 from hz1]
        ring_nf
      refine ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hp⟩ ↦ ⟨?_, hy⟩⟩,
        Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hp⟩ ↦ ⟨?_, hy⟩⟩⟩
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv ⊢
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        have hlt := C.mem_image_toCoord.mp hm
        rw [mem_ball_zero_iff, hfrom y, abs_lt] at hlt
        change 0 < y 0; linarith [(abs_lt.mp hyv).1, (abs_lt.mp hyv).2]
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv hp
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        change 0 < y 0 at hp
        rw [C.mem_image_toCoord, mem_ball_zero_iff, hfrom y, abs_lt]
        exact ⟨by linarith [(abs_lt.mp hyv).2], by linarith⟩
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv ⊢
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        have heq := C.mem_image_toCoord.mp hm
        rw [mem_sphere_zero_iff_norm, hfrom y] at heq
        change y 0 = 0
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1 <;>
          linarith [(abs_lt.mp hyv).1, (abs_lt.mp hyv).2]
      · rw [verticalCoord_apply_of_pos Nat.one_pos] at hp
        change y 0 = 0 at hp
        rw [C.mem_image_toCoord, mem_sphere_zero_iff_norm, hfrom y, hp]; norm_num
    · let C : BoundaryGraphChart 1 :=
        { center := z, rotation := LinearIsometryEquiv.refl ℝ _, profile := fun _ ↦ 0 }
      refine ⟨C, rfl, rfl, fun _ _ ↦ by simp [C], ?_⟩
      rw [BoundaryGraphChart.matchesCylinder_iff,
        frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero]
      have hfrom : ∀ y : EuclideanSpace ℝ (Fin 1), ‖C.fromCoord y‖ = |-1 + y 0| := fun y ↦ by
        rw [hnorm1, C.fromCoord_apply]
        have hrot : (C.rotation.symm y) 0 = y 0 := rfl
        rw [PiLp.add_apply, hrot, show C.center 0 = -1 from hz1]
      refine ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hp⟩ ↦ ⟨?_, hy⟩⟩,
        Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hp⟩ ↦ ⟨?_, hy⟩⟩⟩
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv ⊢
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        have hlt := C.mem_image_toCoord.mp hm
        rw [mem_ball_zero_iff, hfrom y, abs_lt] at hlt
        change 0 < y 0; linarith [(abs_lt.mp hyv).1, (abs_lt.mp hyv).2]
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv hp
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        change 0 < y 0 at hp
        rw [C.mem_image_toCoord, mem_ball_zero_iff, hfrom y, abs_lt]
        exact ⟨by linarith, by linarith [(abs_lt.mp hyv).2]⟩
      · have hyv := (mem_boundaryCylinder.mp hy).2
        rw [verticalCoord_apply_of_pos Nat.one_pos] at hyv ⊢
        change |y 0| < (2 * (1 / 4) + 2) * (1 / 4) at hyv
        have heq := C.mem_image_toCoord.mp hm
        rw [mem_sphere_zero_iff_norm, hfrom y] at heq
        change y 0 = 0
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1 <;>
          linarith [(abs_lt.mp hyv).1, (abs_lt.mp hyv).2]
      · rw [verticalCoord_apply_of_pos Nat.one_pos] at hp
        change y 0 = 0 at hp
        rw [C.mem_image_toCoord, mem_sphere_zero_iff_norm, hfrom y, hp]; norm_num
  · exact (isBoundedCkHolderDomain_ball (Nat.succ_le_succ hm) le_rfl (γ := 1)
      zero_le_one le_rfl zero_lt_one 0).isBoundedLipschitzDomain

/-- Boundedness of `unitBallOpen m` in `ℝ^{m+1}`. -/
theorem unitBall_isBounded (m : ℕ) :
    IsBounded (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [coe_unitBallOpen]; exact isBounded_ball

/-- Nonemptiness of `unitBallOpen m` in `ℝ^{m+1}`. -/
theorem unitBall_nonempty (m : ℕ) :
    (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty :=
  ⟨0, by rw [coe_unitBallOpen]; exact mem_ball_self zero_lt_one⟩

/-- Preconnectedness of `unitBallOpen m` in `ℝ^{m+1}`. -/
theorem unitBall_isPreconnected (m : ℕ) :
    IsPreconnected (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [coe_unitBallOpen]; exact (convex_ball 0 1).isPreconnected

/-- Surface Hausdorff measure on `∂B_1^{m+1}`. -/
abbrev ballSurfMeas (m : ℕ) : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  euclideanSurfaceMeasure (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1))))

/-- Characterization of `ballSurfMeas m` as `μHE[m]` restricted to the unit sphere. -/
theorem ballSurfMeas_eq_restrict_sphere (m : ℕ) :
    ballSurfMeas m = (μHE[m] : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  rw [ballSurfMeas, coe_unitBallOpen, TauCeti.PDE.euclideanSurfaceMeasure_def,
    frontier_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) one_ne_zero, Nat.add_sub_cancel]

/-- Finite-measure theorem for `ballSurfMeas m`. -/
theorem isFiniteMeasure_ballSurfMeas (m : ℕ) : IsFiniteMeasure (ballSurfMeas m) :=
  ⟨by
    rw [ballSurfMeas, TauCeti.PDE.euclideanSurfaceMeasure_def, Measure.restrict_apply_univ,
      ← inter_self (frontier (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1))))),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
    exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      (isBoundedLipschitzDomain_unitBall m)⟩

/-- Real-exponent subcriticality `(m + 1) / 2 < m / p + 1` lifted to `ℝ≥0∞` on `ℝ^{m+1}`. -/
theorem subcritical_ennreal_of_real {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hreal : ((m : ℝ) + 1) / 2 < (m : ℝ) / p + 1) :
    ((m + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ <
      (((m + 1 - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal p)⁻¹ + 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsub_eq : (m + 1 - 1 : ℕ) = m := Nat.add_sub_cancel m 1
  rw [hsub_eq, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast (m + 1),
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (m + 1)), ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hreal

/-- If `1 < q` and (`2 ≤ m → q < (m + 1) / (m - 1)`), then `p = q + 1` satisfies the Euclidean
`W^{1,2}` boundary trace subcriticality inequality in `ℝ^{m+1}` for all `1 ≤ m`. -/
theorem subcritical_trace_of_q {m : ℕ} (_hm : 1 ≤ m) {q : ℝ} (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    ((m + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ <
      (((m + 1 - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (q + 1))⁻¹ + 1) := by
  have hp1 : 1 ≤ q + 1 := by linarith
  have hp_pos : 0 < q + 1 := by linarith
  refine subcritical_ennreal_of_real hp1 ?_
  by_cases hm2 : 2 ≤ m
  · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hmul := (lt_div_iff₀ hm1_pos).mp (hq2 hm2)
    have hexact : (m : ℝ) / (q + 1) + 1 - ((m : ℝ) + 1) / 2 =
        (((m : ℝ) + 1) - q * ((m : ℝ) - 1)) / (2 * (q + 1)) := by
      field_simp [hp_pos.ne']; ring
    linarith [div_pos (sub_pos.mpr hmul) (by positivity : 0 < 2 * (q + 1))]
  · have hm_eq : m = 1 := by omega
    subst hm_eq; norm_num; positivity

/-- Explicit strictly subcritical boundary trace exponent `r₀ > q + 1` on `B_1^{m+1}`. -/
@[expose] def ballMarginExp (m : ℕ) (q : ℝ) : ℝ :=
  if 2 ≤ m then ((q + 1) + 2 * (m : ℝ) / ((m : ℝ) - 1)) / 2 else q + 2

/-- Strict margin `q + 1 < ballMarginExp m q` in the subcritical regime. -/
theorem lt_ballMarginExp {m : ℕ} {q : ℝ} (_hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    q + 1 < ballMarginExp m q := by
  dsimp [ballMarginExp]
  split_ifs with hm2
  · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hq_lt := hq2 hm2
    have hcrit : q + 1 < 2 * (m : ℝ) / ((m : ℝ) - 1) := by
      have h1 : (m + 1 : ℝ) / (m - 1 : ℝ) + 1 = 2 * (m : ℝ) / ((m : ℝ) - 1) := by
        field_simp [hm1_pos.ne']; ring
      linarith
    linarith
  · linarith

/-- Subcriticality of `ballMarginExp m q` for `W^{1,2}(B_1^{m+1})`. -/
theorem subcritical_ballMarginExp {m : ℕ} (_hm : 1 ≤ m) {q : ℝ} (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    ((m + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ <
      (((m + 1 - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (ballMarginExp m q))⁻¹ + 1) := by
  have hr_gt := lt_ballMarginExp (m := m) hq1 hq2
  have hr1 : 1 ≤ ballMarginExp m q := by linarith
  have hr_pos : 0 < ballMarginExp m q := by linarith
  refine subcritical_ennreal_of_real hr1 ?_
  dsimp [ballMarginExp] at hr_pos ⊢
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceIte] at hr_pos ⊢
    set r₀ := ((q + 1) + 2 * (m : ℝ) / ((m : ℝ) - 1)) / 2
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hq_lt := hq2 hm2
    have hr_lt : r₀ < 2 * (m : ℝ) / ((m : ℝ) - 1) := by
      have h1 : (m + 1 : ℝ) / (m - 1 : ℝ) + 1 = 2 * (m : ℝ) / ((m : ℝ) - 1) := by
        field_simp [hm1_pos.ne']; ring
      dsimp [r₀]; linarith
    have hmul := (lt_div_iff₀ hm1_pos).mp hr_lt
    have hexact : (m : ℝ) / r₀ + 1 - ((m : ℝ) + 1) / 2 =
        (2 * (m : ℝ) - r₀ * ((m : ℝ) - 1)) / (2 * r₀) := by
      field_simp [hr_pos.ne']; ring
    linarith [div_pos (sub_pos.mpr hmul) (by positivity : 0 < 2 * r₀)]
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, Nat.cast_one]
    norm_num; positivity

/-- Canonical `L^2` boundary trace `W^{1,2}(B_1^{m+1}) →L[ℝ] L^2(∂B_1^{m+1}, σ_∂)`. -/
@[irreducible] def ballTraceL2 (m : ℕ) :
    W1p volume (unitBallOpen m) 2 →L[ℝ] Lp ℝ 2 (ballSurfMeas m) :=
  euclideanFrontierTraceLp (isBoundedLipschitzDomain_unitBall m) ENNReal.ofNat_ne_top

/-- Definitional unfolding of `ballTraceL2`. -/
theorem ballTraceL2_def (m : ℕ) :
    ballTraceL2 m =
      euclideanFrontierTraceLp (p := 2)
        (isBoundedLipschitzDomain_unitBall m) ENNReal.ofNat_ne_top := by
  unfold ballTraceL2; rfl

/-- Evaluation of `ballTraceL2` on functions continuous on `closure (unitBallOpen m)`. -/
theorem ballTraceL2_ae_eq_of_continuousOn {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContinuousOn g (closure (unitBallOpen m : Set _)))
    {u : W1p volume (unitBallOpen m) 2}
    (hu : ⇑(W1p.value u) =ᵐ[volume.restrict (unitBallOpen m : Set _)] g) :
    ⇑(ballTraceL2 m u) =ᵐ[ballSurfMeas m] g := by
  rw [ballTraceL2_def]
  exact euclideanFrontierTraceLp_ae_eq_of_continuousOn
    (isBoundedLipschitzDomain_unitBall m) ENNReal.ofNat_ne_top hg hu

/-- `Fact (1 ≤ ENNReal.ofReal (q + 1))` from `1 < q`. -/
theorem fact_one_le_ofReal_add_one {q : ℝ} (hq1 : 1 < q) :
    Fact (1 ≤ ENNReal.ofReal (q + 1)) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Subcritical `L^{q+1}` boundary trace `W^{1,2}(B_1^{m+1}) →L[ℝ] L^{q+1}(∂B_1^{m+1}, σ_∂)`. -/
@[irreducible] def ballSubcriticalTraceL {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    W1p volume (unitBallOpen m) 2 →L[ℝ] Lp ℝ (ENNReal.ofReal (q + 1)) (ballSurfMeas m) :=
  euclideanSubcriticalFrontierTraceL (isBoundedLipschitzDomain_unitBall m)
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    (subcritical_trace_of_q hm hq1 hq2)

/-- Pointwise a.e. agreement of `ballSubcriticalTraceL` and `ballTraceL2` on `∂B_1^{m+1}`. -/
theorem ballSubcriticalTraceL_ae_eq_ballTraceL2 {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ))
    (w : W1p volume (unitBallOpen m) 2) :
    ballSubcriticalTraceL hm hq1 hq2 w =ᵐ[ballSurfMeas m] ballTraceL2 m w := by
  unfold ballSubcriticalTraceL
  rw [ballTraceL2_def]
  exact euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp
    (isBoundedLipschitzDomain_unitBall m) (by norm_num) ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top (subcritical_trace_of_q hm hq1 hq2) w

/-- Evaluation of `ballSubcriticalTraceL` on functions continuous on `closure (unitBallOpen m)`. -/
theorem ballSubcriticalTraceL_ae_eq_of_continuousOn {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ))
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContinuousOn g (closure (unitBallOpen m : Set _)))
    {u : W1p volume (unitBallOpen m) 2}
    (hu : ⇑(W1p.value u) =ᵐ[volume.restrict (unitBallOpen m : Set _)] g) :
    ⇑(ballSubcriticalTraceL hm hq1 hq2 u) =ᵐ[ballSurfMeas m] g := by
  unfold ballSubcriticalTraceL
  exact euclideanSubcriticalFrontierTraceL_ae_eq_of_continuousOn
    (isBoundedLipschitzDomain_unitBall m) (by norm_num) ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top (subcritical_trace_of_q hm hq1 hq2) hg hu

/-! ### 2. Nonlinear Composition Commutation with `ballTraceL2` -/

private def unitBallSplitOpen (m : ℕ) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1 - 1)))) :=
  ⟨euclideanSplitEquiv (Nat.succ_pos m) '' (unitBallOpen m : Set _),
    (euclideanSplitEquiv (Nat.succ_pos m)).toHomeomorph.isOpenMap _ (unitBallOpen m).isOpen⟩

private lemma preimage_unitBallSplitOpen (m : ℕ) :
    (unitBallOpen m : Set _) =
      (euclideanSplitEquiv (Nat.succ_pos m)).toAffineIsometryEquiv ⁻¹'
        (unitBallSplitOpen m : Set _) := by
  ext x; simp [unitBallSplitOpen]

private def unitBallPullBackL (m : ℕ) :
    W1p volume (unitBallSplitOpen m) 2 →L[ℝ] W1p volume (unitBallOpen m) 2 :=
  W1p.compAffineIsometryEquivL (p := 2)
    (euclideanSplitEquiv (Nat.succ_pos m)).toAffineIsometryEquiv
    (preimage_unitBallSplitOpen m)

private lemma surjective_unitBallPullBackL (m : ℕ) :
    Function.Surjective (unitBallPullBackL m) := fun u ↦ by
  let hm0 := Nat.succ_pos m
  let e := (euclideanSplitEquiv hm0).toAffineIsometryEquiv
  let Ω := unitBallOpen m
  let Ω' := unitBallSplitOpen m
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) :=
    (euclideanSplitEquiv hm0).toEquiv.image_eq_preimage_symm _
  refine ⟨W1p.compAffineIsometryEquivL (p := 2) e.symm hpre u, ?_⟩
  apply W1p.ext_value; apply Lp.ext
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) :=
    (preimage_unitBallSplitOpen m) ▸ (measurePreserving_euclideanSplitEquiv hm0).restrict_preimage
      Ω'.isOpen.measurableSet
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e (preimage_unitBallSplitOpen m)
      (W1p.compAffineIsometryEquivL (p := 2) e.symm hpre u),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_compAffineIsometryEquivL_ae e.symm hpre u)] with x hx1 hx2
  simpa [unitBallPullBackL, Function.comp_apply, e.symm_apply_apply] using hx1.trans hx2

private lemma denseRange_pullBack_testFunction_unitBall (m : ℕ) :
    DenseRange (fun ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1 - 1))))), ℝ) ↦
      unitBallPullBackL m
        ((W1p.restrictL (le_top : unitBallSplitOpen m ≤ ⊤))
          (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) := by
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image
    (isBoundedLipschitzDomain_unitBall m) (Nat.succ_pos m)
  have hd_split : DenseRange (fun ψ : 𝓓((⊤ : Opens _), ℝ) ↦
      (W1p.restrictL (le_top : unitBallSplitOpen m ≤ ⊤)) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) :=
    W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
      hLD.choose_spec.1 hLD.choose_spec.2
  exact (surjective_unitBallPullBackL m).denseRange.comp hd_split (unitBallPullBackL m).continuous

/-- Commutation of `ballTraceL2 m` with any continuous `W^{1,2}` lifting `Φ` of a Lipschitz map
`F : ℝ → ℝ` satisfying `F 0 = 0`. -/
theorem ballTraceL2_comp_ae {m : ℕ} {F : ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K F) (hF0 : F 0 = 0)
    (Φ : W1p volume (unitBallOpen m) 2 → W1p volume (unitBallOpen m) 2)
    (hΦ_cont : Continuous Φ)
    (hΦ_val : ∀ u, ⇑(W1p.value (Φ u)) =ᵐ[volume.restrict (unitBallOpen m : Set _)]
      fun x ↦ F (W1p.value u x))
    (u : W1p volume (unitBallOpen m) 2) :
    ⇑(ballTraceL2 m (Φ u)) =ᵐ[ballSurfMeas m] fun x ↦ F (ballTraceL2 m u x) := by
  let σ := ballSurfMeas m
  let FLp : Lp ℝ 2 σ → Lp ℝ 2 σ := fun f ↦ (hlip.comp_memLp hF0 (Lp.memLp f)).toLp (F ∘ f)
  have hFLp_cont : Continuous FLp := by
    refine ((lipschitzWith_iff_dist_le_mul (K := K)).mpr fun f g ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have hdom : ∀ᵐ x ∂σ, ‖(FLp f - FLp g) x‖ ≤ (K : ℝ) * ‖(f - g) x‖ := by
      filter_upwards [Lp.coeFn_sub (FLp f) (FLp g), (hlip.comp_memLp hF0 (Lp.memLp f)).coeFn_toLp,
        (hlip.comp_memLp hF0 (Lp.memLp g)).coeFn_toLp, Lp.coeFn_sub f g] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, Function.comp_apply, Function.comp_apply, h4, Pi.sub_apply,
        ← dist_eq_norm, ← dist_eq_norm]
      exact hlip.dist_le_mul (f x) (g x)
    exact Lp.norm_le_mul_norm_of_ae_le_mul hdom
  have heq : (fun w ↦ ballTraceL2 m (Φ w)) = (fun w ↦ FLp (ballTraceL2 m w)) := by
    refine (denseRange_pullBack_testFunction_unitBall m).equalizer
      ((ballTraceL2 m).continuous.comp hΦ_cont) (hFLp_cont.comp (ballTraceL2 m).continuous)
      (funext fun ψ ↦ ?_)
    let hm0 := Nat.succ_pos m
    let e := (euclideanSplitEquiv hm0).toAffineIsometryEquiv
    let wψ := unitBallPullBackL m
      ((W1p.restrictL (le_top : unitBallSplitOpen m ≤ ⊤)) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    let gψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := ψ ∘ e
    have hgψ_cont : Continuous gψ := ψ.continuous.comp e.continuous
    apply Lp.ext
    have hmp : MeasurePreserving e (volume.restrict (unitBallOpen m : Set _))
        (volume.restrict (unitBallSplitOpen m : Set _)) :=
      (preimage_unitBallSplitOpen m) ▸ (measurePreserving_euclideanSplitEquiv hm0).restrict_preimage
        (unitBallSplitOpen m).isOpen.measurableSet
    have hw_val : ⇑(W1p.value wψ) =ᵐ[volume.restrict (unitBallOpen m : Set _)] gψ := by
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae (p := 2) e
          (preimage_unitBallSplitOpen m)
          ((W1p.restrictL (le_top : unitBallSplitOpen m ≤ ⊤)) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)),
        hmp.quasiMeasurePreserving.ae_eq_comp
          (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top ψ)] with x hx1 hx2
      exact hx1.trans hx2
    have hΦw_val : ⇑(W1p.value (Φ wψ)) =ᵐ[volume.restrict (unitBallOpen m : Set _)] F ∘ gψ :=
      (hΦ_val wψ).trans (hw_val.mono fun x hx ↦ by dsimp; rw [hx])
    have htr_w := ballTraceL2_ae_eq_of_continuousOn hgψ_cont.continuousOn hw_val
    have htr_Φw := ballTraceL2_ae_eq_of_continuousOn
      (hlip.continuous.comp hgψ_cont).continuousOn hΦw_val
    filter_upwards [htr_Φw, (hlip.comp_memLp hF0 (Lp.memLp (ballTraceL2 m wψ))).coeFn_toLp,
      htr_w] with x hx1 hx2 hx3
    change ballTraceL2 m (Φ wψ) x = FLp (ballTraceL2 m wψ) x
    rw [hx1, hx2, Function.comp_apply, Function.comp_apply, ← hx3]
  have happ := congrFun heq u
  rw [happ]
  exact (hlip.comp_memLp hF0 (Lp.memLp (ballTraceL2 m u))).coeFn_toLp

private lemma jet_norm_contDiffComp_le {m : ℕ} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (v : W1p volume (unitBallOpen m) 2) :
    ∀ᵐ x ∂volume.restrict (unitBallOpen m : Set _),
      ‖(W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 v :
        Sobolev1JetLp volume (unitBallOpen m) 2) x‖ ≤
      ‖((M : ℝ) • (v : Sobolev1JetLp volume (unitBallOpen m) 2)) x‖ := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable (by norm_num)) hM
  let gv := W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 v
  have hdom := W1p.jet_norm_le_of_value_gradient_le gv v M.coe_nonneg
    ((W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 v).mono fun x hx ↦ by
      rw [hx]; simpa [hF0, dist_zero_right] using hlip.dist_le_mul (W1p.value v x) 0)
    ((W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 v).mono fun x hx ↦ by
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [← NNReal.coe_le_coe] using hM (W1p.value v x)) (norm_nonneg _))
  filter_upwards [hdom, Lp.coeFn_smul (M : ℝ) (v : Sobolev1JetLp volume (unitBallOpen m) 2)]
    with x hx hsm
  rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
  exact hx

private lemma tendsto_ae_jet_contDiffComp {m : ℕ} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (f : ℕ → W1p volume (unitBallOpen m) 2) (u : W1p volume (unitBallOpen m) 2)
    (hae : ∀ᵐ x ∂volume.restrict (unitBallOpen m : Set _),
      Tendsto (fun n ↦ (f n : Sobolev1JetLp volume (unitBallOpen m) 2) x) atTop
        (𝓝 ((u : Sobolev1JetLp volume (unitBallOpen m) 2) x))) :
    ∀ᵐ x ∂volume.restrict (unitBallOpen m : Set _),
      Tendsto (fun n ↦ (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (f n) :
          Sobolev1JetLp volume (unitBallOpen m) 2) x) atTop
        (𝓝 ((W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u :
          Sobolev1JetLp volume (unitBallOpen m) 2) x)) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable (by norm_num)) hM
  have hcont_d : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  let g : ℕ → W1p volume (unitBallOpen m) 2 := fun n ↦
    W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (f n)
  let g₀ := W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u
  filter_upwards [hae,
      ae_all_iff.mpr fun n ↦ W1p.value_apply_ae (f n),
      ae_all_iff.mpr fun n ↦ W1p.gradient_apply_ae (f n),
      ae_all_iff.mpr fun n ↦ W1p.value_apply_ae (g n),
      ae_all_iff.mpr fun n ↦ W1p.gradient_apply_ae (g n),
      ae_all_iff.mpr fun n ↦ W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 (f n),
      ae_all_iff.mpr fun n ↦ W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 (f n),
      W1p.value_apply_ae u, W1p.gradient_apply_ae u,
      W1p.value_apply_ae g₀, W1p.gradient_apply_ae g₀,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u,
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u]
    with x hlim hfv hfg hgv hgg hcv hcg huv hug hg0v hg0g hc0v hc0g
  have hfst : Tendsto (fun n ↦ W1p.value (f n) x) atTop (𝓝 (W1p.value u x)) := by
    have h1 := ((WithLp.continuous_fst 2 ℝ _).tendsto _).comp hlim
    simpa only [Function.comp_def, ← hfv, ← huv] using h1
  have hsnd : Tendsto (fun n ↦ W1p.gradient (f n) x) atTop (𝓝 (W1p.gradient u x)) := by
    have h1 := ((WithLp.continuous_snd 2 ℝ _).tendsto _).comp hlim
    simpa only [Function.comp_def, ← hfg, ← hug] using h1
  have hjet_eq : ∀ n, (g n : Sobolev1JetLp volume (unitBallOpen m) 2) x =
      WithLp.toLp 2 (F (W1p.value (f n) x),
        deriv F (W1p.value (f n) x) • W1p.gradient (f n) x) := fun n ↦ by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change WithLp.fst ((g n : Sobolev1JetLp volume (unitBallOpen m) 2) x) = _
      rw [← hgv n, hcv n]
    · change WithLp.snd ((g n : Sobolev1JetLp volume (unitBallOpen m) 2) x) = _
      rw [← hgg n, hcg n]
  have hjet0 : (g₀ : Sobolev1JetLp volume (unitBallOpen m) 2) x =
      WithLp.toLp 2 (F (W1p.value u x), deriv F (W1p.value u x) • W1p.gradient u x) := by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change WithLp.fst ((g₀ : Sobolev1JetLp volume (unitBallOpen m) 2) x) = _
      rw [← hg0v, hc0v]
    · change WithLp.snd ((g₀ : Sobolev1JetLp volume (unitBallOpen m) 2) x) = _
      rw [← hg0g, hc0g]
  change Tendsto (fun n ↦ (g n : Sobolev1JetLp volume (unitBallOpen m) 2) x) atTop
    (𝓝 ((g₀ : Sobolev1JetLp volume (unitBallOpen m) 2) x))
  simp_rw [hjet_eq, hjet0]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.tendsto _ |>.comp
    (((hlip.continuous.tendsto _).comp hfst).prodMk_nhds
      (((hcont_d.tendsto _).comp hfst).smul hsnd))

/-- Continuity of `W1p.contDiffComp` in `W^{1,2}(unitBallOpen m)` for `C^1` maps with bounded
derivative vanishing at `0`. -/
theorem continuous_contDiffComp {m : ℕ} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) :
    Continuous (W1p.contDiffComp (mu := volume) (Omega := unitBallOpen m) (p := 2)
      ENNReal.ofNat_ne_top hF hM hF0) := by
  rw [continuous_iff_seqContinuous]
  intro a u ha
  apply tendsto_subtype_rng.mpr
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsrc : Tendsto (fun n ↦ (a (ns n) : Sobolev1JetLp volume (unitBallOpen m) 2)) atTop
      (𝓝 (u : Sobolev1JetLp volume (unitBallOpen m) 2)) :=
    (tendsto_subtype_rng.mp ha).comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsrc).exists_seq_tendsto_ae
  exact ⟨ms, W1p.tendsto_jet_Lp_of_dominated
    (f := fun n ↦ (M : ℝ) • (a (ns (ms n)) : Sobolev1JetLp volume (unitBallOpen m) 2))
    (f₀ := (M : ℝ) • (u : Sobolev1JetLp volume (unitBallOpen m) 2)) ENNReal.ofNat_ne_top
    ((hsrc.comp hms.tendsto_atTop).const_smul (M : ℝ))
    (fun n ↦ jet_norm_contDiffComp_le hF hM hF0 (a (ns (ms n))))
    (tendsto_ae_jet_contDiffComp hF hM hF0 (fun n ↦ a (ns (ms n))) u hae)⟩

/-! ### 3. Robin Bilinear Form, Coercivity, and Weak Minimizer -/

/-- Symmetric continuous Robin bilinear form
`B_lam(u, v) = ⟪∇u, ∇v⟫_{L^2(B_1)} + lam * ⟪T_2 u, T_2 v⟫_{L^2(∂B_1)}` on `W^{1,2}(B_1^{m+1})`. -/
@[irreducible] def ballRobinForm (m : ℕ) (lam : ℝ) :
    W1p volume (unitBallOpen m) 2 →L[ℝ] W1p volume (unitBallOpen m) 2 →L[ℝ] ℝ :=
  ((((innerSL ℝ).comp
      (W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2))).flip.comp
      (W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2))).flip) +
    lam • (((innerSL ℝ).comp (ballTraceL2 m)).flip.comp (ballTraceL2 m)).flip

/-- Pointwise evaluation formula for `ballRobinForm`. -/
theorem ballRobinForm_apply (m : ℕ) (lam : ℝ) (u v : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪ballTraceL2 m u, ballTraceL2 m v⟫_ℝ := by
  unfold ballRobinForm; simp

/-- Symmetry of `ballRobinForm`. -/
theorem ballRobinForm_symm (m : ℕ) (lam : ℝ) (u v : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam u v = ballRobinForm m lam v u := by
  rw [ballRobinForm_apply, ballRobinForm_apply]
  have h1 : ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = ⟪W1p.gradient v, W1p.gradient u⟫_ℝ :=
    real_inner_comm (W1p.gradient v) (W1p.gradient u)
  have h2 : ⟪ballTraceL2 m u, ballTraceL2 m v⟫_ℝ = ⟪ballTraceL2 m v, ballTraceL2 m u⟫_ℝ :=
    real_inner_comm (ballTraceL2 m v) (ballTraceL2 m u)
  exact congrArg₂ (· + ·) h1 (congrArg (lam * ·) h2)

/-- Quadratic evaluation `ballRobinForm m lam u u`. -/
theorem ballRobinForm_self (m : ℕ) (lam : ℝ) (u : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam u u =
      ‖W1p.gradient u‖ ^ 2 + lam * ‖ballTraceL2 m u‖ ^ 2 := by
  rw [ballRobinForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Peetre trace coercivity of `ballRobinForm m lam` on `W^{1,2}(B_1^{m+1})` for `0 < lam`. -/
theorem isCoercive_ballRobinForm (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (ballRobinForm m lam) := by
  obtain ⟨c, hc, hker⟩ := exists_pos_mul_norm_w1p_le_of_ker
    (isBoundedLipschitzDomain_unitBall m) (ballTraceL2 m) fun u hgrad htr ↦ by
      obtain ⟨a, ha⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
        (unitBall_isPreconnected m) hgrad
      have htr_a := ballTraceL2_ae_eq_of_continuousOn continuousOn_const ha
      have ha0 : a = 0 := by
        by_contra hne_a
        have h0 : (ballTraceL2 m u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[ballSurfMeas m]
            fun _ ↦ (0 : ℝ) := by
          rw [htr]; exact Lp.coeFn_zero ℝ 2 _
        have hsub : frontier (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
            {x | (ballTraceL2 m u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ≠ a} ∪
              {x | (ballTraceL2 m u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ≠ 0} :=
          fun x _ ↦ by
            by_cases hx : (ballTraceL2 m u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = a
            · exact Or.inr (by change _ ≠ 0; rw [hx]; exact hne_a)
            · exact Or.inl hx
        have hnull : ballSurfMeas m
            (frontier (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1))))) = 0 :=
          measure_mono_null hsub (measure_union_null (ae_iff.1 htr_a) (ae_iff.1 h0))
        exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
          (isBoundedLipschitzDomain_unitBall m) (unitBall_nonempty m)).ne' hnull
      apply Lp.ext
      have hz0 := Lp.coeFn_zero ℝ 2
        (volume.restrict (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))))
      filter_upwards [ha, hz0] with x hx1 hx2
      rw [hx1, ha0, hx2, Pi.zero_apply]
  let m₀ := min 1 lam
  have hm₀ : 0 < m₀ := lt_min zero_lt_one hlam
  refine ⟨m₀ * c ^ 2 / 2, by positivity, fun u ↦ ?_⟩
  have h1 := hker u
  have hsq : c ^ 2 * ‖u‖ ^ 2 ≤ 2 * (‖W1p.gradient u‖ ^ 2 + ‖ballTraceL2 m u‖ ^ 2) := by
    have h2 : (c * ‖u‖) ^ 2 ≤ (‖W1p.gradient u‖ + ‖ballTraceL2 m u‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (‖W1p.gradient u‖ - ‖ballTraceL2 m u‖)]
  rw [ballRobinForm_self]
  have hm1 : m₀ ≤ 1 := min_le_left 1 lam
  have hm2 : m₀ ≤ lam := min_le_right 1 lam
  calc m₀ * c ^ 2 / 2 * ‖u‖ * ‖u‖
      = (m₀ / 2) * (c ^ 2 * ‖u‖ ^ 2) := by ring
    _ ≤ (m₀ / 2) * (2 * (‖W1p.gradient u‖ ^ 2 + ‖ballTraceL2 m u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m₀ * ‖W1p.gradient u‖ ^ 2 + m₀ * ‖ballTraceL2 m u‖ ^ 2 := by ring
    _ ≤ 1 * ‖W1p.gradient u‖ ^ 2 + lam * ‖ballTraceL2 m u‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hm2 (sq_nonneg _))
    _ = ‖W1p.gradient u‖ ^ 2 + lam * ‖ballTraceL2 m u‖ ^ 2 := by ring

/-- Weak Rayleigh infimum `S_{lam, q}^{wk}` of `ballRobinForm m lam w w` over `w ∈ W^{1,2}(B_1)`
with unit `L^{q+1}(∂B_1)` boundary trace norm. -/
@[irreducible] def ballWeakTraceInf {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (lam : ℝ) : ℝ :=
  let _ : Fact (1 ≤ ENNReal.ofReal (q + 1)) := fact_one_le_ofReal_add_one hq1
  sInf {r : ℝ | ∃ w : W1p volume (unitBallOpen m) 2,
    ‖ballSubcriticalTraceL hm hq1 hq2 w‖ = 1 ∧ ballRobinForm m lam w w = r}

/-- Definitional unfolding of `ballWeakTraceInf`. -/
theorem ballWeakTraceInf_def {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (lam : ℝ) :
    ballWeakTraceInf hm hq1 hq2 lam =
      sInf {r : ℝ | ∃ w : W1p volume (unitBallOpen m) 2,
        ‖ballSubcriticalTraceL hm hq1 hq2 w‖ = 1 ∧ ballRobinForm m lam w w = r} := by
  unfold ballWeakTraceInf; rfl

private lemma hasDerivAt_abs_rpow_local {p : ℝ} (hp : 2 ≤ p) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |y| ^ (p - 2) * y) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 y] fun s ↦ (-s) ^ p := by
      filter_upwards [Iio_mem_nhds hy_neg] with s hs; rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-y) ^ (p - 1) * (-1)) y := by
      simpa using (hasDerivAt_neg y).rpow_const (Or.inl (neg_pos.mpr hy_neg).ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : (-y) ^ (p - 2) * (-y) = (-y) ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
      exact (Real.rpow_add_one (neg_pos.mpr hy_neg).ne' _).symm
    rw [abs_of_neg hy_neg]
    calc p * (-y) ^ (p - 1) * (-1) = -(p * ((-y) ^ (p - 2) * (-y))) := by rw [hpow]; ring
      _ = p * (-y) ^ (p - 2) * y := by ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_tendsto]
    have hp1 : 0 < p - 1 := by linarith
    have hlim : Tendsto (fun z : ℝ ↦ |z| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).tendsto 0
    refine hlim.congr fun z ↦ ?_
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Real.zero_rpow hp1.ne']
    · rw [Real.rpow_sub (abs_pos.mpr hz), Real.rpow_one, div_eq_inv_mul]
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 y] fun s ↦ s ^ p := by
      filter_upwards [Ioi_mem_nhds hy_pos] with s hs; rw [abs_of_pos hs]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have hpow : y ^ (p - 2) * y = y ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
      exact (Real.rpow_add_one hy_pos.ne' _).symm
    rw [abs_of_pos hy_pos, mul_assoc, hpow]

private lemma abs_mul_abs_rpow_sub_two_eq_local {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    |p * |s| ^ (p - 2) * s| = p * |s| ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow hp1.ne']
  · rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hs).ne' (p - 2)]
    ring_nf

private lemma integrable_rpow_add_mul_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ (|f x| + |g x|) ^ (p - 1) * |g x|) μ := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp' : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal (p / (p - 1)) :=
    (ENNReal.ofReal_div_of_pos hp1_pos).symm
  have h := (hf.abs.add hg.abs).norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [ENNReal.toReal_ofReal hp1_pos.le, hp'] at h
  have hrpow : MemLp (fun x ↦ (|f x| + |g x|) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ :=
    h.ae_eq (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply, Pi.abs_apply]
      rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
  have _ : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).symm.ennrealOfReal
  exact hrpow.integrable_mul hg.abs

private lemma integrable_abs_rpow_sub_two_mul_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ |f x| ^ (p - 2) * f x * g x) μ := by
  have hp_pos : 0 < p := by linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ (p - 2) * f x * g x) μ :=
    (((continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable.pow_const
      (p - 2)).mul hf.aestronglyMeasurable.aemeasurable).mul
      hg.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  refine (integrable_rpow_add_mul_local hp hf hg).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |(|f x| ^ (p - 2) * f x)| = |f x| ^ (p - 1) := by
    have h := abs_mul_abs_rpow_sub_two_eq_local hp (f x)
    rw [mul_assoc, abs_mul, abs_of_pos hp_pos] at h
    exact mul_left_cancel₀ hp_pos.ne' h
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_nonneg (g x)]) (by linarith))
    (abs_nonneg _)

private lemma hasDerivAt_integral_abs_rpow_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, |f x + t * g x| ^ p ∂μ)
      (p * ∫ x, |f x| ^ (p - 2) * f x * g x ∂μ) 0 := by
  have hp_pos : 0 < p := by linarith
  let F : ℝ → α → ℝ := fun t x ↦ |f x + t * g x| ^ p
  let F' : ℝ → α → ℝ := fun t x ↦ p * |f x + t * g x| ^ (p - 2) * (f x + t * g x) * g x
  let bound : α → ℝ := fun x ↦ p * ((|f x| + |g x|) ^ (p - 1) * |g x|)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := Eventually.of_forall fun t ↦
    ((continuous_abs.comp_aestronglyMeasurable (hf.aestronglyMeasurable.add
      (hg.aestronglyMeasurable.const_mul t))).aemeasurable.pow_const p).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have h0 : F 0 = fun x ↦ ‖f x‖ ^ (ENNReal.ofReal p).toReal := by
      ext x; simp [F, Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le]
    rw [h0, ← memLp_one_iff_integrable]
    exact hf.norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have h0 : F' 0 = fun x ↦ p * (|f x| ^ (p - 2) * f x * g x) := by
      ext x; simp [F', mul_assoc]
    rw [h0]
    exact ((integrable_abs_rpow_sub_two_mul_local hp hf hg).const_mul p).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := ae_of_all _ fun x t ht ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have hle : |f x + t * g x| ≤ |f x| + |g x| := calc
      |f x + t * g x| ≤ |f x| + |t * g x| := abs_add_le _ _
      _ = |f x| + |t| * |g x| := by rw [abs_mul]
      _ ≤ |f x| + 1 * |g x| := by gcongr
      _ = |f x| + |g x| := by rw [one_mul]
    calc ‖F' t x‖ = |p * |f x + t * g x| ^ (p - 2) * (f x + t * g x) * g x| := Real.norm_eq_abs _
      _ = |p * |f x + t * g x| ^ (p - 2) * (f x + t * g x)| * |g x| := abs_mul _ _
      _ = (p * |f x + t * g x| ^ (p - 1)) * |g x| := by
          rw [abs_mul_abs_rpow_sub_two_eq_local hp (f x + t * g x)]
      _ ≤ (p * (|f x| + |g x|) ^ (p - 1)) * |g x| := by gcongr; linarith
      _ = bound x := by dsimp [bound]; ring
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    ae_of_all _ fun x t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ |s| ^ p)
          (p * |f x + t * g x| ^ (p - 2) * (f x + t * g x)) (f x + t * g x) :=
        hasDerivAt_abs_rpow_local hp (f x + t * g x)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
        simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
      exact ((hd1.comp t hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [F'])
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
    hF_meas hF_int hF'_meas h_bound ((integrable_rpow_add_mul_local hp hf hg).const_mul p) h_diff).2
  convert hmain using 1
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [F', mul_assoc])

/-- Integral formula `‖h‖^p = ∫ |h|^p` for `h ∈ Lp ℝ (ENNReal.ofReal p) μ` (`0 < p`). -/
theorem norm_lp_rpow_eq_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) (h : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖h‖ ^ p = ∫ x, |h x| ^ p ∂μ := by
  have heq := congrArg ENNReal.toReal <| (Lp.memLp h).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [← Lp.norm_def, ENNReal.toReal_ofReal hp.le] at heq
  have hI : 0 ≤ ∫ x, ‖h x‖ ^ p ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)] at heq
  rw [heq, ← Real.rpow_mul hI, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  simp_rw [Real.norm_eq_abs]

private lemma ballSubcriticalTraceL_ne_zero {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    ballSubcriticalTraceL hm hq1 hq2 ≠ 0 := by
  intro h0
  let c1 : W1p volume (unitBallOpen m) 2 :=
    constantW1p (p := 2) (unitBallOpen m) (unitBall_isBounded m) 1
  have hc1_ae : ballSubcriticalTraceL hm hq1 hq2 c1 =ᵐ[ballSurfMeas m] fun _ ↦ (1 : ℝ) :=
    ballSubcriticalTraceL_ae_eq_of_continuousOn hm hq1 hq2 continuousOn_const
      (value_constantW1p_ae (unitBallOpen m) (unitBall_isBounded m) 1)
  have hc0_ae : (ballSubcriticalTraceL hm hq1 hq2 c1 :
      EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[ballSurfMeas m] fun _ ↦ (0 : ℝ) := by
    have hzero_c1 : ballSubcriticalTraceL hm hq1 hq2 c1 = 0 := by rw [h0, zero_apply]
    rw [hzero_c1]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal (q + 1)) _
  have hsub : frontier (unitBallOpen m : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      {x | (ballSubcriticalTraceL hm hq1 hq2 c1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ≠ 1} ∪
        {x | (ballSubcriticalTraceL hm hq1 hq2 c1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ≠ 0} :=
    fun x _ ↦ by
      by_cases hx : (ballSubcriticalTraceL hm hq1 hq2 c1 :
          EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 1
      · exact Or.inr (by change _ ≠ 0; rw [hx]; exact (one_ne_zero (α := ℝ)))
      · exact Or.inl hx
  have hnull : ballSurfMeas m (frontier (unitBallOpen m : Set _)) = 0 :=
    measure_mono_null hsub (measure_union_null (ae_iff.1 hc1_ae) (ae_iff.1 hc0_ae))
  exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    (isBoundedLipschitzDomain_unitBall m) (unitBall_nonempty m)).ne' hnull

private lemma abstract_minimizing_seq {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S₀ : X → Y} {B : X → X → ℝ} {scale : ℝ → X → X}
    (hS₀ : ∃ w, S₀ w ≠ 0)
    (hS₀_scale : ∀ (c : ℝ) (w : X), S₀ (scale c w) = c • S₀ w)
    (hB_scale : ∀ (c : ℝ) (w : X), B (scale c w) (scale c w) = c * (c * B w w))
    (hB_nn : ∀ w : X, 0 ≤ B w w)
    {S_star : ℝ} (hS_def : S_star = sInf {r : ℝ | ∃ w : X, ‖S₀ w‖ = 1 ∧ B w w = r}) :
    (∀ w : X, S₀ w ≠ 0 → S_star ≤ B w w / ‖S₀ w‖ ^ 2) ∧
    ∃ seq : ℕ → X,
      (∀ k, B (seq k) (seq k) ≤ S_star + 1) ∧
      (∀ k, ‖S₀ (seq k)‖ = 1) ∧
      (∀ k, S_star ≤ B (seq k) (seq k)) ∧
      (∀ k, B (seq k) (seq k) < S_star + 1 / ((k : ℝ) + 1)) := by
  obtain ⟨w_init, hw_init⟩ := hS₀
  let u_init := scale ‖S₀ w_init‖⁻¹ w_init
  have hu_init_K : ‖S₀ u_init‖ = 1 := by
    change ‖S₀ (scale ‖S₀ w_init‖⁻¹ w_init)‖ = 1
    rw [hS₀_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_init)]
  let Eset : Set ℝ := {r | ∃ w : X, ‖S₀ w‖ = 1 ∧ B w w = r}
  have hE_ne : Eset.Nonempty := ⟨_, u_init, hu_init_K, rfl⟩
  have hE_bdd : BddBelow Eset := ⟨0, by rintro r ⟨w, -, rfl⟩; exact hB_nn w⟩
  have hmin_all : ∀ w : X, S₀ w ≠ 0 → S_star ≤ B w w / ‖S₀ w‖ ^ 2 := fun w hw ↦ by
    have hwnorm : ‖S₀ (scale ‖S₀ w‖⁻¹ w)‖ = 1 := by
      rw [hS₀_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hle : S_star ≤ B (scale ‖S₀ w‖⁻¹ w) (scale ‖S₀ w‖⁻¹ w) :=
      hS_def ▸ csInf_le hE_bdd ⟨scale ‖S₀ w‖⁻¹ w, hwnorm, rfl⟩
    have hscale : B (scale ‖S₀ w‖⁻¹ w) (scale ‖S₀ w‖⁻¹ w) = B w w / ‖S₀ w‖ ^ 2 := by
      rw [hB_scale]
      have hne : ‖S₀ w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      field_simp
    rwa [hscale] at hle
  have hseq : ∀ k : ℕ, ∃ w : X, ‖S₀ w‖ = 1 ∧ B w w < S_star + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨r, ⟨w, hwK, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hE_ne
      (show sInf Eset < S_star + 1 / ((k : ℝ) + 1) by
        rw [← hS_def]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨w, hwK, hr⟩
  choose seq hseq_K hseq_lt using hseq
  have hseq_bdd : ∀ k, B (seq k) (seq k) ≤ S_star + 1 := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [hseq_lt k]
  exact ⟨hmin_all, seq, hseq_bdd, hseq_K,
    fun k ↦ hS_def ▸ csInf_le hE_bdd ⟨seq k, hseq_K k, rfl⟩, hseq_lt⟩

private lemma abstract_unit_minimizer {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S₀ : X → Y} {B : X → X → ℝ} {scale : ℝ → X → X}
    (hS₀ : ∃ w, S₀ w ≠ 0)
    (hS₀_scale : ∀ (c : ℝ) (w : X), S₀ (scale c w) = c • S₀ w)
    (hB_scale : ∀ (c : ℝ) (w : X), B (scale c w) (scale c w) = c * (c * B w w))
    (hB_nn : ∀ w : X, 0 ≤ B w w)
    (hB_pos_of_S₀ : ∀ w : X, S₀ w ≠ 0 → 0 < B w w)
    (hB_quad_nonneg : ∀ u v : X, 0 ≤ B u u - 2 * B u v + B v v)
    (hex_lim : ∀ (seq : ℕ → X) (M : ℝ), (∀ k, B (seq k) (seq k) ≤ M) →
      ∃ w₀ : X, ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧
        Tendsto (fun k ↦ S₀ (seq (φ_sub k))) atTop (𝓝 (S₀ w₀)) ∧
        Tendsto (fun k ↦ B (seq (φ_sub k)) w₀) atTop (𝓝 (B w₀ w₀)))
    {S_star : ℝ} (hS_def : S_star = sInf {r : ℝ | ∃ w : X, ‖S₀ w‖ = 1 ∧ B w w = r}) :
    0 < S_star ∧
      (∀ w : X, S₀ w ≠ 0 → S_star ≤ B w w / ‖S₀ w‖ ^ 2) ∧
      ∃ w₀ : X, ‖S₀ w₀‖ = 1 ∧ B w₀ w₀ = S_star := by
  obtain ⟨hmin_all, seq, hseq_bdd, hseq_K, hseq_ge, hseq_lt⟩ :=
    abstract_minimizing_seq hS₀ hS₀_scale hB_scale hB_nn hS_def
  obtain ⟨w₀, φ_sub, hφ_mono, hφ_S₀, hB_cross⟩ := hex_lim seq (S_star + 1) hseq_bdd
  have hw₀_K : ‖S₀ w₀‖ = 1 := by
    have hnorm := hφ_S₀.norm
    have hconst : (fun k ↦ ‖S₀ (seq (φ_sub k))‖) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ hseq_K (φ_sub k)
    rw [hconst] at hnorm
    exact tendsto_nhds_unique hnorm tendsto_const_nhds
  have hw₀_S₀_ne : S₀ w₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hw₀_K]; exact (one_ne_zero (α := ℝ)))
  have hS_le_w₀ : S_star ≤ B w₀ w₀ := by
    simpa [hw₀_K] using hmin_all w₀ hw₀_S₀_ne
  have hB_lim : Tendsto (fun k ↦ B (seq (φ_sub k)) (seq (φ_sub k))) atTop (𝓝 S_star) := by
    have h0 := (tendsto_const_nhds (x := S_star)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, Function.comp_apply] using h0)
      (fun k ↦ hseq_ge (φ_sub k)) (fun k ↦ (hseq_lt (φ_sub k)).le)
  have hw₀_eq : B w₀ w₀ = S_star := by
    refine le_antisymm ?_ hS_le_w₀
    have hdiff_nn : ∀ k, 0 ≤ B (seq (φ_sub k)) (seq (φ_sub k)) -
        2 * B (seq (φ_sub k)) w₀ + B w₀ w₀ := fun k ↦ hB_quad_nonneg (seq (φ_sub k)) w₀
    have hlim := (hB_lim.sub (hB_cross.const_mul 2)).add (tendsto_const_nhds (x := B w₀ w₀))
    linarith [ge_of_tendsto hlim (Eventually.of_forall hdiff_nn)]
  exact ⟨hw₀_eq ▸ hB_pos_of_S₀ w₀ hw₀_S₀_ne, hmin_all, w₀, hw₀_K, hw₀_eq⟩

private lemma abstract_euler_lagrange_unit {X : Type*}
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q S_star : ℝ} [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    {S₀ : X → Lp ℝ (ENNReal.ofReal (q + 1)) μ} {T₂ : X → Lp ℝ 2 μ} {B : X → X → ℝ}
    {addX : X → X → X} {scale : ℝ → X → X}
    (hadd_zero : ∀ u φ : X, addX u (scale 0 φ) = u)
    (hS₀_add : ∀ u v : X, S₀ (addX u v) = S₀ u + S₀ v)
    (hS₀_smul : ∀ (c : ℝ) (u : X), S₀ (scale c u) = c • S₀ u)
    (hS₀_T₂ : ∀ w : X, S₀ w =ᵐ[μ] T₂ w)
    (hB_line : ∀ (u φ : X) (t : ℝ),
      B (addX u (scale t φ)) (addX u (scale t φ)) =
        B u u + 2 * B u φ * t + B φ φ * t ^ 2)
    {u₀ : X} (htr_nn : ∀ᵐ y ∂μ, 0 ≤ T₂ u₀ y)
    (hu₀_K : ‖S₀ u₀‖ = 1) (hu₀_B : B u₀ u₀ = S_star)
    (hmin_all : ∀ w : X, S₀ w ≠ 0 → S_star ≤ B w w / ‖S₀ w‖ ^ 2) (φ : X) :
    B u₀ φ = S_star * ∫ y, (T₂ u₀ y) ^ q * (S₀ φ y) ∂μ := by
  let p := q + 1
  have hp_ge2 : 2 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let f₀ := ⇑(S₀ u₀)
  let g₀ := ⇑(S₀ φ)
  let I : ℝ → ℝ := fun t ↦ ∫ y, |f₀ y + t * g₀ y| ^ p ∂μ
  let D : ℝ → ℝ := fun t ↦ I t ^ (2 / p)
  let N : ℝ → ℝ := fun t ↦ B (addX u₀ (scale t φ)) (addX u₀ (scale t φ))
  let Q : ℝ → ℝ := fun t ↦ N t / D t
  have hI_eq : ∀ t : ℝ, I t = ‖S₀ (addX u₀ (scale t φ))‖ ^ p := fun t ↦ by
    rw [norm_lp_rpow_eq_integral_ofReal hp_pos (S₀ (addX u₀ (scale t φ))), hS₀_add, hS₀_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (S₀ u₀) (t • S₀ φ), Lp.coeFn_smul t (S₀ φ)] with y ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
  have hD_eq : ∀ t : ℝ, D t = ‖S₀ (addX u₀ (scale t φ))‖ ^ 2 := fun t ↦ by
    dsimp [D]
    have hexp : p * (2 / p) = 2 := mul_div_cancel₀ 2 hp_pos.ne'
    rw [hI_eq t, ← Real.rpow_mul (norm_nonneg _), hexp, Real.rpow_two]
  have hI0 : I 0 = 1 := by rw [hI_eq 0, hadd_zero, hu₀_K, Real.one_rpow]
  have hD0 : D 0 = 1 := by rw [hD_eq 0, hadd_zero, hu₀_K, one_pow]
  have hcont_S : Continuous fun t : ℝ ↦ ‖S₀ (addX u₀ (scale t φ))‖ := by
    have heq : (fun t : ℝ ↦ ‖S₀ (addX u₀ (scale t φ))‖) = fun t : ℝ ↦ ‖S₀ u₀ + t • S₀ φ‖ :=
      funext fun t ↦ by rw [hS₀_add, hS₀_smul]
    rw [heq]
    exact (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hpos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖S₀ (addX u₀ (scale t φ))‖ :=
    hcont_S.continuousAt.eventually (isOpen_Ioi.mem_nhds (by
      change 0 < ‖S₀ (addX u₀ (scale (0 : ℝ) φ))‖; rw [hadd_zero, hu₀_K]; exact zero_lt_one))
  have hQ_min : IsLocalMin Q 0 := hpos_nhds.mono fun t ht ↦ by
    simpa [Q, N, hadd_zero, hD0, div_one, hu₀_B, hD_eq t] using
      hmin_all (addX u₀ (scale t φ)) (norm_pos_iff.mp ht)
  have hN_deriv : HasDerivAt N (2 * B u₀ φ) 0 := by
    have hN_eq : N = fun t : ℝ ↦ B u₀ u₀ + 2 * B u₀ φ * t + B φ φ * t ^ 2 :=
      funext (hB_line u₀ φ)
    rw [hN_eq]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * B u₀ φ)).const_add (B u₀ u₀)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (B φ φ))
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
  have hI_deriv : HasDerivAt I (p * ∫ y, |f₀ y| ^ (p - 2) * f₀ y * g₀ y ∂μ) 0 :=
    hasDerivAt_integral_abs_rpow_local hp_ge2 (Lp.memLp (S₀ u₀)) (Lp.memLp (S₀ φ))
  have hD_deriv : HasDerivAt D (2 * ∫ y, |f₀ y| ^ (p - 2) * f₀ y * g₀ y ∂μ) 0 := by
    have hpow := hI_deriv.rpow_const (p := 2 / p)
      (Or.inl (by rw [hI0]; exact (one_ne_zero (α := ℝ))))
    refine hpow.congr_deriv ?_; rw [hI0, Real.one_rpow, mul_one]; field_simp [hp_pos.ne']
  have hQ_deriv : HasDerivAt Q
      ((2 * B u₀ φ * 1 - S_star * (2 * ∫ y, |f₀ y| ^ (p - 2) * f₀ y * g₀ y ∂μ)) / 1 ^ 2) 0 := by
    have hN0 : N 0 = S_star := by dsimp [N]; rw [hadd_zero, hu₀_B]
    have hdiv := hN_deriv.div hD_deriv (by rw [hD0]; exact (one_ne_zero (α := ℝ)))
    rw [hN0, hD0] at hdiv; exact hdiv
  have hzero :
      (2 * B u₀ φ * 1 - S_star * (2 * ∫ y, |f₀ y| ^ (p - 2) * f₀ y * g₀ y ∂μ)) / 1 ^ 2 = 0 :=
    hQ_deriv.deriv ▸ hQ_min.deriv_eq_zero
  have heq_int : ∫ y, |f₀ y| ^ (p - 2) * f₀ y * g₀ y ∂μ =
      ∫ y, (T₂ u₀ y) ^ q * (S₀ φ y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hS₀_T₂ u₀, htr_nn] with y hy1 hnn
    dsimp [f₀, g₀]
    rw [hy1, abs_of_nonneg hnn]
    rcases eq_or_lt_of_le hnn with hy0 | hy_pos
    · rw [← hy0, mul_zero, zero_mul, Real.zero_rpow (by linarith), zero_mul]
    · have hrpow : (T₂ u₀ y) ^ (p - 2) * T₂ u₀ y = (T₂ u₀ y) ^ q := by
        rw [← Real.rpow_add_one hy_pos.ne']
        congr 1; dsimp [p]; ring
      rw [hrpow]
  rw [heq_int, mul_left_comm S_star 2] at hzero
  linarith

private lemma abstract_rescale_minimizer {X : Type*}
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q S_star c_scale : ℝ}
    (hq1 : 1 < q) (hS_pos : 0 < S_star) (hc_def : c_scale = S_star ^ (1 / (q - 1)))
    {S₀ : X → Lp ℝ (ENNReal.ofReal (q + 1)) μ} {T₂ : X → Lp ℝ 2 μ} {B : X → X → ℝ}
    {scale : ℝ → X → X}
    (hT₂_smul : ∀ (c : ℝ) (u : X), T₂ (scale c u) = c • T₂ u)
    (hB_smul_left : ∀ (c : ℝ) (u v : X), B (scale c u) v = c * B u v)
    (hB_smul_self : ∀ (c : ℝ) (u : X), B (scale c u) (scale c u) = c * (c * B u u))
    (hS₀_T₂ : ∀ w : X, S₀ w =ᵐ[μ] T₂ w)
    {u₀ : X} (htr_nn : ∀ᵐ y ∂μ, 0 ≤ T₂ u₀ y)
    (hu₀_K : ‖S₀ u₀‖ = 1) (hu₀_B : B u₀ u₀ = S_star)
    (hel_u₀ : ∀ φ : X, B u₀ φ = S_star * ∫ y, (T₂ u₀ y) ^ q * (S₀ φ y) ∂μ) :
    (∀ᵐ y ∂μ, 0 ≤ T₂ (scale c_scale u₀) y) ∧
      ∫ y, (T₂ (scale c_scale u₀) y) ^ (q + 1) ∂μ = S_star ^ ((q + 1) / (q - 1)) ∧
      B (scale c_scale u₀) (scale c_scale u₀) = S_star ^ ((q + 1) / (q - 1)) ∧
      ∀ φ : X, B (scale c_scale u₀) φ = ∫ y, (T₂ (scale c_scale u₀) y) ^ q * (S₀ φ y) ∂μ := by
  subst hc_def
  let p := q + 1
  have hp_pos : 0 < p := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  let c_scale := S_star ^ (1 / (q - 1))
  have hc_pos' : 0 < c_scale := Real.rpow_pos_of_pos hS_pos _
  refine ⟨?_, ?_, ?_, fun φ ↦ ?_⟩
  · filter_upwards [Lp.coeFn_smul c_scale (T₂ u₀), htr_nn] with y hy1 hnn
    rw [hT₂_smul, hy1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc_pos'.le hnn
  · have h1 : ∫ y, |S₀ u₀ y| ^ p ∂μ = 1 := by
      have h := norm_lp_rpow_eq_integral_ofReal hp_pos (S₀ u₀)
      rw [hu₀_K, Real.one_rpow] at h
      exact h.symm
    have h2 : ∫ y, (T₂ (scale c_scale u₀) y) ^ p ∂μ = c_scale ^ p * ∫ y, |S₀ u₀ y| ^ p ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c_scale (T₂ u₀), hS₀_T₂ u₀, htr_nn] with y hy1 hy2 hnn
      change (T₂ (scale c_scale u₀) y) ^ p = c_scale ^ p * |S₀ u₀ y| ^ p
      rw [hT₂_smul, hy1, Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc_pos'.le hnn, hy2,
        abs_of_nonneg hnn]
    rw [h2, h1, mul_one]
    dsimp [c_scale, p]
    rw [← Real.rpow_mul hS_pos.le, one_div_mul_eq_div]
  · rw [hB_smul_self, hu₀_B]
    have h1 : c_scale * (c_scale * S_star) =
        S_star ^ (1 / (q - 1) + 1 / (q - 1) + 1) := by
      dsimp [c_scale]
      rw [← mul_assoc, ← Real.rpow_add hS_pos, ← Real.rpow_add_one hS_pos.ne']
    rw [h1]; congr 1; field_simp [hq1_pos.ne']; ring
  · rw [hB_smul_left, hel_u₀ φ, ← mul_assoc, ← integral_const_mul]
    have hc_S : c_scale * S_star = c_scale ^ q := by
      dsimp [c_scale]
      rw [← Real.rpow_add_one hS_pos.ne', ← Real.rpow_mul hS_pos.le]
      congr 1; field_simp [hq1_pos.ne']; ring
    rw [hc_S]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c_scale (T₂ u₀), htr_nn] with y hy1 hnn
    symm
    rw [hT₂_smul, hy1, Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc_pos'.le hnn, mul_assoc]

private lemma real_inner_line_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) (t : ℝ) :
    ⟪a + t • b, a + t • b⟫_ℝ = ⟪a, a⟫_ℝ + 2 * ⟪a, b⟫_ℝ * t + ⟪b, b⟫_ℝ * t ^ 2 := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm b a]
  ring

private lemma real_inner_smul_add_lam {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (lam c : ℝ) (g₁ g₂ : H₁) (t₁ t₂ : H₂) :
    ⟪c • g₁, g₂⟫_ℝ + lam * ⟪c • t₁, t₂⟫_ℝ = c * (⟪g₁, g₂⟫_ℝ + lam * ⟪t₁, t₂⟫_ℝ) := by
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

private lemma ballRobinForm_smul_left (m : ℕ) (lam c : ℝ)
    (u v : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam (c • u) v = c * ballRobinForm m lam u v := by
  have hg : W1p.gradient (c • u) = c • W1p.gradient u :=
    (W1p.gradientL_apply _).symm.trans
      (((W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2)).toLinearMap.map_smul
        c u).trans (congrArg (c • ·) (W1p.gradientL_apply u)))
  have ht : ballTraceL2 m (c • u) = c • ballTraceL2 m u :=
    (ballTraceL2 m).toLinearMap.map_smul c u
  exact (ballRobinForm_apply m lam (c • u) v).trans
    ((congrArg₂ (· + ·) (congrArg (⟪·, W1p.gradient v⟫_ℝ) hg)
      (congrArg (lam * ·) (congrArg (⟪·, ballTraceL2 m v⟫_ℝ) ht))).trans
      ((real_inner_smul_add_lam lam c _ _ _ _).trans
        (congrArg (c * ·) (ballRobinForm_apply m lam u v).symm)))

private lemma ballRobinForm_smul_self (m : ℕ) (lam c : ℝ)
    (u : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam (c • u) (c • u) = c * (c * ballRobinForm m lam u u) :=
  (ballRobinForm_smul_left m lam c u (c • u)).trans
    (congrArg (c * ·) ((ballRobinForm_symm m lam u (c • u)).trans
      (ballRobinForm_smul_left m lam c u u)))

private lemma real_inner_line_add_lam {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (lam t : ℝ) (g₁ g₂ : H₁) (t₁ t₂ : H₂) :
    ⟪g₁ + t • g₂, g₁ + t • g₂⟫_ℝ + lam * ⟪t₁ + t • t₂, t₁ + t • t₂⟫_ℝ =
      (⟪g₁, g₁⟫_ℝ + lam * ⟪t₁, t₁⟫_ℝ) +
        2 * (⟪g₁, g₂⟫_ℝ + lam * ⟪t₁, t₂⟫_ℝ) * t +
        (⟪g₂, g₂⟫_ℝ + lam * ⟪t₂, t₂⟫_ℝ) * t ^ 2 := by
  rw [real_inner_line_expand, real_inner_line_expand]
  ring

private lemma ballRobinForm_line (m : ℕ) (lam : ℝ)
    (u φ : W1p volume (unitBallOpen m) 2) (t : ℝ) :
    ballRobinForm m lam (u + t • φ) (u + t • φ) =
      ballRobinForm m lam u u + 2 * ballRobinForm m lam u φ * t +
        ballRobinForm m lam φ φ * t ^ 2 := by
  have hg1 : W1p.gradient (u + t • φ) = W1p.gradient u + W1p.gradient (t • φ) :=
    (W1p.gradientL_apply _).symm.trans
      (((W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2)).toLinearMap.map_add
        u (t • φ)).trans (congrArg₂ (· + ·) (W1p.gradientL_apply u)
          (W1p.gradientL_apply (t • φ))))
  have hg2 : W1p.gradient (t • φ) = t • W1p.gradient φ :=
    (W1p.gradientL_apply _).symm.trans
      (((W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2)).toLinearMap.map_smul
        t φ).trans (congrArg (t • ·) (W1p.gradientL_apply φ)))
  have hg : W1p.gradient (u + t • φ) = W1p.gradient u + t • W1p.gradient φ :=
    hg1.trans (congrArg (W1p.gradient u + ·) hg2)
  have ht : ballTraceL2 m (u + t • φ) = ballTraceL2 m u + t • ballTraceL2 m φ :=
    ((ballTraceL2 m).toLinearMap.map_add u (t • φ)).trans
      (congrArg (ballTraceL2 m u + ·) ((ballTraceL2 m).toLinearMap.map_smul t φ))
  have hstep1 : ballRobinForm m lam (u + t • φ) (u + t • φ) =
      ⟪W1p.gradient u + t • W1p.gradient φ, W1p.gradient u + t • W1p.gradient φ⟫_ℝ +
        lam * ⟪ballTraceL2 m u + t • ballTraceL2 m φ,
          ballTraceL2 m u + t • ballTraceL2 m φ⟫_ℝ :=
    (ballRobinForm_apply m lam _ _).trans
      (congrArg₂ (· + ·) (congrArg₂ (⟪·, ·⟫_ℝ) hg hg)
        (congrArg (lam * ·) (congrArg₂ (⟪·, ·⟫_ℝ) ht ht)))
  have hstep2 := hstep1.trans (real_inner_line_add_lam lam t _ _ _ _)
  have hb1 := (ballRobinForm_apply m lam u u).symm
  have hb2 := (ballRobinForm_apply m lam u φ).symm
  have hb3 := (ballRobinForm_apply m lam φ φ).symm
  exact hstep2.trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) hb1 (congrArg (fun x ↦ 2 * x * t) hb2))
      (congrArg (· * t ^ 2) hb3))

private lemma ballRobinForm_nonneg (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (w : W1p volume (unitBallOpen m) 2) : 0 ≤ ballRobinForm m lam w w := by
  rw [ballRobinForm_self]
  positivity

private lemma ballRobinForm_quad_sub_nonneg (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (u v : W1p volume (unitBallOpen m) 2) :
    0 ≤ ballRobinForm m lam u u - 2 * ballRobinForm m lam u v + ballRobinForm m lam v v := by
  have h0 := ballRobinForm_nonneg m hlam (u + (-1 : ℝ) • v)
  rw [ballRobinForm_line] at h0
  linarith

private lemma ballRobinForm_pos_of_trace_ne_zero {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    {w : W1p volume (unitBallOpen m) 2} (hw : ballSubcriticalTraceL hm hq1 hq2 w ≠ 0) :
    0 < ballRobinForm m lam w w := by
  rw [ballRobinForm_self]
  by_contra hnot
  have htr0 : ‖ballTraceL2 m w‖ = 0 := by
    have hsq0 : ‖ballTraceL2 m w‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖W1p.gradient w‖, sq_nonneg ‖ballTraceL2 m w‖]
    nlinarith [sq_nonneg ‖ballTraceL2 m w‖, norm_nonneg (ballTraceL2 m w)]
  have htr_eq : ballTraceL2 m w = 0 := norm_eq_zero.mp htr0
  refine hw (Lp.ext ?_)
  filter_upwards [ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2 w,
    htr_eq ▸ Lp.coeFn_zero ℝ 2 (ballSurfMeas m),
    Lp.coeFn_zero ℝ (ENNReal.ofReal (q + 1)) (ballSurfMeas m)] with y h1 h2 h3
  rw [h1, h2, h3]

private lemma isBounded_of_ballRobinForm_le (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {seq : ℕ → W1p volume (unitBallOpen m) 2} {M : ℝ}
    (hM : ∀ k, ballRobinForm m lam (seq k) (seq k) ≤ M) :
    IsBounded (range seq) ∧ ∃ R : ℝ, ∀ k, ‖seq k‖ ≤ R := by
  obtain ⟨c_coer, hc_pos, hc_bound⟩ := isCoercive_ballRobinForm m hlam
  let R := Real.sqrt (max M 0 / c_coer)
  have hR : ∀ k, ‖seq k‖ ≤ R := fun k ↦ by
    have h1 : c_coer * ‖seq k‖ ^ 2 ≤ max M 0 := calc
      c_coer * ‖seq k‖ ^ 2 = c_coer * ‖seq k‖ * ‖seq k‖ := by ring
      _ ≤ ballRobinForm m lam (seq k) (seq k) := hc_bound (seq k)
      _ ≤ M := hM k
      _ ≤ max M 0 := le_max_left M 0
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc_pos).mpr h1)
  exact ⟨isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR k⟩, R, hR⟩

private lemma ballTraceL2_abs_ae (m : ℕ) (w₀ : W1p volume (unitBallOpen m) 2) :
    ⇑(ballTraceL2 m (W1p.abs ENNReal.ofNat_ne_top w₀)) =ᵐ[ballSurfMeas m]
      fun y ↦ |ballTraceL2 m w₀ y| := by
  have hlip_abs : LipschitzWith 1 (fun t : ℝ ↦ |t|) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_sub_le_iff.mpr
        ⟨abs_sub_abs_le_abs_sub a b, by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub b a⟩
  exact ballTraceL2_comp_ae hlip_abs abs_zero (W1p.abs ENNReal.ofNat_ne_top)
    (W1p.continuous_abs ENNReal.ofNat_ne_top) (W1p.value_abs_ae ENNReal.ofNat_ne_top) w₀

private lemma norm_subcriticalTrace_abs_eq_one {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ))
    {w₀ : W1p volume (unitBallOpen m) 2} (hw₀_K : ‖ballSubcriticalTraceL hm hq1 hq2 w₀‖ = 1) :
    ‖ballSubcriticalTraceL hm hq1 hq2 (W1p.abs ENNReal.ofNat_ne_top w₀)‖ = 1 := by
  have hp_pos : 0 < q + 1 := by linarith
  have hpow : ‖ballSubcriticalTraceL hm hq1 hq2 (W1p.abs ENNReal.ofNat_ne_top w₀)‖ ^ (q + 1) =
      1 := by
    rw [norm_lp_rpow_eq_integral_ofReal hp_pos]
    have hw_pow := norm_lp_rpow_eq_integral_ofReal hp_pos (ballSubcriticalTraceL hm hq1 hq2 w₀)
    rw [hw₀_K, Real.one_rpow] at hw_pow
    refine (integral_congr_ae ?_).trans hw_pow.symm
    filter_upwards [ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2
        (W1p.abs ENNReal.ofNat_ne_top w₀),
      ballTraceL2_abs_ae m w₀,
      ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2 w₀] with y h1 h2 h3
    rw [h1, h2, h3, abs_abs]
  have h1 : ‖ballSubcriticalTraceL hm hq1 hq2 (W1p.abs ENNReal.ofNat_ne_top w₀)‖ ^ (q + 1) =
      (1 : ℝ) ^ (q + 1) := by rw [hpow, Real.one_rpow]
  exact (Real.rpow_left_injOn hp_pos.ne').eq_iff (norm_nonneg _) zero_le_one |>.mp h1

private lemma norm_l2_sq_eq_of_norm_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Lp E 2 μ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : ‖f‖ ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  change ⟪f x, f x⟫_ℝ = ⟪g x, g x⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx]

private lemma norm_gradient_abs_sq (m : ℕ) (w₀ : W1p volume (unitBallOpen m) 2) :
    ‖W1p.gradient (W1p.abs ENNReal.ofNat_ne_top w₀)‖ ^ 2 = ‖W1p.gradient w₀‖ ^ 2 :=
  norm_l2_sq_eq_of_norm_ae (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top w₀)

private lemma norm_ballTraceL2_abs_sq (m : ℕ) (w₀ : W1p volume (unitBallOpen m) 2) :
    ‖ballTraceL2 m (W1p.abs ENNReal.ofNat_ne_top w₀)‖ ^ 2 = ‖ballTraceL2 m w₀‖ ^ 2 :=
  norm_l2_sq_eq_of_norm_ae ((ballTraceL2_abs_ae m w₀).mono fun y hy ↦ by
    have h1 : ‖(ballTraceL2 m (W1p.abs ENNReal.ofNat_ne_top w₀)) y‖ =
        |(ballTraceL2 m (W1p.abs ENNReal.ofNat_ne_top w₀)) y| := Real.norm_eq_abs _
    have h2 : ‖(ballTraceL2 m w₀) y‖ = |(ballTraceL2 m w₀) y| := Real.norm_eq_abs _
    rw [h1, h2, hy, abs_abs])

private lemma ballRobinForm_abs_self (m : ℕ) (lam : ℝ) (w₀ : W1p volume (unitBallOpen m) 2) :
    ballRobinForm m lam (W1p.abs ENNReal.ofNat_ne_top w₀)
      (W1p.abs ENNReal.ofNat_ne_top w₀) = ballRobinForm m lam w₀ w₀ :=
  (ballRobinForm_self m lam _).trans
    ((congrArg₂ (· + ·) (norm_gradient_abs_sq m w₀)
      (congrArg (lam * ·) (norm_ballTraceL2_abs_sq m w₀))).trans
      (ballRobinForm_self m lam w₀).symm)

private lemma isCompactOperator_ballSubcriticalTraceL {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    IsCompactOperator (ballSubcriticalTraceL hm hq1 hq2) := by
  unfold ballSubcriticalTraceL
  exact isCompactOperator_euclideanSubcriticalFrontierTraceL (isBoundedLipschitzDomain_unitBall m)
    (by norm_num) ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top (subcritical_trace_of_q hm hq1 hq2)

private lemma tendsto_ballSubcriticalTraceL_of_weak {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ))
    {u : ℕ → W1p volume (unitBallOpen m) 2} {x : W1p volume (unitBallOpen m) 2}
    {R : ℝ} (hRn : ∀ n, ‖u n‖ ≤ R)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume (unitBallOpen m) 2) (u n))
      atTop (𝓝 (toWeakSpace ℝ (W1p volume (unitBallOpen m) 2) x))) :
    Tendsto (fun n ↦ ballSubcriticalTraceL hm hq1 hq2 (u n))
      atTop (𝓝 (ballSubcriticalTraceL hm hq1 hq2 x)) := by
  let K := ballSubcriticalTraceL hm hq1 hq2
  have hK : IsCompactOperator K := isCompactOperator_ballSubcriticalTraceL hm hq1 hq2
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose ψ₀ hψ₀_ge hψ₀_dist using hfreq
  let ψ : ℕ → ℕ := Nat.rec (ψ₀ 0) fun _ prev ↦ ψ₀ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (hψ₀_ge (ψ k + 1))
  have hψ_dist : ∀ k, ε ≤ dist (K (u (ψ k))) (K x) := fun k ↦ by
    cases k with
    | zero => exact hψ₀_dist 0
    | succ j => exact hψ₀_dist (ψ j + 1)
  obtain ⟨y, σ, hσ_mono, hy⟩ := hK.exists_subseq_tendsto fun k ↦ hRn (ψ k)
  have hy_eq : y = K x := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ ↦ ?_
    have hweak := ((WeakBilin.eval_continuous
      (topDualPairing ℝ (W1p volume (unitBallOpen m) 2)).flip (ℓ.comp K)).tendsto
      (toWeakSpace ℝ (W1p volume (unitBallOpen m) 2) x)).comp hu
    exact tendsto_nhds_unique ((ℓ.continuous.tendsto y).comp hy)
      (hweak.comp (hψ_mono.comp hσ_mono).tendsto_atTop)
  rw [hy_eq] at hy
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy ε hε
  exact (hψ_dist (σ k)).not_gt (hk k le_rfl)

private lemma exists_weak_subseq_unitBall (m : ℕ)
    (seq : ℕ → W1p volume (unitBallOpen m) 2) (hb : IsBounded (range seq)) :
    ∃ w₀ : W1p volume (unitBallOpen m) 2, ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume (unitBallOpen m) 2) (seq (φ_sub k)))
        atTop (𝓝 (toWeakSpace ℝ (W1p volume (unitBallOpen m) 2) w₀)) :=
  W1p.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := unitBallOpen m)
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top hb

private lemma tendsto_weak_innerSL_comp {E Y : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (y : Y) (K : E →L[ℝ] Y) {v : ℕ → E} {x : E}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ E (v k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun k ↦ ⟪y, K (v k)⟫_ℝ) atTop (𝓝 ⟪y, K x⟫_ℝ) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip ((innerSL ℝ y).comp K)).tendsto
    (toWeakSpace ℝ E x)).comp hv

private lemma tendsto_nhds_of_eq {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α}
    {b₁ b₂ : β} (h : Tendsto f l (𝓝 b₁)) (heq : b₁ = b₂) : Tendsto f l (𝓝 b₂) :=
  heq ▸ h

private lemma exists_subseq_of_ballRobinForm_le {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    (seq : ℕ → W1p volume (unitBallOpen m) 2) (M : ℝ)
    (hM : ∀ k, ballRobinForm m lam (seq k) (seq k) ≤ M) :
    ∃ w₀ : W1p volume (unitBallOpen m) 2, ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧
      Tendsto (fun k ↦ ballSubcriticalTraceL hm hq1 hq2 (seq (φ_sub k)))
        atTop (𝓝 (ballSubcriticalTraceL hm hq1 hq2 w₀)) ∧
      Tendsto (fun k ↦ ballRobinForm m lam (seq (φ_sub k)) w₀)
        atTop (𝓝 (ballRobinForm m lam w₀ w₀)) := by
  have hbR := isBounded_of_ballRobinForm_le m hlam hM
  exact Exists.elim hbR.2 fun R hRn ↦
    Exists.elim (exists_weak_subseq_unitBall m seq hbR.1) fun w₀ hw₀_ex ↦
      Exists.elim hw₀_ex fun φ_sub hφ_ex ↦
        have hφ_mono := hφ_ex.1
        have hφ_weak := hφ_ex.2
        have hw1 := (tendsto_weak_innerSL_comp (W1p.gradient w₀)
          (W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2)) hφ_weak).congr
          fun k ↦ congrArg (⟪W1p.gradient w₀, ·⟫_ℝ) (W1p.gradientL_apply (seq (φ_sub k)))
        have hw2 := tendsto_weak_innerSL_comp (ballTraceL2 m w₀) (ballTraceL2 m) hφ_weak
        have hlim_eq : ⟪W1p.gradient w₀,
              (W1p.gradientL (mu := volume) (Omega := unitBallOpen m) (p := 2)) w₀⟫_ℝ +
            lam * ⟪ballTraceL2 m w₀, ballTraceL2 m w₀⟫_ℝ = ballRobinForm m lam w₀ w₀ :=
          (congrArg₂ (· + ·) (congrArg (⟪W1p.gradient w₀, ·⟫_ℝ) (W1p.gradientL_apply w₀))
            rfl).trans (ballRobinForm_apply m lam w₀ w₀).symm
        have hw12 := tendsto_nhds_of_eq (hw1.add (hw2.const_mul lam)) hlim_eq
        ⟨w₀, φ_sub, hφ_mono,
          tendsto_ballSubcriticalTraceL_of_weak hm hq1 hq2 (fun k ↦ hRn (φ_sub k)) hφ_weak,
          hw12.congr fun k ↦
            (ballRobinForm_apply m lam w₀ (seq (φ_sub k))).symm.trans
              (ballRobinForm_symm m lam w₀ (seq (φ_sub k)))⟩

private lemma exists_unit_ballRobin_concrete {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam) :
    0 < ballWeakTraceInf hm hq1 hq2 lam ∧
      (∀ w : W1p volume (unitBallOpen m) 2, ballSubcriticalTraceL hm hq1 hq2 w ≠ 0 →
        ballWeakTraceInf hm hq1 hq2 lam ≤
          ballRobinForm m lam w w / ‖ballSubcriticalTraceL hm hq1 hq2 w‖ ^ 2) ∧
      ∃ w₀ : W1p volume (unitBallOpen m) 2,
        ‖ballSubcriticalTraceL hm hq1 hq2 w₀‖ = 1 ∧
        ballRobinForm m lam w₀ w₀ = ballWeakTraceInf hm hq1 hq2 lam := by
  have hS₀_ex : ∃ w, ballSubcriticalTraceL hm hq1 hq2 w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp (ballSubcriticalTraceL_ne_zero hm hq1 hq2)
  exact abstract_unit_minimizer
    (X := W1p volume (unitBallOpen m) 2)
    (Y := Lp ℝ (ENNReal.ofReal (q + 1)) (ballSurfMeas m))
    (S₀ := fun w ↦ ballSubcriticalTraceL hm hq1 hq2 w)
    (B := fun u v ↦ ballRobinForm m lam u v)
    (scale := fun c w ↦ c • w)
    hS₀_ex
    (fun c w ↦ (ballSubcriticalTraceL hm hq1 hq2).toLinearMap.map_smul c w)
    (ballRobinForm_smul_self m lam)
    (ballRobinForm_nonneg m hlam)
    (fun _ hw ↦ ballRobinForm_pos_of_trace_ne_zero hm hq1 hq2 hlam hw)
    (ballRobinForm_quad_sub_nonneg m hlam)
    (exists_subseq_of_ballRobinForm_le hm hq1 hq2 hlam)
    (ballWeakTraceInf_def hm hq1 hq2 lam)

private lemma value_smul_abs_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w₀ : W1p volume (unitBallOpen m) 2) :
    ∀ᵐ x ∂volume.restrict (unitBallOpen m : Set _),
      0 ≤ W1p.value (c • W1p.abs ENNReal.ofNat_ne_top w₀) x := by
  filter_upwards [W1p.value_smul_ae c (W1p.abs ENNReal.ofNat_ne_top w₀),
    W1p.value_abs_ae ENNReal.ofNat_ne_top w₀] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  exact mul_nonneg hc (abs_nonneg _)

private lemma add_zero_smul_w1p (m : ℕ) (u φ : W1p volume (unitBallOpen m) 2) :
    u + (0 : ℝ) • φ = u :=
  Subtype.ext (by change u.1 + (0 : ℝ) • φ.1 = u.1; rw [zero_smul, add_zero])

/-- **Existence, nonnegativity, Rayleigh minimality, and weak Euler–Lagrange equation** for the
rescaled Robin trace minimizer on `unitBallOpen m`. -/
theorem exists_nonneg_ballRobin_minimizer {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam) :
    0 < ballWeakTraceInf hm hq1 hq2 lam ∧
      ∃ u₁ : W1p volume (unitBallOpen m) 2,
        (∀ᵐ x ∂volume.restrict (unitBallOpen m : Set _), 0 ≤ W1p.value u₁ x) ∧
        (∀ᵐ y ∂ballSurfMeas m, 0 ≤ ballTraceL2 m u₁ y) ∧
        ∫ y, (ballTraceL2 m u₁ y) ^ (q + 1) ∂ballSurfMeas m =
          (ballWeakTraceInf hm hq1 hq2 lam) ^ ((q + 1) / (q - 1)) ∧
        ballRobinForm m lam u₁ u₁ =
          (ballWeakTraceInf hm hq1 hq2 lam) ^ ((q + 1) / (q - 1)) ∧
        (∀ w : W1p volume (unitBallOpen m) 2, ballSubcriticalTraceL hm hq1 hq2 w ≠ 0 →
          ballWeakTraceInf hm hq1 hq2 lam ≤
            ballRobinForm m lam w w / ‖ballSubcriticalTraceL hm hq1 hq2 w‖ ^ 2) ∧
        (∀ φ : W1p volume (unitBallOpen m) 2,
          ballRobinForm m lam u₁ φ =
            ∫ y, (ballTraceL2 m u₁ y) ^ q * (ballSubcriticalTraceL hm hq1 hq2 φ y)
              ∂ballSurfMeas m) := by
  have hunit := exists_unit_ballRobin_concrete hm hq1 hq2 hlam
  have hS_pos := hunit.1
  have hmin_all := hunit.2.1
  refine ⟨hS_pos, Exists.elim hunit.2.2 fun w₀ hw₀ ↦ ?_⟩
  have hw₀_K := hw₀.1
  have hw₀_eq := hw₀.2
  have htr_nn : ∀ᵐ y ∂ballSurfMeas m,
      0 ≤ ballTraceL2 m (W1p.abs ENNReal.ofNat_ne_top w₀) y :=
    (ballTraceL2_abs_ae m w₀).mono fun _ hy ↦ hy.symm ▸ abs_nonneg _
  have hu₀_K := norm_subcriticalTrace_abs_eq_one hm hq1 hq2 hw₀_K
  have hu₀_B : ballRobinForm m lam (W1p.abs ENNReal.ofNat_ne_top w₀)
      (W1p.abs ENNReal.ofNat_ne_top w₀) = ballWeakTraceInf hm hq1 hq2 lam :=
    (ballRobinForm_abs_self m lam w₀).trans hw₀_eq
  have hel_u₀ := abstract_euler_lagrange_unit
    (X := W1p volume (unitBallOpen m) 2)
    (S₀ := fun w ↦ ballSubcriticalTraceL hm hq1 hq2 w)
    (T₂ := fun w ↦ ballTraceL2 m w)
    (B := fun u v ↦ ballRobinForm m lam u v)
    (addX := fun u v ↦ u + v)
    (scale := fun c u ↦ c • u)
    hq1
    (add_zero_smul_w1p m)
    (fun u v ↦ (ballSubcriticalTraceL hm hq1 hq2).toLinearMap.map_add u v)
    (fun c u ↦ (ballSubcriticalTraceL hm hq1 hq2).toLinearMap.map_smul c u)
    (ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2)
    (ballRobinForm_line m lam) htr_nn hu₀_K hu₀_B hmin_all
  have hres := abstract_rescale_minimizer
    (X := W1p volume (unitBallOpen m) 2)
    (c_scale := (ballWeakTraceInf hm hq1 hq2 lam) ^ (1 / (q - 1)))
    (S₀ := fun w ↦ ballSubcriticalTraceL hm hq1 hq2 w)
    (T₂ := fun w ↦ ballTraceL2 m w)
    (B := fun u v ↦ ballRobinForm m lam u v)
    (scale := fun c u ↦ c • u)
    hq1 hS_pos rfl
    (fun c u ↦ (ballTraceL2 m).toLinearMap.map_smul c u)
    (ballRobinForm_smul_left m lam)
    (ballRobinForm_smul_self m lam)
    (ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2) htr_nn hu₀_K hu₀_B hel_u₀
  exact ⟨(ballWeakTraceInf hm hq1 hq2 lam) ^ (1 / (q - 1)) •
      W1p.abs ENNReal.ofNat_ne_top w₀,
    value_smul_abs_nonneg (Real.rpow_nonneg hS_pos.le _) w₀,
    hres.1, hres.2.1, hres.2.2.1, hmin_all, hres.2.2.2⟩

end PaperLib.Sobolev

end
