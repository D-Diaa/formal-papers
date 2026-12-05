module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Arc-Chord Expansions for Unit-Speed Curves and Riemannian Submanifolds

Fourth-order asymptotic expansions relating chord length `‖α r - α 0‖` and arc-length `r` for
unit-speed `C³` curves, local inversion `invChordParam`, smooth Riemannian isometric immersion
specializations via `CovariantDerivative.manifoldSecondFundamentalForm`, tangential/normal Taylor
expansions, and unit-circle vs. straight-line curvature witnesses.

## Main declarations

* `RiemannianGeometry.norm_sub_sq_arc_chord`, `RiemannianGeometry.invChordParam_spec`,
  `RiemannianGeometry.second_deriv_isometricImmersion_exp`, `RiemannianGeometry.unitCircleCurve`,
  `RiemannianGeometry.isometricImmersion_tangent_normal_expansion`, `RiemannianGeometry.lineCurve`.
-/

public section
open Asymptotics Bundle Filter Function InnerProductSpace Manifold Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
noncomputable section
namespace RiemannianGeometry

/-! ### 1. Asymptotic helpers and unit-speed C³ space curves -/

private lemma pow_isBigO_pow_of_le {m n : ℕ} (hmn : n ≤ m) :
    (fun s : ℝ ↦ s ^ m) =O[𝓝 (0 : ℝ)] fun s ↦ s ^ n :=
  isBigO_iff.mpr ⟨1, eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun s hs ↦ by
    simpa only [one_mul, Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg s)
      (by simpa [Real.dist_eq] using hs : |s| < 1).le hmn⟩

private lemma pow_bigO_gt (m n : ℕ) (hmn : n ≤ m := by omega) :
    (fun s : ℝ ↦ s ^ m) =O[𝓝[>] (0 : ℝ)] fun s ↦ s ^ n :=
  (pow_isBigO_pow_of_le hmn).mono nhdsWithin_le_nhds

private lemma tendsto_one_sub_sq_nhdsGT (c : ℝ) :
    Tendsto (fun r : ℝ ↦ 1 - c * r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_pow_nhdsGT (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun r : ℝ ↦ c * r ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (Continuous.tendsto' (by fun_prop) 0 0 (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds

private lemma isBigO_half_mul (f : ℝ → ℝ) (l : Filter ℝ) : f =O[l] fun r ↦ (1 / 2 : ℝ) * f r :=
  isBigO_iff.mpr ⟨2, .of_forall fun _ ↦ by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith⟩

private lemma isBigO_pow_succ_of_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ φ' : ℝ → G} {k : ℕ} (hder : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt φ (φ' r) r)
    (hφ' : φ' =O[𝓝 0] fun r ↦ r ^ k) (hφ0 : φ 0 = 0) : φ =O[𝓝 (0 : ℝ)] fun r ↦ r ^ (k + 1) :=
  have hf' : (fun x ↦ ‖fderiv ℝ φ x‖) =ᶠ[𝓝 0] fun x ↦ ‖φ' x‖ :=
    hder.mono fun _ hr ↦ by simp [hr.hasFDerivAt.fderiv]
  (isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero (Nat.cast_nonneg k)
    (hder.mono fun _ h ↦ h.differentiableAt) (isBigO_norm_left.mp ((hφ'.trans (isBigO_iff.mpr
      ⟨1, .of_forall fun _ ↦ by simp [Real.rpow_natCast]⟩)).norm_left.congr' hf'.symm .rfl))
    hφ0).trans (isBigO_iff.mpr ⟨1, .of_forall fun _ ↦ by
      simp only [one_mul, Real.norm_eq_abs, sub_zero, Real.rpow_natCast, abs_pow, abs_abs,
        show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]; exact le_rfl⟩)

private lemma isBigO_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {l : Filter ℝ} {u v : ℝ → F} {f g : ℝ → ℝ} (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun r ↦ ⟪u r, v r⟫_ℝ) =O[l] fun r ↦ f r * g r :=
  (isBigO_iff.mpr ⟨1, .of_forall fun r ↦ by
    simpa [abs_mul] using abs_real_inner_le_norm (u r) (v r)⟩).trans (hu.norm_left.mul hv.norm_left)

private lemma isBigO_div_nhdsGT {num den g : ℝ → ℝ} {k : ℕ}
    (hg_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < g r) (hg_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), g r ≤ den r)
    (hnum : num =O[𝓝[>] (0 : ℝ)] fun r ↦ g r * r ^ k) :
    (fun r ↦ num r / den r) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := hnum.exists_pos; refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hg_pos, hg_le, hC.bound] with r hr hgp hle hnr
  have hdp := hgp.trans_le hle
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hdp, abs_of_pos hr,
    abs_of_pos hgp, div_le_iff₀ hdp] at hnr ⊢
  exact (hnr.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hle (mul_nonneg hC_pos.le (pow_nonneg hr.le k)))

private lemma isBigO_sqrt_quartic {f : ℝ → ℝ} (hf : ∀ r, 0 ≤ f r) (k : ℝ)
    (hsq : (fun r ↦ f r ^ 2 - (r ^ 2 - 2 * k * r ^ 4)) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 5) :
    (fun r ↦ f r - (r - k * r ^ 3)) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 4 := by
  let p : ℝ → ℝ := fun r ↦ r - k * r ^ 3
  have hden : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * r ≤ f r + p r := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_one_sub_sq_nhdsGT k).eventually_const_le
      (by norm_num : (1 / 2 : ℝ) < 1)] with r hr hge
    have := mul_le_mul_of_nonneg_left hge hr.le; dsimp only [p]; linarith [hf r]
  refine (isBigO_div_nhdsGT (k := 4) (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦
    mul_pos (by norm_num) hr) hden (show (fun r ↦ f r ^ 2 - p r ^ 2) =O[𝓝[>] (0 : ℝ)]
      fun r ↦ (1 / 2 : ℝ) * r * r ^ 4 from ((hsq.sub ((pow_bigO_gt 6 5).const_mul_left
        (k ^ 2))).congr_left fun _ ↦ by dsimp only [p]; ring).trans
      ((isBigO_half_mul _ _).congr_right fun _ ↦ by ring))).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin, hden] with r hr hsum
  have hpos := lt_of_lt_of_le (mul_pos (by norm_num) hr) hsum; field_simp [hpos.ne']
  dsimp only [p]; ring

section UnitSpeedCurves
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
private lemma contDiffAt_deriv {α : ℝ → F} {n : ℕ} (hcd : ContDiffAt ℝ (n + 1) α 0) :
    ContDiffAt ℝ n (deriv α) 0 :=
  ((hcd.fderiv_right (m := n) le_rfl).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    ).congr_of_eventuallyEq (.of_forall fun _ ↦ fderiv_apply_one_eq_deriv.symm)

private lemma deriv_sub_v₀_taylor {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0) :
    (fun s : ℝ ↦ deriv α s - deriv α 0 - s • deriv (deriv α) 0) =O[𝓝 0] fun s : ℝ ↦ s ^ 2 :=
  have hd2 := contDiffAt_deriv (n := 2) hcd
  isBigO_pow_succ_of_deriv (k := 1) ((hd2.eventually (by simp)).mono fun y hy ↦
    ((hy.differentiableAt (by norm_num)).hasDerivAt.sub_const _).sub
      (by simpa using (hasDerivAt_id y).smul_const (deriv (deriv α) 0))) (by simpa only
    [sub_zero, pow_one] using ((contDiffAt_deriv (n := 1) hd2).differentiableAt
      one_ne_zero).isBigO_sub) (by simp)

private lemma norm_sq_deriv_sub_v₀_taylor {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0) :
    (fun s : ℝ ↦ ‖deriv α s - deriv α 0‖ ^ 2 - ‖deriv (deriv α) 0‖ ^ 2 * s ^ 2) =O[𝓝 0]
      fun s : ℝ ↦ s ^ 3 := by
  let a₀ := deriv (deriv α) 0; let r : ℝ → F := fun s ↦ deriv α s - deriv α 0 - s • a₀
  have hr := deriv_sub_v₀_taylor hcd
  have h1 : (fun s : ℝ ↦ 2 * ⟪s • a₀, r s⟫_ℝ) =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 3 :=
    ((isBigO_inner (isBigO_iff.mpr ⟨‖a₀‖, .of_forall fun _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]⟩) hr).congr_right
      fun _ ↦ by ring).const_mul_left 2
  refine (h1.add (((hr.norm_left.pow 2).congr_right fun _ ↦ by ring).trans
    (pow_isBigO_pow_of_le (m := 4) (n := 3) (by norm_num)))).congr_left fun s ↦ ?_
  rw [show ‖deriv α s - deriv α 0‖ ^ 2 = ‖s • a₀ + r s‖ ^ 2 by simp [r], norm_add_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp only [a₀]; ring

private lemma inner_v₀_sub_taylor {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun r : ℝ ↦ ⟪deriv α 0, α r - α 0⟫_ℝ - (r - (1 / 6 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * r ^ 3))
      =O[𝓝 (0 : ℝ)] fun r : ℝ ↦ r ^ 4 := by
  let v₀ := deriv α 0; let a₀ := deriv (deriv α) 0; have hv₀ := hspeed.self_of_nhds
  refine isBigO_pow_succ_of_deriv (k := 3) ?_
    ((norm_sq_deriv_sub_v₀_taylor hcd).const_mul_left (-(1 / 2 : ℝ))) (by simp)
  filter_upwards [hcd.eventually (by simp), hspeed] with r hr hsp
  have hsq := norm_sub_sq_real (deriv α r) v₀; rw [hsp, hv₀, one_pow, real_inner_comm] at hsq
  exact (((by simpa using (hasDerivAt_const r v₀).inner ℝ ((hr.differentiableAt
    (by norm_num)).hasDerivAt.sub_const _) : HasDerivAt (fun s ↦ ⟪v₀, α s - α 0⟫_ℝ) _ r).sub
    ((hasDerivAt_id' r).sub ((hasDerivAt_pow 3 r).const_mul ((1 / 6 : ℝ) * ‖a₀‖ ^ 2))))
    ).congr_deriv (by dsimp only [a₀]; norm_num; linarith)

private lemma sub_taylor_two {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0) :
    (fun r : ℝ ↦ α r - α 0 - r • deriv α 0 - ((1 / 2 : ℝ) * r ^ 2) • deriv (deriv α) 0) =O[𝓝 0]
      fun r : ℝ ↦ r ^ 3 :=
  (hcd.isBigO_sub_taylor_two.congr_left fun r ↦ by
    rw [show fderiv ℝ α 0 (r - 0) = r • deriv α 0 by
        rw [sub_zero, ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one],
      show (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ α) 0 (r - 0) (r - 0) = ((1 / 2 : ℝ) * r ^ 2) •
        deriv (deriv α) 0 by rw [sub_zero, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
          iteratedDeriv_succ, iteratedDeriv_one, smul_smul]; congr 1; ring]).trans
    (isBigO_iff.mpr ⟨1, .of_forall fun _ ↦ by simp⟩)

private lemma inner_sub_deriv_arc_chord {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun r : ℝ ↦ ⟪α r - α 0, deriv α r⟫_ℝ - (r - (1 / 6 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * r ^ 3))
      =O[𝓝 (0 : ℝ)] fun r : ℝ ↦ r ^ 4 := by
  let v₀ := deriv α 0; let a₀ := deriv (deriv α) 0; let W : ℝ → F := fun r ↦ deriv α r - v₀
  have hv₀ := hspeed.self_of_nhds
  have h1 : (fun r : ℝ ↦ ⟪α r - α 0, v₀⟫_ℝ - (r - (1 / 6 : ℝ) * ‖a₀‖ ^ 2 * r ^ 3)) =O[𝓝 0]
      fun r ↦ r ^ 4 := by simpa only [real_inner_comm] using inner_v₀_sub_taylor hcd hspeed
  have h2a : (fun r : ℝ ↦ ⟪r • v₀, W r⟫_ℝ + (1 / 2 : ℝ) * ‖a₀‖ ^ 2 * r ^ 3) =O[𝓝 0]
      fun r ↦ r ^ 4 := (((isBigO_refl (fun r : ℝ ↦ r) (𝓝 0)).mul
    (norm_sq_deriv_sub_v₀_taylor hcd)).const_mul_left (-(1 / 2 : ℝ))).congr' (hspeed.mono
      fun r hr ↦ Eq.symm (by
        have hsq := norm_sub_sq_real (deriv α r) v₀; rw [hr, hv₀, one_pow, real_inner_comm] at hsq
        dsimp only; rw [real_inner_smul_left, show ⟪v₀, W r⟫_ℝ = -(1 / 2 : ℝ) * ‖W r‖ ^ 2 by
          rw [show W r = deriv α r - v₀ from rfl, inner_sub_right, real_inner_self_eq_norm_sq,
            hv₀, one_pow]; linarith]; ring)) (.of_forall fun _ ↦ by ring)
  have h2b : (fun r : ℝ ↦ ⟪((1 / 2 : ℝ) * r ^ 2) • a₀, W r⟫_ℝ - (1 / 2 : ℝ) * ‖a₀‖ ^ 2 * r ^ 3)
      =O[𝓝 (0 : ℝ)] fun r ↦ r ^ 4 := ((((isBigO_refl (fun r : ℝ ↦ r ^ 2) (𝓝 0)).const_mul_left
    (1 / 2 : ℝ)).mul (isBigO_inner (isBigO_const_one ℝ a₀ (𝓝 0))
    (deriv_sub_v₀_taylor hcd))).congr_right fun _ ↦ by ring).congr_left fun r ↦ by
      rw [real_inner_smul_left, show W r = r • a₀ + (W r - r • a₀) by abel,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hW : W =O[𝓝 (0 : ℝ)] fun r ↦ r := by simpa only [sub_zero] using
    ((contDiffAt_deriv (n := 2) hcd).differentiableAt (by norm_num)).isBigO_sub
  have hW_exp (r : ℝ) : ⟪α r - α 0, W r⟫_ℝ = ⟪r • v₀, W r⟫_ℝ + ⟪((1 / 2 : ℝ) * r ^ 2) • a₀, W r⟫_ℝ
      + ⟪α r - α 0 - r • v₀ - ((1 / 2 : ℝ) * r ^ 2) • a₀, W r⟫_ℝ := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  refine (((h1.add h2a).add h2b).add ((isBigO_inner (sub_taylor_two hcd) hW).congr_right
    fun _ ↦ by ring)).congr_left fun r ↦ ?_
  rw [show deriv α r = v₀ + W r by simp [W], inner_add_right, hW_exp r]; dsimp only [v₀, a₀]; ring

/-- For a unit-speed `C³` curve `α : ℝ → F` at `0`, `⟪α'(0), α''(0)⟫ = 0`. -/
theorem inner_deriv_deriv_deriv_eq_zero {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) : ⟪deriv α 0, deriv (deriv α) 0⟫_ℝ = 0 :=
  have h0 : HasDerivAt (fun s : ℝ ↦ ‖deriv α s‖ ^ 2) 0 0 :=
    (hasDerivAt_const 0 1).congr_of_eventuallyEq (hspeed.mono fun _ hs ↦ by simp [hs])
  by linarith [((contDiffAt_deriv (n := 2) hcd).differentiableAt
    (by norm_num)).hasDerivAt.norm_sq.unique h0]

/-- Squared arc-chord expansion: `‖α r - α 0‖² = r² - (1/12) ‖α''(0)‖² r⁴ + O(r⁵)` as `r → 0`. -/
theorem norm_sub_sq_arc_chord {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun r : ℝ ↦ ‖α r - α 0‖ ^ 2 - (r ^ 2 - (1 / 12 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * r ^ 4))
      =O[𝓝 (0 : ℝ)] fun r : ℝ ↦ r ^ 5 := by
  refine isBigO_pow_succ_of_deriv (k := 4) ?_
    ((inner_sub_deriv_arc_chord hcd hspeed).const_mul_left 2) (by simp)
  filter_upwards [hcd.eventually (by simp)] with r hr
  exact ((by simpa using ((hr.differentiableAt (by norm_num)).hasDerivAt.sub_const
    (α 0)).norm_sq : HasDerivAt (fun s ↦ ‖α s - α 0‖ ^ 2) (2 * ⟪α r - α 0, deriv α r⟫_ℝ) r).sub
    ((hasDerivAt_pow 2 r).sub ((hasDerivAt_pow 4 r).const_mul
      ((1 / 12 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2)))).congr_deriv (by norm_num; ring)

/-- Linear arc-chord expansion: `‖α r - α 0‖ = r - (1/24) ‖α''(0)‖² r³ + O(r⁴)` as `r → 0⁺`. -/
theorem norm_sub_arc_chord {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun r : ℝ ↦ ‖α r - α 0‖ - (r - (1 / 24 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * r ^ 3))
      =O[𝓝[>] (0 : ℝ)] fun r : ℝ ↦ r ^ 4 :=
  isBigO_sqrt_quartic (fun r ↦ norm_nonneg (α r - α 0)) ((1 / 24 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2)
    (((norm_sub_sq_arc_chord hcd hspeed).mono nhdsWithin_le_nhds).congr_left fun _ ↦ by ring)

private lemma norm_sub_ge_half_eventually {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * r ≤ ‖α r - α 0‖ := by
  obtain ⟨C, _, hC⟩ := ((((norm_sub_arc_chord hcd hspeed).trans (pow_bigO_gt 4 3)).sub
    ((isBigO_refl _ _).const_mul_left ((1 / 24 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2))).congr_left
      fun _ ↦ by ring : (fun r : ℝ ↦ ‖α r - α 0‖ - r) =O[𝓝[>] (0 : ℝ)] fun r : ℝ ↦ r ^ 3).exists_pos
  filter_upwards [self_mem_nhdsWithin, hC.bound, (tendsto_mul_pow_nhdsGT C (k := 2)
    (by decide)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with r hr hbd _
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hr] at hbd
  linarith [(abs_le.mp (hbd.trans (show C * r ^ 3 ≤ (1 / 2 : ℝ) * r by nlinarith [hr.le]))).1]

/-- Radial derivative expansion: `r ↦ ‖α r - α 0‖` is differentiable on `(0, r₀)` for some
`r₀ > 0`, with `d/dr ‖α r - α 0‖ = 1 - (1/8) ‖α''(0)‖² r² + O(r³)` as `r → 0⁺`. -/
theorem deriv_norm_sub_arc_chord {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∃ r₀ > (0 : ℝ), (∀ r ∈ Set.Ioo 0 r₀, DifferentiableAt ℝ (fun s ↦ ‖α s - α 0‖) r) ∧
      (fun r : ℝ ↦ deriv (fun s ↦ ‖α s - α 0‖) r -
          (1 - (1 / 8 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * r ^ 2))
        =O[𝓝[>] (0 : ℝ)] fun r : ℝ ↦ r ^ 3 := by
  let a₀ := deriv (deriv α) 0; let Q : ℝ → ℝ := fun r ↦ 1 - (1 / 8 : ℝ) * ‖a₀‖ ^ 2 * r ^ 2
  have hpos_ev := norm_sub_ge_half_eventually hcd hspeed
  obtain ⟨r₀, hr₀, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    ((((hcd.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and hpos_ev)
  refine ⟨r₀, hr₀, fun r hr ↦ ((hball hr).1.sub_const (α 0)).norm ℝ
    (norm_ne_zero_iff.mp (by linarith [hr.1, (hball hr).2])), ?_⟩
  have hderiv_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      deriv (fun s ↦ ‖α s - α 0‖) r = ⟪α r - α 0, deriv α r⟫_ℝ / ‖α r - α 0‖ := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hpos : 0 < ‖α r - α 0‖ := by linarith [hr.1, (hball hr).2]
    have hsqrt := (by simpa using ((hball hr).1.hasDerivAt.sub_const (α 0)).norm_sq :
      HasDerivAt (fun s ↦ ‖α s - α 0‖ ^ 2) (2 * ⟪α r - α 0, deriv α r⟫_ℝ) r).sqrt
        (pow_pos hpos 2).ne'
    simp only [Real.sqrt_sq (norm_nonneg _)] at hsqrt; rw [hsqrt.deriv]; field_simp [hpos.ne']
  refine (isBigO_div_nhdsGT (k := 3) (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦
    mul_pos (by norm_num) hr) hpos_ev (show (fun r : ℝ ↦ ⟪α r - α 0, deriv α r⟫_ℝ -
      ‖α r - α 0‖ * Q r) =O[𝓝[>] (0 : ℝ)] fun r ↦ (1 / 2 : ℝ) * r * r ^ 3 from
    (((((inner_sub_deriv_arc_chord hcd hspeed).mono nhdsWithin_le_nhds).sub (by
      simpa [Q] using (norm_sub_arc_chord hcd hspeed).mul
        ((tendsto_one_sub_sq_nhdsGT ((1 / 8 : ℝ) * ‖a₀‖ ^ 2)).isBigO_one ℝ))).sub
      ((pow_bigO_gt 5 4).const_mul_left ((1 / 192 : ℝ) * ‖a₀‖ ^ 4))).congr_left
      fun _ ↦ by dsimp only [a₀, Q]; ring).trans
      ((isBigO_half_mul _ _).congr_right fun _ ↦ by ring))).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin, hderiv_eq, hpos_ev] with r hr hder hge
  have hpos := lt_of_lt_of_le (mul_pos (by norm_num) hr) hge; dsimp only [a₀, Q]
  rw [hder]; field_simp [hpos.ne']
end UnitSpeedCurves

section NormedGroupChord
variable {F : Type*} [NormedAddCommGroup F]
/-- Mean-value theorem for the chord-length map `r ↦ ‖α r - α 0‖` on `[r₁, r₂] ⊂ (0, r₀)`. -/
theorem mean_value_norm_sub_arc_chord {α : ℝ → F} {r₀ r₁ r₂ : ℝ}
    (hdiff : ∀ r ∈ Set.Ioo 0 r₀, DifferentiableAt ℝ (fun s ↦ ‖α s - α 0‖) r)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < r₀) : ∃ c ∈ Set.Ioo r₁ r₂,
      (‖α r₂ - α 0‖ - ‖α r₁ - α 0‖) / (r₂ - r₁) = deriv (fun s ↦ ‖α s - α 0‖) c :=
  let ⟨c, hc, h⟩ := exists_deriv_eq_slope (fun s ↦ ‖α s - α 0‖) hr₁₂
    (fun _ hr ↦ (hdiff _ ⟨hr₁.trans_le hr.1, hr.2.trans_lt hr₂⟩).continuousAt.continuousWithinAt)
    (fun _ hr ↦ (hdiff _ ⟨hr₁.trans hr.1, hr.2.trans hr₂⟩).differentiableWithinAt)
  ⟨c, hc, h.symm⟩

/-! ### 2. Local inverse chord parametrization -/

/-- Canonical local inverse arc-length parameter `r(t)` of `r ↦ ‖α r - α 0‖`. -/
def invChordParam (α : ℝ → F) (t : ℝ) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ ‖α r - α 0‖ = t}

/-- Definitional formula for `invChordParam α t`. -/
theorem invChordParam_def (α : ℝ → F) (t : ℝ) :
    invChordParam α t = sInf {r : ℝ | 0 ≤ r ∧ ‖α r - α 0‖ = t} := by rfl

/-- The inverse chord parameter `invChordParam α t` is always nonnegative. -/
theorem invChordParam_nonneg (α : ℝ → F) (t : ℝ) : 0 ≤ invChordParam α t := by
  by_cases h : {r : ℝ | 0 ≤ r ∧ ‖α r - α 0‖ = t}.Nonempty
  · exact le_csInf h fun _ hr ↦ hr.1
  · rw [invChordParam_def, Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

/-- At chord distance `0`, `invChordParam α 0 = 0`. -/
@[simp] theorem invChordParam_zero (α : ℝ → F) : invChordParam α 0 = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, by simp⟩) (invChordParam_nonneg α 0)
end NormedGroupChord

section InverseChordParam
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
private lemma exists_local_chord_monotone {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∃ r₀ > (0 : ℝ), ContinuousOn (fun s ↦ ‖α s - α 0‖) (Set.Icc 0 r₀) ∧
      (∀ r ∈ Set.Ioo 0 r₀, DifferentiableAt ℝ (fun s ↦ ‖α s - α 0‖) r) ∧
      (∀ r ∈ Set.Ioo 0 r₀, 0 < deriv (fun s ↦ ‖α s - α 0‖) r) ∧
      StrictMonoOn (fun s ↦ ‖α s - α 0‖) (Set.Icc 0 r₀) := by
  obtain ⟨r₁, hr₁, hdiff₁, hder⟩ := deriv_norm_sub_arc_chord hcd hspeed
  obtain ⟨C, _, hC⟩ := hder.exists_pos
  have hder_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < deriv (fun s ↦ ‖α s - α 0‖) r := by
    filter_upwards [self_mem_nhdsWithin, hC.bound, (tendsto_one_sub_sq_nhdsGT ((1 / 8 : ℝ) *
      ‖deriv (deriv α) 0‖ ^ 2)).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      (tendsto_mul_pow_nhdsGT C (k := 3) (by decide)).eventually_lt_const
        (by norm_num : (0 : ℝ) < 1 / 4)] with r hr hbd _ hlt
    simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hr] at hbd
    linarith [(abs_le.mp (hbd.trans hlt.le)).1]
  obtain ⟨r₃, hr₃, hball_der⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hder_pos
  let r₀ := min (r₁ / 2) r₃
  have hcont : ContinuousOn (fun s ↦ ‖α s - α 0‖) (Set.Icc 0 r₀) := fun s hs ↦
    (eq_or_lt_of_le hs.1).elim (fun h0 ↦ h0 ▸ (hcd.continuousAt.sub
      continuousAt_const).norm.continuousWithinAt) fun hs0 ↦ (hdiff₁ s ⟨hs0, by
        linarith [hs.2, min_le_left (r₁ / 2) r₃]⟩).continuousAt.continuousWithinAt
  have hpos : ∀ r ∈ Set.Ioo 0 r₀, 0 < deriv (fun s ↦ ‖α s - α 0‖) r := fun _ hr ↦
    hball_der ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  exact ⟨r₀, lt_min (half_pos hr₁) hr₃, hcont, fun r hr ↦ hdiff₁ r ⟨hr.1, by
    linarith [hr.2, min_le_left (r₁ / 2) r₃]⟩, hpos, strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    hcont fun _ hr ↦ by rw [interior_Icc] at hr; exact hpos _ hr⟩

/-- Local specification for `invChordParam`: two-sided monotone continuous inverse on `[0, t₀)`,
differentiable on `(0, t₀)` with reciprocal derivative. -/
theorem invChordParam_spec {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∃ r₀ > (0 : ℝ), ∃ t₀ > (0 : ℝ),
      (∀ t ∈ Set.Ico 0 t₀, invChordParam α t ∈ Set.Ico 0 r₀ ∧ ‖α (invChordParam α t) - α 0‖ = t) ∧
      (∀ r ∈ Set.Ico 0 r₀, ‖α r - α 0‖ ∈ Set.Ico 0 t₀ ∧ invChordParam α ‖α r - α 0‖ = r) ∧
      StrictMonoOn (invChordParam α) (Set.Ico 0 t₀) ∧
      ContinuousOn (invChordParam α) (Set.Ico 0 t₀) ∧
      (∀ t ∈ Set.Ioo 0 t₀, DifferentiableAt ℝ (invChordParam α) t ∧
        deriv (invChordParam α) t = (deriv (fun s ↦ ‖α s - α 0‖) (invChordParam α t))⁻¹) := by
  obtain ⟨r₀, hr₀, hcont, hdiff, hder_pos, hmono⟩ := exists_local_chord_monotone hcd hspeed
  let f : ℝ → ℝ := fun s ↦ ‖α s - α 0‖; let t₀ := f r₀; have hf0 : f 0 = 0 := by simp [f]
  have ht₀ : 0 < t₀ := by
    dsimp only [f] at hf0; simpa only [hf0] using hmono ⟨le_rfl, hr₀.le⟩ ⟨hr₀.le, le_rfl⟩ hr₀
  have hsInf_eq : ∀ r ∈ Set.Ico 0 r₀, invChordParam α (f r) = r := fun r hr ↦ le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr.1, rfl⟩) (le_csInf ⟨r, hr.1, rfl⟩ fun s hs ↦ by
      by_contra hlt; rw [not_le] at hlt; dsimp only [f] at hs
      exact absurd hs.2 (hmono ⟨hs.1, (hlt.trans hr.2).le⟩ ⟨hr.1, hr.2.le⟩ hlt).ne)
  have hleft : ∀ t ∈ Set.Ico 0 t₀,
      invChordParam α t ∈ Set.Ico 0 r₀ ∧ f (invChordParam α t) = t := fun t ht ↦ by
    obtain ⟨r, hricc, hreq⟩ := intermediate_value_Icc hr₀.le hcont
      (show t ∈ Set.Icc (f 0) (f r₀) by simpa only [hf0] using ⟨ht.1, ht.2.le⟩)
    have hrico : r ∈ Set.Ico 0 r₀ :=
      ⟨hricc.1, lt_of_le_of_ne hricc.2 (by rintro rfl; exact ht.2.ne hreq.symm)⟩
    have hi : invChordParam α t = r := hreq ▸ hsInf_eq r hrico; exact ⟨hi ▸ hrico, hi ▸ hreq⟩
  have hright : ∀ r ∈ Set.Ico 0 r₀, f r ∈ Set.Ico 0 t₀ ∧ invChordParam α (f r) = r := fun r hr ↦
    ⟨⟨norm_nonneg _, hmono ⟨hr.1, hr.2.le⟩ ⟨hr₀.le, le_rfl⟩ hr.2⟩, hsInf_eq r hr⟩
  have hinv_mono : StrictMonoOn (invChordParam α) (Set.Ico 0 t₀) := fun t₁ ht₁ t₂ ht₂ _ ↦ by
    by_contra hle; rw [not_lt] at hle; linarith [(hleft t₁ ht₁).2, (hleft t₂ ht₂).2,
      hmono.monotoneOn ⟨(hleft t₂ ht₂).1.1, (hleft t₂ ht₂).1.2.le⟩
        ⟨(hleft t₁ ht₁).1.1, (hleft t₁ ht₁).1.2.le⟩ hle]
  have hpos_t : ∀ t ∈ Set.Ioo 0 t₀, 0 < invChordParam α t := fun _ ht ↦
    invChordParam_zero α ▸ hinv_mono ⟨le_rfl, ht₀⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have him_sub : Set.Ico 0 r₀ ⊆ invChordParam α '' Set.Ico 0 t₀ := fun r hr ↦ ⟨f r, hright r hr⟩
  have hcont_at : ∀ t ∈ Set.Ioo 0 t₀, ContinuousAt (invChordParam α) t := fun t ht ↦
    hinv_mono.continuousAt_of_image_mem_nhds (Ico_mem_nhds ht.1 ht.2) (Filter.mem_of_superset
      (Ioo_mem_nhds (hpos_t t ht) (hleft t ⟨ht.1.le, ht.2⟩).1.2)
      (Set.Ioo_subset_Ico_self.trans him_sub))
  have hcont_Ico : ContinuousOn (invChordParam α) (Set.Ico 0 t₀) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact (hinv_mono.continuousWithinAt_right_of_image_mem_nhdsWithin (Ico_mem_nhdsGE ht₀) (by
        simpa [invChordParam_zero] using Filter.mem_of_superset (Ico_mem_nhdsGE hr₀)
          him_sub)).mono Ico_subset_Ici_self
    · exact (hcont_at t ⟨ht0, ht.2⟩).continuousWithinAt
  refine ⟨r₀, hr₀, t₀, ht₀, hleft, hright, hinv_mono, hcont_Ico, fun t ht ↦ ?_⟩
  have hinv := (hdiff _ ⟨hpos_t t ht, (hleft t ⟨ht.1.le, ht.2⟩).1.2⟩).hasDerivAt
    |>.of_local_left_inverse (hcont_at t ht) (hder_pos _ ⟨hpos_t t ht,
      (hleft t ⟨ht.1.le, ht.2⟩).1.2⟩).ne' (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun _ hs ↦ (hleft _ ⟨hs.1.le, hs.2⟩).2)
  exact ⟨hinv.differentiableAt, hinv.deriv⟩

/-- Eventually as `t → 0⁺`, `‖α (invChordParam α t) - α 0‖ = t`. -/
theorem norm_invChordParam {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), ‖α (invChordParam α t) - α 0‖ = t :=
  let ⟨_, _, _, ht₀, hleft, _⟩ := invChordParam_spec hcd hspeed
  eventually_of_mem (Ico_mem_nhdsGE ht₀) fun _ ht ↦ (hleft _ ht).2

/-- Eventually as `r → 0⁺`, `invChordParam α ‖α r - α 0‖ = r`. -/
theorem invChordParam_norm {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), invChordParam α ‖α r - α 0‖ = r :=
  let ⟨_, hr₀, _, _, _, hright, _⟩ := invChordParam_spec hcd hspeed
  eventually_of_mem (Ico_mem_nhdsGE hr₀) fun _ hr ↦ (hright _ hr).2

/-- `invChordParam α` is strictly increasing on `[0, t₀)` for some `t₀ > 0`. -/
theorem strictMonoOn_invChordParam {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    ∃ t₀ > (0 : ℝ), StrictMonoOn (invChordParam α) (Set.Ico 0 t₀) :=
  let ⟨_, _, t₀, ht₀, _, _, hmono, _⟩ := invChordParam_spec hcd hspeed; ⟨t₀, ht₀, hmono⟩

private lemma tendsto_invChordParam_nhdsGT {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    Tendsto (invChordParam α) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  let ⟨_, _, t₀, ht₀, _, _, hmono, hcont, _⟩ := invChordParam_spec hcd hspeed
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [invChordParam_zero] using ((hcont 0 ⟨le_rfl, ht₀⟩).tendsto.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ico_self)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT ht₀))))
    (eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun _ ht ↦
      invChordParam_zero α ▸ hmono ⟨le_rfl, ht₀⟩ ⟨ht.1.le, ht.2⟩ ht.1)

private lemma invChordParam_isBigO_id {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    invChordParam α =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t := by
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_invChordParam_nhdsGT hcd hspeed).eventually
    (norm_sub_ge_half_eventually hcd hspeed), (norm_invChordParam hcd hspeed).filter_mono
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t ht hhalf hright
  rw [hright] at hhalf; simpa [Real.norm_eq_abs, abs_of_nonneg (invChordParam_nonneg α t),
    abs_of_pos ht] using (by linarith : invChordParam α t ≤ 2 * t)

/-- Squared expansion: `(invChordParam α t)² = t² + (1/12) ‖α''(0)‖² t⁴ + O(t⁵)` as `t → 0⁺`. -/
theorem invChordParam_sq {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun t : ℝ ↦ (invChordParam α t) ^ 2 -
        (t ^ 2 + (1 / 12 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * t ^ 4))
      =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 5 := by
  let a₀ := deriv (deriv α) 0; let r := invChordParam α
  have hr := invChordParam_isBigO_id hcd hspeed
  have hstep : (fun t : ℝ ↦ r t ^ 2 - t ^ 2 - (1 / 12 : ℝ) * ‖a₀‖ ^ 2 * r t ^ 4)
      =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 5 := (((norm_sub_sq_arc_chord hcd hspeed).comp_tendsto
    ((tendsto_invChordParam_nhdsGT hcd hspeed).mono_right nhdsWithin_le_nhds)).trans
    (hr.pow 5)).neg_left.congr' (by
      filter_upwards [(norm_invChordParam hcd hspeed).filter_mono
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with _ ht
      simp only [Function.comp_apply, ht]; ring) .rfl
  have hr2 : (fun t : ℝ ↦ r t ^ 2 - t ^ 2) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 4 :=
    ((hstep.trans (pow_bigO_gt 5 4)).add ((hr.pow 4).const_mul_left
      ((1 / 12 : ℝ) * ‖a₀‖ ^ 2))).congr_left fun _ ↦ by ring
  have hdiff : (fun t : ℝ ↦ (1 / 12 : ℝ) * ‖a₀‖ ^ 2 * (r t ^ 4 - t ^ 4)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ t ^ 5 := ((((hr2.mul ((hr.pow 2).add (isBigO_refl (fun t : ℝ ↦ t ^ 2)
    _))).congr_right fun _ ↦ by ring).trans (pow_bigO_gt 6 5)).const_mul_left
    ((1 / 12 : ℝ) * ‖a₀‖ ^ 2)).congr_left fun _ ↦ by ring
  exact (hstep.add hdiff).congr_left fun _ ↦ by dsimp only [a₀, r]; ring

/-- Linear expansion: `invChordParam α t = t + (1/24) ‖α''(0)‖² t³ + O(t⁴)` as `t → 0⁺`. -/
theorem invChordParam_linear {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (fun t : ℝ ↦ invChordParam α t - (t + (1 / 24 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * t ^ 3))
      =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 4 :=
  (isBigO_sqrt_quartic (invChordParam_nonneg α) (-((1 / 24 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2))
    ((invChordParam_sq hcd hspeed).congr_left fun _ ↦ by ring)).congr_left fun _ ↦ by ring

/-- Derivative expansion of `invChordParam α`: differentiable on `(0, t₀)` for some `t₀ > 0`,
with `r'(t) = 1 + (1/8) ‖α''(0)‖² t² + O(t³)` as `t → 0⁺`. -/
theorem deriv_invChordParam {α : ℝ → F} (hcd : ContDiffAt ℝ 3 α 0)
    (hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv α s‖ = 1) :
    (∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo 0 t₀, DifferentiableAt ℝ (invChordParam α) t) ∧
      (fun t : ℝ ↦ deriv (invChordParam α) t - (1 + (1 / 8 : ℝ) * ‖deriv (deriv α) 0‖ ^ 2 * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 3 := by
  obtain ⟨_, _, t₀, ht₀, _, _, _, _, hder_Ioo⟩ := invChordParam_spec hcd hspeed
  refine ⟨⟨t₀, ht₀, fun _ ht ↦ (hder_Ioo _ ht).1⟩, ?_⟩
  let a₀ := deriv (deriv α) 0; let r := invChordParam α
  let g : ℝ → ℝ := fun s ↦ deriv (fun u ↦ ‖α u - α 0‖) s
  let P : ℝ → ℝ := fun t ↦ 1 + (1 / 8 : ℝ) * ‖a₀‖ ^ 2 * t ^ 2
  obtain ⟨_, _, _, hder_chord⟩ := deriv_norm_sub_arc_chord hcd hspeed
  have hg_t : (fun t : ℝ ↦ g (r t) - (1 - (1 / 8 : ℝ) * ‖a₀‖ ^ 2 * t ^ 2)) =O[𝓝[>] 0]
      fun t ↦ t ^ 3 := (((hder_chord.comp_tendsto (tendsto_invChordParam_nhdsGT hcd hspeed)).trans
    ((invChordParam_isBigO_id hcd hspeed).pow 3)).sub ((((invChordParam_sq hcd hspeed).trans
      (pow_bigO_gt 5 3)).add ((pow_bigO_gt 4 3).const_mul_left ((1 / 12 : ℝ) * ‖a₀‖ ^ 2))
      ).const_mul_left ((1 / 8 : ℝ) * ‖a₀‖ ^ 2))).congr_left fun _ ↦ by
        dsimp only [a₀, g, r, Function.comp_apply]; ring
  have hmul : (fun t : ℝ ↦ (g (r t) - (1 - (1 / 8 : ℝ) * ‖a₀‖ ^ 2 * t ^ 2)) * P t) =O[𝓝[>] 0]
      fun t ↦ t ^ 3 := by
    simpa using hg_t.mul (((Continuous.tendsto' (by fun_prop) 0 1 (by simp [P])).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ)
  have hprod : (fun t : ℝ ↦ 1 - g (r t) * P t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 3 :=
    ((hmul.neg_left.add ((pow_bigO_gt 4 3).const_mul_left ((1 / 64 : ℝ) * ‖a₀‖ ^ 4))).congr_left
      fun _ ↦ by dsimp only [P]; ring).trans (isBigO_half_mul _ _)
  have hg_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ g (r t) :=
    have h0 := hg_t.trans_tendsto (by simpa using tendsto_mul_pow_nhdsGT 1 (k := 3) (by decide))
    have hlim := tendsto_one_sub_sq_nhdsGT ((1 / 8 : ℝ) * ‖a₀‖ ^ 2)
    (by simpa [sub_add_cancel] using h0.add hlim :
      Tendsto (fun t : ℝ ↦ g (r t)) (𝓝[>] (0 : ℝ)) (𝓝 1)).eventually_const_le (by norm_num)
  refine (isBigO_div_nhdsGT (k := 3) (.of_forall fun _ ↦ by norm_num) hg_ge hprod).congr' ?_ .rfl
  filter_upwards [Ioo_mem_nhdsGT ht₀, hg_ge] with t ht_ioo hge
  have hg_pos : 0 < g (r t) := lt_of_lt_of_le (by norm_num) hge
  dsimp only [a₀, g, P, r] at hg_pos ⊢; rw [(hder_Ioo t ht_ioo).2]; field_simp [hg_pos.ne']
end InverseChordParam

/-! ### 3. Smooth Riemannian isometric immersion specializations -/

section IsometricImmersion
open TauCeti.Manifold CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
private lemma exp_smul_contDiffAt {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) (u : TangentSpace I p) :
    ContDiffAt ℝ 3 (fun s : ℝ ↦ ι (riemannianExp I M p (s • u))) 0 :=
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) ((0 : ℝ) • u) := by
    simpa using contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)
  (contMDiffAt_iff_contDiffAt.mp ((hι.contMDiff.contMDiffAt).comp 0
    (hexp.comp 0 (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt))).of_le (by simp)

private lemma exp_smul_unitSpeed {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖deriv (fun t : ℝ ↦ ι (riemannianExp I M p (t • u))) s‖ = 1 := by
  let σ : ℝ → M := fun s ↦ riemannianExp I M p (s • u)
  have hσ_eq : σ = maximalGeodesic I M p u := funext (riemannianExp_smul p u)
  filter_upwards [(isOpen_geodesicInterval (I := I) (M := M) (p := p) (v := u)).mem_nhds
    zero_mem_geodesicInterval] with s hs
  change ‖deriv (ι ∘ σ) s‖ = 1
  rw [(hasDerivAt_comp_curve (hι.mdifferentiableAt (by simp) (σ s)) (hasMFDerivAt_curveVelocity
    (hσ_eq ▸ ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p u).isGeodesicCurveOn
      |>.contMDiffOn.contMDiffAt (isOpen_geodesicInterval.mem_nhds hs)).mdifferentiableAt
      (by simp)))).deriv, ← norm_mfderiv_eq_norm_mvfderiv, hι.norm_mfderiv, hσ_eq,
    norm_eq_sqrt_real_inner, inner_curveVelocity_maximalGeodesic_self hs,
    real_inner_self_eq_norm_sq, hu, one_pow, Real.sqrt_one]

/-- Along `s ↦ exp_p(s u)` under a smooth Riemannian isometric immersion `ι`, the second ambient
derivative at `0` equals `II_ι(p)(u, u)`. -/
theorem second_deriv_isometricImmersion_exp {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) (u : TangentSpace I p) :
    deriv (deriv (fun s : ℝ ↦ ι (riemannianExp I M p (s • u)))) 0 =
      manifoldSecondFundamentalForm I ι p u u := by
  obtain ⟨r₀, hr₀, hU⟩ := exists_isNormalDomain_ball (I := I) p
  let X := normalCoordinateField I M p (Metric.ball 0 r₀) u
  let exp := riemannianExp I M p; let σ : ℝ → M := fun s ↦ exp (s • u)
  have hσ0_eq : σ 0 = p := by simp [σ, exp, riemannianExp_zero]
  have hd0 : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hderiv1 : deriv (ι ∘ σ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ mvfderiv I ι (σ s) (X (σ s)) := by
    have hsm : ContinuousAt (fun s : ℝ ↦ s • u) 0 := continuousAt_id.smul continuousAt_const
    filter_upwards [hsm.preimage_mem_nhds (by
      simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))] with s hs
    rw [(hasDerivAt_comp_curve (hι.mdifferentiableAt (by simp) (σ s)) (hasMFDerivAt_curveVelocity
      (((contMDiffAt_riemannianExp (I := I) (hU.subset_expDomain hs)).mdifferentiableAt
        (by simp)).comp s ((hasDerivAt_id s).smul_const u).differentiableAt.mdifferentiableAt
        ))).deriv, hU.curveVelocity_riemannianExp_smul_eq_normalCoordinateField hs]
  have hι_C2 : ContMDiff I 𝓘(ℝ, F) 2 ι := hι.contMDiff.of_le (by simp)
  have hderiv2 : deriv (deriv (ι ∘ σ)) 0 = mvfderiv I (fun y ↦ mvfderiv I ι y (X y)) p u := by
    rw [hderiv1.deriv_eq]; let F' := fun y ↦ mvfderiv I ι y (X y)
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hexp0 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I exp ((0 : ℝ) • u) := by
      simpa only [zero_smul] using
        (contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)).mdifferentiableAt (by simp)
    have hvel0 : curveVelocity I σ 0 = u := by
      change curveVelocity I (exp ∘ fun s : ℝ ↦ s • u) 0 = u
      rw [curveVelocity_riemannianExp_comp hd0 (by simp), zero_smul,
        mfderiv_riemannianExp_apply_zero]
    have hmv_diff : MDiffAt F' (σ 0) := hσ0_eq ▸ TauCeti.mdifferentiableAt_mvfderiv_apply
      hι_C2.contMDiffAt (by simp) (hU.mdifferentiableAt_normalCoordinateField u hU.self_mem_image)
    have hcast : ∀ (y : M) (_ : y = p) (w : TangentSpace I y), HEq w u →
        mvfderiv I F' y w = mvfderiv I F' p u := by rintro y rfl w hw; cases eq_of_heq hw; rfl
    rw [show (fun s ↦ F' (σ s)) = F' ∘ σ from rfl,
      (hasDerivAt_comp_curve hmv_diff (hasMFDerivAt_curveVelocity (hexp0.comp (0 : ℝ)
        (by simpa using hd0.differentiableAt.mdifferentiableAt)))).deriv,
      hcast (σ 0) hσ0_eq _ (by rw [hσ0_eq]; exact heq_of_eq hvel0)]
  have hgauss := mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm hι_C2.contMDiffAt X
    (hU.mdifferentiableAt_normalCoordinateField u hU.self_mem_image)
  simp only [X, hU.normalCoordinateField_self, hU.leviCivitaConnection_normalCoordinateField_self,
    zero_apply, map_zero, zero_add] at hgauss; exact hderiv2.trans hgauss

/-- Squared chord-arc expansion along a unit-speed geodesic `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_chord_arc_sq {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : (fun r : ℝ ↦ ‖ι (riemannianExp I M p (r • u)) - ι p‖ ^ 2 -
      (r ^ 2 - (1 / 12 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * r ^ 4))
        =O[𝓝 (0 : ℝ)] fun r ↦ r ^ 5 := by
  simpa [riemannianExp_zero, second_deriv_isometricImmersion_exp hι p u] using
    norm_sub_sq_arc_chord (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Linear chord-arc expansion along a unit-speed geodesic `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_chord_arc {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : (fun r : ℝ ↦ ‖ι (riemannianExp I M p (r • u)) - ι p‖ -
      (r - (1 / 24 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * r ^ 3))
        =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 4 := by
  simpa [riemannianExp_zero, second_deriv_isometricImmersion_exp hι p u] using
    norm_sub_arc_chord (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Radial derivative expansion of the chord length along `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_deriv_norm_sub {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : ∃ r₀ > (0 : ℝ), (∀ r ∈ Set.Ioo 0 r₀,
        DifferentiableAt ℝ (fun s ↦ ‖ι (riemannianExp I M p (s • u)) - ι p‖) r) ∧
      (fun r : ℝ ↦ deriv (fun s ↦ ‖ι (riemannianExp I M p (s • u)) - ι p‖) r -
        (1 - (1 / 8 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * r ^ 2))
          =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 3 := by
  simpa [riemannianExp_zero, second_deriv_isometricImmersion_exp hι p u] using
    deriv_norm_sub_arc_chord (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Squared inverse chord-arc expansion along a unit-speed geodesic `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_invChordParam_sq {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : (fun t : ℝ ↦ (invChordParam (fun s ↦ ι (riemannianExp I M p (s • u))) t) ^ 2
      - (t ^ 2 + (1 / 12 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * t ^ 4))
        =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 5 := by
  simpa [second_deriv_isometricImmersion_exp hι p u] using
    invChordParam_sq (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Linear inverse chord-arc expansion along a unit-speed geodesic `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_invChordParam_linear {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : (fun t : ℝ ↦ invChordParam (fun s ↦ ι (riemannianExp I M p (s • u))) t -
      (t + (1 / 24 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * t ^ 3))
        =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 4 := by
  simpa [second_deriv_isometricImmersion_exp hι p u] using
    invChordParam_linear (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Derivative expansion of `invChordParam` along a unit-speed geodesic `s ↦ ι(exp_p(s u))`. -/
theorem isometricImmersion_deriv_invChordParam {ι : M → F}
    (hι : IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) {u : TangentSpace I p}
    (hu : ‖u‖ = 1) : (∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo 0 t₀,
        DifferentiableAt ℝ (invChordParam (fun s ↦ ι (riemannianExp I M p (s • u)))) t) ∧
      (fun t : ℝ ↦ deriv (invChordParam (fun s ↦ ι (riemannianExp I M p (s • u)))) t -
        (1 + (1 / 8 : ℝ) * ‖manifoldSecondFundamentalForm I ι p u u‖ ^ 2 * t ^ 2))
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 3 := by
  simpa [second_deriv_isometricImmersion_exp hι p u] using
    deriv_invChordParam (exp_smul_contDiffAt hι p u) (exp_smul_unitSpeed hι p hu)

/-- Tangential and normal second-order Taylor expansions of `w ↦ ι(exp_p(w)) - ι(p)` around
`0 : T_p M`, projecting onto `(dι_p).range` and `(dι_p).rangeᗮ`. -/
theorem isometricImmersion_tangent_normal_expansion
    {ι : M → F} (hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion I 𝓘(ℝ, F) ∞ ι) (p : M) :
    let P_T := (mvfderiv I ι p).range.starProjection
    let P_N := (mvfderiv I ι p).rangeᗮ.starProjection
    ((fun w : TangentSpace I p ↦ P_T (ι (riemannianExp I M p w) - ι p) - mvfderiv I ι p w)
      =O[𝓝 (0 : TangentSpace I p)] fun w ↦ ‖w‖ ^ 3) ∧
    ((fun w : TangentSpace I p ↦ P_N (ι (riemannianExp I M p w) - ι p) -
        (1 / 2 : ℝ) • manifoldSecondFundamentalForm I ι p w w)
      =O[𝓝 (0 : TangentSpace I p)] fun w ↦ ‖w‖ ^ 3) := by
  let P_T := (mvfderiv I ι p).range.starProjection
  let P_N := (mvfderiv I ι p).rangeᗮ.starProjection
  let exp := riemannianExp I M p; let II := manifoldSecondFundamentalForm I ι p
  let α : TangentSpace I p → F := fun w ↦ ι (exp w) - ι p
  have hα_cd : ContDiffAt ℝ 3 α 0 := ((contMDiffAt_iff_contDiffAt.mp
    ((hι.contMDiff.contMDiffAt).comp 0 (contMDiffAt_riemannianExp (I := I)
      (zero_mem_expDomain p)))).of_le (by simp)).sub contDiffAt_const
  have hf1 : ∀ w : TangentSpace I p, fderiv ℝ α 0 w = mvfderiv I ι p w := fun w ↦ by
    have hsub : fderiv ℝ α 0 = fderiv ℝ (ι ∘ exp) 0 := fderiv_sub_const _
    have hmfd : (mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, F) (ι ∘ exp) 0 :
        TangentSpace I p →L[ℝ] F) = fderiv ℝ (ι ∘ exp) 0 := mfderiv_eq_fderiv
    have hcast : ∀ (y : M) (_ : y = p) (v : TangentSpace I y), HEq v w →
        mfderiv I 𝓘(ℝ, F) ι y v = mvfderiv I ι p w := by
      rintro y rfl v hv; cases eq_of_heq hv; rw [mvfderiv_apply_eq_mfderiv_apply]
    rw [hsub, ← hmfd]; exact (mfderiv_comp_apply 0 (hι.mdifferentiableAt (by simp) _)
      ((contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)).mdifferentiableAt
        (by simp)) w).trans (hcast _ (riemannianExp_zero p) _
      (heq_of_eq (mfderiv_riemannianExp_apply_zero p w)))
  have hf2 : ∀ w : TangentSpace I p, fderiv ℝ (fderiv ℝ α) 0 w w = II w w := fun w ↦ by
    have hl : fderiv ℝ (fderiv ℝ α) 0 w w = deriv (deriv (fun s : ℝ ↦ α (s • w))) 0 := by
      simpa using (ContDiffAt.deriv_deriv_comp_add_smul (f := α) (x := 0) (t := (0 : ℝ)) (y := w)
        (by simpa using hα_cd.of_le (by norm_num))).symm
    rw [hl, show deriv (fun s : ℝ ↦ α (s • w)) = deriv (fun s : ℝ ↦ ι (exp (s • w))) from
      funext fun _ ↦ deriv_sub_const _, second_deriv_isometricImmersion_exp hι p w]
  have hrem : (fun w : TangentSpace I p ↦ α w - mvfderiv I ι p w - (1 / 2 : ℝ) • II w w)
      =O[𝓝 (0 : TangentSpace I p)] fun w ↦ ‖w‖ ^ 3 := hα_cd.isBigO_sub_taylor_two.congr'
    (.of_forall fun w ↦ by simp [show α 0 = 0 by simp [α, exp, riemannianExp_zero],
      hf1 w, hf2 w, one_div]) (.of_forall fun _ ↦ by simp)
  have horth : ∀ w : TangentSpace I p, II w w ∈ (mvfderiv I ι p).rangeᗮ := fun w ↦
    manifoldSecondFundamentalForm_mem_orthogonal (hι.contMDiff.of_le (by simp)).contMDiffAt
      (fun y v w' ↦ by simp only [mvfderiv_apply_eq_mfderiv_apply]; exact
        (hι.inner_mfderiv y v w').symm) w w
  have hmem (w : TangentSpace I p) : mvfderiv I ι p w ∈ (mvfderiv I ι p).range := ⟨w, rfl⟩
  have hproj (L : F →L[ℝ] F) : (fun w ↦ L (α w - mvfderiv I ι p w - (1 / 2 : ℝ) • II w w))
      =O[𝓝 (0 : TangentSpace I p)] fun w ↦ ‖w‖ ^ 3 :=
    (isBigO_iff.mpr ⟨‖L‖, .of_forall fun w ↦ L.le_opNorm _⟩).trans hrem
  refine ⟨(hproj P_T).congr_left fun w ↦ by
    dsimp only [P_T, α, exp, II]
    rw [map_sub, map_sub, map_smul, (mvfderiv I ι p).range.starProjection_eq_self_iff.mpr
      (hmem w), (mvfderiv I ι p).range.starProjection_apply_eq_zero_iff.mpr (horth w),
      smul_zero, sub_zero], (hproj P_N).congr_left fun w ↦ by
    dsimp only [P_N, α, exp, II]
    rw [map_sub, map_sub, map_smul, (mvfderiv I ι p).rangeᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (hmem w)),
      (mvfderiv I ι p).rangeᗮ.starProjection_eq_self_iff.mpr (horth w), sub_zero]⟩
end IsometricImmersion

/-! ### 4. Concrete unit-circle and straight-line witnesses -/

section Witnesses
private lemma norm_euclid_two {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖!₂[x, y]‖ = 1 :=
  have hsq : ‖!₂[x, y]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_two]
  by nlinarith [norm_nonneg (!₂[x, y])]

private lemma hasDerivAt_lp2 {c₁ c₂ : ℝ → ℝ} {v₁ v₂ t : ℝ}
    (h₁ : HasDerivAt c₁ v₁ t) (h₂ : HasDerivAt c₂ v₂ t) :
    HasDerivAt (fun s ↦ !₂[c₁ s, c₂ s]) !₂[v₁, v₂] t :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₁; exact h₂] :
      HasDerivAt (fun s ↦ ![c₁ s, c₂ s]) ![v₁, v₂] t)).congr_deriv
    (by ext i; fin_cases i <;> rfl)

private lemma hasDerivAt_unitCircleCurve (θ : ℝ) :
    HasDerivAt (fun s ↦ !₂[Real.cos s, Real.sin s]) !₂[-Real.sin θ, Real.cos θ] θ :=
  hasDerivAt_lp2 (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

/-- Unit-speed planar circle curve `θ ↦ (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitCircleCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Definitional formula for `unitCircleCurve θ`. -/
theorem unitCircleCurve_def (θ : ℝ) : unitCircleCurve θ = !₂[Real.cos θ, Real.sin θ] := by rfl

/-- The planar unit circle curve is smooth (`C^∞`). -/
theorem unitCircleCurve_contDiff : ContDiff ℝ ∞ unitCircleCurve :=
  contDiff_euclidean.mpr fun i ↦ by fin_cases i <;>
    [simpa [unitCircleCurve] using Real.contDiff_cos;
      simpa [unitCircleCurve] using Real.contDiff_sin]

/-- At every parameter `θ`, the velocity of `unitCircleCurve` has unit norm. -/
theorem norm_deriv_unitCircleCurve (θ : ℝ) : ‖deriv unitCircleCurve θ‖ = 1 :=
  (hasDerivAt_unitCircleCurve θ).deriv ▸ norm_euclid_two (by simp [Real.sin_sq_add_cos_sq])

/-- At `0`, the acceleration of `unitCircleCurve` has unit norm (nonzero curvature witness). -/
theorem norm_deriv_deriv_unitCircleCurve : ‖deriv (deriv unitCircleCurve) 0‖ = 1 := by
  rw [show deriv unitCircleCurve = fun θ ↦ !₂[-Real.sin θ, Real.cos θ] from
      funext fun θ ↦ (hasDerivAt_unitCircleCurve θ).deriv,
    (hasDerivAt_lp2 (Real.hasDerivAt_sin 0).fun_neg (Real.hasDerivAt_cos 0)).deriv,
    Real.cos_zero, Real.sin_zero, neg_zero]
  exact norm_euclid_two (by norm_num)

/-- Exact squared chord length `‖unitCircleCurve r - unitCircleCurve 0‖² = 4 sin²(r / 2)`. -/
theorem norm_sub_sq_unitCircleCurve (r : ℝ) :
    ‖unitCircleCurve r - unitCircleCurve 0‖ ^ 2 = 4 * Real.sin (r / 2) ^ 2 := by
  rw [unitCircleCurve_def, unitCircleCurve_def, Real.cos_zero, Real.sin_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have h := Real.cos_two_mul (r / 2); rw [show 2 * (r / 2) = r by ring] at h
  linarith [Real.sin_sq_add_cos_sq (r / 2), Real.sin_sq_add_cos_sq r]

section LineCurves
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Unit-speed straight line `t ↦ t • e₀` in a real inner product space `F`. -/
def lineCurve (e₀ : F) (t : ℝ) : F := t • e₀

/-- Definitional formula for `lineCurve e₀ t`. -/
theorem lineCurve_def (e₀ : F) (t : ℝ) : lineCurve e₀ t = t • e₀ := by rfl

/-- The straight line `lineCurve e₀` is smooth (`C^∞`). -/
theorem lineCurve_contDiff (e₀ : F) : ContDiff ℝ ∞ (lineCurve e₀) := contDiff_id.smul contDiff_const

private lemma deriv_lineCurve (e₀ : F) (t : ℝ) : deriv (lineCurve e₀) t = e₀ := by
  change deriv (fun s : ℝ ↦ s • e₀) t = e₀; simpa using ((hasDerivAt_id t).smul_const e₀).deriv

/-- For `‖e₀‖ = 1`, the straight line `lineCurve e₀` has unit speed at every parameter `t`. -/
theorem norm_deriv_lineCurve {e₀ : F} (he₀ : ‖e₀‖ = 1) (t : ℝ) : ‖deriv (lineCurve e₀) t‖ = 1 := by
  rw [deriv_lineCurve, he₀]

/-- The straight line `lineCurve e₀` has identically vanishing acceleration (`‖α''(0)‖ = 0`). -/
theorem deriv_deriv_lineCurve (e₀ : F) (t : ℝ) : deriv (deriv (lineCurve e₀)) t = 0 := by
  rw [funext (deriv_lineCurve e₀), deriv_const']
end LineCurves
end Witnesses
end RiemannianGeometry
end
