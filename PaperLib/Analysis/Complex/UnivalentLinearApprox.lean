module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Linear Approximation and Conformal Angular Distortion for Univalent Maps

This module develops explicit uniform linear-approximation bounds for univalent holomorphic maps
on open complex discs and applies them to radial-to-Stolz angular distortion near the real axis
and the unit circle, all under standard Lean axioms from Koebe's distortion theorem without de
Branges'
coefficient theorem.

## Main declarations

* `Complex.univalentApproxConst`, `Complex.univalentApproxConst_pos`,
  `Complex.univalentApproxConst_nonneg`, `Complex.univalentApproxConst_strictMonoOn`,
  `Complex.tendsto_univalentApproxConst`: explicit uniform error constant
  $C(r) = 6 r / (1 - r)^4$ and its positivity, monotonicity, and decay as $r \to 0^+$.
* `Complex.norm_iteratedDeriv_two_le_of_isSchlicht`, `Complex.norm_deriv_sub_one_le_of_isSchlicht`,
  `Complex.norm_sub_id_le_of_isSchlicht`, `Complex.norm_sub_id_le_of_isSchlicht_of_mem_ball`,
  `Complex.norm_div_sub_one_le_of_isSchlicht`,
  `Complex.norm_div_sub_one_le_of_isSchlicht_of_mem_ball`: second-derivative, derivative, and
  linear-approximation bounds for normalized schlicht functions $\varphi \in \mathcal{S}$.
* `Complex.norm_sub_affine_le_of_differentiableOn_injOn`,
  `Complex.norm_sub_affine_le_of_differentiableOn_injOn_ball`: uniform affine approximation
  $|\varphi(z) - (\varphi(z_0) + \varphi'(z_0)(z - z_0))| \le C(r / r_0) |\varphi'(z_0)| |z - z_0|$
  for arbitrary univalent maps on $B(z_0, r_0)$.
* `Complex.deriv_re_pos_and_im_eq_zero_of_mapsTo_upperHalfPlane`,
  `Complex.exists_stolz_radius_upperHalfPlane_of_differentiableOn_injOn`: real positive boundary
  derivative and uniform radial-to-Stolz angular bound on the upper half-plane.
* `Complex.deriv_mul_div_re_pos_and_im_eq_zero_of_mapsTo_ball`,
  `Complex.exists_stolz_radius_unitCircle_of_differentiableOn_injOn`: radial derivative positivity
  and uniform radial-to-Stolz angular bound on the unit circle.
* Concrete witnesses for `id`, `Complex.koebeFun`, and upper half-plane / unit-disc Möbius
  automorphisms.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Explicit uniform linear-approximation constant -/

/-- Explicit uniform linear-approximation error constant $C(r) = 6 r / (1 - r)^4$ for univalent
maps on subdiscs of radius ratio $r \in [0, 1)$. -/
noncomputable def univalentApproxConst (r : ℝ) : ℝ := 6 * r / (1 - r) ^ 4

/-- Definitional formula for `Complex.univalentApproxConst` as a function `ℝ → ℝ`. -/
theorem univalentApproxConst_def : univalentApproxConst = fun r : ℝ ↦ 6 * r / (1 - r) ^ 4 := by
  unfold univalentApproxConst; rfl

/-- Pointwise evaluation formula `univalentApproxConst r = 6 * r / (1 - r) ^ 4`. -/
@[simp, grind =]
theorem univalentApproxConst_apply (r : ℝ) :
    univalentApproxConst r = 6 * r / (1 - r) ^ 4 := by
  unfold univalentApproxConst; rfl

/-- Value of `Complex.univalentApproxConst` at `0`. -/
theorem univalentApproxConst_zero : univalentApproxConst 0 = 0 := by simp

/-- Nonnegativity of `Complex.univalentApproxConst` on `[0, 1)`. -/
theorem univalentApproxConst_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ univalentApproxConst r := by
  rw [univalentApproxConst_apply]
  exact div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr1.le) 4)

/-- Strict positivity of `Complex.univalentApproxConst` on `(0, 1)`. -/
theorem univalentApproxConst_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < univalentApproxConst r := by
  rw [univalentApproxConst_apply]
  exact div_pos (by positivity) (pow_pos (sub_pos.mpr hr1) 4)

/-- Strict monotonicity of `Complex.univalentApproxConst` on `Set.Ico 0 1`. -/
theorem univalentApproxConst_strictMonoOn : StrictMonoOn univalentApproxConst (Set.Ico 0 1) := by
  intro r hr s hs hrs
  simp only [univalentApproxConst_apply]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hpow : (1 - s) ^ 4 < (1 - r) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) hs1.le (by norm_num)
  rw [div_lt_div_iff₀ (pow_pos hr1 4) (pow_pos hs1 4)]
  nlinarith [hr.1, pow_pos hs1 4]

/-- Monotonicity of `Complex.univalentApproxConst` for `0 ≤ r ≤ s < 1`. -/
theorem univalentApproxConst_le_of_le {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s < 1) :
    univalentApproxConst r ≤ univalentApproxConst s :=
  univalentApproxConst_strictMonoOn.monotoneOn ⟨hr0, hrs.trans_lt hs1⟩ ⟨hr0.trans hrs, hs1⟩ hrs

/-- Continuity of `Complex.univalentApproxConst` away from `1`. -/
theorem continuousAt_univalentApproxConst {r : ℝ} (hr : r ≠ 1) :
    ContinuousAt univalentApproxConst r := by
  rw [univalentApproxConst_def]
  exact (continuousAt_const.mul continuousAt_id).div
    ((continuousAt_const.sub continuousAt_id).pow 4) (pow_ne_zero 4 (sub_ne_zero.mpr hr.symm))

/-- `Complex.univalentApproxConst` tends to `0` at `0`. -/
theorem tendsto_univalentApproxConst_nhds_zero :
    Tendsto univalentApproxConst (𝓝 0) (𝓝 0) := by
  simpa using (continuousAt_univalentApproxConst zero_ne_one).tendsto

/-- `Complex.univalentApproxConst` tends to `0` as `r → 0⁺`. -/
theorem tendsto_univalentApproxConst :
    Tendsto univalentApproxConst (𝓝[>] 0) (𝓝 0) :=
  tendsto_univalentApproxConst_nhds_zero.mono_left nhdsWithin_le_nhds

/-! ### Normalized schlicht linear approximation -/

/-- Second-derivative distortion bound for normalized schlicht maps $\varphi \in \mathcal{S}$:
$\|\varphi''(z)\| \le (2\|z\| + 4) / (1 - \|z\|)^4$ on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_iteratedDeriv_two_le_of_isSchlicht {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv 2 φ z‖ ≤ (2 * ‖z‖ + 4) / (1 - ‖z‖) ^ 4 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using norm_iteratedDeriv_two_zero_le_four hφ
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1mr : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pr : 0 < 1 + ‖z‖ := by positivity
  have h1msq : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hpre := norm_mul_iteratedDeriv_two_div_deriv_sub_le hφ hz
  have hterm : ‖z * (iteratedDeriv 2 φ z / deriv φ z)‖ ≤
      (2 * ‖z‖ ^ 2 + 4 * ‖z‖) / (1 - ‖z‖ ^ 2) := by
    let b : ℂ := ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)
    have htri : ‖z * (iteratedDeriv 2 φ z / deriv φ z)‖ ≤
        ‖z * (iteratedDeriv 2 φ z / deriv φ z) - b‖ + ‖b‖ := by
      simpa [sub_add_cancel] using norm_add_le (z * (iteratedDeriv 2 φ z / deriv φ z) - b) b
    have hreal : ‖b‖ = 2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
      dsimp [b]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [htri, hpre, hreal, show (2 * ‖z‖ ^ 2 + 4 * ‖z‖) / (1 - ‖z‖ ^ 2) =
      2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) + 4 * ‖z‖ / (1 - ‖z‖ ^ 2) by ring]
  have hquo : ‖iteratedDeriv 2 φ z / deriv φ z‖ ≤ (2 * ‖z‖ + 4) / (1 - ‖z‖ ^ 2) := by
    rw [norm_mul] at hterm
    refine le_of_mul_le_mul_left ?_ hz_pos
    simpa [mul_div_assoc', show ‖z‖ * (2 * ‖z‖ + 4) = 2 * ‖z‖ ^ 2 + 4 * ‖z‖ by ring] using hterm
  have hd_ne : deriv φ z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ.differentiableOn isOpen_ball hφ.injOn hz
  have hd_up := (norm_deriv_bounds_of_isSchlicht hφ hz).2
  calc
    ‖iteratedDeriv 2 φ z‖ = ‖iteratedDeriv 2 φ z / deriv φ z‖ * ‖deriv φ z‖ := by
      rw [← norm_mul, div_mul_cancel₀ _ hd_ne]
    _ ≤ ((2 * ‖z‖ + 4) / (1 - ‖z‖ ^ 2)) * ((1 + ‖z‖) / (1 - ‖z‖) ^ 3) :=
      mul_le_mul hquo hd_up (norm_nonneg _) (by positivity)
    _ = (2 * ‖z‖ + 4) / (1 - ‖z‖) ^ 4 := by
      have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      rw [hfac]
      field_simp [h1mr.ne', h1pr.ne']

/-- Derivative approximation for normalized schlicht maps $\varphi \in \mathcal{S}$:
$\|\varphi'(z) - 1\| \le C(\|z\|)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_deriv_sub_one_le_of_isSchlicht {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv φ z - 1‖ ≤ univalentApproxConst ‖z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : Metric.closedBall (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hz_lt
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      ‖iteratedDeriv 2 φ w‖ ≤ 6 / (1 - ‖z‖) ^ 4 := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hsub hw
    have hw_le : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
    have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    refine (norm_iteratedDeriv_two_le_of_isSchlicht hφ hw_ball).trans ?_
    exact div_le_div₀ (by positivity) (by linarith) (pow_pos h1mz_pos 4)
      (pow_le_pow_left₀ h1mz_pos.le (by linarith) 4)
  have hmv := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv φ) (f' := iteratedDeriv 2 φ)
    (fun w hw ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ.differentiableOn.analyticAt
        (isOpen_ball.mem_nhds (hsub hw))).deriv.differentiableAt).hasDerivAt.hasDerivWithinAt)
    hbound (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hφ.deriv_zero, sub_zero] at hmv
  refine hmv.trans_eq ?_
  rw [univalentApproxConst_apply]
  ring

/-- Normalized schlicht linear approximation at the exact radius `‖z‖`:
$\|\varphi(z) - z\| \le C(\|z\|) \|z\|$ for every $\varphi \in \mathcal{S}$ and $z \in B(0, 1)$. -/
theorem norm_sub_id_le_of_isSchlicht {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z - z‖ ≤ univalentApproxConst ‖z‖ * ‖z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : Metric.closedBall (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hz_lt
  have hmv := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w ↦ φ w - w) (f' := fun w ↦ deriv φ w - 1)
    (fun w hw ↦ ((hφ.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hsub hw))).hasDerivAt.sub (hasDerivAt_id w)).hasDerivWithinAt)
    (fun w hw ↦ by
      have hw_le : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hw
      exact (norm_deriv_sub_one_le_of_isSchlicht hφ (hsub hw)).trans
        (univalentApproxConst_le_of_le (norm_nonneg w) hw_le hz_lt))
    (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [hφ.map_zero] using hmv

/-- Normalized schlicht linear approximation on a subdisc $B(0, r)$ ($r \in (0, 1)$):
$\|\varphi(z) - z\| \le C(r) \|z\|$ for every $\varphi \in \mathcal{S}$ and $z \in B(0, r)$. -/
theorem norm_sub_id_le_of_isSchlicht_of_mem_ball {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖φ z - z‖ ≤ univalentApproxConst r * ‖z‖ := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr.2.le hz
  have hle : univalentApproxConst ‖z‖ ≤ univalentApproxConst r :=
    univalentApproxConst_le_of_le (norm_nonneg z) (mem_ball_zero_iff.mp hz).le hr.2
  exact (norm_sub_id_le_of_isSchlicht hφ hz1).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg z))

/-- Normalized schlicht ratio linear approximation at the exact radius `‖z‖`:
$\|\varphi(z) / z - 1\| \le C(\|z\|)$ for $\varphi \in \mathcal{S}$ and
$z \in B(0, 1) \setminus \{0\}$. -/
theorem norm_div_sub_one_le_of_isSchlicht {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖φ z / z - 1‖ ≤ univalentApproxConst ‖z‖ := by
  rw [show φ z / z - 1 = (φ z - z) / z by field_simp [hz0], norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg z)
    (univalentApproxConst_nonneg (norm_nonneg z) (mem_ball_zero_iff.mp hz))
    (norm_sub_id_le_of_isSchlicht hφ hz)

/-- Normalized schlicht ratio linear approximation on a subdisc $B(0, r)$ ($r \in (0, 1)$):
$\|\varphi(z) / z - 1\| \le C(r)$ for $\varphi \in \mathcal{S}$ and
$z \in B(0, r) \setminus \{0\}$. -/
theorem norm_div_sub_one_le_of_isSchlicht_of_mem_ball {φ : ℂ → ℂ} (hφ : IsSchlicht φ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) (hz0 : z ≠ 0) :
    ‖φ z / z - 1‖ ≤ univalentApproxConst r :=
  (norm_div_sub_one_le_of_isSchlicht hφ (ball_subset_ball hr.2.le hz) hz0).trans
    (univalentApproxConst_le_of_le (norm_nonneg z) (mem_ball_zero_iff.mp hz).le hr.2)

/-! ### General univalent disc linear approximation -/

private lemma isSchlicht_renorm_ball {φ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdiff : DifferentiableOn ℂ φ (Metric.ball z₀ r₀))
    (hinj : Set.InjOn φ (Metric.ball z₀ r₀)) :
    IsSchlicht (fun w : ℂ ↦ (φ (z₀ + (r₀ : ℂ) * w) - φ z₀) / ((r₀ : ℂ) * deriv φ z₀)) := by
  have hz₀ : z₀ ∈ Metric.ball z₀ r₀ := mem_ball_self hr₀
  have hd0 : deriv φ z₀ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_ball hinj hz₀
  have hr₀c : (r₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr₀.ne'
  have hden : (r₀ : ℂ) * deriv φ z₀ ≠ 0 := mul_ne_zero hr₀c hd0
  have hmap : ∀ w ∈ Metric.ball (0 : ℂ) 1, z₀ + (r₀ : ℂ) * w ∈ Metric.ball z₀ r₀ := by
    intro w hw
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le]
    simpa [mem_ball_zero_iff] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hr₀
  refine isSchlicht_iff.mpr ⟨?_, ?_, by simp, ?_⟩
  · intro w hw
    have haff : DifferentiableAt ℂ (fun u : ℂ ↦ z₀ + (r₀ : ℂ) * u) w :=
      (differentiableAt_id.const_mul _).const_add _
    have hcomp := (hdiff.differentiableAt (isOpen_ball.mem_nhds (hmap w hw))).comp w haff
    exact ((hcomp.sub_const _).div_const _).differentiableWithinAt
  · intro w₁ hw₁ w₂ hw₂ heq
    have heq' : φ (z₀ + (r₀ : ℂ) * w₁) = φ (z₀ + (r₀ : ℂ) * w₂) := by
      have hsub := congrArg (· * ((r₀ : ℂ) * deriv φ z₀)) heq
      rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hsub
      exact sub_left_inj.mp hsub
    have harg := hinj (hmap w₁ hw₁) (hmap w₂ hw₂) heq'
    exact mul_left_cancel₀ hr₀c (add_left_cancel harg)
  · have haff : HasDerivAt (fun u : ℂ ↦ z₀ + (r₀ : ℂ) * u) (r₀ : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r₀ : ℂ)).const_add z₀
    have hcomp : HasDerivAt (fun u : ℂ ↦ φ (z₀ + (r₀ : ℂ) * u))
        (deriv φ z₀ * (r₀ : ℂ)) 0 := by
      have hφ_at : HasDerivAt φ (deriv φ z₀) (z₀ + (r₀ : ℂ) * 0) := by
        simpa using (hdiff.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
      exact hφ_at.comp 0 haff
    have htot := (hcomp.sub_const (φ z₀)).div_const ((r₀ : ℂ) * deriv φ z₀)
    rw [htot.deriv, mul_comm (deriv φ z₀) (r₀ : ℂ), div_self hden]

/-- Uniform affine linear approximation for an arbitrary univalent holomorphic map on $B(z_0, r_0)$
at exact radius ratio $\|z - z_0\| / r_0$:
$\|\varphi(z) - (\varphi(z_0) + \varphi'(z_0)(z - z_0))\| \le
C(\|z - z_0\| / r_0) \|\varphi'(z_0)\| \|z - z_0\|$. -/
theorem norm_sub_affine_le_of_differentiableOn_injOn {φ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hdiff : DifferentiableOn ℂ φ (Metric.ball z₀ r₀))
    (hinj : Set.InjOn φ (Metric.ball z₀ r₀)) {z : ℂ} (hz : z ∈ Metric.ball z₀ r₀) :
    ‖φ z - (φ z₀ + deriv φ z₀ * (z - z₀))‖ ≤
      univalentApproxConst (‖z - z₀‖ / r₀) * ‖deriv φ z₀‖ * ‖z - z₀‖ := by
  have hr₀c : (r₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr₀.ne'
  have hsch := isSchlicht_renorm_ball hr₀ hdiff hinj
  let w : ℂ := (z - z₀) / (r₀ : ℂ)
  have hw_norm : ‖w‖ = ‖z - z₀‖ / r₀ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm, div_lt_one hr₀]
    exact mem_ball_iff_norm.mp hz
  have hbound := norm_sub_id_le_of_isSchlicht hsch hw_mem
  have hd0 : deriv φ z₀ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_ball hinj (mem_ball_self hr₀)
  have hden : (r₀ : ℂ) * deriv φ z₀ ≠ 0 := mul_ne_zero hr₀c hd0
  have hval : z₀ + (r₀ : ℂ) * w = z := by dsimp [w]; field_simp [hr₀c]; ring
  have hid : φ z - (φ z₀ + deriv φ z₀ * (z - z₀)) =
      ((r₀ : ℂ) * deriv φ z₀) *
        ((φ (z₀ + (r₀ : ℂ) * w) - φ z₀) / ((r₀ : ℂ) * deriv φ z₀) - w) := by
    rw [hval]
    dsimp [w]
    field_simp [hr₀c, hd0]
    ring
  rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  calc
    r₀ * ‖deriv φ z₀‖ *
        ‖(φ (z₀ + (r₀ : ℂ) * w) - φ z₀) / ((r₀ : ℂ) * deriv φ z₀) - w‖
      ≤ r₀ * ‖deriv φ z₀‖ * (univalentApproxConst ‖w‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = univalentApproxConst (‖z - z₀‖ / r₀) * ‖deriv φ z₀‖ * ‖z - z₀‖ := by
        rw [hw_norm]; field_simp [hr₀.ne']

/-- Uniform affine linear approximation on a subdisc $B(z_0, r)$ ($0 < r < r_0$):
$\|\varphi(z) - (\varphi(z_0) + \varphi'(z_0)(z - z₀))\| \le
C(r / r_0) \|\varphi'(z_0)\| \|z - z_0\|$, with constant depending only on $r / r_0$. -/
theorem norm_sub_affine_le_of_differentiableOn_injOn_ball {φ : ℂ → ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : r ∈ Set.Ioo 0 r₀) (hdiff : DifferentiableOn ℂ φ (Metric.ball z₀ r₀))
    (hinj : Set.InjOn φ (Metric.ball z₀ r₀)) {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
    ‖φ z - (φ z₀ + deriv φ z₀ * (z - z₀))‖ ≤
      univalentApproxConst (r / r₀) * ‖deriv φ z₀‖ * ‖z - z₀‖ := by
  have hz₀ : z ∈ Metric.ball z₀ r₀ := ball_subset_ball hr.2.le hz
  have hle : univalentApproxConst (‖z - z₀‖ / r₀) ≤ univalentApproxConst (r / r₀) :=
    univalentApproxConst_le_of_le (div_nonneg (norm_nonneg _) hr₀.le)
      (div_le_div_of_nonneg_right (mem_ball_iff_norm.mp hz).le hr₀.le)
      ((div_lt_one hr₀).mpr hr.2)
  exact (norm_sub_affine_le_of_differentiableOn_injOn hr₀ hdiff hinj hz₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _))

/-! ### Conformal radial-to-Stolz angular distortion lemmas -/

private noncomputable def stolzRatio (α : ℝ) : ℝ := (Real.tan α / (1 + Real.tan α)) / 100

private lemma stolzRatio_props {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < stolzRatio α ∧ stolzRatio α < 1 / 2 ∧
      univalentApproxConst (stolzRatio α) / (1 - univalentApproxConst (stolzRatio α)) <
        Real.tan α ∧
      univalentApproxConst (stolzRatio α) < 1 := by
  have htan_pos : 0 < Real.tan α := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos])))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
  set t : ℝ := Real.tan α
  set δ : ℝ := t / (1 + t)
  have hδ_pos : 0 < δ := div_pos htan_pos (by positivity)
  have hδ_lt_one : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hρ_eq : stolzRatio α = δ / 100 := rfl
  have hρ_pos : 0 < stolzRatio α := by rw [hρ_eq]; positivity
  have hρ_lt_half : stolzRatio α < 1 / 2 := by rw [hρ_eq]; linarith
  have h1mρ_ge : (1 : ℝ) / 2 ≤ 1 - stolzRatio α := by linarith
  have hpow_ge : (1 : ℝ) / 16 ≤ (1 - stolzRatio α) ^ 4 := by
    have : ((1 : ℝ) / 2) ^ 4 ≤ (1 - stolzRatio α) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1mρ_ge 4
    linarith
  have hC_lt_δ : univalentApproxConst (stolzRatio α) < δ := by
    rw [univalentApproxConst_apply]
    have hdiv : 6 * stolzRatio α / (1 - stolzRatio α) ^ 4 ≤ 6 * stolzRatio α / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow_ge
    linarith [hdiv, show 6 * stolzRatio α / ((1 : ℝ) / 16) = 96 * stolzRatio α by ring,
      show (96 : ℝ) * stolzRatio α = 96 / 100 * δ by rw [hρ_eq]; ring]
  have hC_lt_one : univalentApproxConst (stolzRatio α) < 1 := hC_lt_δ.trans hδ_lt_one
  have hC_div_lt :
      univalentApproxConst (stolzRatio α) / (1 - univalentApproxConst (stolzRatio α)) < t := by
    rw [div_lt_iff₀ (sub_pos.mpr hC_lt_one)]
    have hmul : univalentApproxConst (stolzRatio α) * (1 + t) < t := by
      simpa [δ] using (lt_div_iff₀ (by positivity : 0 < 1 + t)).mp hC_lt_δ
    linarith
  exact ⟨hρ_pos, hρ_lt_half, hC_div_lt, hC_lt_one⟩

/-- For a univalent holomorphic map on a disc `Metric.ball (x : ℂ) r₀` sending the upper
half-disc into the upper half-plane and the real diameter into the real axis, the boundary
derivative at `x` is real and strictly positive. -/
theorem deriv_re_pos_and_im_eq_zero_of_mapsTo_upperHalfPlane {H : ℂ → ℂ} {x r₀ : ℝ}
    (hr₀ : 0 < r₀) (hdiff : DifferentiableOn ℂ H (Metric.ball (x : ℂ) r₀))
    (hinj : Set.InjOn H (Metric.ball (x : ℂ) r₀))
    (huhp : Set.MapsTo H (Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | 0 < w.im}) {w : ℂ | 0 < w.im})
    (hreal : Set.MapsTo H (Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | w.im = 0}) {w : ℂ | w.im = 0}) :
    0 < (deriv H (x : ℂ)).re ∧ (deriv H (x : ℂ)).im = 0 := by
  have hx_mem : (x : ℂ) ∈ Metric.ball (x : ℂ) r₀ := mem_ball_self hr₀
  have hd_ne : deriv H (x : ℂ) ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_ball hinj hx_mem
  have hda : HasDerivAt H (deriv H (x : ℂ)) (x : ℂ) :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hx_mem)).hasDerivAt
  have him : (deriv H (x : ℂ)).im = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (H (t : ℂ)).im) (deriv H (x : ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hda.comp_ofReal
    have hev : (fun t : ℝ ↦ (H (t : ℂ)).im) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x hr₀] with t ht
      have htm : (t : ℂ) ∈ Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | w.im = 0} :=
        ⟨by simpa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq] using ht,
          by simp⟩
      exact hreal htm
    simpa [hline.deriv] using hev.deriv_eq
  have hre_nonneg : 0 ≤ (deriv H (x : ℂ)).re := by
    let g : ℝ → ℝ := fun s ↦ (H ((x : ℂ) + (s : ℂ) * I)).im
    have haff : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
    have hda0 : HasDerivAt H (deriv H (x : ℂ)) ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
      simpa using hda
    have hH_s : HasDerivAt (fun s : ℝ ↦ H ((x : ℂ) + (s : ℂ) * I)) (I • deriv H (x : ℂ)) 0 :=
      hda0.scomp 0 haff
    have hg_deriv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hH_s
    simp only [Function.comp_def, Complex.imCLM_apply, smul_eq_mul, Complex.I_mul] at hg_deriv
    have hg0_val : g 0 = 0 := by
      have hxm : (x : ℂ) ∈ Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | w.im = 0} := ⟨hx_mem, by simp⟩
      simpa [g] using hreal hxm
    have htend : Tendsto (fun s : ℝ ↦ g s / s) (𝓝[>] 0) (𝓝 (deriv H (x : ℂ)).re) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
        (nhdsWithin_mono 0 fun _ (hs : _ ∈ Set.Ioi 0) ↦ hs.ne')
      exact hsl.congr fun s ↦ by
        change slope g 0 s = g s / s
        rw [slope_def_field, hg0_val, sub_zero, sub_zero]
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with s hs
    have hsm : (x : ℂ) + (s : ℂ) * I ∈ Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | 0 < w.im} := by
      refine ⟨?_, by simp [hs.1]⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg hs.1.le]
      exact hs.2
    exact div_nonneg (huhp hsm).le hs.1.le
  have hre_ne : (deriv H (x : ℂ)).re ≠ 0 := fun hre0 ↦
    hd_ne (Complex.ext hre0 him)
  exact ⟨lt_of_le_of_ne hre_nonneg hre_ne.symm, him⟩

/-- **Upper half-plane radial-to-Stolz angular distortion:** given `r₀ > 0` and
`α ∈ (0, π / 2)`, there exists `r₁ ∈ (0, r₀)` depending **only** on `α` and `r₀` such that for
every univalent holomorphic map `H` on `Metric.ball (x : ℂ) r₀` preserving the upper half-plane
and the real boundary arc, the image of the vertical ray `{w | w.re = x ∧ 0 < w.im < r₁}` lies
inside the Stolz angle of opening `α` at `H x`. -/
theorem exists_stolz_radius_upperHalfPlane_of_differentiableOn_injOn
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ {H : ℂ → ℂ} {x : ℝ},
      DifferentiableOn ℂ H (Metric.ball (x : ℂ) r₀) →
      Set.InjOn H (Metric.ball (x : ℂ) r₀) →
      Set.MapsTo H (Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | 0 < w.im}) {w : ℂ | 0 < w.im} →
      Set.MapsTo H (Metric.ball (x : ℂ) r₀ ∩ {w : ℂ | w.im = 0}) {w : ℂ | w.im = 0} →
      ∀ {w : ℂ}, w.re = x → 0 < w.im → w.im < r₁ →
        0 < (H w).im ∧ |(H w).re - (H (x : ℂ)).re| / (H w).im < Real.tan α := by
  obtain ⟨hρ_pos, hρ_half, hC_div_lt, hC_lt_one⟩ := stolzRatio_props hα
  set ρ : ℝ := stolzRatio α
  have hρ_lt1 : ρ < 1 := hρ_half.trans (by norm_num)
  refine ⟨ρ * r₀, ⟨mul_pos hρ_pos hr₀, (mul_lt_iff_lt_one_left hr₀).mpr hρ_lt1⟩, ?_⟩
  intro H x hdiff hinj huhp hreal w hw_re hw_im_pos hw_im_lt
  have hr₁_mem : ρ * r₀ ∈ Set.Ioo 0 r₀ :=
    ⟨mul_pos hρ_pos hr₀, (mul_lt_iff_lt_one_left hr₀).mpr hρ_lt1⟩
  have hw_sub : w - (x : ℂ) = (w.im : ℂ) * I := by
    apply Complex.ext <;> simp [hw_re]
  have hw_norm : ‖w - (x : ℂ)‖ = w.im := by
    rw [hw_sub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hw_im_pos.le]
  have hw_ball₁ : w ∈ Metric.ball (x : ℂ) (ρ * r₀) := by
    rw [mem_ball_iff_norm, hw_norm]; exact hw_im_lt
  have hw_ball₀ : w ∈ Metric.ball (x : ℂ) r₀ := ball_subset_ball hr₁_mem.2.le hw_ball₁
  have him_pos : 0 < (H w).im := huhp ⟨hw_ball₀, hw_im_pos⟩
  obtain ⟨hd_re_pos, hd_im_zero⟩ :=
    deriv_re_pos_and_im_eq_zero_of_mapsTo_upperHalfPlane hr₀ hdiff hinj huhp hreal
  have hHx_im : (H (x : ℂ)).im = 0 := hreal ⟨mem_ball_self hr₀, by simp⟩
  have hd_norm : ‖deriv H (x : ℂ)‖ = (deriv H (x : ℂ)).re := by
    rw [Complex.norm_def, Complex.normSq_apply, hd_im_zero, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hd_re_pos.le]
  have hlin := norm_sub_affine_le_of_differentiableOn_injOn_ball hr₀ hr₁_mem hdiff hinj hw_ball₁
  rw [show ρ * r₀ / r₀ = ρ by field_simp [hr₀.ne'], hd_norm, hw_norm] at hlin
  set C : ℝ := univalentApproxConst ρ
  have hC_nn : 0 ≤ C := univalentApproxConst_nonneg hρ_pos.le hρ_lt1
  set E : ℂ := H w - (H (x : ℂ) + deriv H (x : ℂ) * (w - (x : ℂ)))
  have hderiv_mul : deriv H (x : ℂ) * (w - (x : ℂ)) =
      (((deriv H (x : ℂ)).re * w.im : ℝ) : ℂ) * I := by
    rw [hw_sub]
    apply Complex.ext <;> simp [hd_im_zero]
  have hE_re : E.re = (H w).re - (H (x : ℂ)).re := by
    dsimp [E]; rw [hderiv_mul]; simp
  have hE_im : E.im = (H w).im - (deriv H (x : ℂ)).re * w.im := by
    dsimp [E]; rw [hderiv_mul]; simp [hHx_im]
  have hre_le : |(H w).re - (H (x : ℂ)).re| ≤ C * (deriv H (x : ℂ)).re * w.im := by
    rw [← hE_re]
    exact (Complex.abs_re_le_norm E).trans hlin
  have him_ge : (1 - C) * ((deriv H (x : ℂ)).re * w.im) ≤ (H w).im := by
    have habs : |E.im| ≤ C * (deriv H (x : ℂ)).re * w.im :=
      (Complex.abs_im_le_norm E).trans hlin
    rw [hE_im, abs_le] at habs
    linarith [habs.1]
  have hden_pos : 0 < (1 - C) * ((deriv H (x : ℂ)).re * w.im) :=
    mul_pos (sub_pos.mpr hC_lt_one) (mul_pos hd_re_pos hw_im_pos)
  refine ⟨him_pos, ?_⟩
  have hdiv1 : |(H w).re - (H (x : ℂ)).re| / (H w).im ≤
      (C * (deriv H (x : ℂ)).re * w.im) / ((1 - C) * ((deriv H (x : ℂ)).re * w.im)) :=
    div_le_div₀ (by positivity) hre_le hden_pos him_ge
  have hdiv2 : (C * (deriv H (x : ℂ)).re * w.im) / ((1 - C) * ((deriv H (x : ℂ)).re * w.im)) =
      C / (1 - C) := by
    have hprod_ne : (deriv H (x : ℂ)).re * w.im ≠ 0 := (mul_pos hd_re_pos hw_im_pos).ne'
    field_simp [hprod_ne]
  exact hdiv1.trans_lt (hdiv2 ▸ hC_div_lt)

/-- For a univalent holomorphic map on a disc `Metric.ball ξ r₀` (`‖ξ‖ = 1`) mapping
`ball ξ r₀ ∩ ball 0 1` into `ball 0 1` and `ball ξ r₀ ∩ sphere 0 1` into `sphere 0 1`, the
radial logarithmic derivative `deriv G ξ * ξ / G ξ` is real and strictly positive. -/
theorem deriv_mul_div_re_pos_and_im_eq_zero_of_mapsTo_ball {G : ℂ → ℂ} {ξ : ℂ} {r₀ : ℝ}
    (hξ : ‖ξ‖ = 1) (hr₀ : 0 < r₀) (hdiff : DifferentiableOn ℂ G (Metric.ball ξ r₀))
    (hinj : Set.InjOn G (Metric.ball ξ r₀))
    (hdisk : Set.MapsTo G (Metric.ball ξ r₀ ∩ Metric.ball 0 1) (Metric.ball 0 1))
    (hcircle : Set.MapsTo G (Metric.ball ξ r₀ ∩ Metric.sphere 0 1) (Metric.sphere 0 1)) :
    0 < (deriv G ξ * ξ / G ξ).re ∧ (deriv G ξ * ξ / G ξ).im = 0 := by
  have hξ_mem : ξ ∈ Metric.ball ξ r₀ := mem_ball_self hr₀
  have hGξ_norm : ‖G ξ‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using hcircle ⟨hξ_mem, by simpa [mem_sphere_zero_iff_norm]⟩
  have hGξ_ne : G ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hGξ_norm]; norm_num)
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hd_ne : deriv G ξ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_ball hinj hξ_mem
  have hda : HasDerivAt G (deriv G ξ) ξ :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hξ_mem)).hasDerivAt
  have hconj_eq : starRingEnd ℂ (G ξ) = (G ξ)⁻¹ := by
    have hmul : G ξ * starRingEnd ℂ (G ξ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hGξ_norm]
      norm_num
    exact mul_left_cancel₀ hGξ_ne (hmul.trans (mul_inv_cancel₀ hGξ_ne).symm)
  have him : (deriv G ξ * ξ / G ξ).im = 0 := by
    let γ : ℝ → ℂ := fun θ ↦ G (ξ * Complex.exp ((θ : ℂ) * I))
    have hexp_d : HasDerivAt (fun θ : ℝ ↦ ξ * Complex.exp ((θ : ℂ) * I)) (ξ * I) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * I) I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
      simpa using (h1.cexp).const_mul ξ
    have hda0 : HasDerivAt G (deriv G ξ) (ξ * Complex.exp (((0 : ℝ) : ℂ) * I)) := by
      simpa using hda
    have hγ_d := hda0.scomp 0 hexp_d
    have hnorm_d := hγ_d.norm_sq
    simp only [Function.comp_def, smul_eq_mul, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      at hnorm_d
    have hev : (fun θ : ℝ ↦ ‖γ θ‖ ^ 2) =ᶠ[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have htend : Tendsto (fun θ : ℝ ↦ ξ * Complex.exp ((θ : ℂ) * I)) (𝓝 0) (𝓝 ξ) := by
        simpa using hexp_d.continuousAt.tendsto
      filter_upwards [htend.eventually (isOpen_ball.mem_nhds hξ_mem)] with θ hθ
      have hsph : ξ * Complex.exp ((θ : ℂ) * I) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_mul, hξ, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hG_sph : γ θ ∈ Metric.sphere (0 : ℂ) 1 := hcircle ⟨hθ, hsph⟩
      rw [mem_sphere_zero_iff_norm] at hG_sph
      simp [hG_sph]
    have hderiv0 : 2 * inner ℝ (G ξ) (ξ * I * deriv G ξ) = 0 := by
      simpa [γ, hnorm_d.deriv] using hev.deriv_eq
    have hinn : inner ℝ (G ξ) (ξ * I * deriv G ξ) = -(deriv G ξ * ξ / G ξ).im := by
      rw [Complex.inner, hconj_eq,
        show ξ * I * deriv G ξ * (G ξ)⁻¹ = (deriv G ξ * ξ / G ξ) * I by ring,
        Complex.mul_I_re]
    linarith
  have hre_nonneg : 0 ≤ (deriv G ξ * ξ / G ξ).re := by
    let η : ℝ → ℂ := fun t ↦ G ((t : ℂ) * ξ)
    have hline_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ξ) ξ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const ξ
    have hda1 : HasDerivAt G (deriv G ξ) (((1 : ℝ) : ℂ) * ξ) := by simpa using hda
    have hη_d := hda1.scomp 1 hline_d
    have hnorm_d := hη_d.norm_sq
    simp only [Function.comp_def, smul_eq_mul, ofReal_one, one_mul] at hnorm_d
    have htend : Tendsto (fun t : ℝ ↦ (‖η t‖ ^ 2 - ‖η 1‖ ^ 2) / (t - 1)) (𝓝[<] 1)
        (𝓝 (2 * inner ℝ (G ξ) (ξ * deriv G ξ))) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hnorm_d).mono_left
        (nhdsWithin_mono 1 fun _ (ht : _ ∈ Set.Iio 1) ↦ ht.ne)
      exact hsl.congr fun t ↦ by
        change slope (fun t_1 : ℝ ↦ ‖G ((t_1 : ℂ) * ξ)‖ ^ 2) 1 t =
          (‖η t‖ ^ 2 - ‖η 1‖ ^ 2) / (t - 1)
        rw [slope_def_field]
    have h2re_nonneg : 0 ≤ 2 * inner ℝ (G ξ) (ξ * deriv G ξ) := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 (lt_min hr₀ one_pos))] with t ht
      have ht_pos : 0 < t := by linarith [ht.1, min_le_right r₀ 1]
      have hsub_lt : 1 - t < r₀ := by linarith [ht.1, min_le_left r₀ 1]
      have hmem_ball : (t : ℂ) * ξ ∈ Metric.ball ξ r₀ := by
        rw [mem_ball_iff_norm, show (t : ℂ) * ξ - ξ = ((t - 1 : ℝ) : ℂ) * ξ by push_cast; ring,
          norm_mul, Complex.norm_real, hξ, mul_one, Real.norm_of_nonpos (sub_nonpos.mpr ht.2.le),
          neg_sub]
        exact hsub_lt
      have hmem_disk : (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hξ, mul_one,
          Real.norm_of_nonneg ht_pos.le]
        exact ht.2
      have hη_lt : ‖η t‖ < 1 := mem_ball_zero_iff.mp (hdisk ⟨hmem_ball, hmem_disk⟩)
      have hη1 : ‖η 1‖ ^ 2 = 1 := by simp [η, hGξ_norm]
      have hnum_neg : ‖η t‖ ^ 2 - ‖η 1‖ ^ 2 < 0 := by nlinarith [norm_nonneg (η t)]
      have hden_neg : t - 1 < 0 := sub_neg.mpr ht.2
      exact (div_pos_of_neg_of_neg hnum_neg hden_neg).le
    have hinn : inner ℝ (G ξ) (ξ * deriv G ξ) = (deriv G ξ * ξ / G ξ).re := by
      rw [Complex.inner, hconj_eq, show ξ * deriv G ξ * (G ξ)⁻¹ = deriv G ξ * ξ / G ξ by ring]
    linarith
  have hquo_ne : deriv G ξ * ξ / G ξ ≠ 0 := div_ne_zero (mul_ne_zero hd_ne hξ_ne) hGξ_ne
  have hre_ne : (deriv G ξ * ξ / G ξ).re ≠ 0 := fun hre0 ↦ hquo_ne (Complex.ext hre0 him)
  exact ⟨lt_of_le_of_ne hre_nonneg hre_ne.symm, him⟩

/-- **Unit-circle radial-to-Stolz angular distortion:** given `r₀ > 0` and `α ∈ (0, π / 2)`,
there exists `r₁ ∈ (0, min r₀ 1)` depending **only** on `α` and `r₀` such that for every univalent
holomorphic map `G` on `Metric.ball ξ r₀` (`‖ξ‖ = 1`) preserving `Metric.ball 0 1` and
`Metric.sphere 0 1`, the radial image `G (t * ξ)` for `t ∈ (1 - r₁, 1)` enters `G ξ` inside a
Stolz angle of opening `α`: `|Complex.arg (1 - G (t * ξ) / G ξ)| < α`. -/
theorem exists_stolz_radius_unitCircle_of_differentiableOn_injOn
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ r₁ ∈ Set.Ioo 0 (min r₀ 1), ∀ {G : ℂ → ℂ} {ξ : ℂ},
      ‖ξ‖ = 1 →
      DifferentiableOn ℂ G (Metric.ball ξ r₀) →
      Set.InjOn G (Metric.ball ξ r₀) →
      Set.MapsTo G (Metric.ball ξ r₀ ∩ Metric.ball 0 1) (Metric.ball 0 1) →
      Set.MapsTo G (Metric.ball ξ r₀ ∩ Metric.sphere 0 1) (Metric.sphere 0 1) →
      ∀ {t : ℝ}, t ∈ Set.Ioo (1 - r₁) 1 →
        |Complex.arg (1 - G ((t : ℂ) * ξ) / G ξ)| < α := by
  obtain ⟨hρ_pos, hρ_half, hC_div_lt, hC_lt_one⟩ := stolzRatio_props hα
  set ρ : ℝ := stolzRatio α
  have hρ_lt1 : ρ < 1 := hρ_half.trans (by norm_num)
  have hm_pos : 0 < min r₀ 1 := lt_min hr₀ one_pos
  set r₁ : ℝ := ρ * min r₀ 1
  have hr₁_mem : r₁ ∈ Set.Ioo 0 (min r₀ 1) :=
    ⟨mul_pos hρ_pos hm_pos, (mul_lt_iff_lt_one_left hm_pos).mpr hρ_lt1⟩
  have hr₁_r₀ : r₁ ∈ Set.Ioo 0 r₀ := ⟨hr₁_mem.1, hr₁_mem.2.trans_le (min_le_left r₀ 1)⟩
  have hr₁_div_le : r₁ / r₀ ≤ ρ := by
    have : r₁ ≤ ρ * r₀ := mul_le_mul_of_nonneg_left (min_le_left r₀ 1) hρ_pos.le
    exact (div_le_iff₀ hr₀).mpr this
  refine ⟨r₁, hr₁_mem, ?_⟩
  intro G ξ hξ hdiff hinj hdisk hcircle t ht
  have ht_pos : 0 < t := by linarith [ht.1, hr₁_mem.2, min_le_right r₀ 1]
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1mt_lt : 1 - t < r₁ := by linarith [ht.1]
  let z : ℂ := (t : ℂ) * ξ
  have hz_sub : z - ξ = -(((1 - t : ℝ) : ℂ) * ξ) := by
    dsimp [z]; push_cast; ring
  have hz_norm : ‖z - ξ‖ = 1 - t := by
    rw [hz_sub, norm_neg, norm_mul, Complex.norm_real, hξ, mul_one,
      Real.norm_of_nonneg h1mt_pos.le]
  have hz_ball : z ∈ Metric.ball ξ r₁ := by
    rw [mem_ball_iff_norm, hz_norm]; exact h1mt_lt
  have hGξ_norm : ‖G ξ‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using
      hcircle ⟨mem_ball_self hr₀, by simpa [mem_sphere_zero_iff_norm]⟩
  have hGξ_ne : G ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hGξ_norm]; norm_num)
  obtain ⟨hd_re_pos, hd_im_zero⟩ :=
    deriv_mul_div_re_pos_and_im_eq_zero_of_mapsTo_ball hξ hr₀ hdiff hinj hdisk hcircle
  have hquo_norm : ‖deriv G ξ * ξ / G ξ‖ = ‖deriv G ξ‖ := by
    rw [norm_div, norm_mul, hξ, hGξ_norm, mul_one, div_one]
  have hquo_re_eq : (deriv G ξ * ξ / G ξ).re = ‖deriv G ξ‖ := by
    rw [← hquo_norm, Complex.norm_def, Complex.normSq_apply, hd_im_zero, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hd_re_pos.le]
  have hd_pos : 0 < ‖deriv G ξ‖ := hquo_re_eq ▸ hd_re_pos
  set C : ℝ := univalentApproxConst ρ
  have hC_nn : 0 ≤ C := univalentApproxConst_nonneg hρ_pos.le hρ_lt1
  have hC_sub_le : univalentApproxConst (r₁ / r₀) ≤ C :=
    univalentApproxConst_le_of_le (div_nonneg hr₁_mem.1.le hr₀.le) hr₁_div_le hρ_lt1
  have hlin :=
    (norm_sub_affine_le_of_differentiableOn_injOn_ball hr₀ hr₁_r₀ hdiff hinj hz_ball).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_sub_le (norm_nonneg _))
        (norm_nonneg _))
  rw [hz_norm] at hlin
  let W : ℂ := 1 - G z / G ξ
  let W₀ : ℂ := ((1 - t : ℝ) : ℂ) * (deriv G ξ * ξ / G ξ)
  have hW_sub : W - W₀ = (G ξ + deriv G ξ * (z - ξ) - G z) / G ξ := by
    dsimp [W, W₀]; rw [hz_sub]; field_simp [hGξ_ne]; ring
  have hW_diff_le : ‖W - W₀‖ ≤ C * ‖deriv G ξ‖ * (1 - t) := by
    rw [hW_sub, norm_div, hGξ_norm, div_one, norm_sub_rev]
    exact hlin
  have hW₀_re : W₀.re = (1 - t) * ‖deriv G ξ‖ := by
    dsimp [W₀]; rw [Complex.re_ofReal_mul, hquo_re_eq]
  have hW₀_im : W₀.im = 0 := by
    dsimp [W₀]; rw [Complex.im_ofReal_mul, hd_im_zero, mul_zero]
  have hW_im_le : |W.im| ≤ C * ((1 - t) * ‖deriv G ξ‖) := by
    have him_eq : W.im = (W - W₀).im := by simp [hW₀_im]
    rw [him_eq]
    exact (Complex.abs_im_le_norm (W - W₀)).trans
      (hW_diff_le.trans_eq (by ring))
  have hW_re_ge : (1 - C) * ((1 - t) * ‖deriv G ξ‖) ≤ W.re := by
    have habs : |(W - W₀).re| ≤ C * ((1 - t) * ‖deriv G ξ‖) :=
      (Complex.abs_re_le_norm (W - W₀)).trans (hW_diff_le.trans_eq (by ring))
    rw [Complex.sub_re, hW₀_re, abs_le] at habs
    linarith [habs.1]
  have hW₀_re_pos : 0 < (1 - t) * ‖deriv G ξ‖ := mul_pos h1mt_pos hd_pos
  have hW_re_pos : 0 < W.re := lt_of_lt_of_le (mul_pos (sub_pos.mpr hC_lt_one) hW₀_re_pos) hW_re_ge
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have htan_lt : |W.im| / W.re < Real.tan α := by
    have h1 : |W.im| / W.re ≤ (C * ((1 - t) * ‖deriv G ξ‖)) / ((1 - C) * ((1 - t) * ‖deriv G ξ‖)) :=
      div_le_div₀ (by positivity) hW_im_le (mul_pos (sub_pos.mpr hC_lt_one) hW₀_re_pos) hW_re_ge
    have h2 : (C * ((1 - t) * ‖deriv G ξ‖)) / ((1 - C) * ((1 - t) * ‖deriv G ξ‖)) =
        C / (1 - C) := by
      field_simp [hW₀_re_pos.ne']
    exact h1.trans_lt (h2 ▸ hC_div_lt)
  have him_cos_lt : |W.im| * Real.cos α < W.re * Real.sin α := by
    rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hW_re_pos hcos_pos] at htan_lt
    linarith [htan_lt]
  have hsq_lt : W.im ^ 2 * Real.cos α ^ 2 < W.re ^ 2 * Real.sin α ^ 2 := by
    have hneg : -(W.re * Real.sin α) < |W.im| * Real.cos α := by
      linarith [mul_nonneg (abs_nonneg W.im) hcos_pos.le, mul_pos hW_re_pos hsin_pos]
    simpa [mul_pow, sq_abs] using sq_lt_sq' hneg him_cos_lt
  have hnorm_sq : W.im ^ 2 < ‖W‖ ^ 2 * Real.sin α ^ 2 := by
    have hsc : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    have hns : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsc] at hsq_lt
    linarith [hsq_lt, show W.im ^ 2 * (1 - Real.sin α ^ 2) = W.im ^ 2 - W.im ^ 2 * Real.sin α ^ 2
      by ring, show ‖W‖ ^ 2 * Real.sin α ^ 2 = W.re ^ 2 * Real.sin α ^ 2 +
      W.im ^ 2 * Real.sin α ^ 2 by rw [hns]; ring]
  have hdiv_norm_lt : |W.im / ‖W‖| < Real.sin α := by
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hW_re_pos
    rw [abs_div, abs_of_pos hW_pos, div_lt_iff₀ hW_pos]
    have hsq_abs : |W.im| ^ 2 < (Real.sin α * ‖W‖) ^ 2 := by
      simpa [sq_abs, mul_pow, mul_comm] using hnorm_sq
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hsin_pos.le hW_pos.le) hsq_abs
  rw [Complex.arg_of_re_nonneg hW_re_pos.le, abs_lt]
  refine ⟨(Real.lt_arcsin_iff_sin_lt' ⟨by linarith [hα.2], by linarith [hα.1, Real.pi_pos]⟩).mpr ?_,
    (Real.arcsin_lt_iff_lt_sin' ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩).mpr ?_⟩
  · rw [Real.sin_neg]
    exact (abs_lt.mp hdiv_norm_lt).1
  · exact (abs_lt.mp hdiv_norm_lt).2

/-! ### Concrete witnesses -/

/-- Active normalized schlicht witness (`Complex.koebeFun`) for the linear-approximation bound on
`Metric.ball (0 : ℂ) r` ($r \in (0, 1)$). -/
theorem norm_koebeFun_div_sub_one_le {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) (hz0 : z ≠ 0) :
    ‖koebeFun z / z - 1‖ ≤ univalentApproxConst r :=
  norm_div_sub_one_le_of_isSchlicht_of_mem_ball isSchlicht_koebeFun hr hz hz0

/-- Concrete upper half-plane Möbius witness `H(w) = w / (1 - w)` on `Metric.ball (0 : ℂ) (1 / 2)`
satisfying all hypotheses of `Complex.deriv_re_pos_and_im_eq_zero_of_mapsTo_upperHalfPlane`. -/
theorem deriv_re_pos_and_im_eq_zero_moebius_witness :
    let H : ℂ → ℂ := fun w ↦ w / (1 - w)
    0 < (deriv H 0).re ∧ (deriv H 0).im = 0 := by
  intro H
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), 1 - w ≠ 0 := fun w hw ↦
    sub_ne_zero.mpr (fun h1 ↦ by
      have := mem_ball_zero_iff.mp hw
      rw [← h1, norm_one] at this
      norm_num at this)
  have hdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (1 / 2)) := fun w hw ↦
    (differentiableWithinAt_id.div
      ((differentiableWithinAt_const (c := (1 : ℂ))).sub differentiableWithinAt_id)
      (hne w hw))
  have hinj : Set.InjOn H (Metric.ball (0 : ℂ) (1 / 2)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp [H] at heq
    rw [div_eq_div_iff (hne w₁ hw₁) (hne w₂ hw₂)] at heq
    linear_combination heq
  have him_id : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      (H w).im = w.im / Complex.normSq (1 - w) := by
    intro w hw
    dsimp [H]
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
      mul_comm (w * starRingEnd ℂ (1 - w)) (((Complex.normSq (1 - w))⁻¹ : ℝ) : ℂ),
      Complex.im_ofReal_mul]
    have hmul : (w * starRingEnd ℂ (1 - w)).im = w.im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hmul, div_eq_inv_mul]
  have huhp : Set.MapsTo H (Metric.ball (0 : ℂ) (1 / 2) ∩ {w : ℂ | 0 < w.im})
      {w : ℂ | 0 < w.im} := by
    intro w hw
    rw [Set.mem_ofPred_eq, him_id w hw.1]
    exact div_pos hw.2 (Complex.normSq_pos.mpr (hne w hw.1))
  have hreal : Set.MapsTo H (Metric.ball (0 : ℂ) (1 / 2) ∩ {w : ℂ | w.im = 0})
      {w : ℂ | w.im = 0} := by
    intro w hw
    rw [Set.mem_ofPred_eq, him_id w hw.1, hw.2, zero_div]
  exact deriv_re_pos_and_im_eq_zero_of_mapsTo_upperHalfPlane (by norm_num) hdiff hinj huhp hreal

/-- Concrete unit-disc Möbius witness `G(z) = (z - 1 / 2) / (1 - z / 2)` on
`Metric.ball (1 : ℂ) 1` satisfying all hypotheses of
`Complex.deriv_mul_div_re_pos_and_im_eq_zero_of_mapsTo_ball`. -/
theorem deriv_mul_div_re_pos_and_im_eq_zero_moebius_witness :
    let G : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * z)
    0 < (deriv G 1 * 1 / G 1).re ∧ (deriv G 1 * 1 / G 1).im = 0 := by
  intro G
  have hden_ne : ∀ z ∈ Metric.ball (1 : ℂ) 1, 1 - (1 / 2 : ℂ) * z ≠ 0 := by
    intro z hz h0
    have hlt : ‖z - 1‖ < 1 := mem_ball_iff_norm.mp hz
    have h2 : z = 2 := by linear_combination -2 * h0
    rw [h2] at hlt
    norm_num at hlt
  have hdiff : DifferentiableOn ℂ G (Metric.ball (1 : ℂ) 1) := fun z hz ↦
    ((differentiableWithinAt_id.sub (differentiableWithinAt_const (c := (1 / 2 : ℂ)))).div
      ((differentiableWithinAt_const (c := (1 : ℂ))).sub
        ((differentiableWithinAt_const (c := (1 / 2 : ℂ))).mul differentiableWithinAt_id))
      (hden_ne z hz))
  have hinj : Set.InjOn G (Metric.ball (1 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp [G] at heq
    rw [div_eq_div_iff (hden_ne z₁ hz₁) (hden_ne z₂ hz₂)] at heq
    have hlin : (3 / 4 : ℂ) * (z₁ - z₂) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by norm_num))
  have hdisk : Set.MapsTo G (Metric.ball (1 : ℂ) 1 ∩ Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    simpa [G, TauCeti.pseudoHyperbolicExpr_def, map_div₀, map_one, map_ofNat] using
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.mp hz.2)
        (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  have hcircle : Set.MapsTo G (Metric.ball (1 : ℂ) 1 ∩ Metric.sphere 0 1) (Metric.sphere 0 1) := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    rw [mem_sphere_zero_iff_norm]
    dsimp [G]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hden_ne z hz.1)),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdiff_sq : ‖(1 : ℂ) - (1 / 2 : ℂ) * z‖ ^ 2 - ‖z - (1 / 2 : ℂ)‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) := by
      simpa [map_div₀, map_one, map_ofNat] using
        TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (1 / 2 : ℂ)
    rw [hz_norm, one_pow, sub_self, zero_mul, sub_eq_zero] at hdiff_sq
    exact hdiff_sq.symm
  exact deriv_mul_div_re_pos_and_im_eq_zero_of_mapsTo_ball norm_one one_pos hdiff hinj hdisk hcircle

end Complex
