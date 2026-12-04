module

public import PaperLib.Dynamics.Flow.Fenichel.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.OrderClosed

/-!
# Matched-Graph Slow-Manifold Gluing and Fold-Crossing Trajectories

This module proves that whenever left and right planar graph solutions $y_{\mathrm{left}}$ on
$[-\rho', 0]$ and $y_{\mathrm{right}}$ on $[0, \rho']$ ($0 < \rho < \rho'$) satisfy the horizontal
graph differential equation $y'(x) = F_2(x, y(x)) / F_1(x, y(x))$ with strictly positive horizontal
drift $F_1 > 0$ and match at $x = 0$ ($y_{\mathrm{left}}(0) = y_{\mathrm{right}}(0)$), they glue
into a global $C^1$ graph whose open left and right slices are $1$-dimensional $C^1$ locally
flow-invariant slow submanifolds connected across $x = 0$ by an integral curve of $F$:

1. **Piecewise $C^1$ interval-graph gluing (`Dynamics.piecewiseIccGlue`,
   `Dynamics.contDiff_one_piecewise_Icc_glue`,
   `Dynamics.hasDerivAt_piecewiseIccGlue_of_mem_Icc_left`,
   `Dynamics.hasDerivAt_piecewiseIccGlue_of_mem_Icc_right`)**: tangential affine extension outside
   $[a, b]$ ($a < 0 < b$) of value- and slope-matched $C^1$ profiles on $[a, 0]$ and $[0, b]$,
   proved globally $C^1$ via clamped continuous antiderivative representation.
2. **Slow-manifold construction and crossing trajectory from matched graphs
   (`Dynamics.exists_slowManifolds_and_crossing_of_matched_graphs`,
   `Dynamics.exists_slowManifolds_and_rightToLeft_crossing_of_matched_graphs`)**: global monotone
   time-reparametrization $\tau(x) = \int_0^x v_{\mathrm{ext}}(u)^{-1}\,\mathrm{d}u$ (with inverse
   order isomorphism $X = \tau^{-1} \colon \mathbb{R} \simeq_o \mathbb{R}$), yielding locally
   flow-invariant $C^1$ slow submanifolds $S_a \subseteq \{p_1 < 0\}$ and
   $S_r \subseteq \{p_1 > 0\}$ together with an integral curve $\gamma(t) = (X(t), g(X(t)))$
   crossing $x = 0$ from $[-\rho, -\rho/2]$ to $[\rho/2, \rho]$ (and symmetrically right-to-left
   under negative horizontal drift).
3. **Concrete constant-drift and horizontal-drift sharpness witnesses
   (`Dynamics.exists_slowManifolds_and_crossing_constDrift_witness`,
   `Dynamics.not_exists_crossing_of_fst_nonpos`,
   `Dynamics.not_exists_slowManifolds_and_crossing_verticalField`)**: unconditional positive
   witness for constant-horizontal-drift parabolic graphs and sharpness proof that positive
   horizontal drift cannot be omitted when $F_1 \le 0$ (in particular for $F = (0, 1)$).

## Main declarations

* `Dynamics.piecewiseIccGlue`, `Dynamics.piecewiseIccGlue_def`,
  `Dynamics.piecewiseIccGlue_eq_of_mem_Icc_left`,
  `Dynamics.piecewiseIccGlue_eq_of_mem_Icc_right`: tangential affine-extended gluing of left and
  right interval profiles.
* `Dynamics.hasDerivAt_piecewiseIccGlue_of_mem_Icc_left`,
  `Dynamics.hasDerivAt_piecewiseIccGlue_of_mem_Icc_right`,
  `Dynamics.contDiff_one_piecewise_Icc_glue`: global differentiability and $C^1$ regularity of
  matched interval graphs.
* `Dynamics.exists_slowManifolds_and_crossing_of_matched_graphs`: primary matched-graph shooting
  bridge producing $C^1$ locally flow-invariant slow submanifolds $S_a, S_r$ and a crossing
  solution $\gamma$ on $[t_a, t_r]$.
* `Dynamics.exists_slowManifolds_and_rightToLeft_crossing_of_matched_graphs`: reflected
  right-to-left crossing theorem under strictly negative horizontal drift $F_1 < 0$.
* `Dynamics.exists_slowManifolds_and_crossing_constDrift_witness`,
  `Dynamics.not_exists_crossing_of_fst_nonpos`,
  `Dynamics.not_exists_slowManifolds_and_crossing_verticalField`: concrete constant-drift witness
  and sharpness of positive horizontal drift.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology

/-! ### Piecewise $C^1$ Gluing of Value- and Slope-Matched Interval Profiles -/

/-- Global affine-extended gluing of a left profile $y_{\mathrm{left}}$ on $[a, 0]$ and a right
profile $y_{\mathrm{right}}$ on $[0, b]$, extended tangentially outside $[a, b]$ with constant
slopes $s_{\mathrm{left}}$ on $(-\infty, a)$ and $s_{\mathrm{right}}$ on $(b, \infty)$. -/
noncomputable def piecewiseIccGlue (a b : ℝ) (y_left y_right : ℝ → ℝ)
    (s_left s_right x : ℝ) : ℝ :=
  if x < a then y_left a + s_left * (x - a)
  else if x ≤ 0 then y_left x
  else if x ≤ b then y_right x
  else y_right b + s_right * (x - b)

/-- Definitional unfolding for `Dynamics.piecewiseIccGlue`. -/
lemma piecewiseIccGlue_def (a b : ℝ) (y_left y_right : ℝ → ℝ) (s_left s_right x : ℝ) :
    piecewiseIccGlue a b y_left y_right s_left s_right x =
      if x < a then y_left a + s_left * (x - a)
      else if x ≤ 0 then y_left x
      else if x ≤ b then y_right x
      else y_right b + s_right * (x - b) :=
  rfl

/-- Constant profiles with zero boundary slopes glue to the same constant everywhere. -/
@[simp] theorem piecewiseIccGlue_const (a b c x : ℝ) :
    piecewiseIccGlue a b (fun _ ↦ c) (fun _ ↦ c) 0 0 x = c := by
  simp only [piecewiseIccGlue_def, zero_mul, add_zero, ite_self]

/-- On $[a, 0]$, `Dynamics.piecewiseIccGlue` agrees with $y_{\mathrm{left}}$. -/
theorem piecewiseIccGlue_eq_of_mem_Icc_left {a b : ℝ} {y_left y_right : ℝ → ℝ}
    {s_left s_right x : ℝ} (hx : x ∈ Set.Icc a 0) :
    piecewiseIccGlue a b y_left y_right s_left s_right x = y_left x := by
  have hnot_lt : ¬ x < a := not_lt.mpr hx.1
  simp only [piecewiseIccGlue_def, hnot_lt, hx.2, ↓reduceIte]

/-- On $[0, b]$ with $a < 0$ and $y_{\mathrm{left}}(0) = y_{\mathrm{right}}(0)$,
`Dynamics.piecewiseIccGlue` agrees with $y_{\mathrm{right}}$. -/
theorem piecewiseIccGlue_eq_of_mem_Icc_right {a b : ℝ} {y_left y_right : ℝ → ℝ}
    {s_left s_right x : ℝ} (ha : a < 0) (hmatch : y_left 0 = y_right 0)
    (hx : x ∈ Set.Icc 0 b) :
    piecewiseIccGlue a b y_left y_right s_left s_right x = y_right x := by
  have hnot_lt : ¬ x < a := not_lt.mpr (ha.le.trans hx.1)
  simp only [piecewiseIccGlue_def, hnot_lt, ↓reduceIte]
  by_cases hx0 : x ≤ 0
  · simp [le_antisymm hx0 hx.1, hmatch]
  · simp only [hx0, hx.2, ↓reduceIte]

private lemma eqOn_of_hasDerivWithinAt_eq {s : Set ℝ} {f₁ f₂ d : ℝ → ℝ} {x₀ : ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (h0 : f₁ x₀ = f₂ x₀)
    (hf₁ : ∀ x ∈ s, HasDerivWithinAt f₁ (d x) s x)
    (hf₂ : ∀ x ∈ s, HasDerivWithinAt f₂ (d x) s x) :
    Set.EqOn f₁ f₂ s := fun x hx ↦ by
  have hsub : ∀ u ∈ s, HasDerivWithinAt (fun z ↦ f₁ z - f₂ z) 0 s u := fun u hu ↦ by
    simpa only [sub_self] using (hf₁ u hu).fun_sub (hf₂ u hu)
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hsub
    (fun _ _ ↦ by norm_num) hx₀ hx
  rw [h0, sub_self, sub_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hnorm
  exact hnorm

private noncomputable def clampedSlopeExt (a b : ℝ) (d_left d_right : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then d_left (max a (min 0 x)) else d_right (max 0 (min b x))

private lemma clampedSlopeExt_eq_left {a b : ℝ} (d_left d_right : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a 0) :
    clampedSlopeExt a b d_left d_right x = d_left x := by
  simp only [clampedSlopeExt, hx.2, ↓reduceIte, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampedSlopeExt_eq_right {a b : ℝ} {d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hd_match : d_left 0 = d_right 0) {x : ℝ}
    (hx : x ∈ Set.Icc 0 b) :
    clampedSlopeExt a b d_left d_right x = d_right x := by
  dsimp only [clampedSlopeExt]
  split_ifs with hx0
  · rw [le_antisymm hx0 hx.1, min_self, max_eq_right ha.le, hd_match]
  · rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clampedSlopeExt_eq_const_left {a b : ℝ} (ha : a < 0) (d_left d_right : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Iic a) :
    clampedSlopeExt a b d_left d_right x = d_left a := by
  have hx0 : x ≤ 0 := le_trans hx ha.le
  simp only [clampedSlopeExt, hx0, ↓reduceIte, min_eq_right hx0, max_eq_left hx]

private lemma clampedSlopeExt_eq_const_right {a b : ℝ} (hb : 0 < b) (d_left d_right : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ici b) :
    clampedSlopeExt a b d_left d_right x = d_right b := by
  have hx_pos : ¬ x ≤ 0 := not_le.mpr (lt_of_lt_of_le hb hx)
  simp only [clampedSlopeExt, hx_pos, ↓reduceIte, min_eq_left hx, max_eq_right hb.le]

private lemma continuous_clampedSlopeExt {a b : ℝ} {d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hd_match : d_left 0 = d_right 0)
    (hd_left_cont : ContinuousOn d_left (Set.Icc a 0))
    (hd_right_cont : ContinuousOn d_right (Set.Icc 0 b)) :
    Continuous (clampedSlopeExt a b d_left d_right) := by
  have hcl : Continuous (fun x : ℝ ↦ d_left (max a (min 0 x))) :=
    hd_left_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun x ↦ ⟨le_max_left _ _, max_le ha.le (min_le_left _ _)⟩
  have hcr : Continuous (fun x : ℝ ↦ d_right (max 0 (min b x))) :=
    hd_right_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun x ↦ ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩
  refine continuous_if_le continuous_id continuous_const hcl.continuousOn hcr.continuousOn ?_
  intro x hx
  have hx0 : x = 0 := hx
  rw [hx0, min_self, max_eq_right ha.le, min_eq_right hb.le, max_self, hd_match]

private lemma piecewiseIccGlue_eq_integral {a b : ℝ} {y_left y_right d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hmatch : y_left 0 = y_right 0) (hd_match : d_left 0 = d_right 0)
    (hd_left_cont : ContinuousOn d_left (Set.Icc a 0))
    (hd_right_cont : ContinuousOn d_right (Set.Icc 0 b))
    (hderiv_left : ∀ x ∈ Set.Icc a 0, HasDerivWithinAt y_left (d_left x) (Set.Icc a 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y_right (d_right x) (Set.Icc 0 b) x) :
    piecewiseIccGlue a b y_left y_right (d_left a) (d_right b) =
      fun x ↦ y_left 0 + ∫ u in (0 : ℝ)..x, clampedSlopeExt a b d_left d_right u := by
  let d_ext := clampedSlopeExt a b d_left d_right
  have hd_cont : Continuous d_ext :=
    continuous_clampedSlopeExt ha hb hd_match hd_left_cont hd_right_cont
  let G : ℝ → ℝ := fun x ↦ y_left 0 + ∫ u in (0 : ℝ)..x, d_ext u
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (d_ext x) x := fun x ↦
    (hd_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (y_left 0)
  have hG0 : G 0 = y_left 0 := by simp [G]
  have heq_left : Set.EqOn G y_left (Set.Icc a 0) :=
    eqOn_of_hasDerivWithinAt_eq (convex_Icc a 0) ⟨ha.le, le_rfl⟩ hG0
      (fun x hx ↦ clampedSlopeExt_eq_left d_left d_right hx ▸ (hG_deriv x).hasDerivWithinAt)
      hderiv_left
  have heq_right : Set.EqOn G y_right (Set.Icc 0 b) :=
    eqOn_of_hasDerivWithinAt_eq (convex_Icc 0 b) ⟨le_rfl, hb.le⟩ (hG0.trans hmatch)
      (fun x hx ↦
        clampedSlopeExt_eq_right ha hd_match hx ▸ (hG_deriv x).hasDerivWithinAt)
      hderiv_right
  have hGa : G a = y_left a := heq_left ⟨le_rfl, ha.le⟩
  have hGb : G b = y_right b := heq_right ⟨hb.le, le_rfl⟩
  have hL_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ y_left a + d_left a * (u - a)) (d_left a) x :=
    fun x ↦ by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (d_left a) |>.const_add (y_left a)
  have hR_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ y_right b + d_right b * (u - b)) (d_right b) x :=
    fun x ↦ by
      simpa using ((hasDerivAt_id x).sub_const b).const_mul (d_right b) |>.const_add (y_right b)
  have heq_Iic : Set.EqOn G (fun u ↦ y_left a + d_left a * (u - a)) (Set.Iic a) :=
    eqOn_of_hasDerivWithinAt_eq (convex_Iic a) le_rfl (by simp [hGa])
      (fun x hx ↦ clampedSlopeExt_eq_const_left ha d_left d_right hx ▸
        (hG_deriv x).hasDerivWithinAt)
      (fun x _ ↦ (hL_deriv x).hasDerivWithinAt)
  have heq_Ici : Set.EqOn G (fun u ↦ y_right b + d_right b * (u - b)) (Set.Ici b) :=
    eqOn_of_hasDerivWithinAt_eq (convex_Ici b) le_rfl (by simp [hGb])
      (fun x hx ↦ clampedSlopeExt_eq_const_right hb d_left d_right hx ▸
        (hG_deriv x).hasDerivWithinAt)
      (fun x _ ↦ (hR_deriv x).hasDerivWithinAt)
  ext x
  rw [piecewiseIccGlue_def]
  split_ifs with hxa hx0 hxb
  · exact (heq_Iic hxa.le).symm
  · exact (heq_left ⟨not_lt.mp hxa, hx0⟩).symm
  · exact (heq_right ⟨(not_le.mp hx0).le, hxb⟩).symm
  · exact (heq_Ici (not_le.mp hxb).le).symm

/-- Global derivative of `Dynamics.piecewiseIccGlue` at every point of $[a, 0]$ when left and right
profiles and derivatives match at $0$. -/
theorem hasDerivAt_piecewiseIccGlue_of_mem_Icc_left
    {a b : ℝ} {y_left y_right d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hmatch : y_left 0 = y_right 0) (hd_match : d_left 0 = d_right 0)
    (hd_left_cont : ContinuousOn d_left (Set.Icc a 0))
    (hd_right_cont : ContinuousOn d_right (Set.Icc 0 b))
    (hderiv_left : ∀ x ∈ Set.Icc a 0, HasDerivWithinAt y_left (d_left x) (Set.Icc a 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y_right (d_right x) (Set.Icc 0 b) x)
    {x : ℝ} (hx : x ∈ Set.Icc a 0) :
    HasDerivAt (piecewiseIccGlue a b y_left y_right (d_left a) (d_right b)) (d_left x) x := by
  have hd_cont : Continuous (clampedSlopeExt a b d_left d_right) :=
    continuous_clampedSlopeExt ha hb hd_match hd_left_cont hd_right_cont
  rw [piecewiseIccGlue_eq_integral ha hb hmatch hd_match hd_left_cont hd_right_cont
    hderiv_left hderiv_right]
  have hd := (hd_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (y_left 0)
  rwa [clampedSlopeExt_eq_left d_left d_right hx] at hd

/-- Global derivative of `Dynamics.piecewiseIccGlue` at every point of $[0, b]$ when left and right
profiles and derivatives match at $0$. -/
theorem hasDerivAt_piecewiseIccGlue_of_mem_Icc_right
    {a b : ℝ} {y_left y_right d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hmatch : y_left 0 = y_right 0) (hd_match : d_left 0 = d_right 0)
    (hd_left_cont : ContinuousOn d_left (Set.Icc a 0))
    (hd_right_cont : ContinuousOn d_right (Set.Icc 0 b))
    (hderiv_left : ∀ x ∈ Set.Icc a 0, HasDerivWithinAt y_left (d_left x) (Set.Icc a 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y_right (d_right x) (Set.Icc 0 b) x)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    HasDerivAt (piecewiseIccGlue a b y_left y_right (d_left a) (d_right b)) (d_right x) x := by
  have hd_cont : Continuous (clampedSlopeExt a b d_left d_right) :=
    continuous_clampedSlopeExt ha hb hd_match hd_left_cont hd_right_cont
  rw [piecewiseIccGlue_eq_integral ha hb hmatch hd_match hd_left_cont hd_right_cont
    hderiv_left hderiv_right]
  have hd := (hd_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (y_left 0)
  rwa [clampedSlopeExt_eq_right ha hd_match hx] at hd

/-- **Global $C^1$ Gluing of Matched Interval Profiles**: if $y_{\mathrm{left}}$ on $[a, 0]$ and
$y_{\mathrm{right}}$ on $[0, b]$ ($a < 0 < b$) have continuous within-interval derivatives
$d_{\mathrm{left}}$ and $d_{\mathrm{right}}$ with $y_{\mathrm{left}}(0) = y_{\mathrm{right}}(0)$
and $d_{\mathrm{left}}(0) = d_{\mathrm{right}}(0)$, then their tangential affine extension
`Dynamics.piecewiseIccGlue` is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_piecewise_Icc_glue
    {a b : ℝ} {y_left y_right d_left d_right : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hmatch : y_left 0 = y_right 0) (hd_match : d_left 0 = d_right 0)
    (hd_left_cont : ContinuousOn d_left (Set.Icc a 0))
    (hd_right_cont : ContinuousOn d_right (Set.Icc 0 b))
    (hderiv_left : ∀ x ∈ Set.Icc a 0, HasDerivWithinAt y_left (d_left x) (Set.Icc a 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y_right (d_right x) (Set.Icc 0 b) x) :
    ContDiff ℝ 1 (piecewiseIccGlue a b y_left y_right (d_left a) (d_right b)) := by
  let d_ext := clampedSlopeExt a b d_left d_right
  have hd_cont : Continuous d_ext :=
    continuous_clampedSlopeExt ha hb hd_match hd_left_cont hd_right_cont
  rw [piecewiseIccGlue_eq_integral ha hb hmatch hd_match hd_left_cont hd_right_cont
    hderiv_left hderiv_right]
  have hG_deriv : ∀ x : ℝ,
      HasDerivAt (fun z ↦ y_left 0 + ∫ u in (0 : ℝ)..z, d_ext u) (d_ext x) x := fun x ↦
    (hd_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (y_left 0)
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hG_deriv x).differentiableAt,
    (deriv_eq hG_deriv) ▸ hd_cont⟩

/-! ### Monotone Time Reparametrization Along Positive Horizontal Drift -/

private noncomputable def timeOrderIsoOfPosBounded (v_ext : ℝ → ℝ)
    (hv_cont : Continuous v_ext) (hv_pos : ∀ x : ℝ, 0 < v_ext x)
    {M : ℝ} (hM : 0 < M) (hv_le : ∀ x : ℝ, v_ext x ≤ M) : ℝ ≃o ℝ := by
  let w : ℝ → ℝ := fun x ↦ (v_ext x)⁻¹
  have hw_cont : Continuous w := hv_cont.inv₀ fun x ↦ (hv_pos x).ne'
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ inv_pos.mpr (hv_pos x)
  have hw_ge : ∀ x : ℝ, M⁻¹ ≤ w x := fun x ↦ inv_anti₀ (hv_pos x) (hv_le x)
  let τ : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, w u
  have hτ_deriv : ∀ x : ℝ, HasDerivAt τ (w x) x := fun x ↦
    (hw_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hτ_strict : StrictMono τ :=
    strictMono_of_deriv_pos fun x ↦ (hτ_deriv x).deriv ▸ hw_pos x
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun x ↦ (hτ_deriv x).continuousAt
  have hsub_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ τ u - M⁻¹ * u) (w x - M⁻¹) x := fun x ↦ by
    simpa only [mul_one] using (hτ_deriv x).fun_sub ((hasDerivAt_id' x).const_mul M⁻¹)
  have hsub_mono : Monotone (fun u ↦ τ u - M⁻¹ * u) :=
    monotone_of_deriv_nonneg (fun x ↦ (hsub_deriv x).differentiableAt)
      fun x ↦ (hsub_deriv x).deriv ▸ sub_nonneg.mpr (hw_ge x)
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_surj : Function.Surjective τ := fun t ↦ by
    let c : ℝ := M⁻¹
    have hc : 0 < c := inv_pos.mpr hM
    let x_lo : ℝ := min 0 (t / c)
    let x_hi : ℝ := max 0 (t / c)
    have hlo0 : x_lo ≤ 0 := min_le_left _ _
    have hhi0 : 0 ≤ x_hi := le_max_left _ _
    have h_lo_le : τ x_lo ≤ t := by
      have hm := hsub_mono hlo0
      dsimp only at hm
      rw [hτ0, mul_zero, sub_self] at hm
      have hcx : c * x_lo ≤ t := by
        calc c * x_lo ≤ c * (t / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
          _ = t := mul_div_cancel₀ t hc.ne'
      linarith
    have h_hi_ge : t ≤ τ x_hi := by
      have hm := hsub_mono hhi0
      dsimp only at hm
      rw [hτ0, mul_zero, sub_self] at hm
      have hcx : t ≤ c * x_hi := by
        calc t = c * (t / c) := (mul_div_cancel₀ t hc.ne').symm
          _ ≤ c * x_hi := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (hlo0.trans hhi0) hτ_cont.continuousOn
      ⟨h_lo_le, h_hi_ge⟩
    exact ⟨x, hx⟩
  exact hτ_strict.orderIsoOfSurjective τ hτ_surj

private lemma timeOrderIsoOfPosBounded_zero (v_ext : ℝ → ℝ)
    (hv_cont : Continuous v_ext) (hv_pos : ∀ x : ℝ, 0 < v_ext x)
    {M : ℝ} (hM : 0 < M) (hv_le : ∀ x : ℝ, v_ext x ≤ M) :
    timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le 0 = 0 := by
  change ∫ u in (0 : ℝ)..0, (v_ext u)⁻¹ = 0
  exact intervalIntegral.integral_same

private lemma hasDerivAt_symm_timeOrderIsoOfPosBounded (v_ext : ℝ → ℝ)
    (hv_cont : Continuous v_ext) (hv_pos : ∀ x : ℝ, 0 < v_ext x)
    {M : ℝ} (hM : 0 < M) (hv_le : ∀ x : ℝ, v_ext x ≤ M) (t : ℝ) :
    HasDerivAt (timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le).symm
      (v_ext ((timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le).symm t)) t := by
  let e := timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le
  have hw_cont : Continuous (fun x ↦ (v_ext x)⁻¹) := hv_cont.inv₀ fun x ↦ (hv_pos x).ne'
  have hτ_deriv : HasDerivAt e ((v_ext (e.symm t))⁻¹) (e.symm t) :=
    (hw_cont.integral_hasStrictDerivAt 0 (e.symm t)).hasDerivAt
  have hinv := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hτ_deriv
    (inv_ne_zero (hv_pos (e.symm t)).ne') (Eventually.of_forall e.apply_symm_apply)
  rwa [inv_inv] at hinv

private lemma hasDerivAt_graphCurve_of_mem_Icc
    {F : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {g v_ext : ℝ → ℝ}
    (hv_cont : Continuous v_ext) (hv_pos : ∀ x : ℝ, 0 < v_ext x)
    {M : ℝ} (hM : 0 < M) (hv_le : ∀ x : ℝ, v_ext x ≤ M)
    (hv_eq : ∀ x ∈ Set.Icc a b, v_ext x = (F (x, g x)).1)
    (hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g ((F (x, g x)).2 / (F (x, g x)).1) x)
    {t : ℝ} (ht : (timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le).symm t ∈ Set.Icc a b) :
    let X := (timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le).symm
    HasDerivAt (fun s ↦ (X s, g (X s))) (F (X t, g (X t))) t := by
  intro X
  have hX_d : HasDerivAt X (v_ext (X t)) t :=
    hasDerivAt_symm_timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le t
  have hv_x : v_ext (X t) = (F (X t, g (X t))).1 := hv_eq (X t) ht
  have hF1_ne : (F (X t, g (X t))).1 ≠ 0 := (hv_x ▸ hv_pos (X t)).ne'
  rw [hv_x] at hX_d
  have hg_d : HasDerivAt g ((F (X t, g (X t))).2 / (F (X t, g (X t))).1) (X t) := hg_deriv (X t) ht
  have hgX_d : HasDerivAt (fun s ↦ g (X s)) (F (X t, g (X t))).2 t := by
    have hc := hg_d.comp t hX_d
    rwa [div_mul_cancel₀ _ hF1_ne] at hc
  refine (hX_d.hasFDerivAt.prodMk hgX_d.hasFDerivAt).hasDerivAt.congr_deriv ?_
  exact Prod.ext (by simp) (by simp)

private lemma isLocallyFlowInvariantSet_graph_slice
    {F : ℝ × ℝ → ℝ × ℝ} {a b α β : ℝ} {g v_ext : ℝ → ℝ}
    (hα : a ≤ α) (hβ : β ≤ b)
    (hv_cont : Continuous v_ext) (hv_pos : ∀ x : ℝ, 0 < v_ext x)
    {M : ℝ} (hM : 0 < M) (hv_le : ∀ x : ℝ, v_ext x ≤ M)
    (hv_eq : ∀ x ∈ Set.Icc a b, v_ext x = (F (x, g x)).1)
    (hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g ((F (x, g x)).2 / (F (x, g x)).1) x) :
    IsLocallyFlowInvariantSet F (graphSet g ∩ (Set.Ioo α β ×ˢ Set.univ)) := by
  rw [isLocallyFlowInvariantSet_iff]
  rintro ⟨x₀, y₀⟩ ⟨hy₀, hx₀, -⟩
  rw [mem_graphSet_iff] at hy₀
  let e := timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM hv_le
  let X := e.symm
  let t₀ := e x₀
  have ht₀_α : e α < t₀ := e.lt_iff_lt.mpr hx₀.1
  have ht₀_β : t₀ < e β := e.lt_iff_lt.mpr hx₀.2
  let δ := min (t₀ - e α) (e β - t₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht₀_α) (sub_pos.mpr ht₀_β)
  refine ⟨δ, hδ, fun s ↦ (X (t₀ + s), g (X (t₀ + s))), ?_, fun s hs ↦ ?_⟩
  · have hX0 : X (t₀ + 0) = x₀ := by simp [X, t₀]
    ext
    · exact hX0
    · exact (congrArg g hX0).trans hy₀.symm
  · have hts_α : e α < t₀ + s := by linarith [min_le_left (t₀ - e α) (e β - t₀), hs.1]
    have hts_β : t₀ + s < e β := by linarith [min_le_right (t₀ - e α) (e β - t₀), hs.2]
    have hXs_Ioo : X (t₀ + s) ∈ Set.Ioo α β :=
      ⟨e.lt_symm_apply.mpr hts_α, e.symm_apply_lt.mpr hts_β⟩
    have hXs_Icc : X (t₀ + s) ∈ Set.Icc a b :=
      ⟨hα.trans hXs_Ioo.1.le, hXs_Ioo.2.le.trans hβ⟩
    have hd_main := hasDerivAt_graphCurve_of_mem_Icc hv_cont hv_pos hM hv_le hv_eq hg_deriv hXs_Icc
    have hshift : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    have hd_comp : HasDerivAt (fun u ↦ (X (t₀ + u), g (X (t₀ + u))))
        (F (X (t₀ + s), g (X (t₀ + s)))) s := by
      simpa only [Function.comp_def, one_smul] using hd_main.scomp s hshift
    exact ⟨hd_comp, mem_graphSet_iff.mpr rfl, hXs_Ioo, trivial⟩

/-! ### Primary Slow-Manifold and Crossing-Trajectory Theorem -/

/-- **Slow-Manifold Construction and Fold-Crossing Trajectory from Matched Graphs**: given a planar
vector field $F \colon \mathbb{R}^2 \to \mathbb{R}^2$, radii $0 < \rho < \rho'$, scale
$\varepsilon > 0$, and matched left/right solutions $y_{\mathrm{left}}$ on $[-\rho', 0]$ and
$y_{\mathrm{right}}$ on $[0, \rho']$ of $y'(x) = F_2(x, y(x)) / F_1(x, y(x))$ with $F_1 > 0$ and
$|y_{\mathrm{left}}(0)| \le C \varepsilon$, there exist $1$-dimensional $C^1$ locally flow-invariant
slow submanifolds $S_a \subseteq \{p_1 < 0\}$ and $S_r \subseteq \{p_1 > 0\}$ and an integral curve
$\gamma$ crossing $x = 0$ from $[-\rho, -\rho/2]$ on $S_a$ to $[\rho/2, \rho]$ on $S_r$. -/
theorem exists_slowManifolds_and_crossing_of_matched_graphs
    (F : ℝ × ℝ → ℝ × ℝ) {ρ ρ' C ε : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < ρ') (hε : 0 < ε)
    {y_left y_right : ℝ → ℝ}
    (hmatch : y_left 0 = y_right 0)
    (hy0 : |y_left 0| ≤ C * ε)
    (hF_left_cont : ContinuousOn (fun x ↦ F (x, y_left x)) (Set.Icc (-ρ') 0))
    (hF_right_cont : ContinuousOn (fun x ↦ F (x, y_right x)) (Set.Icc 0 ρ'))
    (hF1_left_pos : ∀ x ∈ Set.Icc (-ρ') 0, 0 < (F (x, y_left x)).1)
    (hF1_right_pos : ∀ x ∈ Set.Icc 0 ρ', 0 < (F (x, y_right x)).1)
    (hderiv_left : ∀ x ∈ Set.Icc (-ρ') 0,
      HasDerivWithinAt y_left ((F (x, y_left x)).2 / (F (x, y_left x)).1) (Set.Icc (-ρ') 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 ρ',
      HasDerivWithinAt y_right ((F (x, y_right x)).2 / (F (x, y_right x)).1) (Set.Icc 0 ρ') x) :
    ∃ S_a S_r : Set (ℝ × ℝ), (∀ p ∈ S_a, p.1 < 0) ∧ (∀ p ∈ S_r, 0 < p.1) ∧
      IsCkSubmanifold 1 Set.univ S_a 1 ∧ IsLocallyFlowInvariantSet F S_a ∧
      IsCkSubmanifold 1 Set.univ S_r 1 ∧ IsLocallyFlowInvariantSet F S_r ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ t_a < (0 : ℝ), ∃ t_r > (0 : ℝ),
        (∀ t ∈ Set.Icc t_a t_r, HasDerivAt γ (F (γ t)) t) ∧
        γ t_a ∈ S_a ∧ (γ t_a).1 ∈ Set.Icc (-ρ) (-ρ / 2) ∧ (γ 0).1 = 0 ∧ |(γ 0).2| ≤ C * ε ∧
        γ t_r ∈ S_r ∧ (γ t_r).1 ∈ Set.Icc (ρ / 2) ρ := by
  have hρ'_pos : 0 < ρ' := hρ.trans hρ'
  have hneg_ρ' : -ρ' < 0 := neg_lt_zero.mpr hρ'_pos
  let d_left : ℝ → ℝ := fun x ↦ (F (x, y_left x)).2 / (F (x, y_left x)).1
  let d_right : ℝ → ℝ := fun x ↦ (F (x, y_right x)).2 / (F (x, y_right x)).1
  have hd_match : d_left 0 = d_right 0 := by simp only [d_left, d_right, hmatch]
  have hd_left_cont : ContinuousOn d_left (Set.Icc (-ρ') 0) :=
    (continuous_snd.comp_continuousOn hF_left_cont).div
      (continuous_fst.comp_continuousOn hF_left_cont) fun x hx ↦ (hF1_left_pos x hx).ne'
  have hd_right_cont : ContinuousOn d_right (Set.Icc 0 ρ') :=
    (continuous_snd.comp_continuousOn hF_right_cont).div
      (continuous_fst.comp_continuousOn hF_right_cont) fun x hx ↦ (hF1_right_pos x hx).ne'
  let g : ℝ → ℝ := piecewiseIccGlue (-ρ') ρ' y_left y_right (d_left (-ρ')) (d_right ρ')
  have hg_cd : ContDiff ℝ 1 g :=
    contDiff_one_piecewise_Icc_glue hneg_ρ' hρ'_pos hmatch hd_match
      hd_left_cont hd_right_cont hderiv_left hderiv_right
  have hg_deriv : ∀ x ∈ Set.Icc (-ρ') ρ', HasDerivAt g ((F (x, g x)).2 / (F (x, g x)).1) x := by
    intro x hx
    by_cases hx0 : x ≤ 0
    · have hxl : x ∈ Set.Icc (-ρ') 0 := ⟨hx.1, hx0⟩
      have hgx : g x = y_left x := piecewiseIccGlue_eq_of_mem_Icc_left hxl
      rw [hgx]
      exact hasDerivAt_piecewiseIccGlue_of_mem_Icc_left hneg_ρ' hρ'_pos hmatch hd_match
        hd_left_cont hd_right_cont hderiv_left hderiv_right hxl
    · have hxr : x ∈ Set.Icc 0 ρ' := ⟨(not_le.mp hx0).le, hx.2⟩
      have hgx : g x = y_right x := piecewiseIccGlue_eq_of_mem_Icc_right hneg_ρ' hmatch hxr
      rw [hgx]
      exact hasDerivAt_piecewiseIccGlue_of_mem_Icc_right hneg_ρ' hρ'_pos hmatch hd_match
        hd_left_cont hd_right_cont hderiv_left hderiv_right hxr
  let v_left : ℝ → ℝ := fun x ↦ (F (x, y_left x)).1
  let v_right : ℝ → ℝ := fun x ↦ (F (x, y_right x)).1
  have hv_match : v_left 0 = v_right 0 := by simp only [v_left, v_right, hmatch]
  let v_ext : ℝ → ℝ := clampedSlopeExt (-ρ') ρ' v_left v_right
  have hv_cont : Continuous v_ext :=
    continuous_clampedSlopeExt hneg_ρ' hρ'_pos hv_match
      (continuous_fst.comp_continuousOn hF_left_cont)
      (continuous_fst.comp_continuousOn hF_right_cont)
  have hv_eq : ∀ x ∈ Set.Icc (-ρ') ρ', v_ext x = (F (x, g x)).1 := fun x hx ↦ by
    dsimp only [v_ext, g]
    by_cases hx0 : x ≤ 0
    · have hxl : x ∈ Set.Icc (-ρ') 0 := ⟨hx.1, hx0⟩
      rw [clampedSlopeExt_eq_left v_left v_right hxl,
        piecewiseIccGlue_eq_of_mem_Icc_left (s_left := d_left (-ρ')) (s_right := d_right ρ') hxl]
    · have hxr : x ∈ Set.Icc 0 ρ' := ⟨(not_le.mp hx0).le, hx.2⟩
      rw [clampedSlopeExt_eq_right hneg_ρ' hv_match hxr,
        piecewiseIccGlue_eq_of_mem_Icc_right (s_left := d_left (-ρ')) (s_right := d_right ρ')
          hneg_ρ' hmatch hxr]
  have hv_pos : ∀ x : ℝ, 0 < v_ext x := fun x ↦ by
    dsimp only [v_ext, clampedSlopeExt]
    split_ifs with hx0
    · exact hF1_left_pos _ ⟨le_max_left _ _, max_le hneg_ρ'.le (min_le_left _ _)⟩
    · exact hF1_right_pos _ ⟨le_max_left _ _, max_le hρ'_pos.le (min_le_left _ _)⟩
  have hIcc_ne : (Set.Icc (-ρ') ρ').Nonempty := ⟨0, hneg_ρ'.le, hρ'_pos.le⟩
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hv_cont.continuousOn
  have hM_pos : 0 < v_ext x_max := hv_pos x_max
  have hv_le : ∀ x : ℝ, v_ext x ≤ v_ext x_max := fun x ↦ by
    by_cases hx0 : x ≤ 0
    · let u := max (-ρ') (min 0 x)
      have hu_left : u ∈ Set.Icc (-ρ') 0 := ⟨le_max_left _ _, max_le hneg_ρ'.le (min_le_left _ _)⟩
      have hv_u : v_ext x = v_ext u := by
        simp only [v_ext, clampedSlopeExt, u, hx0, hu_left.2, ↓reduceIte,
          min_eq_right hu_left.2, max_eq_right hu_left.1]
      rw [hv_u]
      exact hx_max ⟨hu_left.1, hu_left.2.trans hρ'_pos.le⟩
    · let u := max 0 (min ρ' x)
      have hu_right : u ∈ Set.Icc 0 ρ' := ⟨le_max_left _ _, max_le hρ'_pos.le (min_le_left _ _)⟩
      have hv_u : v_ext x = v_ext u := by
        have hcr := clampedSlopeExt_eq_right (b := ρ') hneg_ρ' hv_match hu_right
        simp only [v_ext, clampedSlopeExt, u, hx0, ↓reduceIte] at hcr ⊢
        exact hcr.symm
      rw [hv_u]
      exact hx_max ⟨hneg_ρ'.le.trans hu_right.1, hu_right.2⟩
  let e := timeOrderIsoOfPosBounded v_ext hv_cont hv_pos hM_pos hv_le
  have he0 : e 0 = 0 := timeOrderIsoOfPosBounded_zero v_ext hv_cont hv_pos hM_pos hv_le
  let X := e.symm
  let γ : ℝ → ℝ × ℝ := fun t ↦ (X t, g (X t))
  let S_a : Set (ℝ × ℝ) := graphSet g ∩ (Set.Ioo (-ρ') 0 ×ˢ Set.univ)
  let S_r : Set (ℝ × ℝ) := graphSet g ∩ (Set.Ioo 0 ρ' ×ˢ Set.univ)
  have hgraph_sub : IsCkSubmanifold 1 Set.univ (graphSet g) 1 :=
    Module.finrank_self ℝ ▸ isCkSubmanifold_graphSet le_rfl hg_cd
  let t_a : ℝ := e (-3 * ρ / 4)
  let t_r : ℝ := e (3 * ρ / 4)
  have hta_neg : t_a < 0 := he0 ▸ e.lt_iff_lt.mpr (by linarith)
  have htr_pos : 0 < t_r := he0 ▸ e.lt_iff_lt.mpr (by linarith)
  have hX_ta : X t_a = -3 * ρ / 4 := e.symm_apply_apply _
  have hX_tr : X t_r = 3 * ρ / 4 := e.symm_apply_apply _
  have hX_0 : X 0 = 0 := (congrArg e.symm he0).symm.trans (e.symm_apply_apply 0)
  refine ⟨S_a, S_r, fun _ hp ↦ hp.2.1.2, fun _ hp ↦ hp.2.1.1,
    hgraph_sub.inter_open (isOpen_Ioo.prod isOpen_univ),
    isLocallyFlowInvariantSet_graph_slice le_rfl hρ'_pos.le hv_cont hv_pos hM_pos hv_le hv_eq
      hg_deriv,
    hgraph_sub.inter_open (isOpen_Ioo.prod isOpen_univ),
    isLocallyFlowInvariantSet_graph_slice hneg_ρ'.le le_rfl hv_cont hv_pos hM_pos hv_le hv_eq
      hg_deriv,
    γ, t_a, hta_neg, t_r, htr_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hXt_a : -3 * ρ / 4 ≤ X t := e.le_symm_apply.mpr ht.1
    have hXt_r : X t ≤ 3 * ρ / 4 := e.symm_apply_le.mpr ht.2
    have hXt_mem : X t ∈ Set.Icc (-ρ') ρ' := ⟨by linarith, by linarith⟩
    exact hasDerivAt_graphCurve_of_mem_Icc hv_cont hv_pos hM_pos hv_le hv_eq hg_deriv hXt_mem
  · have hta_Ioo : X t_a ∈ Set.Ioo (-ρ') 0 := ⟨by linarith, by linarith⟩
    exact ⟨mem_graphSet_iff.mpr rfl, hta_Ioo, trivial⟩
  · change X t_a ∈ Set.Icc (-ρ) (-ρ / 2)
    exact ⟨by linarith, by linarith⟩
  · exact hX_0
  · have hg0 : (γ 0).2 = y_left 0 := by
      change g (X 0) = y_left 0
      rw [hX_0]
      exact piecewiseIccGlue_eq_of_mem_Icc_left ⟨hneg_ρ'.le, le_rfl⟩
    calc |(γ 0).2| = |y_left 0| := congrArg abs hg0
      _ ≤ C * ε := hy0
      _ = C * ε / ε * ε := (div_mul_cancel₀ (C * ε) hε.ne').symm
      _ = C * ε := div_mul_cancel₀ (C * ε) hε.ne'
  · have htr_Ioo : X t_r ∈ Set.Ioo 0 ρ' := ⟨by linarith, by linarith⟩
    exact ⟨mem_graphSet_iff.mpr rfl, htr_Ioo, trivial⟩
  · change X t_r ∈ Set.Icc (ρ / 2) ρ
    exact ⟨by linarith, by linarith⟩

/-! ### Reflected Right-to-Left Crossing Corollary and Standard-Axiom Witnesses -/

private noncomputable def reflectFstEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ) |>.prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ) |>.prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun ⟨x, y⟩ ↦ by simp) (fun ⟨x, y⟩ ↦ by simp)

private lemma isCkSubmanifold_image_reflectFst {S : Set (ℝ × ℝ)}
    (hS : IsCkSubmanifold 1 Set.univ S 1) :
    IsCkSubmanifold 1 Set.univ (reflectFstEquiv '' S) 1 := by
  refine ⟨le_rfl, subset_univ _, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c⟩ := hS.2.2 p hp
  refine ⟨{
    U := c.U
    W := reflectFstEquiv '' c.W
    φ := reflectFstEquiv ∘ c.φ
    ψ := c.ψ ∘ reflectFstEquiv.symm
    isOpen_U := c.isOpen_U
    zero_mem_U := c.zero_mem_U
    isOpen_W := reflectFstEquiv.toHomeomorph.isOpenMap c.W c.isOpen_W
    center_mem_W := mem_image_of_mem reflectFstEquiv c.center_mem_W
    W_subset := subset_univ _
    contDiffOn_φ := reflectFstEquiv.contDiff.comp_contDiffOn c.contDiffOn_φ
    φ_zero := by simp only [Function.comp_apply, c.φ_zero]
    contDiffOn_ψ := c.contDiffOn_ψ.comp reflectFstEquiv.symm.contDiff.contDiffOn fun z hz ↦ by
      rcases hz with ⟨w, hw, rfl⟩
      simpa using hw
    ψ_center := by
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, c.ψ_center]
    image_φ := by
      rw [image_comp, c.image_φ, Set.image_inter reflectFstEquiv.injective]
    left_inv := fun u hu ↦ by
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, c.left_inv u hu]
    right_inv := fun z hz ↦ by
      rw [← Set.image_inter reflectFstEquiv.injective] at hz
      rcases hz with ⟨w, hw, rfl⟩
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, c.right_inv w hw] }⟩

/-- **Right-to-Left Slow-Manifold Crossing Under Negative Horizontal Drift**: when $F_1 < 0$ on
matched left and right graph solutions over $[-\rho', 0]$ and $[0, \rho']$, reflecting the fast
horizontal coordinate produces slow submanifolds $S_a \subseteq \{p_1 > 0\}$ and
$S_r \subseteq \{p_1 < 0\}$ connected right-to-left across $x = 0$ from $[\rho/2, \rho]$ to
$[-\rho, -\rho/2]$. -/
theorem exists_slowManifolds_and_rightToLeft_crossing_of_matched_graphs
    (F : ℝ × ℝ → ℝ × ℝ) {ρ ρ' C ε : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < ρ') (hε : 0 < ε)
    {y_left y_right : ℝ → ℝ}
    (hmatch : y_left 0 = y_right 0)
    (hy0 : |y_right 0| ≤ C * ε)
    (hF_left_cont : ContinuousOn (fun x ↦ F (x, y_left x)) (Set.Icc (-ρ') 0))
    (hF_right_cont : ContinuousOn (fun x ↦ F (x, y_right x)) (Set.Icc 0 ρ'))
    (hF1_left_neg : ∀ x ∈ Set.Icc (-ρ') 0, (F (x, y_left x)).1 < 0)
    (hF1_right_neg : ∀ x ∈ Set.Icc 0 ρ', (F (x, y_right x)).1 < 0)
    (hderiv_left : ∀ x ∈ Set.Icc (-ρ') 0,
      HasDerivWithinAt y_left ((F (x, y_left x)).2 / (F (x, y_left x)).1) (Set.Icc (-ρ') 0) x)
    (hderiv_right : ∀ x ∈ Set.Icc 0 ρ',
      HasDerivWithinAt y_right ((F (x, y_right x)).2 / (F (x, y_right x)).1) (Set.Icc 0 ρ') x) :
    ∃ S_a S_r : Set (ℝ × ℝ), (∀ p ∈ S_a, 0 < p.1) ∧ (∀ p ∈ S_r, p.1 < 0) ∧
      IsCkSubmanifold 1 Set.univ S_a 1 ∧ IsLocallyFlowInvariantSet F S_a ∧
      IsCkSubmanifold 1 Set.univ S_r 1 ∧ IsLocallyFlowInvariantSet F S_r ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ t_a < (0 : ℝ), ∃ t_r > (0 : ℝ),
        (∀ t ∈ Set.Icc t_a t_r, HasDerivAt γ (F (γ t)) t) ∧
        γ t_a ∈ S_a ∧ (γ t_a).1 ∈ Set.Icc (ρ / 2) ρ ∧ (γ 0).1 = 0 ∧ |(γ 0).2| ≤ C * ε ∧
        γ t_r ∈ S_r ∧ (γ t_r).1 ∈ Set.Icc (-ρ) (-ρ / 2) := by
  let L := reflectFstEquiv
  let F' : ℝ × ℝ → ℝ × ℝ := fun p ↦ L (F (L p))
  let yl : ℝ → ℝ := fun x ↦ y_right (-x)
  let yr : ℝ → ℝ := fun x ↦ y_left (-x)
  have hL_apply : ∀ p : ℝ × ℝ, L p = (-p.1, p.2) := fun _ ↦ rfl
  have hL_inv : ∀ p : ℝ × ℝ, L (L p) = p := fun ⟨x, y⟩ ↦ by simp [hL_apply]
  have hmatch' : yl 0 = yr 0 := by simp [yl, yr, hmatch]
  have hy0' : |yl 0| ≤ C * ε := by simpa [yl] using hy0
  have hneg_Icc_l : ∀ x ∈ Set.Icc (-ρ') 0, -x ∈ Set.Icc 0 ρ' := fun x hx ↦
    ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩
  have hneg_Icc_r : ∀ x ∈ Set.Icc 0 ρ', -x ∈ Set.Icc (-ρ') 0 := fun x hx ↦
    ⟨neg_le_neg hx.2, neg_nonpos.mpr hx.1⟩
  have hFl_cont : ContinuousOn (fun x ↦ F' (x, yl x)) (Set.Icc (-ρ') 0) :=
    L.continuous.comp_continuousOn (hF_right_cont.comp continuousOn_neg hneg_Icc_l)
  have hFr_cont : ContinuousOn (fun x ↦ F' (x, yr x)) (Set.Icc 0 ρ') :=
    L.continuous.comp_continuousOn (hF_left_cont.comp continuousOn_neg hneg_Icc_r)
  have hF1l_pos : ∀ x ∈ Set.Icc (-ρ') 0, 0 < (F' (x, yl x)).1 := fun x hx ↦
    neg_pos.mpr (hF1_right_neg (-x) (hneg_Icc_l x hx))
  have hF1r_pos : ∀ x ∈ Set.Icc 0 ρ', 0 < (F' (x, yr x)).1 := fun x hx ↦
    neg_pos.mpr (hF1_left_neg (-x) (hneg_Icc_r x hx))
  have hdl : ∀ x ∈ Set.Icc (-ρ') 0,
      HasDerivWithinAt yl ((F' (x, yl x)).2 / (F' (x, yl x)).1) (Set.Icc (-ρ') 0) x := by
    intro x hx
    have hd := (hderiv_right (-x) (hneg_Icc_l x hx)).scomp x
      (hasDerivAt_neg x).hasDerivWithinAt hneg_Icc_l
    simpa only [Function.comp_def, smul_eq_mul, neg_one_mul, F', yl, hL_apply, div_neg] using hd
  have hdr : ∀ x ∈ Set.Icc 0 ρ',
      HasDerivWithinAt yr ((F' (x, yr x)).2 / (F' (x, yr x)).1) (Set.Icc 0 ρ') x := by
    intro x hx
    have hd := (hderiv_left (-x) (hneg_Icc_r x hx)).scomp x
      (hasDerivAt_neg x).hasDerivWithinAt hneg_Icc_r
    simpa only [Function.comp_def, smul_eq_mul, neg_one_mul, F', yr, hL_apply, div_neg] using hd
  obtain ⟨S_a', S_r', hSa'_neg, hSr'_pos, hSa'_sub, hSa'_inv, hSr'_sub, hSr'_inv,
    γ', t_a, hta, t_r, htr, hγ'_d, hγ'a_mem, hγ'a_x, hγ'0_x, hγ'0_y, hγ'r_mem, hγ'r_x⟩ :=
      exists_slowManifolds_and_crossing_of_matched_graphs F' hρ hρ' hε hmatch' hy0'
        hFl_cont hFr_cont hF1l_pos hF1r_pos hdl hdr
  have hinv_map : ∀ {S : Set (ℝ × ℝ)}, IsLocallyFlowInvariantSet F' S →
      IsLocallyFlowInvariantSet F (L '' S) := by
    intro S hinv z hz
    rcases hz with ⟨p, hp, rfl⟩
    rw [isLocallyFlowInvariantSet_iff] at hinv
    obtain ⟨δ, hδ, η, hη0, hη⟩ := hinv p hp
    refine ⟨δ, hδ, fun s ↦ L (η s), congrArg L hη0,
      fun s hs ↦ ⟨?_, mem_image_of_mem L (hη s hs).2⟩⟩
    have hc := (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hη s hs).1
    dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, F'] at hc
    rw [hL_inv] at hc
    exact hc
  refine ⟨L '' S_a', L '' S_r', ?_, ?_,
    isCkSubmanifold_image_reflectFst hSa'_sub, hinv_map hSa'_inv,
    isCkSubmanifold_image_reflectFst hSr'_sub, hinv_map hSr'_inv,
    fun t ↦ L (γ' t), t_a, hta, t_r, htr, ?_, mem_image_of_mem L hγ'a_mem, ?_, ?_, ?_,
    mem_image_of_mem L hγ'r_mem, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact neg_pos.mpr (hSa'_neg p hp)
  · rintro _ ⟨p, hp, rfl⟩
    exact neg_lt_zero.mpr (hSr'_pos p hp)
  · intro t ht
    have hc := (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ'_d t ht)
    dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, F'] at hc
    rw [hL_inv] at hc
    exact hc
  · change -(γ' t_a).1 ∈ Set.Icc (ρ / 2) ρ
    exact ⟨by linarith [hγ'a_x.2], by linarith [hγ'a_x.1]⟩
  · simp [hL_apply, hγ'0_x]
  · simpa [hL_apply] using hγ'0_y
  · change -(γ' t_r).1 ∈ Set.Icc (-ρ) (-ρ / 2)
    exact ⟨by linarith [hγ'r_x.2], by linarith [hγ'r_x.1]⟩

/-- **Concrete Constant-Horizontal-Drift Witness**: for any positive drift $v_0 > 0$, curvature
$k \in \mathbb{R}$, radius $\rho > 0$, and scale $\varepsilon > 0$, the planar field
$F(x, y) = (v_0, 2 v_0 k x)$ with matched parabolic graph $y(x) = k x^2 - \varepsilon / 2$
satisfies `Dynamics.exists_slowManifolds_and_crossing_of_matched_graphs` at
$(\rho, 1, \varepsilon)$. -/
theorem exists_slowManifolds_and_crossing_constDrift_witness
    {v₀ k ρ ε : ℝ} (hv₀ : 0 < v₀) (hρ : 0 < ρ) (hε : 0 < ε) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (v₀, 2 * v₀ * k * p.1)
    ∃ S_a S_r : Set (ℝ × ℝ), (∀ p ∈ S_a, p.1 < 0) ∧ (∀ p ∈ S_r, 0 < p.1) ∧
      IsCkSubmanifold 1 Set.univ S_a 1 ∧ IsLocallyFlowInvariantSet F S_a ∧
      IsCkSubmanifold 1 Set.univ S_r 1 ∧ IsLocallyFlowInvariantSet F S_r ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ t_a < (0 : ℝ), ∃ t_r > (0 : ℝ),
        (∀ t ∈ Set.Icc t_a t_r, HasDerivAt γ (F (γ t)) t) ∧
        γ t_a ∈ S_a ∧ (γ t_a).1 ∈ Set.Icc (-ρ) (-ρ / 2) ∧ (γ 0).1 = 0 ∧ |(γ 0).2| ≤ 1 * ε ∧
        γ t_r ∈ S_r ∧ (γ t_r).1 ∈ Set.Icc (ρ / 2) ρ := by
  intro F
  let y_par : ℝ → ℝ := fun x ↦ k * (x * x) - ε / 2
  have hy_deriv : ∀ x : ℝ, HasDerivAt y_par ((F (x, y_par x)).2 / (F (x, y_par x)).1) x := by
    intro x
    have hmul : HasDerivAt (fun u : ℝ ↦ u * u) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hd : HasDerivAt y_par (k * (1 * x + x * 1)) x :=
      (hmul.const_mul k).sub_const (ε / 2)
    refine hd.congr_deriv ?_
    dsimp only [F]
    field_simp [hv₀.ne']
    ring
  have hF_cont : Continuous (fun x : ℝ ↦ F (x, y_par x)) :=
    continuous_const.prodMk (continuous_const.mul continuous_id)
  have hy0 : |y_par 0| ≤ 1 * ε := by
    dsimp only [y_par]
    rw [mul_zero, mul_zero, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  exact exists_slowManifolds_and_crossing_of_matched_graphs F hρ (lt_two_mul_self hρ) hε rfl hy0
    hF_cont.continuousOn hF_cont.continuousOn (fun _ _ ↦ hv₀) (fun _ _ ↦ hv₀)
    (fun x _ ↦ (hy_deriv x).hasDerivWithinAt) (fun x _ ↦ (hy_deriv x).hasDerivWithinAt)

/-- **Sharpness of Positive Horizontal Drift Under $F_1 \le 0$**: if $F_1(p) \le 0$ everywhere on
$\mathbb{R}^2$ and $\rho > 0$, no solution curve $\gamma$ of $\gamma' = F(\gamma)$ on $[t_a, t_r]$
($t_a < 0 < t_r$) can satisfy $\gamma_1(t_a) \in [-\rho, -\rho/2]$ and $\gamma_1(0) = 0$. -/
theorem not_exists_crossing_of_fst_nonpos
    {F : ℝ × ℝ → ℝ × ℝ} {ρ C ε : ℝ} (hρ : 0 < ρ) (hF1 : ∀ p : ℝ × ℝ, (F p).1 ≤ 0) :
    ¬ ∃ S_a S_r : Set (ℝ × ℝ), (∀ p ∈ S_a, p.1 < 0) ∧ (∀ p ∈ S_r, 0 < p.1) ∧
      IsCkSubmanifold 1 Set.univ S_a 1 ∧ IsLocallyFlowInvariantSet F S_a ∧
      IsCkSubmanifold 1 Set.univ S_r 1 ∧ IsLocallyFlowInvariantSet F S_r ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ t_a < (0 : ℝ), ∃ t_r > (0 : ℝ),
        (∀ t ∈ Set.Icc t_a t_r, HasDerivAt γ (F (γ t)) t) ∧
        γ t_a ∈ S_a ∧ (γ t_a).1 ∈ Set.Icc (-ρ) (-ρ / 2) ∧ (γ 0).1 = 0 ∧ |(γ 0).2| ≤ C * ε ∧
        γ t_r ∈ S_r ∧ (γ t_r).1 ∈ Set.Icc (ρ / 2) ρ := by
  rintro ⟨_, _, -, -, -, -, -, -, γ, t_a, hta, t_r, htr, hγ_d, -, hγa_x, hγ0_x, -, -, -⟩
  let x_fn : ℝ → ℝ := fun t ↦ (γ t).1
  have hx_d : ∀ t ∈ Set.Icc t_a 0, HasDerivAt x_fn (F (γ t)).1 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_d t ⟨ht.1, ht.2.trans htr.le⟩)
  have hx_cont : ContinuousOn x_fn (Set.Icc t_a 0) := fun t ht ↦
    (hx_d t ht).continuousAt.continuousWithinAt
  have hx_anti : AntitoneOn x_fn (Set.Icc t_a 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t_a 0) hx_cont
      (fun t ht ↦ (hx_d t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ hF1 (γ t))
  have hge : x_fn 0 ≤ x_fn t_a := hx_anti ⟨le_rfl, hta.le⟩ ⟨hta.le, le_rfl⟩ hta.le
  dsimp only [x_fn] at hge
  linarith [hγ0_x, hγa_x.2]

/-- **Sharpness Witness for the Purely Vertical Field $F = (0, 1)$**: dropping positivity of the
horizontal drift $F_1$ falsifies the crossing conclusion of
`Dynamics.exists_slowManifolds_and_crossing_of_matched_graphs` for $F(x, y) = (0, 1)$ and every
$\rho > 0$. -/
theorem not_exists_slowManifolds_and_crossing_verticalField
    {ρ C ε : ℝ} (hρ : 0 < ρ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
    ¬ ∃ S_a S_r : Set (ℝ × ℝ), (∀ p ∈ S_a, p.1 < 0) ∧ (∀ p ∈ S_r, 0 < p.1) ∧
      IsCkSubmanifold 1 Set.univ S_a 1 ∧ IsLocallyFlowInvariantSet F S_a ∧
      IsCkSubmanifold 1 Set.univ S_r 1 ∧ IsLocallyFlowInvariantSet F S_r ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ t_a < (0 : ℝ), ∃ t_r > (0 : ℝ),
        (∀ t ∈ Set.Icc t_a t_r, HasDerivAt γ (F (γ t)) t) ∧
        γ t_a ∈ S_a ∧ (γ t_a).1 ∈ Set.Icc (-ρ) (-ρ / 2) ∧ (γ 0).1 = 0 ∧ |(γ 0).2| ≤ C * ε ∧
        γ t_r ∈ S_r ∧ (γ t_r).1 ∈ Set.Icc (ρ / 2) ρ :=
  not_exists_crossing_of_fst_nonpos hρ fun _ ↦ le_rfl

end Dynamics
