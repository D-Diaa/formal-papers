/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.Metric.GromovHausdorff.PointedMeasured
public import PaperLib.Geometry.Riemannian.WeightedBishopGromov.VolumeComparison
public import PaperLib.MeasureTheory.OptimalTransport.HeatKernel
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureCondition
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.Isomorphism
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.WeightedLine
public import PaperLib.MeasureTheory.OptimalTransport.NegativeCurvatureDimension
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Topology.MetricSpace.PointedGromovHausdorff
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.MeasureTheory.Function.CheegerEnergy.Sobolev
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Finite

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Bakry–Émery Comparison and Reduced Riemannian Curvature–Dimension Theory

Develops the reduced finite-dimensional Riemannian curvature–dimension condition `RCD*(K, N)`,
the Bacher–Sturm distortion comparison `σ_{K,N}^{(t)}(θ) ≤ τ_{K,N}^{(t)}(θ)` yielding
`CD(K, N) → CD*(K, N)` and `RCD(K, N) → RCD*(K, N)` on full-support metric-measure spaces,
metric-measure isomorphism transport across all `CD`/`RCD` conditions, Bakry–Émery $\Gamma_2$
and Bishop–Gromov bridges (`IsBakryEmeryLowerBound`), `SobolevH1`–Cheeger energy compatibility,
pointed measured Gromov–Hausdorff links, and concrete witnesses.

## Main declarations

- `IsRCDStar`, `IsRCDStar.mono`, `IsRCDStar.dist_le`: `RCD*(K, N)` API & Bonnet–Myers bounds.
- `distortionSigma_le_distortionTau`, `isRCDStar_of_isRCD`,
  `curvatureDimension_to_reducedCurvatureDimension_of_support_eq_univ`: Bacher–Sturm `CD → CD*`.
- `isInfinitesimallyHilbertian_of_iso`, `curvatureDimension_of_iso`, `isRCD_of_iso`,
  `isRCDStar_of_iso`: `MetricMeasureIso` transport across `CD` and `RCD` conditions.
- `bilinearCarreDuChamp_weightedLaplacian`, `bakryEmeryGamma2`, `IsBakryEmeryLowerBound`:
  Bakry–Émery $\Gamma_2$ criterion and weighted Bishop–Gromov volume comparison.
- `localLipschitzConstant_le_enorm_mgradient`, `two_mul_cheegerEnergy_toLp_le_dirichletForm`,
  `toCheegerSobolevSpace`: `SobolevH1`–Cheeger energy compatibility and embedding.
- `pointedGHDist_eq_zero_of_metricMeasureIso`, `pairDiracMetricMeasure_not_isRCDStar`,
  `bakryEmeryRicci_euclidean_quadratic`, `weightedLineMetricMeasure_zero_zero_splits_and_negCD`:
  pointed MGH bridges and concrete witnesses.

## Source correspondence

- Standard synthetic and smooth Bakry–Émery comparison theory (Bacher–Sturm 2010; Bakry–Émery
  1985; Ambrosio–Gigli–Savaré 2014; Qian 1997):
  - `\label{bakry-emery-rcd:rcd-star}`: `PaperLib.BakryEmeryRCD.IsRCDStar` and its API.
  - `\label{bakry-emery-rcd:bacher-sturm}`: Bacher–Sturm distortion comparison and `CD → CD*`.
  - `\label{bakry-emery-rcd:iso-transport}`: `MetricMeasureIso` invariance theorems.
  - `\label{bakry-emery-rcd:gamma2-bishop-gromov}`: Bakry–Émery $\Gamma_2$ and Bishop–Gromov.
  - `\label{bakry-emery-rcd:sobolev-cheeger}`: `SobolevH1`–Cheeger energy compatibility.
  - `\label{bakry-emery-rcd:pmgh-witnesses}`: pointed MGH bridges and concrete witnesses.
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric ProbabilityTheory Set
open PaperLib.MeasureTheory.OptimalTransport TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.BakryEmeryRCD

/-! ### 1. Reduced Riemannian Curvature–Dimension Condition `RCD*(K, N)` -/

section RCDStar

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- The **reduced finite-dimensional Riemannian curvature–dimension condition** `RCD*(K, N)`:
the reduced curvature–dimension condition `CD*(K, N)` together with infinitesimal Hilbertianity. -/
def IsRCDStar (M : MetricMeasureSpace X) (K N : ℝ) : Prop :=
  M.ReducedCurvatureDimension K N ∧ IsInfinitesimallyHilbertian M

/-- Definitional unfolding of `PaperLib.BakryEmeryRCD.IsRCDStar`. -/
theorem isRCDStar_def (M : MetricMeasureSpace X) (K N : ℝ) :
    IsRCDStar M K N ↔ M.ReducedCurvatureDimension K N ∧ IsInfinitesimallyHilbertian M := Iff.rfl

/-- Characterization of `PaperLib.BakryEmeryRCD.IsRCDStar`. -/
@[simp]
theorem isRCDStar_iff {M : MetricMeasureSpace X} {K N : ℝ} :
    IsRCDStar M K N ↔ M.ReducedCurvatureDimension K N ∧ IsInfinitesimallyHilbertian M := Iff.rfl

/-- `RCD*(K, N)` implies `CD*(K, N)`. -/
theorem IsRCDStar.reducedCurvatureDimension {M : MetricMeasureSpace X} {K N : ℝ}
    (h : IsRCDStar M K N) : M.ReducedCurvatureDimension K N := h.1

/-- `RCD*(K, N)` implies infinitesimal Hilbertianity. -/
theorem IsRCDStar.isInfinitesimallyHilbertian {M : MetricMeasureSpace X} {K N : ℝ}
    (h : IsRCDStar M K N) : IsInfinitesimallyHilbertian M := h.2

/-- An `RCD*(K, N)` space has full support. -/
theorem IsRCDStar.support_eq_univ {M : MetricMeasureSpace X} {K N : ℝ}
    (h : IsRCDStar M K N) : M.support = Set.univ :=
  ((MetricMeasureSpace.reducedCurvatureDimension_iff).1 h.1).support_eq_univ

/-- Monotonicity of `RCD*(K, N)`: `K' ≤ K` and `0 ≤ N ≤ N'`. -/
theorem IsRCDStar.mono {M : MetricMeasureSpace X} {K K' N N' : ℝ} (h : IsRCDStar M K N)
    (hK : K' ≤ K) (hN : N ≤ N') (hN₀ : 0 ≤ N) : IsRCDStar M K' N' := ⟨h.1.mono hK hN hN₀, h.2⟩

/-- Bonnet–Myers pointwise distance bound under `RCD*(K, N)` for `K > 0` and `N > 0`. -/
theorem IsRCDStar.dist_le {M : MetricMeasureSpace X} {K N : ℝ} (h : IsRCDStar M K N)
    (hK : 0 < K) (hN : 0 < N) (x y : X) : dist x y ≤ π * √(N / K) := h.1.dist_le hK hN x y

/-- Bonnet–Myers diameter bound under `RCD*(K, N)` for `K > 0` and `N > 0`. -/
theorem IsRCDStar.diam_univ_le {M : MetricMeasureSpace X} {K N : ℝ} (h : IsRCDStar M K N)
    (hK : 0 < K) (hN : 0 < N) : diam (Set.univ : Set X) ≤ π * √(N / K) := h.1.diam_univ_le hK hN

/-- An `RCD*(K, N)` space with `K > 0` and `N > 0` is bounded. -/
theorem IsRCDStar.isBounded_univ {M : MetricMeasureSpace X} {K N : ℝ} (h : IsRCDStar M K N)
    (hK : 0 < K) (hN : 0 < N) : Bornology.IsBounded (Set.univ : Set X) :=
  Metric.isBounded_iff.2 ⟨π * √(N / K), fun x _ y _ ↦ h.dist_le hK hN x y⟩

end RCDStar

/-! ### 2. Bacher–Sturm Distortion Comparison and `CD(K, N) → CD*(K, N)` -/

section BacherSturm

private theorem tan_ge_add_cube_div_three {z : ℝ} (hz₀ : 0 ≤ z) (hzπ : z < π / 2) :
    z + z ^ 3 / 3 ≤ Real.tan z := by
  have hcos : ∀ w ∈ Ico (0 : ℝ) (π / 2), 0 < Real.cos w := fun w hw ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1], hw.2⟩
  have hc_tan : ContinuousOn Real.tan (Ico 0 (π / 2)) := fun w hw ↦
    (Real.continuousAt_tan.2 (hcos w hw).ne').continuousWithinAt
  have hd_tan : ∀ w ∈ interior (Ico (0 : ℝ) (π / 2)),
      HasDerivAt Real.tan (1 / Real.cos w ^ 2) w := fun w hw ↦ by
    rw [interior_Ico] at hw; exact Real.hasDerivAt_tan (hcos w ⟨hw.1.le, hw.2⟩).ne'
  have htan_ge : ∀ w ∈ Ico (0 : ℝ) (π / 2), w ≤ Real.tan w := fun w hw ↦ by
    have hm : MonotoneOn (fun w ↦ Real.tan w - w) (Ico 0 (π / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2)) (hc_tan.sub continuousOn_id)
        (fun x hx ↦
          ((hd_tan x hx).fun_sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [((hd_tan x hx).fun_sub (hasDerivAt_id' x)).deriv, sub_nonneg]
          rw [interior_Ico] at hx; rw [one_le_div (sq_pos_of_pos (hcos x ⟨hx.1.le, hx.2⟩))]
          exact Real.cos_sq_le_one x
    simpa using hm (Set.mem_Ico.2 ⟨le_rfl, by positivity⟩) hw hw.1
  have hm : MonotoneOn (fun w ↦ Real.tan w - (w + w ^ 3 / 3)) (Ico 0 (π / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
      (hc_tan.sub (continuousOn_id.add ((continuousOn_id.pow 3).div_const 3)))
      (fun w hw ↦ ((hd_tan w hw).fun_sub ((hasDerivAt_id' w).fun_add
        ((hasDerivAt_pow 3 w).div_const 3))).differentiableAt.differentiableWithinAt)
      fun w hw ↦ by
        have hd := (hd_tan w hw).fun_sub
          ((hasDerivAt_id' w).fun_add ((hasDerivAt_pow 3 w).div_const 3))
        rw [interior_Ico] at hw
        have hwc := hcos w ⟨hw.1.le, hw.2⟩
        have hsec : 1 / Real.cos w ^ 2 = 1 + Real.tan w ^ 2 := by
          rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hwc.ne'), add_comm,
            Real.sin_sq_add_cos_sq]
        rw [hd.deriv, hsec]; simp only [Nat.cast_ofNat, Nat.reduceSub]
        nlinarith [hw.1, htan_ge w ⟨hw.1.le, hw.2⟩]
  simpa using hm (Set.mem_Ico.2 ⟨le_rfl, by positivity⟩) ⟨hz₀, hzπ⟩ hz₀

private theorem sinh_ge_add_cube_div_six {z : ℝ} (hz : 0 ≤ z) : z + z ^ 3 / 6 ≤ Real.sinh z := by
  have hsh_ge : ∀ w ≥ 0, w ≤ Real.sinh w := fun w hw ↦ by
    have hm : MonotoneOn (fun x ↦ Real.sinh x - x) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop) (by fun_prop) fun x _ ↦ by
        rw [((Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x)).deriv]
        linarith [Real.one_le_cosh x]
    simpa using hm (Set.mem_Ici.2 le_rfl) hw hw
  have hcosh : ∀ w ≥ 0, 1 + w ^ 2 / 2 ≤ Real.cosh w := fun w hw ↦ by
    have hm : MonotoneOn (fun x ↦ Real.cosh x - (1 + x ^ 2 / 2)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop) (by fun_prop) fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [((Real.hasDerivAt_cosh x).fun_sub
          ((hasDerivAt_const x 1).fun_add ((hasDerivAt_pow 2 x).div_const 2))).deriv]
        simp only [Nat.cast_ofNat, Nat.reduceSub]; linarith [hsh_ge x hx.le]
    simpa using hm (Set.mem_Ici.2 le_rfl) hw hw
  have hm : MonotoneOn (fun w ↦ Real.sinh w - (w + w ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop) (by fun_prop) fun w hw ↦ by
      rw [interior_Ici] at hw
      rw [((Real.hasDerivAt_sinh w).fun_sub
        ((hasDerivAt_id' w).fun_add ((hasDerivAt_pow 3 w).div_const 6))).deriv]
      simp only [Nat.cast_ofNat, Nat.reduceSub]; linarith [hcosh w hw.le]
  simpa using hm (Set.mem_Ici.2 le_rfl) hz hz

private theorem sinh_div_cosh_ge_sub_cube {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 3 ≤ Real.sinh z / Real.cosh z := by
  have hd_tanh : ∀ w, HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x) (1 / Real.cosh w ^ 2) w :=
    fun w ↦ ((Real.hasDerivAt_sinh w).fun_div (Real.hasDerivAt_cosh w)
      (Real.cosh_pos w).ne').congr_deriv <| by
        field_simp [(Real.cosh_pos w).ne']; linarith [Real.cosh_sq_sub_sinh_sq w]
  have hc_tanh : ContinuousOn (fun x ↦ Real.sinh x / Real.cosh x) (Ici 0) :=
    Real.continuous_sinh.continuousOn.div Real.continuous_cosh.continuousOn
      fun x _ ↦ (Real.cosh_pos x).ne'
  have hle : ∀ w ≥ 0, Real.sinh w / Real.cosh w ≤ w := fun w hw ↦ by
    have hm : AntitoneOn (fun x ↦ Real.sinh x / Real.cosh x - x) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (hc_tanh.sub continuousOn_id)
        (fun x _ ↦
          ((hd_tanh x).fun_sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt)
        fun x _ ↦ by
          rw [((hd_tanh x).fun_sub (hasDerivAt_id' x)).deriv, sub_nonpos,
            div_le_one (sq_pos_of_pos (Real.cosh_pos x))]
          nlinarith [Real.one_le_cosh x]
    simpa using hm (Set.mem_Ici.2 le_rfl) hw hw
  have hm : MonotoneOn (fun w ↦ Real.sinh w / Real.cosh w - (w - w ^ 3 / 3)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hc_tanh.sub (continuousOn_id.sub ((continuousOn_id.pow 3).div_const 3)))
      (fun w _ ↦ ((hd_tanh w).fun_sub ((hasDerivAt_id' w).fun_sub
        ((hasDerivAt_pow 3 w).div_const 3))).differentiableAt.differentiableWithinAt)
      fun w hw ↦ by
        rw [interior_Ici] at hw
        rw [((hd_tanh w).fun_sub
          ((hasDerivAt_id' w).fun_sub ((hasDerivAt_pow 3 w).div_const 3))).deriv]
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        have hp := (Real.cosh_pos w).ne'; have hid := Real.cosh_sq_sub_sinh_sq w
        rw [show 1 / Real.cosh w ^ 2 - (1 - 3 * w ^ 2 / 3) =
            w ^ 2 - (Real.sinh w / Real.cosh w) ^ 2 by field_simp [hp]; linear_combination -hid]
        have hnn : 0 ≤ Real.sinh w / Real.cosh w :=
          div_nonneg (Real.sinh_nonneg_iff.2 hw.le) (Real.cosh_pos w).le
        nlinarith [hle w hw.le]
  simpa using hm (Set.mem_Ici.2 le_rfl) hz hz

private theorem phi_antitoneOn {S C : ℝ → ℝ} {σ : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hIo : IsOpen I) (hIpos : ∀ z ∈ I, 0 < z) (hSpos : ∀ z ∈ I, 0 < S z)
    (hdS : ∀ z, HasDerivAt S (C z) z) (hdC : ∀ z, HasDerivAt C (σ * S z) z)
    (hpyth : ∀ z, C z ^ 2 - σ * S z ^ 2 = 1)
    (hnum : ∀ z ∈ I, 0 ≤ C z * S z ^ 2 + z * S z - 2 * z ^ 2 * C z) :
    AntitoneOn (fun z ↦ C z / (z * S z) - 1 / S z ^ 2) I := by
  refine antitoneOn_of_deriv_nonpos hI
    (ContinuousOn.sub (continuousOn_of_forall_continuousAt fun z hz ↦
      ((hdC z).continuousAt.div (continuousAt_id.mul (hdS z).continuousAt)
        (mul_ne_zero (hIpos z hz).ne' (hSpos z hz).ne')))
      (continuousOn_const.div (continuousOn_of_forall_continuousAt fun z _ ↦
        ((hdS z).continuousAt.pow 2)) fun z hz ↦ pow_ne_zero 2 (hSpos z hz).ne'))
    (fun z hz ↦ by
      rw [hIo.interior_eq] at hz; have hS := (hSpos z hz).ne'
      exact (((hdC z).differentiableAt.div (differentiableAt_id.mul (hdS z).differentiableAt)
        (mul_ne_zero (hIpos z hz).ne' hS)).sub ((differentiableAt_const 1).div
        ((hdS z).differentiableAt.pow 2) (pow_ne_zero 2 hS))).differentiableWithinAt)
    fun z hz ↦ by
      rw [hIo.interior_eq] at hz; have hz0 := hIpos z hz; have hS0 := hSpos z hz
      have hd1 : HasDerivAt (fun w ↦ C w / (w * S w))
          ((-z - C z * S z) / (z ^ 2 * S z ^ 2)) z := by
        refine ((hdC z).fun_div ((hasDerivAt_id' z).fun_mul (hdS z))
          (mul_ne_zero hz0.ne' hS0.ne')).congr_deriv ?_
        have hp := hpyth z; field_simp [hz0.ne', hS0.ne']; linear_combination -z * hp
      have hd2 : HasDerivAt (fun w ↦ 1 / S w ^ 2) (-2 * C z / S z ^ 3) z := by
        refine ((hasDerivAt_const z 1).fun_div ((hdS z).fun_pow 2)
          (pow_ne_zero 2 hS0.ne')).congr_deriv ?_
        field_simp [hS0.ne']; norm_num; ring
      rw [(hd1.fun_sub hd2).deriv, show (-z - C z * S z) / (z ^ 2 * S z ^ 2) -
          (-2 * C z / S z ^ 3) =
          -(C z * S z ^ 2 + z * S z - 2 * z ^ 2 * C z) / (z ^ 2 * S z ^ 3) by
        field_simp [hz0.ne', hS0.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hnum z hz))
        (mul_pos (sq_pos_of_pos hz0) (pow_pos hS0 3)).le

private theorem phiSin_antitoneOn :
    AntitoneOn (fun z ↦ Real.cos z / (z * Real.sin z) - 1 / Real.sin z ^ 2) (Ioo 0 π) := by
  refine phi_antitoneOn (σ := -1) (convex_Ioo 0 π) isOpen_Ioo (fun _ hz ↦ hz.1)
    (fun _ hz ↦ Real.sin_pos_of_mem_Ioo hz) Real.hasDerivAt_sin
    (fun z ↦ by rw [neg_one_mul]; exact Real.hasDerivAt_cos z)
    (fun z ↦ by rw [neg_one_mul, sub_neg_eq_add, add_comm]; exact Real.sin_sq_add_cos_sq z)
    fun z hz ↦ ?_
  have hsin := Real.sin_pos_of_mem_Ioo hz
  rcases le_or_gt (π / 2) z with hhalf | hhalf
  · have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf
      (hz.2.le.trans (by linarith [Real.pi_pos]))
    have h2z : Real.sin z ^ 2 ≤ 2 * z ^ 2 := by
      have := Real.sin_sq_le_one z; have := Real.two_le_pi; nlinarith [Real.pi_pos]
    nlinarith [mul_nonneg hz.1.le hsin.le, mul_nonpos_of_nonpos_of_nonneg hcos (sub_nonneg.2 h2z)]
  · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1], hhalf⟩
    have hsin_gt := Real.sin_gt_sub_cube hz.1
    have hsub_nn : 0 ≤ z - z ^ 3 / 6 := by
      have hz2 : z < 2 := hhalf.trans_le (by linarith [Real.pi_le_four])
      nlinarith [hz.1, show 0 < 6 - z ^ 2 by nlinarith [hz.1, hz2]]
    have hz_tan : (z + z ^ 3 / 3) * Real.cos z ≤ Real.sin z := by
      rw [← le_div_iff₀ hcos, ← Real.tan_eq_sin_div_cos]
      exact tan_ge_add_cube_div_three hz.1.le hhalf
    have h1 := mul_le_mul_of_nonneg_right (by nlinarith : (z - z ^ 3 / 6) ^ 2 ≤ Real.sin z ^ 2)
      hcos.le
    have h2 := mul_le_mul_of_nonneg_left hz_tan hz.1.le
    linarith [show 0 ≤ z ^ 6 / 36 * Real.cos z by positivity]

private theorem psiSinh_antitoneOn :
    AntitoneOn (fun z ↦ Real.cosh z / (z * Real.sinh z) - 1 / Real.sinh z ^ 2) (Ioi 0) := by
  refine phi_antitoneOn (σ := 1) (convex_Ioi 0) isOpen_Ioi (fun _ hz ↦ hz)
    (fun _ hz ↦ Real.sinh_pos_iff.2 hz) Real.hasDerivAt_sinh
    (fun z ↦ by rw [one_mul]; exact Real.hasDerivAt_cosh z)
    (fun z ↦ by rw [one_mul]; exact Real.cosh_sq_sub_sinh_sq z) fun z hz ↦ ?_
  have hz0 : 0 ≤ z := hz.le; have hcosh := Real.cosh_pos z
  have hsh := sinh_ge_add_cube_div_six hz0
  have hsh_nn : 0 ≤ z + z ^ 3 / 6 := by positivity
  have hth : (z - z ^ 3 / 3) * Real.cosh z ≤ Real.sinh z := by
    rw [← le_div_iff₀ hcosh]; exact sinh_div_cosh_ge_sub_cube hz0
  have h1 := mul_le_mul_of_nonneg_right
    (by nlinarith : (z + z ^ 3 / 6) ^ 2 ≤ Real.sinh z ^ 2) hcosh.le
  have h2 := mul_le_mul_of_nonneg_left hth hz0
  linarith [show 0 ≤ z ^ 6 / 36 * Real.cosh z by positivity]

private theorem log_ratio_convexOn {S C : ℝ → ℝ} {σ t c : ℝ} {I D : Set ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) (hD_cvx : Convex ℝ D) (hD_open : IsOpen D)
    (hD_pos : ∀ u ∈ D, 0 < u) (hmap : ∀ u ∈ D, c * √u ∈ I)
    (hI_mul : ∀ s ∈ Icc t 1, ∀ y ∈ I, s * y ∈ I) (hI_pos : ∀ z ∈ I, 0 < z)
    (hS_pos : ∀ z ∈ I, 0 < S z) (hdS : ∀ z, HasDerivAt S (C z) z)
    (hdC : ∀ z, HasDerivAt C (σ * S z) z) (hpyth : ∀ z, C z ^ 2 - σ * S z ^ 2 = 1)
    (hanti_phi : AntitoneOn (fun z ↦ C z / (z * S z) - 1 / S z ^ 2) I) :
    ConvexOn ℝ D (fun u ↦ Real.log (S (t * c * √u) / S (c * √u))) := by
  let g' : ℝ → ℝ := fun u ↦ (c ^ 2 / 2) *
    (t * C (t * c * √u) / (c * √u * S (t * c * √u)) - 1 * C (c * √u) / (c * √u * S (c * √u)))
  have hderiv : ∀ u ∈ D, HasDerivAt
      (fun w ↦ Real.log (S (t * c * √w) / S (c * √w))) (g' u) u := fun u hu ↦ by
    have hy := hmap u hu
    have hs1 : S (t * c * √u) ≠ 0 := by
      rw [mul_assoc]; exact (hS_pos _ (hI_mul t (left_mem_Icc.2 ht1.le) _ hy)).ne'
    have hs2 : S (c * √u) ≠ 0 := (hS_pos _ hy).ne'
    have hds := Real.hasDerivAt_sqrt (hD_pos u hu).ne'
    refine (((hdS _).comp u (hds.const_mul (t * c))).fun_div
      ((hdS _).comp u (hds.const_mul c)) hs2 |>.log (div_ne_zero hs1 hs2)).congr_deriv ?_
    dsimp only [g', Function.comp_apply]
    field_simp [hc.ne', (Real.sqrt_pos.2 (hD_pos u hu)).ne', hs1, hs2]
  refine MonotoneOn.convexOn_of_deriv hD_cvx
    (continuousOn_of_forall_continuousAt fun u hu ↦ (hderiv u hu).continuousAt)
    (by rw [hD_open.interior_eq]
        exact fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
    ?_
  rw [hD_open.interior_eq]; intro u₁ hu₁ u₂ hu₂ hu12
  rw [(hderiv u₁ hu₁).deriv, (hderiv u₂ hu₂).deriv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let F : ℝ → ℝ → ℝ := fun s y ↦ s * C (s * y) / (y * S (s * y))
  have hanti : ∀ y ∈ I, ∀ y' ∈ I, y ≤ y' →
      AntitoneOn (fun s ↦ F s y' - F s y) (Icc t 1) := fun y hy y' hy' hyy' ↦ by
    have hFs : ∀ z ∈ I, ∀ s ∈ Icc t 1, HasDerivAt (fun r ↦ F r z)
        (s * (C (s * z) / (s * z * S (s * z)) - 1 / S (s * z) ^ 2)) s := fun z hz s hs ↦ by
      have hs_pos : 0 < s := ht0.trans_le hs.1
      have hS := (hS_pos _ (hI_mul s hs z hz)).ne'
      have hz' : HasDerivAt (fun r ↦ r * z) z s := by simpa using (hasDerivAt_id' s).mul_const z
      have hc' : HasDerivAt (fun r ↦ C (r * z)) (σ * S (s * z) * z) s :=
        (hdC (s * z)).comp s hz'
      have hs' : HasDerivAt (fun r ↦ S (r * z)) (C (s * z) * z) s := (hdS (s * z)).comp s hz'
      have hnum : HasDerivAt (fun r ↦ r * C (r * z)) (C (s * z) + s * (σ * S (s * z) * z)) s := by
        simpa only [one_mul] using (hasDerivAt_id' s).fun_mul hc'
      refine (hnum.fun_div (hs'.const_mul z) (mul_ne_zero (hI_pos z hz).ne' hS)).congr_deriv ?_
      have hp := hpyth (s * z)
      field_simp [hs_pos.ne', (hI_pos z hz).ne', hS]
      linear_combination -(s * z) * hp
    refine antitoneOn_of_deriv_nonpos (convex_Icc t 1)
      (continuousOn_of_forall_continuousAt fun s hs ↦
        ((hFs y' hy' s hs).fun_sub (hFs y hy s hs)).continuousAt)
      (by rw [interior_Icc]; exact fun s hs ↦ ((hFs y' hy' s ⟨hs.1.le, hs.2.le⟩).fun_sub
        (hFs y hy s ⟨hs.1.le, hs.2.le⟩)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs; have hsm : s ∈ Icc t 1 := ⟨hs.1.le, hs.2.le⟩
        rw [((hFs y' hy' s hsm).fun_sub (hFs y hy s hsm)).deriv, ← mul_sub]
        have hs_pos : 0 < s := ht0.trans hs.1
        exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.2 <| hanti_phi
          (hI_mul s hsm y hy) (hI_mul s hsm y' hy') (mul_le_mul_of_nonneg_left hyy' hs_pos.le))
  have hcmp := hanti (c * √u₁) (hmap u₁ hu₁) (c * √u₂) (hmap u₂ hu₂)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu12) hc.le)
    (left_mem_Icc.2 ht1.le) (right_mem_Icc.2 ht1.le) ht1.le
  dsimp only [F] at hcmp; simp only [one_mul, mul_assoc] at hcmp ⊢; linarith

private theorem tendsto_log_div_sqrt_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (hd : HasDerivAt f 1 0)
    {t c : ℝ} (ht0 : 0 < t) (hc : 0 < c) :
    Tendsto (fun u ↦ Real.log (f (t * c * √u) / f (c * √u))) (𝓝[>] 0) (𝓝 (Real.log t)) := by
  have hsqrt : Tendsto (fun u : ℝ ↦ c * √u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using ((Real.continuous_sqrt.tendsto 0).const_mul c).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hc (Real.sqrt_pos.2 hu)⟩
  have hlim : Tendsto (fun y : ℝ ↦ f y / y) (𝓝[>] 0) (𝓝 1) := by
    have hs := hd.tendsto_slope_zero
    simp only [hf0, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at hs
    exact hs.mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)
  have htlim : Tendsto (fun y : ℝ ↦ f (t * y) / (t * y)) (𝓝[>] 0) (𝓝 1) := hlim.comp <|
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_id.tendsto 0).const_mul t).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy using mul_pos ht0 hy⟩
  have hq : Tendsto (fun y : ℝ ↦ f (t * y) / f y) (𝓝[>] 0) (𝓝 t) := by
    have hdiv := (htlim.const_mul t).div hlim one_ne_zero; rw [mul_one, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    dsimp only [Pi.div_apply]; field_simp [ht0.ne', hy.ne']
  exact (((Real.continuousAt_log ht0.ne').tendsto.comp hq).comp hsqrt).congr
    fun u ↦ by simp [mul_assoc]

private theorem rpow_limit_from_convex {f : ℝ → ℝ} {S : Set ℝ} {N t : ℝ}
    (hN : 1 < N) (hf : ConvexOn ℝ S f) (hbS : 1 / (N - 1) ∈ S)
    (hS0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ S) (hlim : Tendsto f (𝓝[>] 0) (𝓝 (Real.log t))) :
    f (1 / N) ≤ (1 / N) * Real.log t + (1 - 1 / N) * f (1 / (N - 1)) := by
  set a := 1 / N; set b := 1 / (N - 1); have ha0 : 0 < a := by positivity
  have hab : a < b := one_div_lt_one_div_of_lt (sub_pos.2 hN) (by linarith)
  have hb0 : b ≠ 0 := (ha0.trans hab).ne'
  have h1 : Tendsto (fun ε : ℝ ↦ (b - a) / (b - ε)) (𝓝[>] 0) (𝓝 (1 / N)) := by
    rw [← show (b - a) / (b - 0) = 1 / N by
      dsimp only [a, b]; field_simp [hb0, (zero_lt_one.trans hN).ne', (sub_pos.2 hN).ne']; ring]
    exact (Tendsto.div tendsto_const_nhds (tendsto_const_nhds.sub tendsto_id)
      (sub_ne_zero.2 hb0)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ (a - ε) / (b - ε)) (𝓝[>] 0) (𝓝 (1 - 1 / N)) := by
    rw [← show (a - 0) / (b - 0) = 1 - 1 / N by
      dsimp only [a, b]; field_simp [hb0, (zero_lt_one.trans hN).ne', (sub_pos.2 hN).ne']; ring]
    exact ((tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.sub tendsto_id)
      (sub_ne_zero.2 hb0)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((h1.mul hlim).add (h2.mul tendsto_const_nhds)) ?_
  filter_upwards [hS0, Ioo_mem_nhdsGT ha0] with ε hεS hεa
  have hba : 0 < b - ε := by linarith [hεa.2, hab]
  have hc := hf.2 hεS hbS (div_nonneg (sub_nonneg.2 hab.le) hba.le)
    (div_nonneg (sub_nonneg.2 hεa.2.le) hba.le) (by field_simp [hba.ne']; ring)
  rw [show ((b - a) / (b - ε)) • ε + ((a - ε) / (b - ε)) • b = a by
    simp only [smul_eq_mul]; field_simp [hba.ne']; ring] at hc
  simpa only [smul_eq_mul] using hc

private theorem sigma_le_rpow_ratio {t c N : ℝ} (ht0 : 0 < t) (hN : 1 < N)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hd : HasDerivAt f 1 0) (hc : 0 < c) {S : Set ℝ}
    (hcvx : ConvexOn ℝ S fun u ↦ Real.log (f (t * c * √u) / f (c * √u)))
    (hbS : 1 / (N - 1) ∈ S) (hS0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ S)
    (hpN : 0 < f (t * (c * √(1 / N))) / f (c * √(1 / N)))
    (hpNm1 : 0 < f (t * (c * √(1 / (N - 1)))) / f (c * √(1 / (N - 1)))) :
    ENNReal.ofReal (f (t * (c * √(1 / N))) / f (c * √(1 / N))) ≤
      ENNReal.ofReal t ^ (1 / N) *
        ENNReal.ofReal (f (t * (c * √(1 / (N - 1)))) / f (c * √(1 / (N - 1)))) ^ (1 - 1 / N) := by
  rw [ENNReal.ofReal_rpow_of_pos ht0, ENNReal.ofReal_rpow_of_pos hpNm1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog := rpow_limit_from_convex hN hcvx hbS hS0 (tendsto_log_div_sqrt_zero hf0 hd ht0 hc)
  simp only [mul_assoc] at hlog; rw [mul_comm (1 / N), mul_comm (1 - 1 / N)] at hlog
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log hpN, Real.exp_add, Real.exp_mul, Real.exp_mul, Real.exp_log ht0,
    Real.exp_log hpNm1] at hexp

/-- **Bacher–Sturm distortion comparison.** For every `K : ℝ`, `N ≥ 1`, `t ∈ [0, 1]`, and `θ : ℝ`,
the reduced distortion coefficient `σ_{K,N}^{(t)}(θ)` is bounded above by Sturm's distortion
coefficient `τ_{K,N}^{(t)}(θ)`. -/
theorem distortionSigma_le_distortionTau {K N t θ : ℝ} (hN : 1 ≤ N) (ht : t ∈ Icc (0 : ℝ) 1) :
    distortionSigma K N t θ ≤ distortionTau K N t θ := by
  rcases eq_or_lt_of_le hN with rfl | hN1
  · rcases lt_or_ge 0 (K * θ ^ 2) with hpos | hnonpos
    · rw [distortionTau_one_eq_top_of_pos hpos]; exact le_top
    · rw [distortionTau_one_of_nonpos hnonpos]
      rcases eq_or_ne θ 0 with rfl | hθ
      · rw [distortionSigma_zero_right]
      · exact distortionSigma_le_ofReal ht.2 zero_le_one
          (nonpos_of_mul_nonpos_left hnonpos (sq_pos_of_ne_zero hθ))
  · rcases le_or_gt ((N - 1) * π ^ 2) (K * θ ^ 2) with htop | hsub
    · rw [distortionTau_eq_top_of_le hN1 htop]; exact le_top
    · have hN₀ : 0 < N := zero_lt_one.trans hN1; have hN1_pos : 0 < N - 1 := sub_pos.2 hN1
      have hsubN : K * θ ^ 2 < N * π ^ 2 := hsub.trans (by nlinarith [Real.pi_pos])
      rw [distortionTau_of_one_lt hN1 hsub]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [distortionSigma_time_zero hN₀ hsubN]; exact zero_le
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [distortionSigma_time_one hN₀ hsubN, distortionSigma_time_one hN1_pos hsub]; simp
        · have hrpow :
              ENNReal.ofReal t ^ N⁻¹ * ENNReal.ofReal t ^ (1 - N⁻¹) = ENNReal.ofReal t := by
            rw [← ENNReal.rpow_add N⁻¹ (1 - N⁻¹) (ENNReal.ofReal_pos.2 ht0).ne'
              ENNReal.ofReal_ne_top, add_sub_cancel, ENNReal.rpow_one]
          rcases eq_or_ne θ 0 with rfl | hθ
          · simp [hrpow.ge]
          · rcases lt_trichotomy K 0 with hK | rfl | hK
            · set c := |θ| * √(-K)
              have hc : 0 < c := mul_pos (abs_pos.2 hθ) (Real.sqrt_pos.2 (neg_pos.2 hK))
              have hc2 : c ^ 2 = -K * θ ^ 2 := by
                dsimp only [c]; rw [mul_pow, sq_abs, Real.sq_sqrt (neg_pos.2 hK).le]; ring
              have hsq (M : ℝ) (hM : 0 < M) : √(-(K * θ ^ 2 / M)) = c * √(1 / M) :=
                (Real.sqrt_eq_iff_eq_sq (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg hK.le (sq_nonneg _)) hM.le)) (by positivity)).2
                  (by rw [mul_pow, Real.sq_sqrt (by positivity), hc2]; ring)
              have hKθ : K * θ ^ 2 < 0 := mul_neg_of_neg_of_pos hK (sq_pos_of_ne_zero hθ)
              rw [distortionSigma_of_neg hN₀ hKθ, distortionSigma_of_neg hN1_pos hKθ,
                hsq N hN₀, hsq (N - 1) hN1_pos]
              have hpos (M : ℝ) (hM : 0 < M) :
                  0 < Real.sinh (t * (c * √(1 / M))) / Real.sinh (c * √(1 / M)) := div_pos
                (Real.sinh_pos_iff.2 (mul_pos ht0 (mul_pos hc (Real.sqrt_pos.2 (by positivity)))))
                (Real.sinh_pos_iff.2 (mul_pos hc (Real.sqrt_pos.2 (by positivity))))
              have hcvx := log_ratio_convexOn (σ := 1) ht0 ht1 hc (convex_Ioi 0) isOpen_Ioi
                (fun _ h ↦ h) (fun _ hu ↦ mul_pos hc (Real.sqrt_pos.2 hu))
                (fun s hs _ hy ↦ mul_pos (ht0.trans_le hs.1) hy) (fun _ h ↦ h)
                (fun _ h ↦ Real.sinh_pos_iff.2 h) Real.hasDerivAt_sinh
                (fun z ↦ by rw [one_mul]; exact Real.hasDerivAt_cosh z)
                (fun z ↦ by rw [one_mul]; exact Real.cosh_sq_sub_sinh_sq z) psiSinh_antitoneOn
              exact sigma_le_rpow_ratio ht0 hN1 Real.sinh_zero
                (by simpa using Real.hasDerivAt_sinh 0) hc hcvx
                (show (0 : ℝ) < 1 / (N - 1) by positivity) eventually_mem_nhdsWithin
                (hpos N hN₀) (hpos (N - 1) hN1_pos)
            · simp [hrpow.ge]
            · set c := |θ| * √K
              have hc : 0 < c := mul_pos (abs_pos.2 hθ) (Real.sqrt_pos.2 hK)
              have hc2 : c ^ 2 = K * θ ^ 2 := by
                dsimp only [c]; rw [mul_pow, sq_abs, Real.sq_sqrt hK.le]; ring
              have hsq (M : ℝ) (hM : 0 < M) : √(K * θ ^ 2 / M) = c * √(1 / M) :=
                (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
                  (by rw [mul_pow, Real.sq_sqrt (by positivity), hc2]; ring)
              have hKθ : 0 < K * θ ^ 2 := mul_pos hK (sq_pos_of_ne_zero hθ)
              rw [distortionSigma_of_pos hKθ hsubN, distortionSigma_of_pos hKθ hsub,
                hsq N hN₀, hsq (N - 1) hN1_pos]
              have hbD : 1 / (N - 1) < π ^ 2 / c ^ 2 := by
                rw [div_lt_div_iff₀ hN1_pos (sq_pos_of_pos hc), one_mul, hc2]; linarith
              have hy_Ioo : ∀ u ∈ Ioo (0 : ℝ) (π ^ 2 / c ^ 2), c * √u ∈ Ioo 0 π := fun u hu ↦
                ⟨mul_pos hc (Real.sqrt_pos.2 hu.1), lt_of_pow_lt_pow_left₀ 2 Real.pi_pos.le <| by
                  rw [mul_pow, Real.sq_sqrt hu.1.le]
                  exact (lt_div_iff₀' (sq_pos_of_pos hc)).1 hu.2⟩
              have hpos (M : ℝ) (hM : 0 < M) (hMD : 1 / M < π ^ 2 / c ^ 2) :
                  0 < Real.sin (t * (c * √(1 / M))) / Real.sin (c * √(1 / M)) :=
                let hy := hy_Ioo _ ⟨by positivity, hMD⟩
                div_pos (Real.sin_pos_of_mem_Ioo ⟨mul_pos ht0 hy.1,
                  (mul_lt_of_lt_one_left hy.1 ht1).trans hy.2⟩) (Real.sin_pos_of_mem_Ioo hy)
              have hcvx := log_ratio_convexOn (σ := -1) ht0 ht1 hc (convex_Ioo 0 (π ^ 2 / c ^ 2))
                isOpen_Ioo (fun _ h ↦ h.1) hy_Ioo (fun s hs _ hy ↦ ⟨mul_pos (ht0.trans_le hs.1)
                  hy.1, (mul_le_of_le_one_left hy.1.le hs.2).trans_lt hy.2⟩) (fun _ h ↦ h.1)
                (fun _ h ↦ Real.sin_pos_of_mem_Ioo h) Real.hasDerivAt_sin
                (fun z ↦ by rw [neg_one_mul]; exact Real.hasDerivAt_cos z)
                (fun z ↦ by
                  rw [neg_one_mul, sub_neg_eq_add, add_comm]; exact Real.sin_sq_add_cos_sq z)
                phiSin_antitoneOn
              exact sigma_le_rpow_ratio ht0 hN1 Real.sin_zero
                (by simpa using Real.hasDerivAt_sin 0) hc hcvx
                ⟨by positivity, hbD⟩ (Ioo_mem_nhdsGT (by positivity))
                (hpos N hN₀ ((one_div_lt_one_div_of_lt hN1_pos (by linarith)).trans hbD))
                (hpos (N - 1) hN1_pos hbD)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Bacher–Sturm `CD(K, N) → CD*(K, N)`.** On a full-support metric-measure space with `1 ≤ N`,
Sturm's curvature–dimension condition `CD(K, N)` implies the reduced condition `CD*(K, N)`. -/
theorem curvatureDimension_to_reducedCurvatureDimension_of_support_eq_univ
    {M : MetricMeasureSpace X} {K N : ℝ} (hN : 1 ≤ N) (hsupp : M.support = Set.univ)
    (hCD : M.CurvatureDimension K N) : M.ReducedCurvatureDimension K N := by
  rw [MetricMeasureSpace.reducedCurvatureDimension_iff]
  refine ⟨hsupp, fun μ₀ μ₁ hb₀ hac₀ hb₁ hac₁ ↦ ?_⟩
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (MetricMeasureSpace.curvatureDimension_iff).1 hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, by simpa only [ENNReal.toReal_ofNat] using hq, γ, hγ, fun t ht ↦ ?_⟩
  obtain ⟨hac, hb, hS⟩ := hall t ht
  refine ⟨hb, hac, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  have hN'1 : 1 ≤ N' := hN.trans hN'
  rw [distortedRenyiEntropy_def, hq.toIsCoupling.fst_eq, hq.toIsCoupling.snd_eq,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine lintegral_mono fun z ↦ add_le_add
    (mul_le_mul_of_nonneg_right
      (distortionSigma_le_distortionTau hN'1 ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) zero_le)
    (mul_le_mul_of_nonneg_right (distortionSigma_le_distortionTau hN'1 ht) zero_le)

/-- **Bacher–Sturm `RCD(K, N) → RCD*(K, N)`.** On a full-support metric-measure space with
`1 ≤ N`, `RCD(K, N)` implies `RCD*(K, N)`. -/
theorem isRCDStar_of_isRCD {M : MetricMeasureSpace X} {K N : ℝ} (hN : 1 ≤ N)
    (hsupp : M.support = Set.univ) (h : IsRCD M K N) : IsRCDStar M K N :=
  let ⟨hCD, hIH⟩ := (isRCD_def M K N).1 h
  ⟨curvatureDimension_to_reducedCurvatureDimension_of_support_eq_univ hN hsupp hCD, hIH⟩

end BacherSturm

/-! ### 3. Metric-Measure Isomorphism Invariance (`MetricMeasureIso`) -/

section MetricMeasureIsoTransport

variable {X Y : Type*}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

private def isoME {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') : X ≃ᵐ Y where
  toFun := e; invFun := e.symm
  left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply
  measurable_toFun := e.isometry.continuous.measurable
  measurable_invFun := e.symm.isometry.continuous.measurable

private theorem isoME_isometry {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') : Isometry (isoME e) := e.isometry

private theorem support_eq_univ_of_iso {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (hsupp : M.support = Set.univ) : M'.support = Set.univ := by
  ext y; simp only [Set.mem_univ, iff_true, MetricMeasureSpace.support_def]
  refine (Measure.mem_support_iff_forall y).2 fun U hU ↦ ?_
  obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.1 hU
  have hs : e.symm y ∈ M.reference.support := by
    rw [← MetricMeasureSpace.support_def, hsupp]; exact Set.mem_univ _
  have hpos := (Measure.mem_support_iff_forall (e.symm y)).1 hs _
    ((hVo.preimage e.isometry.continuous).mem_nhds (by simp [e.apply_symm_apply, hyV]))
  rw [e.measurePreserving.measure_preimage hVo.measurableSet.nullMeasurableSet] at hpos
  exact hpos.trans_le (measure_mono hVU)

private theorem isBounded_support_map {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') {μ : Measure X} (hb : Bornology.IsBounded μ.support) :
    Bornology.IsBounded (μ.map e).support := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
  refine Metric.isBounded_iff.2 ⟨R, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hmem : ∀ y ∈ (μ.map e).support, e.symm y ∈ μ.support := fun y hy ↦
    (Measure.mem_support_iff_forall (e.symm y)).2 fun U hU ↦ by
      obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.1 hU
      have hpos := (Measure.mem_support_iff_forall y).1 hy _
        ((hVo.preimage e.symm.isometry.continuous).mem_nhds hyV)
      rw [Measure.map_apply e.isometry.continuous.measurable
        (hVo.measurableSet.preimage e.symm.isometry.continuous.measurable)] at hpos
      exact hpos.trans_le (measure_mono fun x hx ↦
        hVU <| by simpa [e.symm_apply_apply] using hx)
  rw [← e.symm.isometry.dist_eq y₁ y₂]; exact hR (hmem y₁ hy₁) (hmem y₂ hy₂)

private theorem ac_map {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') {μ : Measure X} (hμ : μ ≪ M.reference) :
    μ.map e ≪ M'.reference := by
  rw [← e.measurePreserving.map_eq]; exact hμ.map e.isometry.continuous.measurable

private theorem internalEnergy_map_eq {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') {U : ℝ → ℝ} (hU : Measurable U) {μ : Measure X}
    [SigmaFinite μ] (hμ : μ ≪ M.reference) :
    internalEnergy U M'.reference (μ.map e) = internalEnergy U M.reference μ := by
  let me := isoME e; have hme : (me : X → Y) = e := rfl
  rw [internalEnergy_of_absolutelyContinuous hμ,
    internalEnergy_of_absolutelyContinuous (ac_map e hμ), ← e.measurePreserving.map_eq, ← hme]
  have hmeas : Measurable fun x ↦
      U ((∂Measure.map (⇑me) μ/∂Measure.map (⇑me) M.reference) x).toReal :=
    hU.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))
  rw [potentialEnergy_map hmeas me.measurable.aemeasurable]
  refine potentialEnergy_congr_ae ?_
  filter_upwards [me.measurableEmbedding.rnDeriv_map μ M.reference] with x hx; simp only [hx]

private theorem boltzmannEntropy_map_eq {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (μ : Measure X) [SigmaFinite μ] :
    boltzmannEntropy M'.reference (μ.map e) = boltzmannEntropy M.reference μ := by
  by_cases hμ : μ ≪ M.reference
  · rw [boltzmannEntropy_def, boltzmannEntropy_def]
    exact internalEnergy_map_eq e (measurable_id.mul Real.measurable_log) hμ
  · have hnot : ¬ μ.map e ≪ M'.reference := fun h ↦ hμ <| by
      have hback := ac_map e.symm h
      rwa [Measure.map_map e.symm.isometry.continuous.measurable e.isometry.continuous.measurable,
        show (e.symm ∘ e : X → X) = id from funext e.symm_apply_apply, Measure.map_id] at hback
    rw [boltzmannEntropy_of_not_absolutelyContinuous hμ,
      boltzmannEntropy_of_not_absolutelyContinuous hnot]

private theorem localLipschitzConstant_comp_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M') {u : X → ℝ}
    (hu : ∃ K, LipschitzWith K u) (y : Y) :
    localLipschitzConstant (u ∘ e.symm) y = localLipschitzConstant u (e.symm y) := by
  obtain ⟨K, hK⟩ := hu
  have hzu : ∀ x', edist x' (e.symm y) = 0 → edist (u x') (u (e.symm y)) = 0 := fun x' hx ↦
    nonpos_iff_eq_zero.1 <| by simpa [hx] using hK.edist_le_mul x' (e.symm y)
  have hzv : ∀ y', edist y' y = 0 → edist ((u ∘ e.symm) y') ((u ∘ e.symm) y) = 0 :=
    fun y' hy ↦ hzu (e.symm y') (by rwa [e.symm.isometry.edist_eq])
  rw [localLipschitzConstant_eq_iInf_iSup hzv, localLipschitzConstant_eq_iInf_iSup hzu]
  refine iInf_congr fun k ↦ le_antisymm (iSup₂_le fun y' hy' ↦ ?_) (iSup₂_le fun x' hx' ↦ ?_)
  · rw [← e.symm.isometry.edist_eq y' y] at hy' ⊢
    exact le_iSup_of_le (e.symm y') (le_iSup_of_le hy' le_rfl)
  · have hd : edist (e x') y = edist x' (e.symm y) := by
      simpa [e.symm_apply_apply] using (e.symm.isometry.edist_eq (e x') y).symm
    have hq : edist (u x') (u (e.symm y)) / edist x' (e.symm y) =
        edist ((u ∘ e.symm) (e x')) ((u ∘ e.symm) y) / edist (e x') y := by
      simp only [Function.comp_apply, e.symm_apply_apply, hd]
    rw [hq]; exact le_iSup_of_le (e x') (le_iSup_of_le (hd ▸ hx') le_rfl)

private def isoLpEquiv {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') : Lp ℝ 2 M.reference ≃ₗᵢ[ℝ] Lp ℝ 2 M'.reference :=
  Lp.compMeasurePreservingₗᵢEquiv (p := 2) ℝ e.symm.measurePreserving e.measurePreserving
    (Eventually.of_forall e.symm_apply_apply)

private theorem cheegerEnergy_isoLpEquiv_le {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M') (f : Lp ℝ 2 M.reference) :
    cheegerEnergy M'.reference (isoLpEquiv e f) ≤ cheegerEnergy M.reference f := by
  rw [cheegerEnergy_eq_iInf_liminf f]
  refine le_iInf fun u ↦ le_iInf fun hlip ↦ le_iInf fun hu ↦ le_iInf fun htend ↦ ?_
  have hlip_v : ∀ n, ∃ K, LipschitzWith K (u n ∘ e.symm) := fun n ↦
    let ⟨K, hK⟩ := hlip n; ⟨K, by simpa using hK.comp e.symm.isometry.lipschitzWith⟩
  have hv : ∀ n, MemLp (u n ∘ e.symm) 2 M'.reference :=
    fun n ↦ (hu n).comp_measurePreserving e.symm.measurePreserving
  have heq : ∀ n, (hv n).toLp (u n ∘ e.symm) = isoLpEquiv e ((hu n).toLp (u n)) := fun n ↦
    Lp.ext <| (hv n).coeFn_toLp.trans <| ((Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
      e.symm.measurePreserving e.measurePreserving (Eventually.of_forall e.symm_apply_apply)
      ((hu n).toLp (u n))).trans
      (e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hu n).coeFn_toLp)).symm
  refine (cheegerEnergy_le_liminf hlip_v hv <| by
    simp_rw [heq]; exact (isoLpEquiv e).continuous.continuousAt.tendsto.comp htend).trans_eq ?_
  congr 1; ext n; congr 1
  rw [show (fun y ↦ localLipschitzConstant (u n ∘ e.symm) y ^ 2) =
      (fun x ↦ localLipschitzConstant (u n) x ^ 2) ∘ e.symm from
    funext fun y ↦ congrArg (· ^ 2) (localLipschitzConstant_comp_iso e (hlip n) y)]
  exact e.symm.measurePreserving.lintegral_comp
    ((hlip n).choose_spec.continuous.measurable_localLipschitzConstant.pow_const 2)

private theorem cheegerEnergy_isoLpEquiv {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M') (f : Lp ℝ 2 M.reference) :
    cheegerEnergy M'.reference (isoLpEquiv e f) = cheegerEnergy M.reference f := by
  refine le_antisymm (cheegerEnergy_isoLpEquiv_le e f) ?_
  have hinv : isoLpEquiv e.symm (isoLpEquiv e f) = f := Lp.ext <| by
    have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ e.symm.symm.measurePreserving
      e.symm.measurePreserving (Eventually.of_forall e.symm.symm_apply_apply) (isoLpEquiv e f)
    have h2 := e.symm.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp <|
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ e.symm.measurePreserving e.measurePreserving
        (Eventually.of_forall e.symm_apply_apply) f
    filter_upwards [h1, h2] with x hx1 hx2
    have hss : e.symm.symm x = e x := congrArg (fun φ ↦ φ x) (MetricMeasureIso.symm_symm e)
    exact (hx1.trans hx2).trans (by simp only [Function.comp_apply, hss, e.symm_apply_apply])
  simpa [hinv] using cheegerEnergy_isoLpEquiv_le e.symm (isoLpEquiv e f)

/-- Infinitesimal Hilbertianity is invariant under metric-measure isomorphisms. -/
theorem isInfinitesimallyHilbertian_of_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M')
    (h : IsInfinitesimallyHilbertian M) : IsInfinitesimallyHilbertian M' := by
  rw [isInfinitesimallyHilbertian_def] at h ⊢
  intro g₁ hg₁ g₂ hg₂; let Φ := isoLpEquiv e
  have hmem :
      ∀ g ∈ cheegerEnergyDomain M'.reference, Φ.symm g ∈ cheegerEnergyDomain M.reference :=
    fun g hg ↦ by
      rw [mem_cheegerEnergyDomain, ← cheegerEnergy_isoLpEquiv e (Φ.symm g), Φ.apply_symm_apply]
      exact mem_cheegerEnergyDomain.1 hg
  have hpar := h (Φ.symm g₁) (hmem g₁ hg₁) (Φ.symm g₂) (hmem g₂ hg₂)
  rw [← cheegerEnergy_isoLpEquiv e (Φ.symm g₁ + Φ.symm g₂),
    ← cheegerEnergy_isoLpEquiv e (Φ.symm g₁ - Φ.symm g₂),
    ← cheegerEnergy_isoLpEquiv e (Φ.symm g₁), ← cheegerEnergy_isoLpEquiv e (Φ.symm g₂)] at hpar
  simpa only [Φ, map_add, map_sub, LinearIsometryEquiv.apply_symm_apply] using hpar

private def isoW {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') : WassersteinSpace 2 X ≃ᵢ WassersteinSpace 2 Y :=
  WassersteinSpace.mapIsometryEquiv (isoME e) (isoME_isometry e)

private theorem coe_isoW {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (μ : WassersteinSpace 2 X) :
    ((isoW e μ : ProbabilityMeasure Y) : Measure Y) =
      ((μ : ProbabilityMeasure X) : Measure X).map e := by
  rw [isoW, WassersteinSpace.mapIsometryEquiv_apply, WassersteinSpace.coe_map,
    ProbabilityMeasure.toMeasure_map]; rfl

private theorem coe_isoW_symm {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (ν : WassersteinSpace 2 Y) :
    (((isoW e).symm ν : ProbabilityMeasure X) : Measure X) =
      ((ν : ProbabilityMeasure Y) : Measure Y).map e.symm := by
  rw [isoW, WassersteinSpace.mapIsometryEquiv_symm_apply, WassersteinSpace.coe_map,
    ProbabilityMeasure.toMeasure_map]; rfl

/-- `CD(K, ∞)` is invariant under metric-measure isomorphisms. -/
theorem curvatureDimensionInfinity_of_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} {K : ℝ} (e : MetricMeasureIso M M')
    (h : M.CurvatureDimensionInfinity K) : M'.CurvatureDimensionInfinity K := by
  refine ⟨support_eq_univ_of_iso e h.support_eq_univ, fun ν₀ ν₁ hν₀ hν₁ ↦ ?_⟩
  let Ψ := isoW e; let μ₀ := Ψ.symm ν₀; let μ₁ := Ψ.symm ν₁
  have hE : ∀ μ : WassersteinSpace 2 X,
      boltzmannEntropy M'.reference ((Ψ μ : ProbabilityMeasure Y) : Measure Y) =
        boltzmannEntropy M.reference ((μ : ProbabilityMeasure X) : Measure X) := fun μ ↦ by
    rw [coe_isoW e μ]; exact boltzmannEntropy_map_eq e ((μ : ProbabilityMeasure X) : Measure X)
  have hE' (ν : WassersteinSpace 2 Y) :
      boltzmannEntropy M'.reference ((ν : ProbabilityMeasure Y) : Measure Y) =
        boltzmannEntropy M.reference ((Ψ.symm ν : ProbabilityMeasure X) : Measure X) := by
    simpa using hE (Ψ.symm ν)
  have hμ₀ : boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ :=
    (hE' ν₀).symm.trans_ne hν₀
  have hμ₁ : boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ :=
    (hE' ν₁).symm.trans_ne hν₁
  obtain ⟨γ, hγ, hconv⟩ := h.exists_isGeodesicSegment_convexAlong hμ₀ hμ₁
  have hγ' : IsGeodesicSegment (Ψ ∘ γ) ν₀ ν₁ := by
    simpa [μ₀, μ₁] using hγ.comp_isometry Ψ.isometry
  refine ⟨Ψ ∘ γ, hγ', hγ'.convexAlong_iff.2 fun t ht ↦ ?_⟩
  have hd : dist ν₀ ν₁ = dist μ₀ μ₁ := by simpa [μ₀, μ₁] using Ψ.isometry.dist_eq μ₀ μ₁
  rw [Function.comp_apply, hE (γ t), hE' ν₀, hE' ν₁, hd]
  exact hγ.convexAlong_iff.1 hconv t ht

private theorem distortedRenyiEntropy_map_eq {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M') (β : ℝ → ℝ → ℝ≥0∞)
    (N' : ℝ) {q : Measure (X × X)} (hq₀ : q.fst ≪ M.reference) (hq₁ : q.snd ≪ M.reference)
    [SigmaFinite q.fst] [SigmaFinite q.snd] (t : ℝ) :
    distortedRenyiEntropy β N' M'.reference (q.map (Prod.map (isoME e) (isoME e))) t =
      distortedRenyiEntropy β N' M.reference q t := by
  let me := isoME e; let q' := q.map (Prod.map me me); have hme : (me : X → Y) = e := rfl
  have hfst : q'.fst = q.fst.map me := by
    rw [Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (me.measurable.prodMap me.measurable),
      Measure.map_map me.measurable measurable_fst]; rfl
  have hsnd : q'.snd = q.snd.map me := by
    rw [Measure.snd, Measure.snd,
      Measure.map_map measurable_snd (me.measurable.prodMap me.measurable),
      Measure.map_map me.measurable measurable_snd]; rfl
  have h0ae : ∀ᵐ z ∂q, q'.fst.rnDeriv M'.reference (me z.1) = q.fst.rnDeriv M.reference z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable <| by
      change ∀ᵐ x ∂q.fst, q'.fst.rnDeriv M'.reference (me x) = q.fst.rnDeriv M.reference x
      rw [hfst, ← e.measurePreserving.map_eq, ← hme]
      exact hq₀.ae_eq (me.measurableEmbedding.rnDeriv_map q.fst M.reference)
  have h1ae : ∀ᵐ z ∂q, q'.snd.rnDeriv M'.reference (me z.2) = q.snd.rnDeriv M.reference z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable <| by
      change ∀ᵐ x ∂q.snd, q'.snd.rnDeriv M'.reference (me x) = q.snd.rnDeriv M.reference x
      rw [hsnd, ← e.measurePreserving.map_eq, ← hme]
      exact hq₁.ae_eq (me.measurableEmbedding.rnDeriv_map q.snd M.reference)
  rw [distortedRenyiEntropy_def, distortedRenyiEntropy_def]; congr 2
  change ∫⁻ z, (β (1 - t) (dist z.1 z.2) * q'.fst.rnDeriv M'.reference z.1 ^ (-N'⁻¹) +
      β t (dist z.1 z.2) * q'.snd.rnDeriv M'.reference z.2 ^ (-N'⁻¹))
        ∂(q.map (me.prodCongr me)) = _
  rw [(me.prodCongr me).measurableEmbedding.lintegral_map _]
  refine lintegral_congr_ae ?_
  filter_upwards [h0ae, h1ae] with z hz0 hz1
  change β (1 - t) (dist (me z.1) (me z.2)) * q'.fst.rnDeriv M'.reference (me z.1) ^ (-N'⁻¹) +
      β t (dist (me z.1) (me z.2)) * q'.snd.rnDeriv M'.reference (me z.2) ^ (-N'⁻¹) = _
  rw [(isoME_isometry e).dist_eq z.1 z.2, hz0, hz1]

private theorem renyiEntropy_map_eq {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (N' : ℝ) {μ : Measure X} [SigmaFinite μ]
    (hμ : μ ≪ M.reference) :
    renyiEntropy N' M'.reference (μ.map e) = renyiEntropy N' M.reference μ := by
  rw [renyiEntropy_def, renyiEntropy_def]
  exact internalEnergy_map_eq e (Measurable.neg (measurable_id.mul (by fun_prop))) hμ

private theorem iso_pullback_props {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') (ν : WassersteinSpace 2 Y)
    (hb : Bornology.IsBounded ((ν : ProbabilityMeasure Y) : Measure Y).support)
    (hac : ((ν : ProbabilityMeasure Y) : Measure Y) ≪ M'.reference) :
    Bornology.IsBounded (((isoW e).symm ν : ProbabilityMeasure X) : Measure X).support ∧
      (((isoW e).symm ν : ProbabilityMeasure X) : Measure X) ≪ M.reference := by
  rw [coe_isoW_symm e ν]; exact ⟨isBounded_support_map e.symm hb, ac_map e.symm hac⟩

private theorem isoOptimalCoupling_map {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y}
    (e : MetricMeasureIso M M') {ν₀ ν₁ : WassersteinSpace 2 Y} {q : Measure (X × X)}
    (hq : IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
      (((isoW e).symm ν₀ : ProbabilityMeasure X) : Measure X)
      (((isoW e).symm ν₁ : ProbabilityMeasure X) : Measure X)) :
    IsOptimalCoupling (fun z : Y × Y ↦ edist z.1 z.2 ^ (2 : ℝ))
      (q.map (Prod.map (isoME e) (isoME e)))
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
  let me := isoME e
  have hν_eq : ∀ ν : WassersteinSpace 2 Y,
      (((isoW e).symm ν : ProbabilityMeasure X) : Measure X).map me =
        ((ν : ProbabilityMeasure Y) : Measure Y) := fun ν ↦ by
    change (((isoW e).symm ν : ProbabilityMeasure X) : Measure X).map e = _
    rw [← coe_isoW e ((isoW e).symm ν), (isoW e).apply_symm_apply ν]
  rw [← hν_eq ν₀, ← hν_eq ν₁]
  exact IsOptimalCoupling.map me me <| by simpa only [me, (isoME_isometry e).edist_eq] using hq

/-- `DistortedCurvatureDimension` is invariant under metric-measure isomorphisms. -/
theorem distortedCurvatureDimension_of_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} {β : ℝ → ℝ → ℝ → ℝ≥0∞} {N : ℝ} (e : MetricMeasureIso M M')
    (h : M.DistortedCurvatureDimension β N) : M'.DistortedCurvatureDimension β N := by
  refine ⟨support_eq_univ_of_iso e h.support_eq_univ, fun ν₀ ν₁ hb₀ hν₀ hb₁ hν₁ ↦ ?_⟩
  let Ψ := isoW e
  obtain ⟨hμ₀b, hμ₀ac⟩ := iso_pullback_props e ν₀ hb₀ hν₀
  obtain ⟨hμ₁b, hμ₁ac⟩ := iso_pullback_props e ν₁ hb₁ hν₁
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    h.exists_isOptimalCoupling_isGeodesicSegment hμ₀b hμ₀ac hμ₁b hμ₁ac
  simp only [ENNReal.toReal_ofNat] at hq
  have : SigmaFinite q.fst := by rw [hq.toIsCoupling.fst_eq]; infer_instance
  have : SigmaFinite q.snd := by rw [hq.toIsCoupling.snd_eq]; infer_instance
  refine ⟨_, by simpa only [ENNReal.toReal_ofNat] using isoOptimalCoupling_map e hq, Ψ ∘ γ,
    by simpa only [Ψ, (isoW e).apply_symm_apply] using hγ.comp_isometry Ψ.isometry,
    fun t ht ↦ ?_⟩
  obtain ⟨hbt, hact, hrent⟩ := hall t ht
  refine ⟨by rw [Function.comp_apply, coe_isoW e (γ t)]; exact isBounded_support_map e hbt,
    by rw [Function.comp_apply, coe_isoW e (γ t)]; exact ac_map e hact, fun N' hN' ↦ ?_⟩
  rw [Function.comp_apply, coe_isoW e (γ t), renyiEntropy_map_eq e N' hact,
    distortedRenyiEntropy_map_eq e (β N') N'
      (hq.toIsCoupling.fst_eq ▸ hμ₀ac) (hq.toIsCoupling.snd_eq ▸ hμ₁ac) t]
  exact hrent N' hN'

/-- `CD*(K, N)` is invariant under metric-measure isomorphisms. -/
theorem reducedCurvatureDimension_of_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} {K N : ℝ} (e : MetricMeasureIso M M')
    (h : M.ReducedCurvatureDimension K N) : M'.ReducedCurvatureDimension K N := by
  rw [MetricMeasureSpace.reducedCurvatureDimension_iff] at h ⊢
  exact distortedCurvatureDimension_of_iso e h

/-- `CD(K, N)` is invariant under metric-measure isomorphisms. -/
theorem curvatureDimension_of_iso {M : MetricMeasureSpace X}
    {M' : MetricMeasureSpace Y} {K N : ℝ} (e : MetricMeasureIso M M')
    (h : M.CurvatureDimension K N) : M'.CurvatureDimension K N := by
  rw [MetricMeasureSpace.curvatureDimension_iff] at h ⊢
  intro ν₀ ν₁ hν₀ hν₁ hb₀ hb₁; let Ψ := isoW e
  obtain ⟨hμ₀b, hμ₀ac⟩ := iso_pullback_props e ν₀ hb₀ hν₀
  obtain ⟨hμ₁b, hμ₁ac⟩ := iso_pullback_props e ν₁ hb₁ hν₁
  obtain ⟨q, hq, γ, hγ, hall⟩ := h hμ₀ac hμ₁ac hμ₀b hμ₁b
  have : SigmaFinite q.fst := by rw [hq.toIsCoupling.fst_eq]; infer_instance
  have : SigmaFinite q.snd := by rw [hq.toIsCoupling.snd_eq]; infer_instance
  have hq' := isoOptimalCoupling_map e hq
  refine ⟨_, hq', Ψ ∘ γ,
    by simpa only [Ψ, (isoW e).apply_symm_apply] using hγ.comp_isometry Ψ.isometry,
    fun t ht ↦ ?_⟩
  obtain ⟨hact, hbt, hrent⟩ := hall t ht
  refine ⟨by rw [Function.comp_apply, coe_isoW e (γ t)]; exact ac_map e hact,
    by rw [Function.comp_apply, coe_isoW e (γ t)]; exact isBounded_support_map e hbt,
    fun N' hN' ↦ ?_⟩
  rw [Function.comp_apply, coe_isoW e (γ t), renyiEntropy_map_eq e N' hact]
  have hdre := distortedRenyiEntropy_map_eq e (distortionTau K N') N'
    (hq.toIsCoupling.fst_eq ▸ hμ₀ac) (hq.toIsCoupling.snd_eq ▸ hμ₁ac) t
  rw [distortedRenyiEntropy_def, distortedRenyiEntropy_def, hq'.toIsCoupling.fst_eq,
    hq'.toIsCoupling.snd_eq, hq.toIsCoupling.fst_eq, hq.toIsCoupling.snd_eq] at hdre
  exact (hrent N' hN').trans_eq hdre.symm

/-- `RCD(K, ∞)` is invariant under metric-measure isomorphisms. -/
theorem isRCDInfinity_of_iso {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y} {K : ℝ}
    (e : MetricMeasureIso M M') (h : IsRCDInfinity M K) : IsRCDInfinity M' K :=
  (isRCDInfinity_def M' K).2
    ⟨curvatureDimensionInfinity_of_iso e ((isRCDInfinity_def M K).1 h).1,
      isInfinitesimallyHilbertian_of_iso e ((isRCDInfinity_def M K).1 h).2⟩

/-- `RCD(K, N)` is invariant under metric-measure isomorphisms. -/
theorem isRCD_of_iso {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y} {K N : ℝ}
    (e : MetricMeasureIso M M') (h : IsRCD M K N) : IsRCD M' K N :=
  (isRCD_def M' K N).2
    ⟨curvatureDimension_of_iso e ((isRCD_def M K N).1 h).1,
      isInfinitesimallyHilbertian_of_iso e ((isRCD_def M K N).1 h).2⟩

/-- `RCD*(K, N)` is invariant under metric-measure isomorphisms. -/
theorem isRCDStar_of_iso {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y} {K N : ℝ}
    (e : MetricMeasureIso M M') (h : IsRCDStar M K N) : IsRCDStar M' K N :=
  ⟨reducedCurvatureDimension_of_iso e h.1, isInfinitesimallyHilbertian_of_iso e h.2⟩

/-- Finite-dimensional `RCD(K, ∞)` is invariant under metric-measure isomorphisms. -/
theorem isFiniteDimRCD_of_iso {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y} {K : ℝ}
    (e : MetricMeasureIso M M') (h : IsFiniteDimRCD M K) : IsFiniteDimRCD M' K := by
  obtain ⟨hinf, K', N, hN, hrcd⟩ := (isFiniteDimRCD_def M K).1 h
  exact (isFiniteDimRCD_def M' K).2 ⟨isRCDInfinity_of_iso e hinf, K', N, hN, isRCD_of_iso e hrcd⟩

end MetricMeasureIsoTransport

/-! ### 4. Bakry–Émery $\Gamma_2$, Weighted Bishop–Gromov, and `SobolevH1`–Cheeger Compatibility -/

section BakryEmeryGamma2

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The bilinear carré du champ of the drift Laplacian `Δ_f` equals the Riemannian inner product
of gradients: `Γ(u, v) = ⟨∇u, ∇v⟩`. -/
theorem bilinearCarreDuChamp_weightedLaplacian (f : M → ℝ) {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    bilinearCarreDuChamp (weightedLaplacian I f) u v x =
      inner ℝ (mgradient I u x) (mgradient I v x) := by
  rw [bilinearCarreDuChamp_apply, weightedLaplacian_mul f hu hv x]; ring

/-- On the diagonal, the carré du champ of the drift Laplacian `Δ_f` equals `‖∇u‖²`. -/
theorem bilinearCarreDuChamp_weightedLaplacian_self (f : M → ℝ) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    bilinearCarreDuChamp (weightedLaplacian I f) u u x = ‖mgradient I u x‖ ^ 2 := by
  rw [bilinearCarreDuChamp_weightedLaplacian I f hu hu x, real_inner_self_eq_norm_sq]

/-- The **Bakry–Émery iterated carré du champ** operator
`Γ₂(u)(x) = (1/2) Δ_f(‖∇u‖²)(x) - ⟨∇u(x), ∇(Δ_f u)(x)⟩`. -/
def bakryEmeryGamma2 (f u : M → ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * weightedLaplacian I f (fun y ↦ ‖mgradient I u y‖ ^ 2) x -
    inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I f u) x)

/-- Definitional unfolding of `PaperLib.BakryEmeryRCD.bakryEmeryGamma2`. -/
theorem bakryEmeryGamma2_def (f u : M → ℝ) (x : M) :
    bakryEmeryGamma2 I f u x =
      (1 / 2 : ℝ) * weightedLaplacian I f (fun y ↦ ‖mgradient I u y‖ ^ 2) x -
        inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I f u) x) := by
  rw [bakryEmeryGamma2]

end Operators

section SmoothGamma2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For smooth `f` and `u`, `bakryEmeryGamma2` matches the iterated carré du champ
`(1/2) Δ_f(Γ(u, u)) - Γ(u, Δ_f u)`. -/
theorem bakryEmeryGamma2_eq_bilinearCarreDuChamp (f : M → ℝ) {u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    bakryEmeryGamma2 I f u x = (1 / 2 : ℝ) *
        weightedLaplacian I f (bilinearCarreDuChamp (weightedLaplacian I f) u u) x -
        bilinearCarreDuChamp (weightedLaplacian I f) u (weightedLaplacian I f u) x := by
  have h1 : bilinearCarreDuChamp (weightedLaplacian I f) u u = fun y ↦ ‖mgradient I u y‖ ^ 2 :=
    funext fun y ↦ bilinearCarreDuChamp_weightedLaplacian_self I f (hu.of_le (by simp)) y
  have hΔ : ContMDiff I 𝓘(ℝ) 2 (weightedLaplacian I f u) :=
    (contMDiff_weightedLaplacian (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hf hu).of_le
      (by simp)
  rw [bakryEmeryGamma2_def, h1,
    bilinearCarreDuChamp_weightedLaplacian I f (hu.of_le (by simp)) hΔ x]

end SmoothGamma2

section BochnerAndLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Finite-dimensional Bakry–Émery `Γ₂` criterion.** If `dim M < N` and
`Ric_f^{N - dim M} ≥ K g`, then `(Δ_f u)² / N + K ‖∇u‖² ≤ Γ₂(u)`. -/
theorem bakryEmeryGamma2_ge_of_bakryEmeryRicciDim_ge {f u : M → ℝ} {K N : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) < N) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      K * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I f (N - (Module.finrank ℝ E : ℝ)) x w w) (x : M) :
    weightedLaplacian I f u x ^ 2 / N + K * ‖mgradient I u x‖ ^ 2 ≤ bakryEmeryGamma2 I f u x := by
  have hboch := bakryEmeryRicciDim_le_weightedLaplacian_norm_sq_mgradient (sub_pos.2 hN) hf hu x
  rw [show (Module.finrank ℝ E : ℝ) + (N - (Module.finrank ℝ E : ℝ)) = N by ring] at hboch
  rw [bakryEmeryGamma2_def]; linarith [hRic x (mgradient I u x)]

/-- **Infinite-dimensional Bakry–Émery `Γ₂` criterion.** If `Ric_f ≥ K g`, then
`K ‖∇u‖² ≤ Γ₂(u)`. -/
theorem bakryEmeryGamma2_ge_of_bakryEmeryRicci_ge {f u : M → ℝ} {K : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hRic : ∀ (x : M) (w : TangentSpace I x), K * ‖w‖ ^ 2 ≤ bakryEmeryRicci I f x w w)
    (x : M) : K * ‖mgradient I u x‖ ^ 2 ≤ bakryEmeryGamma2 I f u x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := weightedLaplacian_norm_sq_mgradient hf hu x b
  have hH2 : 0 ≤ ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2 := by positivity
  rw [bakryEmeryGamma2_def]; linarith [hRic x (mgradient I u x)]

/-- The **Bakry–Émery curvature–dimension lower bound** `BE(K, N)` on a smooth weighted
Riemannian manifold `(M, g, f)` for `K : ℝ` and `N : WithTop ℝ`. When `N = n` is finite, it
requires `dim M ≤ n`, `∇f ≡ 0` if `n = dim M`, and `Ric_f^{n - dim M} ≥ K g`; when `N = ⊤`,
it requires `Ric_f ≥ K g`. -/
def IsBakryEmeryLowerBound (f : M → ℝ) (K : ℝ) (N : WithTop ℝ) : Prop := N.recTopCoe
  (∀ (x : M) (w : TangentSpace I x), K * ‖w‖ ^ 2 ≤ bakryEmeryRicci I f x w w)
  (fun n ↦ (Module.finrank ℝ E : ℝ) ≤ n ∧
    ((Module.finrank ℝ E : ℝ) = n → ∀ x, mgradient I f x = 0) ∧
    ∀ (x : M) (w : TangentSpace I x),
      K * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I f (n - (Module.finrank ℝ E : ℝ)) x w w)

/-- Definitional unfolding of `PaperLib.BakryEmeryRCD.IsBakryEmeryLowerBound`. -/
theorem isBakryEmeryLowerBound_def (f : M → ℝ) (K : ℝ) (N : WithTop ℝ) :
    IsBakryEmeryLowerBound I f K N ↔
      N.recTopCoe
        (∀ (x : M) (w : TangentSpace I x), K * ‖w‖ ^ 2 ≤ bakryEmeryRicci I f x w w)
        (fun n ↦ (Module.finrank ℝ E : ℝ) ≤ n ∧
          ((Module.finrank ℝ E : ℝ) = n → ∀ x, mgradient I f x = 0) ∧
          ∀ (x : M) (w : TangentSpace I x),
            K * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I f (n - (Module.finrank ℝ E : ℝ)) x w w) := Iff.rfl

variable {I}

/-- Characterization of `BE(K, ∞)`. -/
theorem isBakryEmeryLowerBound_top_iff {f : M → ℝ} {K : ℝ} :
    IsBakryEmeryLowerBound I f K ⊤ ↔
      ∀ (x : M) (w : TangentSpace I x), K * ‖w‖ ^ 2 ≤ bakryEmeryRicci I f x w w := Iff.rfl

/-- Characterization of finite-dimensional `BE(K, n)`. -/
theorem isBakryEmeryLowerBound_coe_iff {f : M → ℝ} {K n : ℝ} :
    IsBakryEmeryLowerBound I f K (n : WithTop ℝ) ↔
      (Module.finrank ℝ E : ℝ) ≤ n ∧
        ((Module.finrank ℝ E : ℝ) = n → ∀ x, mgradient I f x = 0) ∧
        ∀ (x : M) (w : TangentSpace I x),
          K * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I f (n - (Module.finrank ℝ E : ℝ)) x w w := Iff.rfl

/-- Curvature monotonicity of `BE(K, N)`: `K' ≤ K` relaxes the lower bound. -/
theorem IsBakryEmeryLowerBound.mono_curv {f : M → ℝ} {K K' : ℝ} {N : WithTop ℝ}
    (h : IsBakryEmeryLowerBound I f K N) (hK : K' ≤ K) : IsBakryEmeryLowerBound I f K' N := by
  cases N with
  | top => exact isBakryEmeryLowerBound_top_iff.2 fun x w ↦
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)).trans (isBakryEmeryLowerBound_top_iff.1 h x w)
  | coe n =>
    obtain ⟨hn, heq, hRic⟩ := isBakryEmeryLowerBound_coe_iff.1 h
    exact isBakryEmeryLowerBound_coe_iff.2 ⟨hn, heq, fun x w ↦
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)).trans (hRic x w)⟩

/-- Dimension monotonicity of `BE(K, N)`: `N ≤ N'` relaxes the dimension bound. -/
theorem IsBakryEmeryLowerBound.mono_dim {f : M → ℝ} {K : ℝ} {N N' : WithTop ℝ}
    (h : IsBakryEmeryLowerBound I f K N) (hN : N ≤ N') : IsBakryEmeryLowerBound I f K N' := by
  cases N with
  | top => obtain rfl := top_le_iff.1 hN; exact h
  | coe n =>
    obtain ⟨hn, heq, hRic⟩ := isBakryEmeryLowerBound_coe_iff.1 h
    cases N' with
    | top =>
      refine isBakryEmeryLowerBound_top_iff.2 fun x w ↦ (hRic x w).trans ?_
      rcases eq_or_lt_of_le hn with hdim | hdim
      · rw [bakryEmeryRicciDim_apply, mgradient_eq_zero_iff.1 (heq hdim x)]; simp
      · exact bakryEmeryRicciDim_le_bakryEmeryRicci (sub_pos.2 hdim) x w
    | coe n' =>
      have hnn' : n ≤ n' := WithTop.coe_le_coe.1 hN
      refine isBakryEmeryLowerBound_coe_iff.2 ⟨hn.trans hnn', fun h' ↦ heq (by linarith),
        fun x w ↦ (hRic x w).trans ?_⟩
      rcases eq_or_lt_of_le hn with hdim | hdim
      · rw [bakryEmeryRicciDim_apply, bakryEmeryRicciDim_apply,
          mgradient_eq_zero_iff.1 (heq hdim x)]; simp
      · rw [bakryEmeryRicciDim_apply, bakryEmeryRicciDim_apply, sub_le_sub_iff_left]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sub_pos.2 hdim) (sub_le_sub_right hnn' _)) (mul_self_nonneg _)

/-- Finite-dimensional `BE(K, n)` with `dim M < n` implies the `Γ₂` inequality. -/
theorem IsBakryEmeryLowerBound.bakryEmeryGamma2_ge_coe {f : M → ℝ} {K n : ℝ}
    (h : IsBakryEmeryLowerBound I f K (n : WithTop ℝ)) (hn : (Module.finrank ℝ E : ℝ) < n)
    {u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    weightedLaplacian I f u x ^ 2 / n + K * ‖mgradient I u x‖ ^ 2 ≤ bakryEmeryGamma2 I f u x :=
  bakryEmeryGamma2_ge_of_bakryEmeryRicciDim_ge I hn hf hu
    (isBakryEmeryLowerBound_coe_iff.1 h).2.2 x

/-- Infinite-dimensional `BE(K, ∞)` implies the `Γ₂` inequality. -/
theorem IsBakryEmeryLowerBound.bakryEmeryGamma2_ge_top {f : M → ℝ} {K : ℝ}
    (h : IsBakryEmeryLowerBound I f K ⊤) {u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    K * ‖mgradient I u x‖ ^ 2 ≤ bakryEmeryGamma2 I f u x :=
  bakryEmeryGamma2_ge_of_bakryEmeryRicci_ge I hf hu (isBakryEmeryLowerBound_top_iff.1 h) x

end BochnerAndLowerBound

section WeightedBishopGromovBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M]

local instance instContRiem_bakryEmeryRCD :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Weighted Bishop–Gromov volume ratio bound** from `BE(-κ, n)`. -/
theorem IsBakryEmeryLowerBound.weightedVolumeMeasure_ball_ratio_le {h : M → ℝ} {n κ : ℝ}
    (hBE : IsBakryEmeryLowerBound I h (-κ) (n : WithTop ℝ))
    (hdim : 2 ≤ Module.finrank ℝ E) (hh : ContMDiff I 𝓘(ℝ) 2 h) (hκ : 0 ≤ κ)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (weightedVolumeMeasure I M h).real (Metric.ball p R) ≤
      (R / r) ^ n * Real.exp (Real.sqrt ((n - 1) * κ) * (R - r)) *
        (weightedVolumeMeasure I M h).real (Metric.ball p r) :=
  let ⟨hn, heq, hRic⟩ := isBakryEmeryLowerBound_coe_iff.1 hBE
  TauCeti.Manifold.weightedVolumeMeasure_ball_ratio_le hdim hh hn heq hκ hRic p hr hrR

/-- **Weighted Bishop–Gromov exponential volume doubling** from `BE(-κ, n)`. -/
theorem IsBakryEmeryLowerBound.weightedVolumeMeasure_ball_doubling_exp {h : M → ℝ} {n κ : ℝ}
    (hBE : IsBakryEmeryLowerBound I h (-κ) (n : WithTop ℝ))
    (hdim : 2 ≤ Module.finrank ℝ E) (hh : ContMDiff I 𝓘(ℝ) 2 h) (hκ : 0 ≤ κ)
    (p : M) {r : ℝ} (hr : 0 < r) :
    (weightedVolumeMeasure I M h).real (Metric.ball p (2 * r)) ≤
      2 ^ n * Real.exp (Real.sqrt ((n - 1) * κ) * r) *
        (weightedVolumeMeasure I M h).real (Metric.ball p r) :=
  let ⟨hn, heq, hRic⟩ := isBakryEmeryLowerBound_coe_iff.1 hBE
  TauCeti.Manifold.weightedVolumeMeasure_ball_doubling_exp hdim hh hn heq hκ hRic p hr

end WeightedBishopGromovBridge

end BakryEmeryGamma2

section SobolevCheegerCompatibility

section LocalSlope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- At any differentiability point `x`, the metric local Lipschitz constant of `f : M → ℝ` is
bounded above by the Riemannian gradient norm `‖∇f(x)‖ₑ`. -/
theorem localLipschitzConstant_le_enorm_mgradient {f : M → ℝ} (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    localLipschitzConstant f x ≤ ‖mgradient I f x‖ₑ := by
  rw [← ofReal_norm, norm_mgradient_eq_norm_mvfderiv, ofReal_norm]
  let idL : TangentSpace I x →L[ℝ] E :=
    (LinearMap.id (R := ℝ) (M := E) : TangentSpace I x →ₗ[ℝ] E).toContinuousLinearMap
  have hstep : ∀ n : ℕ, localLipschitzConstant f x ≤
      ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) *
        (‖mvfderiv I f x‖ₑ + ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * ‖idL‖ₑ) := fun n ↦ by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    have hr : 1 < 1 + ε := lt_add_of_pos_right 1 hε
    have htend : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] (extChartAt I x x)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(continuousAt_extChartAt x).tendsto, Eventually.of_forall fun y ↦ mem_range_self _⟩
    refine localLipschitzConstant_le_of_eventually_le <| nhdsWithin_le_nhds ?_
    filter_upwards [htend.eventually (hf.hasMFDerivAt.2.isLittleO.bound hε),
      extChartAt_source_mem_nhds (I := I) x,
      eventually_enorm_apply_extChartAt_sub_le (I := I) (F := ℝ) x hr,
      eventually_enorm_apply_extChartAt_sub_le (I := I) (F := E) x hr]
      with y hy_o hy_src hyℝ hyE
    rw [writtenInExtChartAt_apply_extChartAt hy_src,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source (I := I) x)] at hy_o
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hy_o
    change ‖f y - f x - mvfderiv I f x (extChartAt I x y - extChartAt I x x)‖ ≤
      ε * ‖idL (extChartAt I x y - extChartAt I x x)‖ at hy_o
    have htri : ‖f y - f x‖ ≤ ‖mvfderiv I f x (extChartAt I x y - extChartAt I x x)‖ +
        ε * ‖idL (extChartAt I x y - extChartAt I x x)‖ := by
      have h1 := norm_add_le (f y - f x - mvfderiv I f x (extChartAt I x y - extChartAt I x x))
        (mvfderiv I f x (extChartAt I x y - extChartAt I x x))
      rw [sub_add_cancel] at h1; linarith
    calc edist (f y) (f x) = ‖f y - f x‖ₑ := eDist_eq_eNorm_sub (f y) (f x)
      _ ≤ ‖mvfderiv I f x (extChartAt I x y - extChartAt I x x)‖ₑ +
            ENNReal.ofReal ε * ‖idL (extChartAt I x y - extChartAt I x x)‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hε.le,
            ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal htri
      _ ≤ ENNReal.ofReal (1 + ε) * ‖mvfderiv I f x‖ₑ * edist x y +
            ENNReal.ofReal ε * (ENNReal.ofReal (1 + ε) * ‖idL‖ₑ * edist x y) :=
          add_le_add (hyℝ (mvfderiv I f x)) (mul_le_mul_of_nonneg_left (hyE idL) zero_le)
      _ = ENNReal.ofReal (1 + ε) * (‖mvfderiv I f x‖ₑ + ENNReal.ofReal ε * ‖idL‖ₑ) *
            edist y x := by rw [edist_comm]; ring
  have htinv_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htinv_r
  have ht1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) :=
    ENNReal.ofReal_one ▸ (ENNReal.continuous_ofReal.tendsto 1).comp <| by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add htinv_r
  have ht2 : Tendsto (fun n : ℕ ↦ ‖mvfderiv I f x‖ₑ + ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * ‖idL‖ₑ)
      atTop (𝓝 ‖mvfderiv I f x‖ₑ) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const htinv (Or.inr eNorm_lt_top.ne))
  have hmul := ENNReal.Tendsto.mul ht1 (Or.inl one_ne_zero) ht2 (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hmul; exact ge_of_tendsto hmul (Eventually.of_forall hstep)

end LocalSlope

section GlobalSobolevCheeger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem memLp_smooth (u : C^∞⟮I, M; ℝ⟯) : MemLp u 2 (riemannianVolume I M) :=
  let ⟨C, hC⟩ := (isCompact_univ.image (map_continuous u).norm).bddAbove
  MemLp.of_bound (map_continuous u).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC ⟨x, Set.mem_univ _, rfl⟩)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem lipschitzWith_smooth (u : C^∞⟮I, M; ℝ⟯) : ∃ C : ℝ≥0, LipschitzWith C u := by
  have hgnorm : Continuous fun x ↦ ‖mgradient I u x‖ :=
    continuous_norm_mgradient (u.contMDiff.of_le (by simp))
  obtain ⟨B, hB⟩ := (isCompact_univ.image hgnorm).bddAbove
  let C : ℝ≥0 := ⟨max B 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hC0 : C ≠ 0 :=
    NNReal.coe_ne_zero.1 (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right B 1)))
  refine ⟨C, fun x y ↦ ?_⟩; rw [IsRiemannianManifold.out (I := I) x y]
  refine edist_le_mul_riemannianEDist (u.contMDiff.of_le (by simp)) hC0 (fun p v ↦ ?_) x y
  have hle : ‖mvfderiv I u p v‖ ≤ C * ‖v‖ := by
    rw [← inner_mgradient]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hB ⟨p, Set.mem_univ _, rfl⟩).trans (le_max_left B 1)) (norm_nonneg _))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- On a compact Riemannian manifold, twice the Cheeger energy of a smooth function in `L²` is
at most its `H¹` Dirichlet energy `∫ ‖∇u‖² dV`. -/
theorem two_mul_cheegerEnergy_toLp_ofSmooth_le_dirichletForm (u : C^∞⟮I, M; ℝ⟯) :
    2 * cheegerEnergy (riemannianVolume I M) (SobolevH1.toLp (SobolevH1.ofSmooth u)) ≤
      ENNReal.ofReal (SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u)) := by
  obtain ⟨C, hC⟩ := lipschitzWith_smooth (I := I) u; have hu := memLp_smooth (I := I) u
  have htoLp : SobolevH1.toLp (SobolevH1.ofSmooth u) = hu.toLp u :=
    Lp.ext <| (SobolevH1.toLp_ofSmooth_ae_eq u).trans hu.coeFn_toLp.symm
  rw [htoLp, SobolevH1.dirichletForm_ofSmooth]
  have hle : 2 * cheegerEnergy (riemannianVolume I M) (hu.toLp u) ≤
      2 * ((∫⁻ x, localLipschitzConstant u x ^ 2 ∂riemannianVolume I M) / 2) := by
    gcongr; exact cheegerEnergy_le_lintegral hC hu
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)] at hle; refine hle.trans ?_
  have hint : Integrable (fun x ↦ ‖mgradient I u x‖ ^ 2) (riemannianVolume I M) :=
    (continuous_norm_sq_mgradient (u.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [real_inner_self_eq_norm_sq]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_mono fun x ↦ ?_
  have hloc := localLipschitzConstant_le_enorm_mgradient x
    ((u.contMDiff.of_le (by simp)).mdifferentiableAt one_ne_zero)
  calc localLipschitzConstant u x ^ 2 ≤ ‖mgradient I u x‖ₑ ^ 2 := by gcongr
    _ = ENNReal.ofReal (‖mgradient I u x‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- On a compact Riemannian manifold, twice the Cheeger energy of every `w ∈ H¹(M)` is bounded
above by the `H¹` Dirichlet energy `D(w, w)`. -/
theorem two_mul_cheegerEnergy_toLp_le_dirichletForm (w : SobolevH1 I M) :
    2 * cheegerEnergy (riemannianVolume I M) (SobolevH1.toLp w) ≤
      ENNReal.ofReal (SobolevH1.dirichletForm w w) := by
  induction w using SobolevH1.induction_on with
  | hp =>
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro w hw
    change ¬ (2 * cheegerEnergy (riemannianVolume I M) (SobolevH1.toLp w) ≤
      ENNReal.ofReal (SobolevH1.dirichletForm w w)) at hw
    obtain ⟨r, hr1, hr2⟩ := exists_between (not_le.1 hw)
    have hLSC : LowerSemicontinuous fun v : SobolevH1 I M ↦
        2 * cheegerEnergy (riemannianVolume I M) (SobolevH1.toLp v) :=
      ((ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).comp_lowerSemicontinuous
        lowerSemicontinuous_cheegerEnergy (fun _ _ h ↦ by gcongr)).comp SobolevH1.toLp.continuous
    have hC : Continuous fun v : SobolevH1 I M ↦ ENNReal.ofReal (SobolevH1.dirichletForm v v) :=
      ENNReal.continuous_ofReal.comp ((SobolevH1.dirichletForm (I := I) (M := M)).continuous₂.comp
        (continuous_id.prodMk continuous_id))
    filter_upwards [(hC.tendsto w).eventually (gt_mem_nhds hr1), hLSC w r hr2] with v hv1 hv2
    exact (hv1.trans hv2).not_ge
  | h u => exact two_mul_cheegerEnergy_toLp_ofSmooth_le_dirichletForm u

private theorem cheegerEnergy_toLp_ne_top (w : SobolevH1 I M) :
    cheegerEnergy (riemannianVolume I M) (SobolevH1.toLp w) ≠ ⊤ := fun htop ↦ by
  have h := two_mul_cheegerEnergy_toLp_le_dirichletForm w
  rw [htop, ENNReal.mul_top (by norm_num)] at h; exact not_le_of_gt ENNReal.ofReal_lt_top h

private def toCheegerLM : SobolevH1 I M →ₗ[ℝ] CheegerSobolevSpace (riemannianVolume I M) where
  toFun w := CheegerSobolevSpace.mk (SobolevH1.toLp w) (cheegerEnergy_toLp_ne_top w)
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

private theorem norm_toCheegerLM_le (w : SobolevH1 I M) : ‖toCheegerLM w‖ ≤ 1 * ‖w‖ := by
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [CheegerSobolevSpace.norm_sq, SobolevH1.norm_sq_eq_dirichletForm_add]
  simp only [toCheegerLM, LinearMap.coe_mk, AddHom.coe_mk, CheegerSobolevSpace.toLp_mk]
  have hr :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (two_mul_cheegerEnergy_toLp_le_dirichletForm w)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (SobolevH1.dirichletForm_self_nonneg w)] at hr; linarith

/-- Continuous linear embedding `H¹(M) →L[ℝ] CheegerSobolevSpace (riemannianVolume I M)` on a
compact Riemannian manifold, showing `‖w‖_{Cheeger} ≤ ‖w‖_{H¹}`. -/
def toCheegerSobolevSpace : SobolevH1 I M →L[ℝ] CheegerSobolevSpace (riemannianVolume I M) :=
  toCheegerLM.mkContinuous 1 norm_toCheegerLM_le

/-- The `L²` value of `toCheegerSobolevSpace w` coincides with `SobolevH1.toLp w`. -/
@[simp]
theorem toLp_toCheegerSobolevSpace (w : SobolevH1 I M) :
    CheegerSobolevSpace.toLp (riemannianVolume I M) (toCheegerSobolevSpace w) =
      SobolevH1.toLp w := by simp [toCheegerSobolevSpace, toCheegerLM]

/-- `toCheegerSobolevSpace` is norm-nonincreasing: `‖toCheegerSobolevSpace w‖ ≤ ‖w‖`. -/
theorem norm_toCheegerSobolevSpace_le (w : SobolevH1 I M) :
    ‖toCheegerSobolevSpace w‖ ≤ ‖w‖ :=
  (toCheegerSobolevSpace (I := I) (M := M) |>.le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

end GlobalSobolevCheeger

end SobolevCheegerCompatibility

/-! ### 5. Pointed Measured Gromov–Hausdorff Links and Concrete Witnesses -/

section PointedMGHAndWitnesses

/-- A metric-measure isomorphism `e : M ≃ᵢ M'` sends `x` to `e x` with zero pointed
Gromov–Hausdorff distance. -/
theorem pointedGHDist_eq_zero_of_metricMeasureIso {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {M : MetricMeasureSpace X} {M' : MetricMeasureSpace Y} (e : MetricMeasureIso M M') (x : X) :
    Metric.pointedGHDist x (e x) = 0 := Metric.pointedGHDist_eq_zero_of_isometryEquiv
  { toEquiv := e.toEquiv
    isometry_toFun := fun a b ↦ by
      simpa [MetricMeasureIso.toEquiv_apply] using e.isometry.edist_eq a b }
  (MetricMeasureIso.toEquiv_apply e x)

/-- Constant sequences of a metric-measure space converge in the pointed measured
Gromov–Hausdorff sense. -/
theorem tendstoPointedMGH_const_of_metricMeasureSpace {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (M : MetricMeasureSpace Y) (q : Y) :
    PaperLib.GromovHausdorff.TendstoPointedMGH (fun _ ↦ Y) (fun _ ↦ M.reference) (fun _ ↦ q)
      M.reference q := PaperLib.GromovHausdorff.tendstoPointedMGH_const M.reference q
  fun D _ ↦ (M.finite_bounded (ball q D) isBounded_ball).ne

/-- **Witness 1 (Counterexample).** `pairDiracMetricMeasure` is infinitesimally Hilbertian yet
fails `RCD*(K, N)` for all `K, N : ℝ`, since its support is `{0, 1} ≠ univ`. -/
theorem pairDiracMetricMeasure_not_isRCDStar (K N : ℝ) :
    ¬ IsRCDStar pairDiracMetricMeasure K N := by
  intro h
  have hmem : (2 : ℝ) ∈ pairDiracMetricMeasure.support := h.support_eq_univ ▸ Set.mem_univ _
  have hpos := (pairDiracMetricMeasure.mem_support_iff 2).1 hmem (ball (2 : ℝ) 2⁻¹)
    (ball_mem_nhds 2 (by norm_num))
  have h0 : (0 : ℝ) ∉ ball (2 : ℝ) 2⁻¹ := by norm_num [Metric.mem_ball, Real.dist_eq]
  have h1 : (1 : ℝ) ∉ ball (2 : ℝ) 2⁻¹ := by norm_num [Metric.mem_ball, Real.dist_eq]
  simp [Set.indicator_of_notMem, h0, h1] at hpos

/-- **Witness 2 (Smooth Bakry–Émery manifold).** On `ℝ²` equipped with the quadratic potential
`f(y) = (K / 2) ‖y‖²`, the Bakry–Émery Ricci tensor equals `K g` despite flat Ricci curvature. -/
theorem bakryEmeryRicci_euclidean_quadratic (K : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    bakryEmeryRicci 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ (K / 2) * ‖y‖ ^ 2) x u v =
      K * inner ℝ u v := by
  let F := EuclideanSpace ℝ (Fin 2); let f : F → ℝ := fun y ↦ (K / 2) * ‖y‖ ^ 2
  have hfd : fderiv ℝ f = ⇑(K • (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) := by
    ext y w
    have hdn : DifferentiableAt ℝ (fun z : F ↦ ‖z‖ ^ 2) y :=
      (contDiff_norm_sq ℝ (E := F) (n := 2)).differentiable (by norm_num) y
    rw [fderiv_const_mul hdn, fderiv_norm_sq_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hgrad_eq : gradient f = fun y : F ↦ K • y := funext fun y ↦ ext_inner_right ℝ fun w ↦ by
    rw [inner_gradient_left, hfd]; simp [real_inner_smul_left]
  have hgrad : DifferentiableAt ℝ (gradient f) x := hgrad_eq ▸ differentiableAt_id.const_smul K
  rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space,
    LinearMap.zero_apply, LinearMap.zero_apply, zero_add]
  change hessian 𝓘(ℝ, F) f x u v = _
  rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply, hfd,
    ContinuousLinearMap.fderiv, inner_tangentSpace_vectorSpace]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]; rw [innerSL_apply_apply]

/-- The quadratic Bakry–Émery space `(ℝ², (K / 2) ‖y‖²)` satisfies `BE(K, ∞)`. -/
theorem isBakryEmeryLowerBound_euclidean_quadratic (K : ℝ) :
    IsBakryEmeryLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (K / 2) * ‖y‖ ^ 2) K ⊤ :=
  isBakryEmeryLowerBound_top_iff.2 fun x w ↦ by
    rw [bakryEmeryRicci_euclidean_quadratic K x w w, real_inner_self_eq_norm_sq]

/-- Smooth `Γ₂` lower bound on `(ℝ², (K / 2) ‖y‖²)`: `K ‖∇u‖² ≤ Γ₂(u)`. -/
theorem bakryEmeryGamma2_euclidean_quadratic (K : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    K * ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u x‖ ^ 2 ≤
      bakryEmeryGamma2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (K / 2) * ‖y‖ ^ 2) u x :=
  (isBakryEmeryLowerBound_euclidean_quadratic K).bakryEmeryGamma2_ge_top
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff hu x

/-- Whenever `K ≠ 0`, `(ℝ², (K / 2) ‖y‖²)` satisfies `BE(K', N)` for no finite `N : ℝ`. -/
theorem not_isBakryEmeryLowerBound_euclidean_quadratic_finite {K : ℝ} (hK : K ≠ 0) (K' N : ℝ) :
    ¬ IsBakryEmeryLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (K / 2) * ‖y‖ ^ 2) K' (N : WithTop ℝ) := by
  let F := EuclideanSpace ℝ (Fin 2); let f : F → ℝ := fun y ↦ (K / 2) * ‖y‖ ^ 2
  intro h; obtain ⟨hdim, heq, hRic⟩ := isBakryEmeryLowerBound_coe_iff.1 h
  have hfin : (Module.finrank ℝ F : ℝ) = 2 := by simp [F]
  rw [hfin] at hdim heq hRic
  let e₀ : F := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hfd (x : F) : mvfderiv 𝓘(ℝ, F) f x ((NormedSpace.fromTangentSpace x).symm e₀) =
      K * inner ℝ x e₀ := by
    have hdn : DifferentiableAt ℝ (fun z : F ↦ ‖z‖ ^ 2) x :=
      (contDiff_norm_sq ℝ (E := F) (n := 2)).differentiable (by norm_num) x
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_const_mul hdn, fderiv_norm_sq_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rcases eq_or_lt_of_le hdim with rfl | hN2
  · have hmv := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace e₀).symm e₀))
      (mgradient_eq_zero_iff.1 (heq rfl e₀))
    rw [hfd e₀, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one] at hmv; exact hK hmv
  · have hm : 0 < N - 2 := sub_pos.2 hN2
    set R : ℝ := √((N - 2) * (max (K - K') 0 + 1)) / |K|
    have hR2 : K ^ 2 * R ^ 2 = (N - 2) * (max (K - K') 0 + 1) := by
      dsimp only [R]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]; field_simp [hK]
    let x : F := R • e₀
    let w : TangentSpace 𝓘(ℝ, F) x := (NormedSpace.fromTangentSpace x).symm e₀
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq, he₀, one_pow]
    have hineq := hRic x w
    rw [hw_sq, mul_one, bakryEmeryRicciDim_apply, bakryEmeryRicci_euclidean_quadratic,
      real_inner_self_eq_norm_sq, hw_sq, mul_one, hfd x] at hineq
    have hin : inner ℝ x e₀ = R := by
      dsimp only [x]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
    have hprod : (N - 2)⁻¹ * (K * R * (K * R)) = max (K - K') 0 + 1 := by
      rw [show K * R * (K * R) = K ^ 2 * R ^ 2 by ring, hR2]; field_simp [hm.ne']
    rw [hin, hprod] at hineq; linarith [le_max_left (K - K') 0]

/-- **Witness 3 (1D weighted line and Gaussian heat kernel).** The standard real line `(ℝ, |·|,
dx)` splits off a `0`-weighted line, satisfies `CD(0, N)` for negative `N`, and its Gaussian heat
kernel attains sharp `p`-Wasserstein contraction at `K = 0` for all `1 ≤ p`. -/
theorem weightedLineMetricMeasure_zero_zero_splits_and_negCD (N : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    SplitsOffWeightedLine (weightedLineMetricMeasure 0 0) 0 ∧
      (weightedLineMetricMeasure 0 0).NegCurvatureDimension 0 N ∧
      gaussianHeatKernelReal.HasSharpWassersteinContraction 0 p := by
  refine ⟨splitsOffWeightedLine_weightedLineMetricMeasure 0 0, ?_,
    gaussianHeatKernelReal_hasSharpWassersteinContraction_zero hp⟩
  have hneg := MetricMeasureSpace.negCurvatureDimension_volume_real N
  have href : (weightedLineMetricMeasure 0 0).reference = volume :=
    weightedLineMetricMeasure_zero_zero_reference
  cases hM : weightedLineMetricMeasure 0 0 with
  | mk r fb => rw [hM] at href; subst href; exact hneg

/-- Pointed measured Gromov–Hausdorff self-convergence of the 1D weighted line
`weightedLineMetricMeasure 0 0`. -/
theorem tendstoPointedMGH_weightedLineMetricMeasure_zero_zero :
    PaperLib.GromovHausdorff.TendstoPointedMGH (fun _ ↦ ℝ)
      (fun _ ↦ (weightedLineMetricMeasure 0 0).reference) (fun _ ↦ (0 : ℝ))
      (volume : Measure ℝ) (0 : ℝ) := by
  rw [weightedLineMetricMeasure_zero_zero_reference]
  exact PaperLib.GromovHausdorff.tendstoPointedMGH_const (volume : Measure ℝ) (0 : ℝ) fun _ _ ↦
    isBounded_ball.measure_lt_top.ne

end PointedMGHAndWitnesses

end PaperLib.BakryEmeryRCD
