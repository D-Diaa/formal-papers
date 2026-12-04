module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.LpMollification
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytical Helpers for DiPerna–Lions Time Modification and Strong $L^q_{\mathrm{loc}}$ Traces

Provides the modular analytical ingredients required to construct the continuous-in-time Borel
representative `uMod` in `TimeModification`:

1. **Uniform-integrability renormalizer** $\varphi_A(s) = |s| - A \arctan(|s|/A)$ and its
   $L^{p'}$ power composition $\psi_{A, p'}(s) = \varphi_A(|s|^{p'})$ ($1 \le p' < \infty$): $C^1$
   regularity, bounded derivative, defect bounds, and tail coercivity $|s|^{p'} \le 2\psi_{A,p'}(s)$
   for $|s|^{p'} \ge 4A$.
2. **Strict-convexity Bregman renormalizer** $\beta_{\sqrt{}}(s) = \sqrt{s^2 + 1} - 1$: $C^1$
   regularity, bounded derivative $|\beta'_{\sqrt{}}| \le 1$, and convergence in measure /
   $L^1_{\mathrm{loc}}$ from vanishing Bregman divergence on compact balls.
3. **Dyadic step-function joint Borel representative**: given a curve $u_{\mathrm{raw}} : [0, T] \to
   L^{p'}$ continuous into $L^1_{\mathrm{loc}}$, constructs a jointly Borel measurable `uMod`
   agreeing a.e. with $u_{\mathrm{raw}}(t)$ at every single $t \in [0, T]$.
4. **Distributional time-pairing continuous representative**: upgrades a weak-derivative pairing
   $\int_0^T f(t) \eta'(t)\, dt = -\int_0^T g(t) \eta(t)\, dt$ on $(0, T)$ to a continuous
   primitive $F$ on $[0, T]$ agreeing with $f$ a.e. on $(0, T)$.
5. **Logarithmic spatial cutoff** `timeModLogCutoff R x` with $(1 + \|x\|) \|\nabla \eta_R(x)\|
   \le C / R$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.arctanTailRenorm`
- `MeasureTheory.ContinuityTransportProof.arctanTailRpowRenorm`
- `MeasureTheory.ContinuityTransportProof.sqrtBregmanRenorm`
- `MeasureTheory.ContinuityTransportProof.tendstoInMeasure_of_tendsto_bregman_sqrt`
- `MeasureTheory.ContinuityTransportProof.exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one`
- `MeasureTheory.ContinuityTransportProof.exists_continuousOn_primitive_of_weak_deriv`
- `MeasureTheory.ContinuityTransportProof.timeModLogCutoff`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Uniform-Integrability Renormalizers $\varphi_A$ and $\psi_{A, p'}$ -/

section ArctanTailRenorm

/-- Uniform-integrability tail renormalizer $\varphi_A(s) = |s| - A \arctan(|s| / A)$ for $A \ge 1$.
Smooth ($C^1$) at $s = 0$ because $|s| - A \arctan(|s|/A) = O(|s|^3)$ near $0$, with derivative
$\mathrm{sgn}(s) \cdot s^2 / (s^2 + A^2)$. -/
def arctanTailRenorm (A s : ℝ) : ℝ := |s| - A * Real.arctan (|s| / A)

/-- Pointwise evaluation of `arctanTailRenorm`. -/
@[simp, grind =]
lemma arctanTailRenorm_apply (A s : ℝ) :
    arctanTailRenorm A s = |s| - A * Real.arctan (|s| / A) := rfl

lemma arctanTailRenorm_zero (A : ℝ) : arctanTailRenorm A 0 = 0 := by
  simp [arctanTailRenorm]

lemma arctanTailRenorm_neg (A s : ℝ) : arctanTailRenorm A (-s) = arctanTailRenorm A s := by
  simp [arctanTailRenorm, abs_neg]

lemma arctanTailRenorm_nonneg {A : ℝ} (hA : 0 ≤ A) (s : ℝ) : 0 ≤ arctanTailRenorm A s := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · simp [arctanTailRenorm]
  · rw [arctanTailRenorm_apply, sub_nonneg, mul_comm, ← le_div_iff₀ hApos]
    exact Real.arctan_le_self (div_nonneg (abs_nonneg s) hApos.le)

lemma arctanTailRenorm_le_abs {A : ℝ} (hA : 0 ≤ A) (s : ℝ) : arctanTailRenorm A s ≤ |s| := by
  rw [arctanTailRenorm_apply, sub_le_self_iff]
  exact mul_nonneg hA (Real.arctan_nonneg.mpr (div_nonneg (abs_nonneg s) hA))

lemma abs_le_two_mul_arctanTailRenorm {A : ℝ} (hA : 0 < A) {s : ℝ} (hs : 4 * A ≤ |s|) :
    |s| ≤ 2 * arctanTailRenorm A s := by
  rw [arctanTailRenorm_apply]
  have hpi_le : Real.arctan (|s| / A) ≤ 2 :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_four])
  have hpi : A * Real.arctan (|s| / A) ≤ 2 * A :=
    (mul_le_mul_of_nonneg_left hpi_le hA.le).trans_eq (mul_comm A 2)
  linarith

private lemma sub_arctan_le_sq {u : ℝ} (hu : 0 ≤ u) : u - Real.arctan u ≤ u ^ 2 := by
  have hmvt : ‖(u - Real.arctan u) - (0 - Real.arctan 0)‖ ≤ u * ‖u - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun x : ℝ ↦ x - Real.arctan x)
      (fun x _ ↦ differentiableAt_id.sub (Real.differentiableAt_arctan x))
      (fun x hx ↦ ?_) (convex_Icc 0 u) (Set.left_mem_Icc.mpr hu)
      (Set.right_mem_Icc.mpr hu)
    have hd : deriv (fun x : ℝ ↦ x - Real.arctan x) x = x ^ 2 / (1 + x ^ 2) := by
      have h := (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      rw [show (fun x : ℝ ↦ x - Real.arctan x) = id - Real.arctan from rfl, h.deriv]
      field_simp; ring
    rw [hd, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)),
      div_le_iff₀ (by positivity)]
    rcases le_or_gt x 1 with hx1 | hx1
    · nlinarith [sq_nonneg x, hx.1, hx.2]
    · have h1 : x * 1 ≤ x * x := by nlinarith
      nlinarith [sq_nonneg x, hx.1, hx.2]
  have hpos : 0 ≤ u - Real.arctan u := sub_nonneg.mpr (Real.arctan_le_self hu)
  simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hpos,
    abs_of_nonneg hu] at hmvt
  nlinarith

lemma tendsto_arctanTailRenorm_atTop (s : ℝ) :
    Tendsto (fun A : ℝ ↦ arctanTailRenorm A s) atTop (𝓝 0) := by
  have hdiff : ∀ {A : ℝ}, 0 < A →
      ‖arctanTailRenorm A s‖ ≤ |s| ^ 2 / A := fun {A} hA ↦ by
    have hnn := arctanTailRenorm_nonneg hA.le s
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, arctanTailRenorm_apply]
    set u : ℝ := |s| / A
    have hu : 0 ≤ u := div_nonneg (abs_nonneg s) hA.le
    have hle_u2 : u - Real.arctan u ≤ u ^ 2 := sub_arctan_le_sq hu
    have hrew : |s| - A * Real.arctan (|s| / A) = A * (u - Real.arctan u) := by
      dsimp only [u]; field_simp [hA.ne']
    rw [hrew]
    calc A * (u - Real.arctan u) ≤ A * u ^ 2 := mul_le_mul_of_nonneg_left hle_u2 hA.le
      _ = |s| ^ 2 / A := by dsimp only [u]; field_simp [hA.ne']
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ |s| ^ 2 / x) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  exact hdiff hA

private noncomputable def arctanTailBranch (A s : ℝ) : ℝ := s - A * Real.arctan (s / A)

private lemma hasDerivAt_arctanTailBranch {A : ℝ} (hA : 0 < A) (s : ℝ) :
    HasDerivAt (arctanTailBranch A) (s ^ 2 / (s ^ 2 + A ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ A * Real.arctan (x / A))
      (A * (1 / (1 + (s / A) ^ 2) * (1 / A))) s :=
    ((hasDerivAt_id s).div_const A).arctan.const_mul A
  have h2 := (hasDerivAt_id s).sub h1
  convert h2 using 1
  · ext x; simp [arctanTailBranch, div_eq_mul_inv]
  · have hpos : s ^ 2 + A ^ 2 ≠ 0 := by positivity
    field_simp [hA.ne']
    ring

lemma hasDerivAt_arctanTailRenorm {A : ℝ} (hA : 0 < A) (s : ℝ) :
    HasDerivAt (arctanTailRenorm A)
      (if 0 ≤ s then s ^ 2 / (s ^ 2 + A ^ 2) else -(s ^ 2 / (s ^ 2 + A ^ 2))) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hbr := (hasDerivAt_arctanTailBranch hA (-s)).comp s (hasDerivAt_neg s)
    have hev : arctanTailRenorm A =ᶠ[𝓝 s] fun x ↦ arctanTailBranch A (-x) :=
      Filter.Eventually.mono (Iio_mem_nhds hs) fun x hx ↦ by
        simp [arctanTailRenorm, arctanTailBranch, abs_of_neg hx]
    refine (hbr.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [not_le.mpr hs]
  · have h0 : (if (0 : ℝ) ≤ 0 then (0 : ℝ) ^ 2 / (0 ^ 2 + A ^ 2)
        else -((0 : ℝ) ^ 2 / (0 ^ 2 + A ^ 2))) = 0 := by simp
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [arctanTailRenorm_zero, sub_zero, smul_zero, zero_add]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hball : Metric.ball (0 : ℝ) (c * A) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (mul_pos hc hA)
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hnn := arctanTailRenorm_nonneg hA.le h
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    set u : ℝ := |h| / A
    have hmvt : u - Real.arctan u ≤ u ^ 2 :=
      sub_arctan_le_sq (div_nonneg (abs_nonneg h) hA.le)
    have hbound : arctanTailRenorm A h ≤ |h| ^ 2 / A := by
      have hrew : arctanTailRenorm A h = A * (u - Real.arctan u) := by
        dsimp only [arctanTailRenorm, u]; field_simp [hA.ne']
      rw [hrew]
      calc A * (u - Real.arctan u) ≤ A * u ^ 2 := mul_le_mul_of_nonneg_left hmvt hA.le
        _ = |h| ^ 2 / A := by dsimp only [u]; field_simp [hA.ne']
    refine hbound.trans ?_
    rw [div_le_iff₀ hA, sq]
    have h1 : |h| ≤ c * A := hh.le
    calc |h| * |h| ≤ (c * A) * |h| := mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
      _ = c * |h| * A := by ring
  · have hbr := hasDerivAt_arctanTailBranch hA s
    have hev : arctanTailRenorm A =ᶠ[𝓝 s] arctanTailBranch A :=
      Filter.Eventually.mono (Ioi_mem_nhds hs) fun x hx ↦ by
        simp [arctanTailRenorm, arctanTailBranch, abs_of_pos hx]
    refine (hbr.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [hs.le]

lemma deriv_arctanTailRenorm {A : ℝ} (hA : 0 < A) (s : ℝ) :
    deriv (arctanTailRenorm A) s =
      if 0 ≤ s then s ^ 2 / (s ^ 2 + A ^ 2) else -(s ^ 2 / (s ^ 2 + A ^ 2)) :=
  (hasDerivAt_arctanTailRenorm hA s).deriv

lemma contDiff_arctanTailRenorm {A : ℝ} (hA : 0 < A) : ContDiff ℝ 1 (arctanTailRenorm A) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_arctanTailRenorm hA s).differentiableAt, ?_⟩
  rw [show deriv (arctanTailRenorm A) =
      (fun s ↦ if 0 ≤ s then s ^ 2 / (s ^ 2 + A ^ 2) else -(s ^ 2 / (s ^ 2 + A ^ 2))) from
    funext (deriv_arctanTailRenorm hA)]
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun x hx ↦ by
    subst hx; simp
  · exact (continuous_pow 2).div ((continuous_pow 2).add continuous_const)
      fun x ↦ (by dsimp; positivity : x ^ 2 + A ^ 2 ≠ 0)
  · exact ((continuous_pow 2).div ((continuous_pow 2).add continuous_const)
      fun x ↦ (by dsimp; positivity : x ^ 2 + A ^ 2 ≠ 0)).neg

lemma abs_deriv_arctanTailRenorm_le {A : ℝ} (hA : 0 < A) (s : ℝ) :
    |deriv (arctanTailRenorm A) s| ≤ 1 := by
  rw [deriv_arctanTailRenorm hA s]
  have hpos : 0 < s ^ 2 + A ^ 2 := by positivity
  have hle : s ^ 2 / (s ^ 2 + A ^ 2) ≤ 1 := (div_le_one hpos).mpr (by linarith [sq_nonneg A])
  split_ifs <;> simp [abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), hle]

lemma deriv_arctanTailRenorm_eq_sign {A : ℝ} (hA : 0 < A) (s : ℝ) :
    deriv (arctanTailRenorm A) s =
      (if 0 ≤ s then 1 else -1) * (s ^ 2 / (s ^ 2 + A ^ 2)) := by
  rw [deriv_arctanTailRenorm hA s]
  split_ifs <;> ring

lemma abs_mul_deriv_arctanTailRenorm_le {A : ℝ} (hA : 0 < A) (s : ℝ) :
    s * deriv (arctanTailRenorm A) s = |s| * (s ^ 2 / (s ^ 2 + A ^ 2)) := by
  rw [deriv_arctanTailRenorm_eq_sign hA s]
  by_cases hs : 0 ≤ s
  · simp [hs, abs_of_nonneg hs]
  · simp [hs, abs_of_neg (lt_of_not_ge hs)]

lemma arctanTailRenorm_defect_nonneg {A : ℝ} (hA : 0 < A) (s : ℝ) :
    0 ≤ s * deriv (arctanTailRenorm A) s - arctanTailRenorm A s := by
  rw [abs_mul_deriv_arctanTailRenorm_le hA s, arctanTailRenorm_apply, sub_nonneg]
  set u : ℝ := |s| / A
  have hu : 0 ≤ u := div_nonneg (abs_nonneg s) hA.le
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.arctan x - x / (1 + x ^ 2)) (Set.Ici 0) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.arctan x - x / (1 + x ^ 2)) (Set.Ici 0) :=
      fun x _ ↦ (Real.continuousAt_arctan.comp continuousAt_id).continuousWithinAt.sub
        ((continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2))
          (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)).continuousWithinAt)
    have hder : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivWithinAt
        (fun y : ℝ ↦ Real.arctan y - y / (1 + y ^ 2))
        (1 / (1 + x ^ 2) - (1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2)
        (interior (Set.Ici 0)) x := fun x _ ↦ by
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
      exact ((Real.hasDerivAt_arctan x).sub
        ((hasDerivAt_id x).div hden (by positivity))).hasDerivWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hder fun x _ ↦ ?_
    have heq : 1 / (1 + x ^ 2) - (1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2 =
        2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by field_simp; ring
    rw [heq]; positivity
  have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [Real.arctan_zero, zero_div, sub_zero] at hge
  have hrew1 : A * (u / (1 + u ^ 2)) = |s| * (A ^ 2 / (s ^ 2 + A ^ 2)) := by
    dsimp only [u]; field_simp [hA.ne']; rw [sq_abs]; ring
  have hrew2 : |s| - |s| * (s ^ 2 / (s ^ 2 + A ^ 2)) = |s| * (A ^ 2 / (s ^ 2 + A ^ 2)) := by
    have hpos : s ^ 2 + A ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have h1 : |s| * (A ^ 2 / (s ^ 2 + A ^ 2)) ≤ A * Real.arctan (|s| / A) := by
    rw [← hrew1]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) hA.le
  linarith [hrew2]

lemma arctanTailRenorm_defect_le {A : ℝ} (hA : 0 < A) (s : ℝ) :
    s * deriv (arctanTailRenorm A) s - arctanTailRenorm A s ≤ 2 * arctanTailRenorm A s := by
  set u : ℝ := |s| / A
  have hu : 0 ≤ u := div_nonneg (abs_nonneg s) hA.le
  have hmono : MonotoneOn
      (fun x : ℝ ↦ x * (3 + 2 * x ^ 2) / (1 + x ^ 2) - 3 * Real.arctan x) (Set.Ici 0) := by
    have hcont : ContinuousOn
        (fun x : ℝ ↦ x * (3 + 2 * x ^ 2) / (1 + x ^ 2) - 3 * Real.arctan x) (Set.Ici 0) :=
      fun x _ ↦ (((continuousAt_id.mul (continuousAt_const.add
        (continuousAt_const.mul (continuousAt_id.pow 2)))).div
        (continuousAt_const.add (continuousAt_id.pow 2))
        (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)).sub
        (continuousAt_const.mul
          (Real.continuousAt_arctan.comp continuousAt_id))).continuousWithinAt
    have hder : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivWithinAt
        (fun y : ℝ ↦ y * (3 + 2 * y ^ 2) / (1 + y ^ 2) - 3 * Real.arctan y)
        (((1 * (3 + 2 * x ^ 2) + x * (2 * (2 * x))) * (1 + x ^ 2) -
            x * (3 + 2 * x ^ 2) * (2 * x)) / (1 + x ^ 2) ^ 2 -
          3 * (1 / (1 + x ^ 2))) (interior (Set.Ici 0)) x := fun x _ ↦ by
      have h32 : HasDerivAt (fun y : ℝ ↦ 3 + 2 * y ^ 2) (2 * (2 * x)) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 2).const_add 3 using 1; ring
      have hnum : HasDerivAt (fun y : ℝ ↦ y * (3 + 2 * y ^ 2))
          (1 * (3 + 2 * x ^ 2) + x * (2 * (2 * x))) x :=
        (hasDerivAt_id x).mul h32
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
      exact ((hnum.div hden (by positivity)).sub
        ((Real.hasDerivAt_arctan x).const_mul 3)).hasDerivWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hder fun x _ ↦ ?_
    have heq :
        ((1 * (3 + 2 * x ^ 2) + x * (2 * (2 * x))) * (1 + x ^ 2) -
          x * (3 + 2 * x ^ 2) * (2 * x)) / (1 + x ^ 2) ^ 2 -
          3 * (1 / (1 + x ^ 2)) =
        2 * x ^ 4 / (1 + x ^ 2) ^ 2 := by
      field_simp; ring
    rw [heq]; positivity
  have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [zero_mul, zero_div, Real.arctan_zero, mul_zero, sub_zero] at hge
  have hineq := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) hA.le
  rw [abs_mul_deriv_arctanTailRenorm_le hA s, arctanTailRenorm_apply]
  have hrew : A * (u * (3 + 2 * u ^ 2) / (1 + u ^ 2)) =
      3 * |s| - |s| * (s ^ 2 / (s ^ 2 + A ^ 2)) := by
    dsimp only [u]; field_simp [hA.ne']; rw [sq_abs]; ring
  linarith [hineq, hrew]

/-- Composition $\psi_{A, p'}(s) = \varphi_A(|s|^{p'})$ for $1 \le p' < \infty$ and $A > 0$.
Provides a $C^1(\mathbb{R})$ balance renormalizer with $|\psi_{A, p'}(s)| \le |s|^{p'}$,
$|s \psi'_{A, p'}(s)| \le p' |s|^{p'}$, defect $|\mathrm{defect}(\psi_{A, p'}, s)| \le
(3 p' + 1) \psi_{A, p'}(s)$, and $|s|^{p'} \le 2 \psi_{A, p'}(s)$ when $|s|^{p'} \ge 4 A$. -/
def arctanTailRpowRenorm (A q s : ℝ) : ℝ := arctanTailRenorm A (|s| ^ q)

@[simp, grind =]
lemma arctanTailRpowRenorm_apply (A q s : ℝ) :
    arctanTailRpowRenorm A q s = arctanTailRenorm A (|s| ^ q) := rfl

lemma arctanTailRpowRenorm_zero {A q : ℝ} (hq : q ≠ 0) :
    arctanTailRpowRenorm A q 0 = 0 := by
  simp [arctanTailRpowRenorm, Real.zero_rpow hq]

lemma arctanTailRpowRenorm_nonneg {A : ℝ} (hA : 0 ≤ A) (q s : ℝ) :
    0 ≤ arctanTailRpowRenorm A q s :=
  arctanTailRenorm_nonneg hA _

lemma arctanTailRpowRenorm_le_abs_rpow {A : ℝ} (hA : 0 ≤ A) (q s : ℝ) :
    arctanTailRpowRenorm A q s ≤ |s| ^ q := by
  have h := arctanTailRenorm_le_abs hA (|s| ^ q)
  rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)] at h

lemma abs_rpow_le_two_mul_arctanTailRpowRenorm {A : ℝ} (hA : 0 < A) (q : ℝ) {s : ℝ}
    (hs : 4 * A ≤ |s| ^ q) :
    |s| ^ q ≤ 2 * arctanTailRpowRenorm A q s := by
  have h := abs_le_two_mul_arctanTailRenorm hA (s := |s| ^ q)
    (by rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)])
  rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)] at h

lemma tendsto_arctanTailRpowRenorm_atTop (q s : ℝ) :
    Tendsto (fun A : ℝ ↦ arctanTailRpowRenorm A q s) atTop (𝓝 0) :=
  tendsto_arctanTailRenorm_atTop (|s| ^ q)

lemma hasDerivAt_arctanTailRpowRenorm {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (s : ℝ) :
    HasDerivAt (arctanTailRpowRenorm A q)
      (deriv (arctanTailRenorm A) (|s| ^ q) *
        (if 0 ≤ s then q * s ^ (q - 1) else -(q * (-s) ^ (q - 1)))) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ q) (-(q * (-s) ^ (q - 1))) s := by
      have h := (Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_pos.mpr hs).ne')).comp s
        (hasDerivAt_neg s)
      exact h.congr_deriv (by ring)
    have hcomp := (hasDerivAt_arctanTailRenorm hA ((-s) ^ q)).comp s hpow
    have hev : arctanTailRpowRenorm A q =ᶠ[𝓝 s] fun x ↦ arctanTailRenorm A ((-x) ^ q) :=
      Filter.Eventually.mono (Iio_mem_nhds hs) fun x hx ↦ by
        simp [arctanTailRpowRenorm, abs_of_neg hx]
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [deriv_arctanTailRenorm hA, abs_of_neg hs]
    simp [not_le.mpr hs]
  · have hderiv0 : deriv (arctanTailRenorm A) (|(0 : ℝ)| ^ q) *
        (if (0 : ℝ) ≤ 0 then q * (0 : ℝ) ^ (q - 1) else -(q * (-(0 : ℝ)) ^ (q - 1))) = 0 := by
      simp [Real.zero_rpow (by linarith : q ≠ 0), deriv_arctanTailRenorm hA]
    rw [hderiv0, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [arctanTailRpowRenorm_zero (by linarith : q ≠ 0), sub_zero, smul_zero, zero_add]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hball : Metric.ball (0 : ℝ) (min 1 (c * A)) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (lt_min zero_lt_one (mul_pos hc hA))
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhc : |h| < c * A := hh.trans_le (min_le_right _ _)
    have hnn := arctanTailRpowRenorm_nonneg hA.le q h
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    set u : ℝ := |h| ^ q / A
    have hmvt : u - Real.arctan u ≤ u ^ 2 :=
      sub_arctan_le_sq (div_nonneg (Real.rpow_nonneg (abs_nonneg h) q) hA.le)
    have hbound : arctanTailRpowRenorm A q h ≤ (|h| ^ q) ^ 2 / A := by
      have hrew : arctanTailRpowRenorm A q h = A * (u - Real.arctan u) := by
        dsimp only [arctanTailRpowRenorm, arctanTailRenorm, u]
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) q)]
        field_simp [hA.ne']
      rw [hrew]
      calc A * (u - Real.arctan u) ≤ A * u ^ 2 := mul_le_mul_of_nonneg_left hmvt hA.le
        _ = (|h| ^ q) ^ 2 / A := by dsimp only [u]; field_simp [hA.ne']
    have hpow_le : |h| ^ q ≤ |h| := by
      rcases eq_or_lt_of_le (abs_nonneg h) with h0 | hpos
      · simp [← h0, Real.zero_rpow (by linarith : q ≠ 0)]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hh1.le hq).trans_eq (Real.rpow_one |h|)
    have hsq_le : (|h| ^ q) ^ 2 ≤ |h| ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg h) q) hpow_le 2
    refine hbound.trans ((div_le_div_iff_of_pos_right hA).mpr hsq_le |>.trans ?_)
    rw [div_le_iff₀ hA, sq]
    calc |h| * |h| ≤ (c * A) * |h| := mul_le_mul_of_nonneg_right hhc.le (abs_nonneg h)
      _ = c * |h| * A := by ring
  · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * s ^ (q - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hcomp := (hasDerivAt_arctanTailRenorm hA (s ^ q)).comp s hpow
    have hev : arctanTailRpowRenorm A q =ᶠ[𝓝 s] fun x ↦ arctanTailRenorm A (x ^ q) :=
      Filter.Eventually.mono (Ioi_mem_nhds hs) fun x hx ↦ by
        simp [arctanTailRpowRenorm, abs_of_pos hx]
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [deriv_arctanTailRenorm hA, abs_of_pos hs]
    simp [hs.le]

lemma deriv_arctanTailRpowRenorm {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (s : ℝ) :
    deriv (arctanTailRpowRenorm A q) s =
      deriv (arctanTailRenorm A) (|s| ^ q) *
        (if 0 ≤ s then q * s ^ (q - 1) else -(q * (-s) ^ (q - 1))) :=
  (hasDerivAt_arctanTailRpowRenorm hA hq s).deriv

lemma contDiff_arctanTailRpowRenorm {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) :
    ContDiff ℝ 1 (arctanTailRpowRenorm A q) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · have heq : arctanTailRpowRenorm A 1 = arctanTailRenorm A :=
      funext fun s ↦ by simp [arctanTailRpowRenorm]
    rw [heq]; exact contDiff_arctanTailRenorm hA
  · refine contDiff_one_iff_deriv.mpr
      ⟨fun s ↦ (hasDerivAt_arctanTailRpowRenorm hA hq s).differentiableAt, ?_⟩
    rw [show deriv (arctanTailRpowRenorm A q) = (fun s ↦ deriv (arctanTailRenorm A) (|s| ^ q) *
        (if 0 ≤ s then q * s ^ (q - 1) else -(q * (-s) ^ (q - 1)))) from
      funext (deriv_arctanTailRpowRenorm hA hq)]
    have hphi_cont : Continuous (fun s : ℝ ↦ deriv (arctanTailRenorm A) (|s| ^ q)) :=
      ((contDiff_arctanTailRenorm hA).continuous_deriv le_rfl).comp
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    refine hphi_cont.mul (Continuous.if_le
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))
      (continuous_const.mul (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith))).neg
      continuous_const continuous_id fun x hx ↦ by
        subst hx; simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)])

lemma abs_mul_deriv_arctanTailRpowRenorm_eq {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (s : ℝ) :
    s * deriv (arctanTailRpowRenorm A q) s =
      q * (|s| ^ q * deriv (arctanTailRenorm A) (|s| ^ q)) := by
  rw [deriv_arctanTailRpowRenorm hA hq s]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpow : (-s) * (-s) ^ (q - 1) = (-s) ^ q := by
      rw [mul_comm, ← Real.rpow_add_one (neg_pos.mpr hs).ne', sub_add_cancel]
    simp only [not_le.mpr hs, ↓reduceIte, abs_of_neg hs]
    linear_combination q * deriv (arctanTailRenorm A) ((-s) ^ q) * hpow
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have hpow : s * s ^ (q - 1) = s ^ q := by
      rw [mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel]
    simp only [hs.le, ↓reduceIte, abs_of_pos hs]
    linear_combination q * deriv (arctanTailRenorm A) (s ^ q) * hpow

lemma abs_mul_deriv_arctanTailRpowRenorm_le {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (s : ℝ) :
    |s * deriv (arctanTailRpowRenorm A q) s| ≤ q * |s| ^ q := by
  rw [abs_mul_deriv_arctanTailRpowRenorm_eq hA hq s, abs_mul, abs_mul,
    abs_of_pos (by linarith : 0 < q),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)]
  calc q * (|s| ^ q * |deriv (arctanTailRenorm A) (|s| ^ q)|)
      ≤ q * (|s| ^ q * 1) := by
        gcongr
        exact abs_deriv_arctanTailRenorm_le hA _
    _ = q * |s| ^ q := by ring

lemma abs_defect_arctanTailRpowRenorm_le {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (s : ℝ) :
    |s * deriv (arctanTailRpowRenorm A q) s - arctanTailRpowRenorm A q s| ≤
      (3 * q + 1) * arctanTailRpowRenorm A q s := by
  have h1 := abs_mul_deriv_arctanTailRpowRenorm_eq hA hq s
  set r : ℝ := |s| ^ q
  have hr : 0 ≤ r := Real.rpow_nonneg (abs_nonneg s) q
  have hφ_nn : 0 ≤ arctanTailRenorm A r := arctanTailRenorm_nonneg hA.le r
  have hdef_nn : 0 ≤ r * deriv (arctanTailRenorm A) r - arctanTailRenorm A r :=
    arctanTailRenorm_defect_nonneg hA r
  have hdef_le :
      r * deriv (arctanTailRenorm A) r - arctanTailRenorm A r ≤ 2 * arctanTailRenorm A r :=
    arctanTailRenorm_defect_le hA r
  have hr_deriv_le : r * deriv (arctanTailRenorm A) r ≤ 3 * arctanTailRenorm A r := by linarith
  have hr_deriv_nn : 0 ≤ r * deriv (arctanTailRenorm A) r := by linarith
  rw [h1, arctanTailRpowRenorm_apply]
  change |q * (r * deriv (arctanTailRenorm A) r) - arctanTailRenorm A r| ≤
    (3 * q + 1) * arctanTailRenorm A r
  rw [abs_le]
  constructor
  · have hq0 : 0 ≤ q * (r * deriv (arctanTailRenorm A) r) := mul_nonneg (by linarith) hr_deriv_nn
    nlinarith
  · have hq_le : q * (r * deriv (arctanTailRenorm A) r) ≤ q * (3 * arctanTailRenorm A r) :=
      mul_le_mul_of_nonneg_left hr_deriv_le (by linarith)
    linarith

end ArctanTailRenorm

/-! ### Section 2: Strict-Convexity Bregman Renormalizer $\sqrt{s^2 + 1} - 1$ -/

section SqrtBregmanRenorm

/-- Strictly convex $C^1$ distributional renormalizer $\beta_{\sqrt{}}(s) = \sqrt{s^2 + 1} - 1$
with $|\beta'_{\sqrt{}}| \le 1$, usable at every exponent $1 \le p' \le \infty$. -/
def sqrtBregmanRenorm (s : ℝ) : ℝ := √(s ^ 2 + 1) - 1

@[simp, grind =]
lemma sqrtBregmanRenorm_apply (s : ℝ) : sqrtBregmanRenorm s = √(s ^ 2 + 1) - 1 := rfl

lemma sqrtBregmanRenorm_zero : sqrtBregmanRenorm 0 = 0 := by
  simp [sqrtBregmanRenorm]

lemma hasDerivAt_sqrtBregmanRenorm (s : ℝ) :
    HasDerivAt sqrtBregmanRenorm (s / √(s ^ 2 + 1)) s := by
  convert (((hasDerivAt_pow 2 s).add_const 1).sqrt (by positivity)).sub_const 1 using 1
  · ext x; simp [sqrtBregmanRenorm]
  · ring

lemma deriv_sqrtBregmanRenorm (s : ℝ) :
    deriv sqrtBregmanRenorm s = s / √(s ^ 2 + 1) :=
  (hasDerivAt_sqrtBregmanRenorm s).deriv

lemma contDiff_sqrtBregmanRenorm : ContDiff ℝ 1 sqrtBregmanRenorm := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_sqrtBregmanRenorm s).differentiableAt, ?_⟩
  rw [show deriv sqrtBregmanRenorm = fun s : ℝ ↦ s / √(s ^ 2 + 1) from
    funext deriv_sqrtBregmanRenorm]
  exact continuous_id.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
    fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma abs_deriv_sqrtBregmanRenorm_le (s : ℝ) : |deriv sqrtBregmanRenorm s| ≤ 1 := by
  rw [deriv_sqrtBregmanRenorm, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
    (Real.sqrt_sq_eq_abs s ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg 1]))

/-- Bregman divergence of $\beta_{\sqrt{}}(s) = \sqrt{s^2 + 1} - 1$:
$D_\beta(a, b) = \beta(a) - \beta(b) - \beta'(b)(a - b)$. -/
def bregmanSqrt (a b : ℝ) : ℝ :=
  sqrtBregmanRenorm a - sqrtBregmanRenorm b - deriv sqrtBregmanRenorm b * (a - b)

@[simp, grind =]
lemma bregmanSqrt_apply (a b : ℝ) :
    bregmanSqrt a b =
      sqrtBregmanRenorm a - sqrtBregmanRenorm b - deriv sqrtBregmanRenorm b * (a - b) := rfl

lemma bregmanSqrt_eq_exact (a b : ℝ) :
    bregmanSqrt a b = (a - b) ^ 2 /
      (√(b ^ 2 + 1) * (√(a ^ 2 + 1) * √(b ^ 2 + 1) + a * b + 1)) := by
  have ha : 0 < √(a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_a : √(a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq_b : √(b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hpos_sum : 0 < √(a ^ 2 + 1) * √(b ^ 2 + 1) + a * b + 1 := by
    have hcs : |a * b| ≤ √(a ^ 2 + 1) * √(b ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs (a * b), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
    linarith [neg_abs_le (a * b)]
  have hcross : (√(a ^ 2 + 1) * √(b ^ 2 + 1) - (a * b + 1)) *
      (√(a ^ 2 + 1) * √(b ^ 2 + 1) + a * b + 1) = (a - b) ^ 2 := by
    have hmul : (√(a ^ 2 + 1) * √(b ^ 2 + 1)) ^ 2 = (a ^ 2 + 1) * (b ^ 2 + 1) := by
      rw [mul_pow, hsq_a, hsq_b]
    linear_combination hmul
  rw [bregmanSqrt_apply, sqrtBregmanRenorm_apply, sqrtBregmanRenorm_apply, deriv_sqrtBregmanRenorm]
  have hnum : (√(a ^ 2 + 1) - 1) - (√(b ^ 2 + 1) - 1) - b / √(b ^ 2 + 1) * (a - b) =
      (√(a ^ 2 + 1) * √(b ^ 2 + 1) - (a * b + 1)) / √(b ^ 2 + 1) := by
    field_simp [hb.ne']
    linear_combination -hsq_b
  rw [hnum]
  field_simp [hb.ne', hpos_sum.ne']
  exact hcross

lemma bregmanSqrt_nonneg (a b : ℝ) : 0 ≤ bregmanSqrt a b := by
  rw [bregmanSqrt_eq_exact]
  have ha : 0 < √(a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpos_sum : 0 < √(a ^ 2 + 1) * √(b ^ 2 + 1) + a * b + 1 := by
    have hcs : |a * b| ≤ √(a ^ 2 + 1) * √(b ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs (a * b), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
    linarith [neg_abs_le (a * b)]
  positivity

private lemma monotone_div_sqrt_sq_add_one : Monotone (fun t : ℝ ↦ t / √(t ^ 2 + 1)) := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun t ↦ (t ^ 2 + 1) ^ (-(3 / 2 : ℝ)))
    (fun t ↦ ?_) (fun t ↦ Real.rpow_nonneg (by positivity) _)
  have htpos : 0 < t ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + 1)) (t / √(t ^ 2 + 1)) t := by
    convert ((hasDerivAt_pow 2 t).add_const 1).sqrt htpos.ne' using 1; ring
  have hd := (hasDerivAt_id t).div hsq (Real.sqrt_pos.mpr htpos).ne'
  refine hd.congr_deriv ?_
  have hsq2 : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt htpos.le
  have hrpow : (t ^ 2 + 1) ^ (-(3 / 2 : ℝ)) = 1 / ((t ^ 2 + 1) * √(t ^ 2 + 1)) := by
    rw [Real.rpow_neg htpos.le, one_div, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add htpos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow, id_eq]
  field_simp [(Real.sqrt_pos.mpr htpos).ne']
  rw [hsq2]; ring

private lemma bregmanSqrt_lower_of_bounded {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) {c b : ℝ}
    (hb : |b| ≤ R) (hc : |c| ≤ R + 1) (hcb : δ ≤ |c - b|) :
    δ ^ 2 / (4 * (R ^ 2 + 2) * (R + 2)) ≤ bregmanSqrt c b := by
  have hpos_b : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h_b_le : √(b ^ 2 + 1) ≤ R + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_abs b, abs_nonneg b]⟩
  have h_c_le : √(c ^ 2 + 1) ≤ R + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_abs c, abs_nonneg c]⟩
  have hcs : |c * b| ≤ √(c ^ 2 + 1) * √(b ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs (c * b), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c, sq_nonneg b])
  have hsum_nn : 0 < √(c ^ 2 + 1) * √(b ^ 2 + 1) + c * b + 1 := by
    linarith [neg_abs_le (c * b)]
  have h1 : c * b ≤ (R + 1) * R := by
    calc c * b ≤ |c * b| := le_abs_self _
      _ = |c| * |b| := abs_mul _ _
      _ ≤ (R + 1) * R := mul_le_mul hc hb (abs_nonneg b) (by linarith)
  have h2 : √(c ^ 2 + 1) * √(b ^ 2 + 1) + c * b + 1 ≤ 4 * (R ^ 2 + 2) := by
    have h_b_le' : √(b ^ 2 + 1) ≤ R + 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith [sq_abs b, abs_nonneg b]⟩
    have hprod : √(c ^ 2 + 1) * √(b ^ 2 + 1) ≤ (R + 2) * (R + 1) :=
      mul_le_mul h_c_le h_b_le' (Real.sqrt_nonneg _) (by linarith)
    nlinarith [sq_nonneg (R - 1)]
  have hden : √(b ^ 2 + 1) * (√(c ^ 2 + 1) * √(b ^ 2 + 1) + c * b + 1) ≤
      4 * (R ^ 2 + 2) * (R + 2) := by
    rw [mul_comm (4 * (R ^ 2 + 2)) (R + 2)]
    exact mul_le_mul h_b_le h2 hsum_nn.le (by positivity)
  rw [bregmanSqrt_eq_exact]
  calc δ ^ 2 / (4 * (R ^ 2 + 2) * (R + 2))
      ≤ (c - b) ^ 2 / (4 * (R ^ 2 + 2) * (R + 2)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (c - b)]
        exact pow_le_pow_left₀ hδ.le hcb 2
    _ ≤ (c - b) ^ 2 / (√(b ^ 2 + 1) * (√(c ^ 2 + 1) * √(b ^ 2 + 1) + c * b + 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hpos_b hsum_nn) hden

lemma bregmanSqrt_lower_bound {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) {a b : ℝ}
    (hb : |b| ≤ R) (hab : ε ≤ |a - b|) :
    min (ε ^ 2) 1 / (4 * (R ^ 2 + 2) * (R + 2)) ≤ bregmanSqrt a b := by
  by_cases ha : |a| ≤ R + 1
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (bregmanSqrt_lower_of_bounded hR hε hb ha hab)
  · set δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_le_ab : δ ≤ |a - b| := (min_le_left ε 1).trans hab
    have hmin_le : min (ε ^ 2) 1 ≤ δ ^ 2 := by
      rcases le_or_gt ε 1 with hε1 | hε1
      · have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_left hsq1, show δ = ε from min_eq_left hε1]
      · have hsq1 : 1 ≤ ε ^ 2 := by nlinarith
        rw [min_eq_right hsq1, show δ = 1 from min_eq_right hε1.le, one_pow]
    have hlow : ∀ c : ℝ, |c| ≤ R + 1 → δ ≤ |c - b| →
        min (ε ^ 2) 1 / (4 * (R ^ 2 + 2) * (R + 2)) ≤ bregmanSqrt c b := fun c hc hcb ↦
      (div_le_div_of_nonneg_right hmin_le (by positivity)).trans
        (bregmanSqrt_lower_of_bounded hR hδ_pos hb hc hcb)
    have hmon_right : ∀ x y : ℝ, b ≤ x → x ≤ y → bregmanSqrt x b ≤ bregmanSqrt y b := by
      intro x y hbx hxy
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
        (fun z _ ↦ ((contDiff_sqrtBregmanRenorm.continuous.sub continuous_const).sub
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt)
        (fun z _ ↦ (((hasDerivAt_sqrtBregmanRenorm z).sub_const _).sub
          (((hasDerivAt_id z).sub_const b).const_mul
            (deriv sqrtBregmanRenorm b))).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [deriv_sqrtBregmanRenorm, mul_one, sub_nonneg]
          rw [interior_Ici] at hz
          exact monotone_div_sqrt_sq_add_one hz.le)
        hbx (hbx.trans hxy) hxy
    have hmon_left : ∀ x y : ℝ, y ≤ x → x ≤ b → bregmanSqrt x b ≤ bregmanSqrt y b := by
      intro x y hyx hxb
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic b)
        (fun z _ ↦ ((contDiff_sqrtBregmanRenorm.continuous.sub continuous_const).sub
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt)
        (fun z _ ↦ (((hasDerivAt_sqrtBregmanRenorm z).sub_const _).sub
          (((hasDerivAt_id z).sub_const b).const_mul
            (deriv sqrtBregmanRenorm b))).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [deriv_sqrtBregmanRenorm, mul_one, sub_nonpos]
          rw [interior_Iic] at hz
          exact monotone_div_sqrt_sq_add_one hz.le)
        (hyx.trans hxb) hxb hyx
    rcases le_total b a with hba | hab_le
    · refine (hlow (b + δ) ?_ ?_).trans (hmon_right (b + δ) a (by linarith) ?_)
      · exact (abs_add_le b δ).trans (by rw [abs_of_pos hδ_pos]; linarith [min_le_right ε 1])
      · simp [abs_of_pos hδ_pos]
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hδ_le_ab; linarith
    · refine (hlow (b - δ) ?_ ?_).trans (hmon_left (b - δ) a ?_ (by linarith))
      · exact (abs_sub b δ).trans (by rw [abs_of_pos hδ_pos]; linarith [min_le_right ε 1])
      · simp [abs_of_pos hδ_pos]
      · rw [abs_of_nonpos (sub_nonpos.mpr hab_le)] at hδ_le_ab; linarith

lemma integrable_bregmanSqrt_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x ↦ bregmanSqrt (u x) (v x)) μ := by
  have hβ_lip : ∀ s : ℝ, |sqrtBregmanRenorm s| ≤ |s| := fun s ↦ by
    have hnn : 0 ≤ sqrtBregmanRenorm s :=
      sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg s]))
    rw [abs_of_nonneg hnn, sqrtBregmanRenorm_apply, sub_le_iff_le_add]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_abs s, abs_nonneg s])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hm : AEStronglyMeasurable (fun x ↦ bregmanSqrt (u x) (v x)) μ := by
    have h1 :=
      contDiff_sqrtBregmanRenorm.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
    have h2 :=
      contDiff_sqrtBregmanRenorm.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
    have h3 := (contDiff_sqrtBregmanRenorm.continuous_deriv le_rfl).comp_aestronglyMeasurable
      hv.aestronglyMeasurable
    exact (h1.sub h2).sub (h3.mul (hu.aestronglyMeasurable.sub hv.aestronglyMeasurable))
  refine ((hu.norm.add hv.norm).add (hu.norm.add hv.norm)).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [bregmanSqrt_apply, Real.norm_eq_abs]
  have hder : |deriv sqrtBregmanRenorm (v x)| ≤ 1 := abs_deriv_sqrtBregmanRenorm_le _
  have h1 : |sqrtBregmanRenorm (u x) - sqrtBregmanRenorm (v x)| ≤ |u x| + |v x| :=
    (abs_sub _ _).trans (add_le_add (hβ_lip _) (hβ_lip _))
  have h2 : |deriv sqrtBregmanRenorm (v x) * (u x - v x)| ≤ |u x| + |v x| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hder).trans (abs_sub _ _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma tendstoInMeasure_of_tendsto_bregman_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu_int : ∀ n, Integrable (u n) μ)
    (hv_int : Integrable v μ)
    (h_breg : Tendsto (fun n ↦ ∫ x, bregmanSqrt (u n x) (v x) ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ u atTop v := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  by_cases hδ_top : δ = ⊤
  · subst hδ_top; exact ⟨0, fun _ _ ↦ le_top⟩
  have hδ2_ne_top : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδ_top (by norm_num)
  have hδ2_pos : 0 < (δ / 2).toReal :=
    ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' (by norm_num)).ne' hδ2_ne_top
  have hI_fin : ∫⁻ x, ‖v x‖ₑ ∂μ < ⊤ := hv_int.hasFiniteIntegral
  have hR_exists : ∃ R : ℕ, 0 < R ∧ μ {x | (R : ℝ) < |v x|} ≤ δ / 2 := by
    obtain ⟨R, hR⟩ := exists_nat_gt ((∫⁻ x, ‖v x‖ₑ ∂μ).toReal / (δ / 2).toReal)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), ?_⟩
    set R' : ℕ := max R 1
    have hR'_pos : (0 : ℝ) < R' := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    have hmark' : ENNReal.ofReal (R' : ℝ) * μ {x | (R' : ℝ) < |v x|} ≤ ∫⁻ x, ‖v x‖ₑ ∂μ := by
      calc ENNReal.ofReal (R' : ℝ) * μ {x | (R' : ℝ) < |v x|}
          ≤ ENNReal.ofReal (R' : ℝ) * μ {x | ENNReal.ofReal (R' : ℝ) ≤ ‖v x‖ₑ} := by
            gcongr with x
            intro hx
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hx.le
        _ ≤ ∫⁻ x, ‖v x‖ₑ ∂μ :=
            mul_meas_ge_le_lintegral₀ hv_int.aestronglyMeasurable.eNorm (ENNReal.ofReal R')
    have hR'_gt : (∫⁻ x, ‖v x‖ₑ ∂μ).toReal / (δ / 2).toReal < R' :=
      hR.trans_le (Nat.cast_le.mpr (le_max_left R 1))
    have hI_le : ∫⁻ x, ‖v x‖ₑ ∂μ ≤ ENNReal.ofReal (R' : ℝ) * (δ / 2) := by
      rw [← ENNReal.ofReal_toReal hI_fin.ne, ← ENNReal.ofReal_toReal hδ2_ne_top,
        ← ENNReal.ofReal_mul hR'_pos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [div_lt_iff₀ hδ2_pos] at hR'_gt
      linarith
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR'_pos).ne'
      ENNReal.ofReal_ne_top).mp (hmark'.trans hI_le)
  obtain ⟨R, hR_pos, hR_meas⟩ := hR_exists
  set c : ℝ := min (ε ^ 2) 1 / (4 * ((R : ℝ) ^ 2 + 2) * ((R : ℝ) + 2))
  have hc_pos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_breg (c * (δ / 2).toReal) (mul_pos hc_pos hδ2_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : ∫ x, bregmanSqrt (u n x) (v x) ∂μ < c * (δ / 2).toReal := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun x ↦ bregmanSqrt_nonneg _ _)] at hdist
    exact hdist
  set S₁ : Set α := {x | ε ≤ ‖u n x - v x‖ ∧ |v x| ≤ R}
  set S₂ : Set α := {x | (R : ℝ) < |v x|}
  have hsub : {x | ε ≤ ‖u n x - v x‖} ⊆ S₁ ∪ S₂ := fun x hx ↦ by
    by_cases hvx : |v x| ≤ R
    · exact Or.inl ⟨hx, hvx⟩
    · exact Or.inr (lt_of_not_ge hvx)
  have hS₁_meas : μ S₁ ≤ δ / 2 := by
    have h_int_S₁ : c * (μ S₁).toReal ≤ ∫ x, bregmanSqrt (u n x) (v x) ∂μ := by
      have h_breg_int := integrable_bregmanSqrt_of_integrable (hu_int n) hv_int
      have hmS₁ : NullMeasurableSet S₁ μ :=
        (((hu_int n).aestronglyMeasurable.sub
          hv_int.aestronglyMeasurable).norm.aemeasurable.nullMeasurable
            measurableSet_Ici).inter
          (hv_int.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Iic)
      calc c * (μ S₁).toReal
          = ∫ _ in S₁, c ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ x in S₁, bregmanSqrt (u n x) (v x) ∂μ := by
            refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ S₁))
              h_breg_int.integrableOn ?_
            filter_upwards [ae_restrict_mem₀ hmS₁] with x hx
            exact bregmanSqrt_lower_bound (Nat.cast_nonneg R) hε hx.2
              (by simpa [Real.norm_eq_abs] using hx.1)
        _ ≤ ∫ x, bregmanSqrt (u n x) (v x) ∂μ :=
            setIntegral_le_integral h_breg_int (ae_of_all _ fun _ ↦ bregmanSqrt_nonneg _ _)
    have hS₁_real_le : (μ S₁).toReal ≤ (δ / 2).toReal := by
      have hlt_c : c * (μ S₁).toReal < c * (δ / 2).toReal := h_int_S₁.trans_lt hn_lt
      exact (lt_of_mul_lt_mul_left hlt_c hc_pos.le).le
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S₁), ← ENNReal.ofReal_toReal hδ2_ne_top]
    exact ENNReal.ofReal_le_ofReal hS₁_real_le
  calc μ {x | ε ≤ ‖u n x - v x‖}
      ≤ μ (S₁ ∪ S₂) := measure_mono hsub
    _ ≤ μ S₁ + μ S₂ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hS₁_meas hR_meas
    _ = δ := ENNReal.add_halves δ

end SqrtBregmanRenorm

/-! ### Section 3: Jointly Borel Measurable Dyadic Step-Function Representative -/

section DyadicBorelRepresentative

private lemma exists_dyadic_step_modulus {d : ℕ} {T : ℝ} (hT : 0 < T)
    {uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ∀ N : ℕ, ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (uRaw t - uRaw t₀) 1
          (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) :
    ∀ N k : ℕ, ∃ M : ℕ, 0 < M ∧
      ∀ s t : ℝ, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → |t - s| ≤ T / (M : ℝ) →
        eLpNorm (uRaw t - uRaw s) 1
          (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (2 * k) := by
  intro N k
  set ε : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (2 * k)
  have hε_pos : 0 < ε := ENNReal.pow_pos (by simp) _
  have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε_pos.ne' (by norm_num)
  have hcover : ∀ s ∈ Set.Icc 0 T, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, |t - s| < δ →
      eLpNorm (uRaw t - uRaw s) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) < ε / 2 := fun s hs ↦ by
    have ht := (hu_cont N s hs).eventually (gt_mem_nhds hε2_pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
    exact ⟨δ, hδ, fun t ht_mem hts ↦
      hball (by simpa [Real.dist_eq] using hts) ht_mem⟩
  -- Uniform continuity of `t ↦ uRaw t` on the compact `[0, T]` into `Lp ℝ 1 (volume.restrict B_N)`:
  -- Cover `[0, T]` by balls `B(s, δ(s)/2)`, extract finite subcover, take `δ₀ = min (δ(s_i)/2)`.
  choose δ hδ_pos hδ_ball using fun s : Set.Icc 0 T ↦ hcover s.1 s.2
  have h_open : ∀ s : Set.Icc 0 T, IsOpen (Metric.ball (s : ℝ) (δ s / 2)) :=
    fun _ ↦ isOpen_ball
  have h_sub : Set.Icc 0 T ⊆ ⋃ s : Set.Icc 0 T, Metric.ball (s : ℝ) (δ s / 2) := fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨t, ht⟩))⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover _ h_open h_sub
  have hF_ne : F.Nonempty := by
    by_contra hF0
    rw [Finset.not_nonempty_iff_eq_empty] at hF0
    have h0 := hF (Set.left_mem_Icc.mpr hT.le)
    simp [hF0] at h0
  set δ₀ : ℝ := F.inf' hF_ne (fun s ↦ δ s / 2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ half_pos (hδ_pos s)
  obtain ⟨M, hM⟩ := exists_nat_gt (T / δ₀)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun s t hs ht hst ↦ ?_⟩
  have hM'_gt : T / δ₀ < (max M 1 : ℕ) := hM.trans_le (Nat.cast_le.mpr (le_max_left M 1))
  have hM'_pos : (0 : ℝ) < (max M 1 : ℕ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  have hst_lt : |t - s| < δ₀ := by
    refine hst.trans_lt ?_
    rw [div_lt_iff₀ hM'_pos]
    rw [div_lt_iff₀ hδ₀_pos] at hM'_gt
    linarith
  obtain ⟨r, hrF, hsr⟩ := Set.mem_iUnion₂.mp (hF hs)
  have hδ₀_le : δ₀ ≤ δ r / 2 := Finset.inf'_le _ hrF
  have hsr' : |s - (r : ℝ)| < δ r := by
    rw [Metric.mem_ball, Real.dist_eq] at hsr
    linarith [hδ_pos r]
  have htr' : |t - (r : ℝ)| < δ r := by
    rw [Metric.mem_ball, Real.dist_eq] at hsr
    calc |t - (r : ℝ)| = |(t - s) + (s - (r : ℝ))| := by ring_nf
      _ ≤ |t - s| + |s - (r : ℝ)| := abs_add_le _ _
      _ < δ₀ + δ r / 2 := add_lt_add hst_lt hsr
      _ ≤ δ r / 2 + δ r / 2 := add_le_add_left hδ₀_le (δ r / 2)
      _ = δ r := add_halves _
  have h1 := hδ_ball r s hs hsr'
  have h2 := hδ_ball r t ht htr'
  have htri : eLpNorm (uRaw t - uRaw s) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) ≤
      eLpNorm (uRaw t - uRaw r) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) +
      eLpNorm (uRaw r - uRaw s) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) := by
    have heq : uRaw t - uRaw s = (uRaw t - uRaw r) + (uRaw r - uRaw s) := by ring
    rw [heq]
    exact eLpNorm_add_le le_rfl
  have hsym : eLpNorm (uRaw r - uRaw s) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) =
      eLpNorm (uRaw s - uRaw r) 1
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)) := by
    rw [← neg_sub (uRaw s) (uRaw r), eLpNorm_neg]
  rw [hsym] at htri
  exact htri.trans (add_le_add h2.le h1.le |>.trans_eq (ENNReal.add_halves ε))

/-- Construct a jointly Borel measurable representative `uMod` agreeing a.e. with `uRaw t` at EVERY
`t ∈ [0, T]`, from spatial `MemLp` at each `t ∈ [0, T]` and `C([0, T]; L^1_loc(ℝ^d))` continuity. -/
theorem exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p' : ℝ≥0∞} {uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : ∀ t ∈ Set.Icc 0 T, MemLp (uRaw t) p' volume)
    (hu_cont : ∀ N : ℕ, ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (uRaw t - uRaw t₀) 1
          (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) :
    ∃ uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry uMod) ∧
      ∀ t ∈ Set.Icc 0 T, uMod t =ᵐ[volume] uRaw t := by
  have hmod := exists_dyadic_step_modulus hT hu_cont
  choose M hM_pos hM_bound using hmod
  let uMeas : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    if ht : t ∈ Set.Icc 0 T then (hu_mem t ht).aestronglyMeasurable.mk (uRaw t) x else 0
  have huMeas_meas : ∀ t : ℝ, Measurable (uMeas t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 T
    · rw [show uMeas t = (hu_mem t ht).aestronglyMeasurable.mk (uRaw t) from
        funext fun x ↦ dite_eq_left_of_eq_true (eq_true ht)]
      exact (hu_mem t ht).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    · rw [show uMeas t = fun _ ↦ 0 from
        funext fun x ↦ dite_eq_right_of_eq_false (eq_false ht)]
      exact measurable_const
  have huMeas_ae : ∀ t ∈ Set.Icc 0 T, uMeas t =ᵐ[volume] uRaw t := fun t ht ↦ by
    rw [show uMeas t = (hu_mem t ht).aestronglyMeasurable.mk (uRaw t) from
      funext fun x ↦ dite_eq_left_of_eq_true (eq_true ht)]
    exact (hu_mem t ht).aestronglyMeasurable.ae_eq_mk.symm
  let stepIdx : ℕ → ℕ → ℝ → ℕ := fun N k t ↦ min (Nat.floor (t * (M N k : ℝ) / T)) (M N k)
  let stepPt : ℕ → ℕ → ℕ → ℝ := fun N k j ↦ ((j : ℝ) / (M N k : ℝ)) * T
  let vApprox : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun N k t x ↦
    if t ∈ Set.Icc 0 T then uMeas (stepPt N k (stepIdx N k t)) x else 0
  have hvApprox_meas : ∀ N k, Measurable (Function.uncurry (vApprox N k)) := fun N k ↦ by
    have hidx : Measurable (fun t : ℝ ↦ stepIdx N k t) :=
      (Nat.measurable_floor.comp ((measurable_id.mul_const _).div_const _)).min measurable_const
    have hfin : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Finset.sum (Finset.range (M N k + 1)) fun j ↦
          if stepIdx N k q.1 = j then uMeas (stepPt N k j) q.2 else 0) := by
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
      · exact (hidx.comp measurable_fst) (MeasurableSet.singleton j)
      · exact (huMeas_meas _).comp measurable_snd
    refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ measurable_const
    convert hfin using 1
    ext ⟨t, x⟩
    simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff,
      show stepIdx N k t ≤ M N k from Nat.min_le_right _ _, ↓reduceIte]
  let wBall : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun N t x ↦
    (liminf (fun k ↦ (vApprox N k t x : EReal)) atTop).toReal
  have hwBall_meas : ∀ N, Measurable (Function.uncurry (wBall N)) := fun N ↦
    measurable_ereal_toReal.comp
      (Measurable.liminf fun k ↦ measurable_coe_real_ereal.comp (hvApprox_meas N k))
  let shellIdx : EuclideanSpace ℝ (Fin d) → ℕ := fun x ↦ ⌈‖x‖⌉₊
  have hshell_meas : Measurable shellIdx := Nat.measurable_ceil.comp continuous_norm.measurable
  let uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    wBall (shellIdx x) t x
  have huMod_meas : Measurable (Function.uncurry uMod) := by
    refine fun S hS ↦ ?_
    have heq : Function.uncurry uMod ⁻¹' S =
        ⋃ N : ℕ, ({q : ℝ × EuclideanSpace ℝ (Fin d) | shellIdx q.2 = N} ∩
          Function.uncurry (wBall N) ⁻¹' S) := by
      ext ⟨t, x⟩; simp [uMod]
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦
      ((hshell_meas.comp measurable_snd) (MeasurableSet.singleton N)).inter
        (hwBall_meas N hS)
  refine ⟨uMod, huMod_meas, fun t ht ↦ ?_⟩
  have hwBall_ae : ∀ N : ℕ,
      wBall N t =ᵐ[volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)] uRaw t := by
    intro N
    set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) N
    have hstep_ae : ∀ k : ℕ,
        eLpNorm (vApprox N k t - uRaw t) 1 (volume.restrict B) ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) := by
      intro k
      have hMpos : 0 < M N k := hM_pos N k
      have hMreal : (0 : ℝ) < M N k := Nat.cast_pos.mpr hMpos
      set j : ℕ := stepIdx N k t
      have hj_le : j ≤ M N k := Nat.min_le_right _ _
      set s : ℝ := stepPt N k j
      have hs_mem : s ∈ Set.Icc 0 T := by
        refine ⟨by dsimp [s, stepPt]; positivity, ?_⟩
        dsimp [s, stepPt]
        calc ((j : ℝ) / (M N k : ℝ)) * T ≤ 1 * T :=
              mul_le_mul_of_nonneg_right ((div_le_one hMreal).mpr (Nat.cast_le.mpr hj_le)) hT.le
          _ = T := one_mul T
      have hts_dist : |t - s| ≤ T / (M N k : ℝ) := by
        have ht0 : 0 ≤ t * (M N k : ℝ) / T := div_nonneg (mul_nonneg ht.1 hMreal.le) hT.le
        have hfl_le : (Nat.floor (t * (M N k : ℝ) / T) : ℝ) ≤ t * (M N k : ℝ) / T :=
          Nat.floor_le ht0
        have hlt_fl : t * (M N k : ℝ) / T < (Nat.floor (t * (M N k : ℝ) / T) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rcases le_or_gt (Nat.floor (t * (M N k : ℝ) / T)) (M N k) with hfl | hfl
        · have hj_eq : j = Nat.floor (t * (M N k : ℝ) / T) := Nat.min_eq_left hfl
          have hs_eq : s = (Nat.floor (t * (M N k : ℝ) / T) : ℝ) / (M N k : ℝ) * T := by
            dsimp [s, stepPt]; rw [hj_eq]
          have h1 : s ≤ t := by
            rw [hs_eq, div_mul_eq_mul_div, div_le_iff₀ hMreal]
            exact (le_div_iff₀ hT).mp hfl_le
          have h2 : t - s ≤ T / (M N k : ℝ) := by
            have hlt' : t * (M N k : ℝ) <
                ((Nat.floor (t * (M N k : ℝ) / T) : ℝ) + 1) * T :=
              (div_lt_iff₀ hT).mp hlt_fl
            rw [hs_eq, sub_le_iff_le_add, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hMreal]
            linarith
          rw [abs_of_nonneg (sub_nonneg.mpr h1)]; exact h2
        · have hj_eq : j = M N k := Nat.min_eq_right hfl.le
          have hs_eq : s = T := by
            dsimp [s, stepPt]; rw [hj_eq, div_self hMreal.ne', one_mul]
          have ht_le_T : t ≤ T := ht.2
          have h_ge : T - T / (M N k : ℝ) ≤ t := by
            have hMle : (M N k : ℝ) ≤ Nat.floor (t * (M N k : ℝ) / T) := Nat.cast_le.mpr hfl.le
            have h1 : (M N k : ℝ) ≤ t * (M N k : ℝ) / T := hMle.trans hfl_le
            have h2 : T ≤ t := by
              have h1' : (M N k : ℝ) * T ≤ t * (M N k : ℝ) := (le_div_iff₀ hT).mp h1
              exact le_of_mul_le_mul_right (by linarith) hMreal
            linarith [show 0 ≤ T / (M N k : ℝ) by positivity]
          rw [hs_eq, abs_of_nonpos (sub_nonpos.mpr ht_le_T)]; linarith
      have hv_ae : vApprox N k t =ᵐ[volume] uRaw s := by
        filter_upwards [huMeas_ae s hs_mem] with x hx
        rw [show vApprox N k t x = uMeas s x from
          ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]
        exact hx
      have hv_sub : (vApprox N k t - uRaw t) =ᵐ[volume.restrict B] (uRaw s - uRaw t) :=
        (ae_restrict_of_ae hv_ae).mono fun x hx ↦ by simp [hx]
      rw [eLpNorm_congr_ae hv_sub, ← neg_sub (uRaw t) (uRaw s), eLpNorm_neg]
      exact hM_bound N k s t hs_mem ht hts_dist
    have hmark : ∀ k : ℕ,
        (volume.restrict B) {x | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖vApprox N k t x - uRaw t x‖ₑ} ≤
          (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦ by
      have hm1 : AEStronglyMeasurable (vApprox N k t - uRaw t) (volume.restrict B) :=
        ((hvApprox_meas N k).comp measurable_prodMk_left).aestronglyMeasurable.sub
          (hu_mem t ht).aestronglyMeasurable.restrict
      have hmul := mul_meas_ge_le_lintegral₀ hm1.eNorm ((2 : ℝ≥0∞)⁻¹ ^ k)
      have hle_L1 : ∫⁻ x in B, ‖vApprox N k t x - uRaw t x‖ₑ ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) := by
        have heq := eLpNorm_one_eq_lintegral_eNorm hm1
        dsimp [Pi.sub_apply] at heq
        rw [← heq]
        exact hstep_ae k
      have hcomb := hmul.trans hle_L1
      have hpow : (2 : ℝ≥0∞)⁻¹ ^ (2 * k) = (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ k := by
        rw [two_mul, pow_add]
      rw [hpow] at hcomb
      have hpos_k : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := pow_ne_zero k (by simp)
      have htop_k : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      exact (ENNReal.mul_le_mul_iff_right hpos_k htop_k).mp hcomb
    have hsum_fin : (∑' k : ℕ, (volume.restrict B)
        {x | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖vApprox N k t x - uRaw t x‖ₑ}) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmark)
      simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
        ENNReal.ofNat_ne_top
    have hae_lim : ∀ᵐ x ∂volume.restrict B,
        Tendsto (fun k ↦ vApprox N k t x) atTop (𝓝 (uRaw t x)) := by
      have hlimsup0 : ∀ᵐ x ∂volume.restrict B,
          x ∉ Filter.atTop.limsup
            (fun k ↦ {x | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖vApprox N k t x - uRaw t x‖ₑ}) :=
        measure_eq_zero_iff_ae_notMem.mp (measure_limsup_atTop_eq_zero hsum_fin)
      refine hlimsup0.mono fun x hx ↦ ?_
      rw [limsup_eq_iInf_iSup_of_nat] at hx
      simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hx
      obtain ⟨K, hKx⟩ := hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max K k₀, fun k hk ↦ ?_⟩
      have hlt := hKx k ((le_max_left K k₀).trans hk)
      rw [← eDist_eq_eNorm_sub, edist_dist,
        show (2 : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]] at hlt
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hlt
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right K k₀).trans hk)
      exact hlt.trans (hpow_le.trans_lt hk₀)
    refine hae_lim.mono fun x hx ↦ ?_
    have hlim_ereal : Tendsto (fun k ↦ (vApprox N k t x : EReal)) atTop (𝓝 (uRaw t x : EReal)) :=
      continuous_coe_real_ereal.tendsto _ |>.comp hx
    simp only [wBall, hlim_ereal.liminf_eq, EReal.toReal_coe]
  have huniv : (⋃ N : ℕ, {x : EuclideanSpace ℝ (Fin d) | shellIdx x = N}) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨shellIdx x, rfl⟩
  have hae_shell : ∀ N : ℕ,
      ∀ᵐ x ∂volume.restrict {x : EuclideanSpace ℝ (Fin d) | shellIdx x = N},
        uMod t x = uRaw t x := fun N ↦ by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | shellIdx x = N} ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin d)) N := fun x hx ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (Nat.le_ceil ‖x‖).trans_eq (by simpa [shellIdx] using hx)
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (hwBall_ae N)
    refine (h1.and (ae_restrict_mem ((hshell_meas (MeasurableSet.singleton N))))).mono
      fun x ⟨hx1, hx2⟩ ↦ ?_
    change shellIdx x = N at hx2
    simpa [uMod, hx2] using hx1
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := volume), ← huniv, ae_restrict_iUnion_iff]
  exact hae_shell

end DyadicBorelRepresentative

/-! ### Section 4: Continuous Primitive Extension from Distributional Time Pairing -/

section ContinuousTimePrimitive

/-- If `f` and `g` are integrable on `(0, T)` with `∫_{(0, T)} f η' = - ∫_{(0, T)} g η` for all
`η ∈ C_c^∞((0, T))`, then `f` agrees a.e. on `(0, T)` with a function `F` continuous on `[0, T]`
satisfying `F t₂ - F t₁ = ∫ s in Ioc t₁ t₂, g s` for all `0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem exists_continuousOn_primitive_of_weak_deriv {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 T) volume)
    (hg : IntegrableOn g (Set.Ioo 0 T) volume)
    (hpair : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo 0 T →
      (∫ t in Set.Ioo 0 T, f t * deriv η t) = -∫ t in Set.Ioo 0 T, g t * η t) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 T) ∧
      f =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, g s := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let α₀ : ℝ → ℝ := fun t ↦ (mollifierBump (T / 4) (by linarith)).normed volume (t - T / 2)
  have hα₀_cd : ContDiff ℝ ∞ α₀ :=
    (mollifierBump (T / 4) (by linarith)).contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hα₀_supp : tsupport α₀ ⊆ Set.Ioo 0 T := by
    have hsub : tsupport ((mollifierBump (E := ℝ) (T / 4) (by linarith)).normed volume) ⊆
        closedBall 0 (T / 4) := by
      rw [tsupport, (mollifierBump _ _).support_normed_eq, mollifierBump_rOut]
      exact closure_minimal ball_subset_closedBall isClosed_closedBall
    have hsub' : Function.support α₀ ⊆ Set.Icc (T / 4) (3 * T / 4) := fun t ht ↦ by
      have hball : t - T / 2 ∈ closedBall (0 : ℝ) (T / 4) :=
        hsub (subset_tsupport _ (by simpa [α₀] using ht))
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
      exact ⟨by linarith, by linarith⟩
    exact (closure_minimal hsub' isClosed_Icc).trans fun t ht ↦
      ⟨lt_of_lt_of_le (by linarith) ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have hα₀_int : ∫ t in Set.Ioo 0 T, α₀ t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        eq_zero_of_notMem_tsupport fun h ↦ ht (hα₀_supp h),
      integral_sub_right_eq_self (fun s ↦
        (mollifierBump (T / 4) (by linarith)).normed volume s) (T / 2),
      (mollifierBump _ _).integral_normed]
  have hα₀_cs : HasCompactSupport α₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans (hα₀_supp.trans Ioo_subset_Icc_self))
  obtain ⟨Cα₀, hCα₀⟩ := hα₀_cs.exists_bound_of_continuous hα₀_cd.continuous
  let c : ℝ := ∫ r in Set.Ioo 0 T, α₀ r * (f r - G r)
  let F : ℝ → ℝ := fun t ↦ c + G t
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := by
    have hG_unif := (intervalIntegral.continuousOn_primitive_interval' hg_ii
      (Set.left_mem_uIcc))
    simpa [Set.uIcc_of_le hT.le] using hG_unif
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_const.add hG_cont
  have hF_diff : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, g s := fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ by
    dsimp only [F, G]
    have ht₁_mem : t₁ ∈ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hT.le]; exact ⟨ht₁, ht₁₂.trans ht₂⟩
    have ht₂_mem : t₂ ∈ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hT.le]; exact ⟨ht₁.trans ht₁₂, ht₂⟩
    have hsub := intervalIntegral.integral_interval_sub_left
      (hg_ii.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc ht₂_mem))
      (hg_ii.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc ht₁_mem))
    rw [intervalIntegral.integral_of_le ht₁₂] at hsub
    linarith
  have hG_ibp : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo 0 T →
      (∫ t in Set.Ioo 0 T, F t * deriv η t) = -∫ t in Set.Ioo 0 T, g t * η t := by
    intro η hη hηc hηs
    have hF_ac : AbsolutelyContinuousOnInterval F 0 T :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
        (hg_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc)
    have hη_ac : AbsolutelyContinuousOnInterval η 0 T :=
      ((hη.of_le (by simp) : ContDiff ℝ 1 η)).contDiffOn.absolutelyContinuousOnInterval
    have hF_der : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt F (g t) t := by
      filter_upwards [hg_ii.ae_hasDerivAt_integral] with t ht hmem
      have hmem' : t ∈ Set.uIcc 0 T := uIoc_subset_uIcc hmem
      exact (ht hmem' 0 Set.left_mem_uIcc).const_add c
    have hη_der : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt η (deriv η t) t :=
      Eventually.of_forall fun t _ ↦ (hη.differentiable (by simp) t).hasDerivAt
    have hibp := hF_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hη_ac hF_der hη_der
    have hη0 : η 0 = 0 := eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hηs h).1
    have hηT : η T = 0 := eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hηs h).2
    rw [hη0, hηT, mul_zero, mul_zero, sub_self, zero_sub,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    exact hibp
  have horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo 0 T →
      ∫ t in Set.Ioo 0 T, (f t - F t) * deriv η t = 0 := fun η hη hηc hηs ↦ by
    obtain ⟨Cη, hCη⟩ := (hηc.deriv).exists_bound_of_continuous (hη.continuous_deriv (by simp))
    have hf_int : IntegrableOn (fun t ↦ f t * deriv η t) (Set.Ioo 0 T) volume :=
      (hf.norm.const_mul (max Cη 0)).mono'
        (hf.aestronglyMeasurable.mul (hη.continuous_deriv (by simp)).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul, mul_comm (max Cη 0)]
          exact mul_le_mul_of_nonneg_left ((hCη t).trans (le_max_left _ _)) (norm_nonneg _))
    have hF_int : IntegrableOn (fun t ↦ F t * deriv η t) (Set.Ioo 0 T) volume :=
      ((hF_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).norm.const_mul
        (max Cη 0)).mono'
        ((hF_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)).mul
          (hη.continuous_deriv (by simp)).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul, mul_comm (max Cη 0)]
          exact mul_le_mul_of_nonneg_left ((hCη t).trans (le_max_left _ _)) (norm_nonneg _))
    rw [show (fun t ↦ (f t - F t) * deriv η t) = fun t ↦ f t * deriv η t - F t * deriv η t from
        funext fun _ ↦ sub_mul _ _ _,
      integral_sub hf_int hF_int, hpair η hη hηc hηs, hG_ibp η hη hηc hηs, sub_self]
  have htest : ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Set.Ioo 0 T →
      ∫ t, Φ t * (f t - F t) = 0 := fun Φ hΦ hΦc hΦs ↦ by
    set mΦ : ℝ := ∫ r in Set.Ioo 0 T, Φ r
    set H : ℝ → ℝ := fun t ↦ Φ t - α₀ t * mΦ
    have hH_cd : ContDiff ℝ ∞ H := hΦ.sub (hα₀_cd.mul contDiff_const)
    have hH_int_zero : ∫ r in Set.Ioo 0 T, H r = 0 := by
      have hi1 : IntegrableOn Φ (Set.Ioo 0 T) volume :=
        hΦ.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun r ↦ α₀ r * mΦ) (Set.Ioo 0 T) volume :=
        (hα₀_cd.continuous.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      simp only [H]
      rw [integral_sub hi1 hi2, integral_mul_const, hα₀_int, one_mul, sub_self]
    set η : ℝ → ℝ := fun t ↦ ∫ s in Set.Icc (0 : ℝ) 1, t * H (s * t)
    have hη_cd : ContDiff ℝ ∞ η :=
      ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        (contDiff_fst.mul (hH_cd.comp (contDiff_snd.mul contDiff_fst)))
    have hη_eq : ∀ t, η t = ∫ s in (0 : ℝ)..t, H s := fun t ↦ by
      simp only [η]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      simpa [mul_comm, smul_eq_mul] using
        intervalIntegral.smul_integral_comp_add_mul (f := H) (a := (0 : ℝ)) (b := 1) t 0
    have hη_deriv : ∀ t, deriv η t = H t := fun t ↦ by
      rw [show η = fun s ↦ ∫ r in (0 : ℝ)..s, H r from funext hη_eq]
      exact (intervalIntegral.integral_hasDerivAt_right (hH_cd.continuous.intervalIntegrable 0 t)
        (hH_cd.continuous.stronglyMeasurableAtFilter _ _) hH_cd.continuous.continuousAt).deriv
    set Kt : Set ℝ := tsupport Φ ∪ tsupport α₀
    have hKt_cpt : IsCompact Kt := hΦc.isCompact.union hα₀_cs.isCompact
    have hKt_sub : Kt ⊆ Set.Ioo 0 T := Set.union_subset hΦs hα₀_supp
    have hKt_ne : Kt.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hα₀_0 : α₀ = 0 := funext fun t ↦ eq_zero_of_notMem_tsupport fun h ↦ by
        have : t ∈ Kt := Set.mem_union_right _ h
        rw [hemp] at this; exact this
      have : (1 : ℝ) = 0 := by rw [← hα₀_int, hα₀_0]; simp
      norm_num at this
    obtain ⟨a, ha_mem, ha_min⟩ := hKt_cpt.exists_isMinOn hKt_ne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hKt_cpt.exists_isMaxOn hKt_ne continuousOn_id
    have ha0 : 0 < a := (hKt_sub ha_mem).1
    have hbT : b < T := (hKt_sub hb_mem).2
    have hab : a ≤ b := ha_min hb_mem
    have hH_zero_s : ∀ s, s ∉ Kt → H s = 0 := fun s hs ↦ by
      simp [H, eq_zero_of_notMem_tsupport fun h ↦ hs (Set.mem_union_left _ h),
        eq_zero_of_notMem_tsupport fun h ↦ hs (Set.mem_union_right _ h)]
    have hη_supp : Function.support η ⊆ Set.Icc a b := fun t ht ↦ by
      rw [Function.mem_support] at ht
      have hta : a ≤ t := by
        by_contra hlt; have hlt' : t < a := not_le.mp hlt
        refine ht ?_
        rw [hη_eq, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦
          hH_zero_s s fun h ↦ (ha_min h).not_gt (lt_of_le_of_lt hs.2 (max_lt ha0 hlt')),
          intervalIntegral.integral_zero]
      have htb : t ≤ b := by
        by_contra hgt; have hgt' : b < t := not_le.mp hgt
        have ht0 : 0 < t := lt_trans (lt_of_lt_of_le ha0 hab) hgt'
        have hred_Ioo : ∀ r, b < r → ∫ s in Set.Ioo 0 r, H s = ∫ s in Set.Icc a b, H s :=
          fun r hbr ↦ setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
            (fun s hs ↦ ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hbr⟩)
            fun s ⟨_, hs⟩ ↦ hH_zero_s s fun h ↦ hs ⟨ha_min h, hb_max h⟩
        refine ht ?_
        rw [hη_eq, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo,
          hred_Ioo t hgt', ← hred_Ioo T hbT, hH_int_zero]
      exact ⟨hta, htb⟩
    have hη_tsupp : tsupport η ⊆ Set.Icc a b := closure_minimal hη_supp isClosed_Icc
    have horth_η := horth η hη_cd
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hη_supp)
      (hη_tsupp.trans fun t ht ↦ ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hbT⟩)
    simp_rw [hη_deriv] at horth_η
    have hfF_int : IntegrableOn (fun t ↦ f t - F t) (Set.Ioo 0 T) volume :=
      hf.sub (hF_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    obtain ⟨CΦ, hCΦ⟩ := hΦc.exists_bound_of_continuous hΦ.continuous
    have hi1 : IntegrableOn (fun t ↦ Φ t * (f t - F t)) (Set.Ioo 0 T) volume :=
      (hfF_int.norm.const_mul (max CΦ 0)).mono'
        (hΦ.continuous.aestronglyMeasurable.mul hfF_int.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hCΦ t).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
            (le_max_right _ _))
    have hi2 : IntegrableOn (fun t ↦ α₀ t * mΦ * (f t - F t)) (Set.Ioo 0 T) volume :=
      (hfF_int.norm.const_mul (max Cα₀ 0 * |mΦ|)).mono'
        (((hα₀_cd.continuous.mul continuous_const).aestronglyMeasurable).mul
          hfF_int.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul ((hCα₀ t).trans (le_max_left _ _)) le_rfl (abs_nonneg _)
            (le_max_right _ _)) le_rfl (norm_nonneg _) (by positivity))
    have h2_zero : ∫ t in Set.Ioo 0 T, (f t - F t) * (α₀ t * mΦ) = 0 := by
      have hα_fg : IntegrableOn (fun t ↦ α₀ t * (f t - G t)) (Set.Ioo 0 T) volume := by
        have hfg : IntegrableOn (fun t ↦ f t - G t) (Set.Ioo 0 T) volume :=
          hf.sub (hG_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        exact (hfg.norm.const_mul (max Cα₀ 0)).mono'
          (hα₀_cd.continuous.aestronglyMeasurable.mul hfg.aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            rw [norm_mul]
            exact mul_le_mul ((hCα₀ t).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
              (le_max_right _ _))
      have hα_c : IntegrableOn (fun t ↦ α₀ t * c) (Set.Ioo 0 T) volume :=
        (hα₀_cd.continuous.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have h_inner : ∫ t in Set.Ioo 0 T, (f t - F t) * (α₀ t * mΦ) =
          mΦ * ∫ t in Set.Ioo 0 T, (α₀ t * (f t - G t) - α₀ t * c) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [F]; ring
      rw [h_inner, integral_sub hα_fg hα_c, integral_mul_const, hα₀_int, one_mul]
      simp [c]
    have hsplit : ∫ t in Set.Ioo 0 T, (f t - F t) * H t =
        (∫ t in Set.Ioo 0 T, Φ t * (f t - F t)) -
        ∫ t in Set.Ioo 0 T, (f t - F t) * (α₀ t * mΦ) := by
      have hi1' : IntegrableOn (fun t ↦ Φ t * (f t - F t)) (Set.Ioo 0 T) volume := hi1
      have hi2' : IntegrableOn (fun t ↦ (f t - F t) * (α₀ t * mΦ)) (Set.Ioo 0 T) volume :=
        hi2.congr_fun (fun t _ ↦ by ring) measurableSet_Ioo
      rw [← integral_sub hi1' hi2']
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [H]; ring
    rw [hsplit, h2_zero, sub_zero] at horth_η
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦ by
      simp [eq_zero_of_notMem_tsupport fun h ↦ ht (hΦs h)]]
    exact horth_η
  have hw_loc : LocallyIntegrableOn (fun t ↦ f t - F t) (Set.Ioo 0 T) volume :=
    (hf.sub (hF_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).locallyIntegrableOn
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_loc
    fun Φ hΦ hΦc hΦs ↦ by simpa only [smul_eq_mul] using htest Φ (by simpa using hΦ) hΦc hΦs
  rw [← ae_restrict_iff' measurableSet_Ioo] at hae
  exact ⟨F, hF_cont, hae.mono fun t ht ↦ (sub_eq_zero.mp ht), hF_diff⟩

end ContinuousTimePrimitive

/-! ### Section 5: Logarithmic Spatial Cutoff Bump -/

section TimeModLogCutoff

/-- Base radial bump on $\mathbb{R}$ equal to $1$ on $[-1, 1]$ and supported in $(-2, 2)$. -/
def timeModLogBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth radial logarithmic spatial cutoff
$\eta_R(x) = \chi(\log(2 + \|x\|^2) / R)$ with $\eta_R = 1$ on small balls, compact support,
and $(1 + \|x\|) \|\nabla \eta_R(x)\| \le C / R$. -/
def timeModLogCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R)

@[simp, grind =]
lemma timeModLogCutoff_apply {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeModLogCutoff R x = timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R) := rfl

lemma timeModLogCutoff_nonneg {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ timeModLogCutoff R x := timeModLogBump.nonneg

lemma timeModLogCutoff_le_one {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeModLogCutoff R x ≤ 1 := timeModLogBump.le_one

lemma timeModLogCutoff_eq_one_of_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (h : Real.log (2 + ‖x‖ ^ 2) / R ≤ 1) :
    timeModLogCutoff R x = 1 :=
  timeModLogBump.one_of_mem_closedBall (by
    have hlog_nn : 0 ≤ Real.log (2 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
    change dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hR.le)]
    exact h)

lemma contDiff_timeModLogCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (timeModLogCutoff (d := d) R) := by
  unfold timeModLogCutoff
  exact (timeModLogBump.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_const.add (contDiff_norm_sq (E := EuclideanSpace ℝ (Fin d)) ℝ)).log
      fun x ↦ (by positivity : (0 : ℝ) < 2 + ‖x‖ ^ 2).ne').div_const R)

lemma hasCompactSupport_timeModLogCutoff {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (timeModLogCutoff (d := d) R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (Real.exp (2 * R))))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : Real.exp (2 * R) < ‖x‖ ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp (2 * R))]) hgt
    rwa [Real.sq_sqrt (Real.exp_pos _).le] at h1
  have hlog : 2 * R < Real.log (2 + ‖x‖ ^ 2) := by
    rw [← Real.log_exp (2 * R)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hdist : timeModLogBump.rOut ≤ dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])) hR.le)]
    change 2 ≤ Real.log (2 + ‖x‖ ^ 2) / R
    rw [le_div_iff₀ hR]; linarith
  exact hx (timeModLogBump.zero_of_le_dist hdist)

lemma hasFDerivAt_timeModLogCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (timeModLogCutoff (d := d) R)
      ((deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R) *
        (2 / (R * (2 + ‖x‖ ^ 2)))) • innerSL ℝ x) x := by
  have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 2 using 1
    ext v; simp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log s / R) ((2 + ‖x‖ ^ 2)⁻¹ / R) (2 + ‖x‖ ^ 2) :=
    (Real.hasDerivAt_log hpos.ne').div_const R
  have h3 : HasDerivAt timeModLogBump (deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R))
      (Real.log (2 + ‖x‖ ^ 2) / R) :=
    ((timeModLogBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (timeModLogCutoff (d := d) R)
      ((deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R) * ((2 + ‖x‖ ^ 2)⁻¹ / R)) •
        ((2 : ℝ) • innerSL ℝ x)) x := by
    unfold timeModLogCutoff
    change HasFDerivAt ((⇑timeModLogBump ∘ fun s ↦ Real.log s / R) ∘
      fun y : EuclideanSpace ℝ (Fin d) ↦ 2 + ‖y‖ ^ 2) _ x
    exact (h3.comp (2 + ‖x‖ ^ 2) h2).comp_hasFDerivAt x h1
  refine hcomp.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  by_cases hR0 : R = 0
  · simp [hR0]
  · field_simp

lemma exists_timeModLogCutoff_fderiv_const {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖) * ‖fderiv ℝ (timeModLogCutoff (d := d) R) x‖ ≤ C / R := by
  have hderiv_cont : Continuous (deriv timeModLogBump) :=
    (timeModLogBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hderiv_cs : HasCompactSupport (deriv timeModLogBump) :=
    timeModLogBump.hasCompactSupport.deriv
  obtain ⟨Cφ, hCφ⟩ := hderiv_cs.exists_bound_of_continuous hderiv_cont
  refine ⟨3 * max Cφ 0, by positivity, fun {R} hR x ↦ ?_⟩
  rw [(hasFDerivAt_timeModLogCutoff R x).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    innerSL_apply_norm]
  have h2pos : 0 < 2 / (R * (2 + ‖x‖ ^ 2)) := by positivity
  rw [abs_of_pos h2pos]
  have hquad : 2 * (1 + ‖x‖) * ‖x‖ ≤ 3 * (2 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hfrac : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ ≤ 3 / R := by
    have hrew : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ =
        (2 * (1 + ‖x‖) * ‖x‖) / (R * (2 + ‖x‖ ^ 2)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) hR]
    nlinarith
  have hd : |deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| ≤ max Cφ 0 :=
    (hCφ _).trans (le_max_left _ _)
  calc (1 + ‖x‖) * (|deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| *
          (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖)
      = |deriv timeModLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| *
          ((1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖) := by ring
    _ ≤ max Cφ 0 * (3 / R) := mul_le_mul hd hfrac (by positivity) (le_max_right _ _)
    _ = 3 * max Cφ 0 / R := by ring

end TimeModLogCutoff

end MeasureTheory.ContinuityTransportProof

