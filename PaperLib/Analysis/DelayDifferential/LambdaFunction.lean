module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Delay Differential Stability Threshold Function $\Lambda$ and Extremal IVP Profile $\psi_s$

Reusable standard Lean axioms analytical infrastructure for the sharp stability–oscillation
threshold function
$\Lambda(s)$ and its companion extremal profile $\psi_s(t)$ arising in first-order linear delay
differential equations with measurable coefficients.

## Main declarations

* Threshold functions and special values: `ODE.stabilityLambda`, `ODE.stabilityLambda_def`,
  `ODE.stabilityLambda_apply`, `ODE.stabilityLambda_two`, `ODE.stabilityLambda_one`,
  `ODE.stabilityLambda_nine_eighths`, `ODE.stabilitySigma`, `ODE.stabilitySigma_def`,
  `ODE.stabilitySigma_apply`, `ODE.stabilitySigma_two`, `ODE.stabilitySigma_one`,
  `ODE.stabilitySigma_nine_eighths`.
* Derivatives, monotonicity, and range: `ODE.hasDerivAt_stabilityLambda`,
  `ODE.continuousOn_stabilityLambda`, `ODE.strictAntiOn_stabilityLambda`,
  `ODE.image_stabilityLambda_Icc`, `ODE.two_le_stabilityLambda`, `ODE.two_lt_stabilityLambda`,
  `ODE.hasDerivAt_stabilitySigma`, `ODE.continuousOn_stabilitySigma`,
  `ODE.strictAntiOn_stabilitySigma_left`, `ODE.strictMonoOn_stabilitySigma_right`,
  `ODE.stabilitySigma_nine_eighths_le`, `ODE.stabilitySigma_nine_eighths_lt`.
* Piecewise breakpoint and ordering: `ODE.stabilityCut`, `ODE.stabilityCut_def`,
  `ODE.stabilityCut_apply`, `ODE.stabilityCut_two`, `ODE.stabilityCut_one`,
  `ODE.stabilityCut_nine_eighths`, `ODE.stabilityCut_two_eq_stabilityLambda_sub_one`,
  `ODE.sub_one_lt_stabilityCut`, `ODE.sub_one_le_stabilityCut`,
  `ODE.stabilityCut_lt_stabilityLambda_sub_one`, `ODE.stabilityCut_le_stabilityLambda_sub_one`,
  `ODE.stabilityCut_pos`, `ODE.stabilityCut_ordering`.
* Extremal IVP profile $\psi_s$: `ODE.stabilityPsi`, `ODE.stabilityPsi_def`,
  `ODE.stabilityPsi_two`, `ODE.stabilityPsi_of_le_sub_one`, `ODE.stabilityPsi_of_mem_mid`,
  `ODE.stabilityPsi_of_ge_cut`, `ODE.stabilityPsi_of_mem_right`, `ODE.stabilityPsi_zero`,
  `ODE.stabilityPsi_cut`, `ODE.stabilityPsi_endpoint`, `ODE.continuous_stabilityPsi`,
  `ODE.continuousOn_stabilityPsi`, `ODE.hasDerivAt_stabilityPsi`,
  `ODE.hasDerivWithinAt_stabilityPsi`, `ODE.strictMono_stabilityPsi`,
  `ODE.strictMonoOn_stabilityPsi`, `ODE.stabilityPsi_nonneg`, `ODE.stabilityPsi_pos_of_pos`,
  `ODE.stabilityPsi_le_one`, `ODE.stabilityPsi_lt_one`, `ODE.stabilityPsi_mem_Icc`,
  `ODE.image_stabilityPsi_Icc`,
  `ODE.eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt_right`,
  `ODE.eqOn_stabilityPsi_of_hasDerivWithinAt`,
  `ODE.eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt`,
  `ODE.eqOn_stabilityPsi_of_continuousOn_of_hasDerivAt`.
* Concrete and sharpness witnesses: `ODE.stabilityLambda_nine_eighths_gt_two`,
  `ODE.not_two_lt_stabilityLambda_two`, `ODE.stabilitySigma_nine_eighths_lt_one`,
  `ODE.stabilitySigma_nine_eighths_lt_two`, `ODE.stabilityPsi_nine_eighths_one_eighth`,
  `ODE.stabilityPsi_nine_eighths_three_eighths`, `ODE.stabilityPsi_nine_eighths_five_eighths`,
  `ODE.not_hasDerivWithinAt_id_stabilityPsi_nine_eighths`.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ODE

section LambdaAndSigma

/-- The sharp delay-oscillation stability threshold function
$\Lambda(s) = 2 + s - \sqrt{2s} - \ln(\sqrt{2s} - 1)$ on $\mathbb{R}$ (used on $[1, 2]$). -/
def stabilityLambda (s : ℝ) : ℝ :=
  2 + s - Real.sqrt (2 * s) - Real.log (Real.sqrt (2 * s) - 1)

lemma stabilityLambda_def (s : ℝ) :
    stabilityLambda s = 2 + s - Real.sqrt (2 * s) - Real.log (Real.sqrt (2 * s) - 1) := rfl

@[simp, grind =]
lemma stabilityLambda_apply (s : ℝ) :
    stabilityLambda s = 2 + s - Real.sqrt (2 * s) - Real.log (Real.sqrt (2 * s) - 1) := rfl

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Evaluation $\Lambda(2) = 2$. -/
theorem stabilityLambda_two : stabilityLambda 2 = 2 := by
  rw [stabilityLambda_def, show (2 : ℝ) * 2 = 4 by norm_num, sqrt_four]
  norm_num

/-- Evaluation $\Lambda(1) = 3 - \sqrt{2} - \ln(\sqrt{2} - 1)$. -/
theorem stabilityLambda_one :
    stabilityLambda 1 = 3 - Real.sqrt 2 - Real.log (Real.sqrt 2 - 1) := by
  rw [stabilityLambda_def]
  ring_nf

/-- Evaluation $\Lambda(9/8) = 13/8 + \ln 2$. -/
theorem stabilityLambda_nine_eighths : stabilityLambda (9 / 8) = 13 / 8 + Real.log 2 := by
  have hsqrt : Real.sqrt (2 * ((9 : ℝ) / 8)) = 3 / 2 := by
    rw [show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [stabilityLambda_def, hsqrt, show (3 : ℝ) / 2 - 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The companion sum function $\sigma(s) = s + \Lambda(s)$. -/
def stabilitySigma (s : ℝ) : ℝ := s + stabilityLambda s

lemma stabilitySigma_def (s : ℝ) : stabilitySigma s = s + stabilityLambda s := rfl

@[simp, grind =]
lemma stabilitySigma_apply (s : ℝ) : stabilitySigma s = s + stabilityLambda s := rfl

/-- Evaluation $\sigma(2) = 4$. -/
theorem stabilitySigma_two : stabilitySigma 2 = 4 := by
  rw [stabilitySigma_def, stabilityLambda_two]
  norm_num

/-- Evaluation $\sigma(1) = 4 - \sqrt{2} - \ln(\sqrt{2} - 1)$. -/
theorem stabilitySigma_one :
    stabilitySigma 1 = 4 - Real.sqrt 2 - Real.log (Real.sqrt 2 - 1) := by
  rw [stabilitySigma_def, stabilityLambda_one]
  ring

/-- Evaluation $\sigma(9/8) = 11/4 + \ln 2$. -/
theorem stabilitySigma_nine_eighths : stabilitySigma (9 / 8) = 11 / 4 + Real.log 2 := by
  rw [stabilitySigma_def, stabilityLambda_nine_eighths]
  ring

private lemma one_lt_sqrt_two_mul {s : ℝ} (hs : 1 / 2 < s) : 1 < Real.sqrt (2 * s) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith)

private lemma sqrt_two_mul_lt_two {s : ℝ} (hs : s < 2) : Real.sqrt (2 * s) < 2 := by
  rcases le_or_gt (2 * s) 0 with hle | hpos
  · rw [Real.sqrt_eq_zero_of_nonpos hle]
    norm_num
  · calc Real.sqrt (2 * s) < Real.sqrt 4 := Real.sqrt_lt_sqrt hpos.le (by linarith)
      _ = 2 := sqrt_four

/-- Exact derivative $\Lambda'(s) = \frac{\sqrt{2s} - 2}{\sqrt{2s} - 1}$ for $s > 1/2$. -/
theorem hasDerivAt_stabilityLambda {s : ℝ} (hs : 1 / 2 < s) :
    HasDerivAt stabilityLambda ((Real.sqrt (2 * s) - 2) / (Real.sqrt (2 * s) - 1)) s := by
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul hs
  have hu0 : Real.sqrt (2 * s) ≠ 0 := by linarith
  have hu_sub0 : Real.sqrt (2 * s) - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have h2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 2
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x)) (2 / (2 * Real.sqrt (2 * s))) s :=
    h2s.sqrt (by linarith)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.sqrt (2 * x) - 1))
      ((2 / (2 * Real.sqrt (2 * s))) / (Real.sqrt (2 * s) - 1)) s :=
    (hsqrt.sub_const 1).log hu_sub0
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 s := by
    simpa only [id_eq] using (hasDerivAt_id s).const_add 2
  have htot := (hlin.sub hsqrt).sub hlog
  refine htot.congr_deriv ?_
  field_simp [hu0, hu_sub0]
  ring

/-- Continuity of $\Lambda$ on $[1, 2]$. -/
theorem continuousOn_stabilityLambda : ContinuousOn stabilityLambda (Icc 1 2) :=
  fun _ hs ↦ (hasDerivAt_stabilityLambda (by linarith [hs.1])).continuousAt.continuousWithinAt

/-- Strict antitonicity of $\Lambda$ on $[1, 2]$. -/
theorem strictAntiOn_stabilityLambda : StrictAntiOn stabilityLambda (Icc 1 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 1 2) continuousOn_stabilityLambda fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_half : 1 / 2 < s := by linarith [hs.1]
  rw [(hasDerivAt_stabilityLambda hs_half).deriv]
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul hs_half
  have hu2 : Real.sqrt (2 * s) < 2 := sqrt_two_mul_lt_two hs.2
  exact div_neg_of_neg_of_pos (sub_neg.mpr hu2) (sub_pos.mpr hu1)

/-- Exact image $\Lambda([1, 2]) = [2, 3 - \sqrt{2} - \ln(\sqrt{2} - 1)]$. -/
theorem image_stabilityLambda_Icc :
    stabilityLambda '' Icc 1 2 = Icc 2 (3 - Real.sqrt 2 - Real.log (Real.sqrt 2 - 1)) := by
  rw [continuousOn_stabilityLambda.image_Icc_of_antitoneOn (by norm_num)
    strictAntiOn_stabilityLambda.antitoneOn, stabilityLambda_two, stabilityLambda_one]

/-- Lower bound $\Lambda(s) \ge 2$ for all $s \in [1, 2]$. -/
theorem two_le_stabilityLambda : ∀ s ∈ Icc 1 2, 2 ≤ stabilityLambda s := by
  intro s hs
  rw [← stabilityLambda_two]
  exact strictAntiOn_stabilityLambda.antitoneOn hs ⟨by norm_num, le_rfl⟩ hs.2

/-- Strict lower bound $\Lambda(s) > 2$ for all $s \in [1, 2)$. -/
theorem two_lt_stabilityLambda : ∀ s ∈ Ico 1 2, 2 < stabilityLambda s := by
  intro s hs
  rw [← stabilityLambda_two]
  exact strictAntiOn_stabilityLambda (Ico_subset_Icc_self hs) ⟨by norm_num, le_rfl⟩ hs.2

/-- Exact derivative $\sigma'(s) = \frac{2\sqrt{2s} - 3}{\sqrt{2s} - 1}$ for $s > 1/2$. -/
theorem hasDerivAt_stabilitySigma {s : ℝ} (hs : 1 / 2 < s) :
    HasDerivAt stabilitySigma ((2 * Real.sqrt (2 * s) - 3) / (Real.sqrt (2 * s) - 1)) s := by
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul hs
  have hu_sub0 : Real.sqrt (2 * s) - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hsum : HasDerivAt stabilitySigma
      (1 + (Real.sqrt (2 * s) - 2) / (Real.sqrt (2 * s) - 1)) s :=
    (hasDerivAt_id s).add (hasDerivAt_stabilityLambda hs)
  refine hsum.congr_deriv ?_
  field_simp [hu_sub0]
  ring

/-- Continuity of $\sigma$ on $[1, 2]$. -/
theorem continuousOn_stabilitySigma : ContinuousOn stabilitySigma (Icc 1 2) :=
  continuousOn_id.add continuousOn_stabilityLambda

/-- Strict antitonicity of $\sigma$ on $[1, 9/8]$. -/
theorem strictAntiOn_stabilitySigma_left : StrictAntiOn stabilitySigma (Icc 1 (9 / 8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 1 (9 / 8))
    (continuousOn_stabilitySigma.mono (Icc_subset_Icc_right (by norm_num))) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_half : 1 / 2 < s := by linarith [hs.1]
  rw [(hasDerivAt_stabilitySigma hs_half).deriv]
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul hs_half
  have hu32 : Real.sqrt (2 * s) < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith [hs.2])
  exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hu1)

/-- Strict monotonicity of $\sigma$ on $[9/8, 2]$. -/
theorem strictMonoOn_stabilitySigma_right : StrictMonoOn stabilitySigma (Icc (9 / 8) 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (9 / 8) 2)
    (continuousOn_stabilitySigma.mono (Icc_subset_Icc_left (by norm_num))) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_half : 1 / 2 < s := by linarith [hs.1]
  rw [(hasDerivAt_stabilitySigma hs_half).deriv]
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul hs_half
  have hu32 : 3 / 2 < Real.sqrt (2 * s) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [hs.1])
  exact div_pos (by linarith) (sub_pos.mpr hu1)

/-- Global minimum of $\sigma$ on $[1, 2]$ attained at $s = 9/8$. -/
theorem stabilitySigma_nine_eighths_le :
    ∀ s ∈ Icc 1 2, stabilitySigma (9 / 8) ≤ stabilitySigma s := by
  intro s hs
  rcases le_total s (9 / 8) with hle | hge
  · exact strictAntiOn_stabilitySigma_left.antitoneOn ⟨hs.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact strictMonoOn_stabilitySigma_right.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hge, hs.2⟩ hge

/-- Strict global minimum of $\sigma$ on $[1, 2]$ at $s = 9/8$. -/
theorem stabilitySigma_nine_eighths_lt :
    ∀ s ∈ Icc 1 2, s ≠ 9 / 8 → stabilitySigma (9 / 8) < stabilitySigma s := by
  intro s hs hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_stabilitySigma_left ⟨hs.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact strictMonoOn_stabilitySigma_right ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hs.2⟩ hgt

end LambdaAndSigma

section StabilityCut

/-- The piecewise transition breakpoint $c_s = 1 + s - \sqrt{2s}$ of the extremal IVP profile
$\psi_s$. -/
def stabilityCut (s : ℝ) : ℝ := 1 + s - Real.sqrt (2 * s)

lemma stabilityCut_def (s : ℝ) : stabilityCut s = 1 + s - Real.sqrt (2 * s) := rfl

@[simp, grind =]
lemma stabilityCut_apply (s : ℝ) : stabilityCut s = 1 + s - Real.sqrt (2 * s) := rfl

/-- Evaluation $c_2 = 1$. -/
theorem stabilityCut_two : stabilityCut 2 = 1 := by
  rw [stabilityCut_def, show (2 : ℝ) * 2 = 4 by norm_num, sqrt_four]
  norm_num

/-- Evaluation $c_1 = 2 - \sqrt{2}$. -/
theorem stabilityCut_one : stabilityCut 1 = 2 - Real.sqrt 2 := by
  rw [stabilityCut_def]
  ring_nf

/-- Evaluation $c_{9/8} = 5/8$. -/
theorem stabilityCut_nine_eighths : stabilityCut (9 / 8) = 5 / 8 := by
  have hsqrt : Real.sqrt (2 * ((9 : ℝ) / 8)) = 3 / 2 := by
    rw [show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [stabilityCut_def, hsqrt]
  norm_num

/-- Breakpoint coincidence $c_2 = \Lambda(2) - 1$ at $s = 2$. -/
theorem stabilityCut_two_eq_stabilityLambda_sub_one : stabilityCut 2 = stabilityLambda 2 - 1 := by
  rw [stabilityCut_two, stabilityLambda_two]
  norm_num

/-- Strict ordering $s - 1 < c_s$ for $s \in [1, 2)$. -/
theorem sub_one_lt_stabilityCut {s : ℝ} (hs : s ∈ Ico 1 2) : s - 1 < stabilityCut s := by
  rw [stabilityCut_def]
  linarith [sqrt_two_mul_lt_two hs.2]

/-- Nonstrict ordering $s - 1 \le c_s$ for $s \in [1, 2]$. -/
theorem sub_one_le_stabilityCut {s : ℝ} (hs : s ∈ Icc 1 2) : s - 1 ≤ stabilityCut s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [stabilityCut_two]
    norm_num
  · exact (sub_one_lt_stabilityCut ⟨hs.1, hlt⟩).le

/-- Strict ordering $c_s < \Lambda(s) - 1$ for $s \in [1, 2)$. -/
theorem stabilityCut_lt_stabilityLambda_sub_one {s : ℝ} (hs : s ∈ Ico 1 2) :
    stabilityCut s < stabilityLambda s - 1 := by
  have hu1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul (by linarith [hs.1])
  have hu2 : Real.sqrt (2 * s) < 2 := sqrt_two_mul_lt_two hs.2
  have hlog_neg : Real.log (Real.sqrt (2 * s) - 1) < 0 :=
    Real.log_neg (sub_pos.mpr hu1) (by linarith)
  rw [stabilityCut_def, stabilityLambda_def]
  linarith

/-- Nonstrict ordering $c_s \le \Lambda(s) - 1$ for $s \in [1, 2]$. -/
theorem stabilityCut_le_stabilityLambda_sub_one {s : ℝ} (hs : s ∈ Icc 1 2) :
    stabilityCut s ≤ stabilityLambda s - 1 := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [stabilityCut_two_eq_stabilityLambda_sub_one]
  · exact (stabilityCut_lt_stabilityLambda_sub_one ⟨hs.1, hlt⟩).le

/-- Positivity $c_s > 0$ for all $s \in [1, 2]$. -/
theorem stabilityCut_pos {s : ℝ} (hs : s ∈ Icc 1 2) : 0 < stabilityCut s := by
  have h1 : 1 < 2 * s := by linarith [hs.1]
  have hlt : Real.sqrt (2 * s) < 1 + s := by
    have hsq : 2 * s < (1 + s) ^ 2 := by nlinarith [hs.1]
    rw [← Real.sqrt_sq (by linarith [hs.1] : 0 ≤ 1 + s)]
    exact Real.sqrt_lt_sqrt (by linarith) hsq
  rw [stabilityCut_def]
  linarith

/-- Combined breakpoint ordering $0 \le s - 1 < c_s < \Lambda(s) - 1$ for $s \in [1, 2)$. -/
theorem stabilityCut_ordering {s : ℝ} (hs : s ∈ Ico 1 2) :
    0 ≤ s - 1 ∧ s - 1 < stabilityCut s ∧ stabilityCut s < stabilityLambda s - 1 :=
  ⟨sub_nonneg.mpr hs.1, sub_one_lt_stabilityCut hs, stabilityCut_lt_stabilityLambda_sub_one hs⟩

end StabilityCut

section StabilityPsi

/-- The explicit closed-form extremal profile $\psi_s(t)$ solving the initial value problem
$\psi_s'(t) = \min\{1, \max(s - t, \psi_s(t))\}$ on $[0, \Lambda(s) - 1]$ with $\psi_s(0) = 0$. -/
def stabilityPsi (s t : ℝ) : ℝ :=
  if s = 2 then t
  else if t ≤ s - 1 then t
  else if t ≤ stabilityCut s then
    (s - 1) + (s * (t - (s - 1)) - (t ^ 2 - (s - 1) ^ 2) / 2)
  else
    (Real.sqrt (2 * s) - 1) * Real.exp (t - stabilityCut s)

lemma stabilityPsi_def (s t : ℝ) :
    stabilityPsi s t =
      if s = 2 then t
      else if t ≤ s - 1 then t
      else if t ≤ stabilityCut s then
        (s - 1) + (s * (t - (s - 1)) - (t ^ 2 - (s - 1) ^ 2) / 2)
      else
        (Real.sqrt (2 * s) - 1) * Real.exp (t - stabilityCut s) := rfl

@[simp, grind =]
lemma stabilityPsi_two (t : ℝ) : stabilityPsi 2 t = t := by
  simp [stabilityPsi_def]

/-- Linear first branch $\psi_s(t) = t$ for $t \le s - 1$. -/
theorem stabilityPsi_of_le_sub_one {s t : ℝ} (ht : t ≤ s - 1) : stabilityPsi s t = t := by
  by_cases hs2 : s = 2
  · subst hs2
    exact stabilityPsi_two t
  · simp [stabilityPsi_def, hs2, ht]

/-- Quadratic middle branch of $\psi_s(t)$ for $s - 1 \le t \le c_s$. -/
theorem stabilityPsi_of_mem_mid {s t : ℝ} (ht₁ : s - 1 ≤ t) (ht₂ : t ≤ stabilityCut s) :
    stabilityPsi s t = (s - 1) + (s * (t - (s - 1)) - (t ^ 2 - (s - 1) ^ 2) / 2) := by
  by_cases hs2 : s = 2
  · subst hs2
    rw [stabilityCut_two] at ht₂
    have ht1 : t = 1 := le_antisymm ht₂ (by linarith)
    subst ht1
    norm_num [stabilityPsi_two]
  · rcases eq_or_lt_of_le ht₁ with rfl | hlt
    · rw [stabilityPsi_of_le_sub_one le_rfl]
      ring
    · simp only [stabilityPsi_def, hs2, ↓reduceIte, not_le.mpr hlt, ht₂]

private lemma stabilityPsi_mid_formula {s t : ℝ} :
    (s - 1) + (s * (t - (s - 1)) - (t ^ 2 - (s - 1) ^ 2) / 2) =
      s - 1 / 2 - (s - t) ^ 2 / 2 := by
  ring

private lemma stabilityPsi_mid_at_cut {s : ℝ} (hs0 : 0 ≤ s) :
    (s - 1) + (s * (stabilityCut s - (s - 1)) - (stabilityCut s ^ 2 - (s - 1) ^ 2) / 2) =
      Real.sqrt (2 * s) - 1 := by
  rw [stabilityPsi_mid_formula, stabilityCut_def]
  have hsq : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  nlinarith

/-- Exponential third branch of $\psi_s(t)$ for $s \in [1, 2)$ and $t \ge c_s$. -/
theorem stabilityPsi_of_ge_cut {s t : ℝ} (hs : s ∈ Ico 1 2) (ht : stabilityCut s ≤ t) :
    stabilityPsi s t = (Real.sqrt (2 * s) - 1) * Real.exp (t - stabilityCut s) := by
  have hcut : s - 1 < stabilityCut s := sub_one_lt_stabilityCut hs
  have hs2 : s ≠ 2 := hs.2.ne
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [stabilityPsi_of_mem_mid hcut.le le_rfl, stabilityPsi_mid_at_cut (by linarith [hs.1]),
      sub_self, Real.exp_zero, mul_one]
  · simp only [stabilityPsi_def, hs2, ↓reduceIte, not_le.mpr (hcut.trans hlt), not_le.mpr hlt]

/-- Exponential third branch on $[c_s, \Lambda(s) - 1]$ for all $s \in [1, 2]$. -/
theorem stabilityPsi_of_mem_right {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht₁ : stabilityCut s ≤ t) (ht₂ : t ≤ stabilityLambda s - 1) :
    stabilityPsi s t = (Real.sqrt (2 * s) - 1) * Real.exp (t - stabilityCut s) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · rw [stabilityCut_two] at ht₁
    rw [stabilityLambda_two] at ht₂
    have ht1 : t = 1 := le_antisymm (by linarith) ht₁
    subst ht1
    rw [stabilityPsi_two, stabilityCut_two, sub_self, Real.exp_zero, mul_one,
      show (2 : ℝ) * 2 = 4 by norm_num, sqrt_four]
    norm_num
  · exact stabilityPsi_of_ge_cut ⟨hs.1, hs2⟩ ht₁

/-- Initial value $\psi_s(0) = 0$ for $s \in [1, 2]$. -/
theorem stabilityPsi_zero {s : ℝ} (hs : s ∈ Icc 1 2) : stabilityPsi s 0 = 0 :=
  stabilityPsi_of_le_sub_one (by linarith [hs.1])

/-- Breakpoint value $\psi_s(c_s) = \sqrt{2s} - 1$ for $s \in [1, 2]$. -/
theorem stabilityPsi_cut {s : ℝ} (hs : s ∈ Icc 1 2) :
    stabilityPsi s (stabilityCut s) = Real.sqrt (2 * s) - 1 := by
  rw [stabilityPsi_of_mem_right hs le_rfl (stabilityCut_le_stabilityLambda_sub_one hs),
    sub_self, Real.exp_zero, mul_one]

/-- Endpoint value $\psi_s(\Lambda(s) - 1) = 1$ for $s \in [1, 2]$. -/
theorem stabilityPsi_endpoint {s : ℝ} (hs : s ∈ Icc 1 2) :
    stabilityPsi s (stabilityLambda s - 1) = 1 := by
  rw [stabilityPsi_of_mem_right hs (stabilityCut_le_stabilityLambda_sub_one hs) le_rfl]
  have hdiff : (stabilityLambda s - 1) - stabilityCut s = -Real.log (Real.sqrt (2 * s) - 1) := by
    rw [stabilityLambda_def, stabilityCut_def]
    ring
  have hpos : 0 < Real.sqrt (2 * s) - 1 := sub_pos.mpr (one_lt_sqrt_two_mul (by linarith [hs.1]))
  rw [hdiff, Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']

private lemma hasDerivAt_stabilityPsi_piecewise {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    HasDerivAt (stabilityPsi s)
      (if s = 2 then 1
       else if t ≤ s - 1 then 1
       else if t ≤ stabilityCut s then s - t
       else (Real.sqrt (2 * s) - 1) * Real.exp (t - stabilityCut s)) t := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · simp only [↓reduceIte]
    exact (hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall stabilityPsi_two)
  have hs_ico : s ∈ Ico 1 2 := ⟨hs.1, hs2⟩
  have hcut : s - 1 < stabilityCut s := sub_one_lt_stabilityCut hs_ico
  have hs_ne : s ≠ 2 := hs2.ne
  let f₁ : ℝ → ℝ := fun u ↦ u
  let f₂ : ℝ → ℝ := fun u ↦ (s - 1) + (s * (u - (s - 1)) - (u ^ 2 - (s - 1) ^ 2) / 2)
  let f₃ : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * s) - 1) * Real.exp (u - stabilityCut s)
  have hf₁ : ∀ u, HasDerivAt f₁ 1 u := fun u ↦ hasDerivAt_id u
  have hf₂ : ∀ u, HasDerivAt f₂ (s - u) u := fun u ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have hsub : HasDerivAt (fun x : ℝ ↦ (x - (s - 1))) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).sub_const (s - 1)
    have htot := (hasDerivAt_const u (s - 1)).add
      ((hsub.const_mul s).sub ((hsq.sub_const ((s - 1) ^ 2)).div_const 2))
    refine htot.congr_deriv ?_
    ring
  have hf₃ : ∀ u, HasDerivAt f₃ ((Real.sqrt (2 * s) - 1) * Real.exp (u - stabilityCut s)) u :=
    fun u ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x - stabilityCut s))
          (Real.exp (u - stabilityCut s)) u := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id u).sub_const (stabilityCut s)).exp
      exact hexp.const_mul (Real.sqrt (2 * s) - 1)
  have heq₁ : ∀ u ≤ s - 1, stabilityPsi s u = f₁ u :=
    fun _ hu ↦ stabilityPsi_of_le_sub_one hu
  have heq₂ : ∀ u ∈ Icc (s - 1) (stabilityCut s), stabilityPsi s u = f₂ u :=
    fun _ hu ↦ stabilityPsi_of_mem_mid hu.1 hu.2
  have heq₃ : ∀ u ≥ stabilityCut s, stabilityPsi s u = f₃ u :=
    fun _ hu ↦ stabilityPsi_of_ge_cut hs_ico hu
  rcases lt_trichotomy t (s - 1) with ht1 | rfl | ht1
  · simp only [hs_ne, ↓reduceIte, ht1.le]
    exact (hf₁ t).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht1) fun _ hu ↦ heq₁ _ hu.le)
  · simp only [hs_ne, ↓reduceIte, le_rfl]
    have hL : HasDerivWithinAt (stabilityPsi s) 1 (Iic (s - 1)) (s - 1) :=
      (hf₁ (s - 1)).hasDerivWithinAt.congr (fun _ hu ↦ heq₁ _ hu) (heq₁ _ le_rfl)
    have hR_icc : HasDerivWithinAt (stabilityPsi s) 1 (Icc (s - 1) (stabilityCut s)) (s - 1) :=
      ((hf₂ (s - 1)).hasDerivWithinAt.congr (fun _ hu ↦ heq₂ _ hu)
        (heq₂ _ ⟨le_rfl, hcut.le⟩)).congr_deriv (by ring)
    have hR : HasDerivWithinAt (stabilityPsi s) 1 (Ici (s - 1)) (s - 1) :=
      hR_icc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hcut)))
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy t (stabilityCut s) with ht2 | rfl | ht2
    · simp only [hs_ne, ↓reduceIte, not_le.mpr ht1, ht2.le]
      exact (hf₂ t).congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds ht1 ht2) fun _ hu ↦ heq₂ _ ⟨hu.1.le, hu.2.le⟩)
    · simp only [hs_ne, ↓reduceIte, not_le.mpr ht1, le_rfl]
      have hL_icc : HasDerivWithinAt (stabilityPsi s) (s - stabilityCut s)
          (Icc (s - 1) (stabilityCut s)) (stabilityCut s) :=
        (hf₂ (stabilityCut s)).hasDerivWithinAt.congr (fun _ hu ↦ heq₂ _ hu)
          (heq₂ _ ⟨hcut.le, le_rfl⟩)
      have hL : HasDerivWithinAt (stabilityPsi s) (s - stabilityCut s)
          (Iic (stabilityCut s)) (stabilityCut s) :=
        hL_icc.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hcut))
          self_mem_nhdsWithin)
      have hR : HasDerivWithinAt (stabilityPsi s) (s - stabilityCut s)
          (Ici (stabilityCut s)) (stabilityCut s) := by
        have hderiv : (Real.sqrt (2 * s) - 1) * Real.exp (stabilityCut s - stabilityCut s) =
            s - stabilityCut s := by
          rw [sub_self, Real.exp_zero, mul_one, stabilityCut_def]
          ring
        rw [← hderiv]
        exact (hf₃ (stabilityCut s)).hasDerivWithinAt.congr (fun _ hu ↦ heq₃ _ hu)
          (heq₃ _ le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · simp only [hs_ne, ↓reduceIte, not_le.mpr ht1, not_le.mpr ht2]
      exact (hf₃ t).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds ht2) fun _ hu ↦ heq₃ _ hu.le)

/-- Global continuity of $\psi_s$ on $\mathbb{R}$ for $s \in [1, 2]$. -/
theorem continuous_stabilityPsi {s : ℝ} (hs : s ∈ Icc 1 2) : Continuous (stabilityPsi s) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_stabilityPsi_piecewise hs t).continuousAt

/-- Continuity of $\psi_s$ on $[0, \Lambda(s) - 1]$ for $s \in [1, 2]$. -/
theorem continuousOn_stabilityPsi {s : ℝ} (hs : s ∈ Icc 1 2) :
    ContinuousOn (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) :=
  (continuous_stabilityPsi hs).continuousOn

/-- Global strict monotonicity of $\psi_s$ on $\mathbb{R}$ for $s \in [1, 2]$. -/
theorem strictMono_stabilityPsi {s : ℝ} (hs : s ∈ Icc 1 2) : StrictMono (stabilityPsi s) := by
  refine strictMono_of_hasDerivAt_pos (fun t ↦ hasDerivAt_stabilityPsi_piecewise hs t) fun t ↦ ?_
  split_ifs with hs2 ht1 ht2
  · norm_num
  · norm_num
  · have hsqrt1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul (by linarith [hs.1])
    have hcut : s - stabilityCut s = Real.sqrt (2 * s) - 1 := by rw [stabilityCut_def]; ring
    linarith
  · have hsqrt1 : 1 < Real.sqrt (2 * s) := one_lt_sqrt_two_mul (by linarith [hs.1])
    exact mul_pos (sub_pos.mpr hsqrt1) (Real.exp_pos _)

/-- Strict monotonicity of $\psi_s$ on $[0, \Lambda(s) - 1]$ for $s \in [1, 2]$. -/
theorem strictMonoOn_stabilityPsi {s : ℝ} (hs : s ∈ Icc 1 2) :
    StrictMonoOn (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) :=
  (strictMono_stabilityPsi hs).strictMonoOn _

/-- Nonnegativity $\psi_s(t) \ge 0$ for $s \in [1, 2]$ and $t \ge 0$. -/
theorem stabilityPsi_nonneg {s t : ℝ} (hs : s ∈ Icc 1 2) (ht : 0 ≤ t) : 0 ≤ stabilityPsi s t := by
  rw [← stabilityPsi_zero hs]
  exact (strictMono_stabilityPsi hs).monotone ht

/-- Positivity $\psi_s(t) > 0$ for $s \in [1, 2]$ and $t > 0$. -/
theorem stabilityPsi_pos_of_pos {s t : ℝ} (hs : s ∈ Icc 1 2) (ht : 0 < t) :
    0 < stabilityPsi s t := by
  rw [← stabilityPsi_zero hs]
  exact strictMono_stabilityPsi hs ht

/-- Upper bound $\psi_s(t) \le 1$ for $s \in [1, 2]$ and $t \le \Lambda(s) - 1$. -/
theorem stabilityPsi_le_one {s t : ℝ} (hs : s ∈ Icc 1 2) (ht : t ≤ stabilityLambda s - 1) :
    stabilityPsi s t ≤ 1 := by
  rw [← stabilityPsi_endpoint hs]
  exact (strictMono_stabilityPsi hs).monotone ht

/-- Strict upper bound $\psi_s(t) < 1$ for $s \in [1, 2]$ and $t < \Lambda(s) - 1$. -/
theorem stabilityPsi_lt_one {s t : ℝ} (hs : s ∈ Icc 1 2) (ht : t < stabilityLambda s - 1) :
    stabilityPsi s t < 1 := by
  rw [← stabilityPsi_endpoint hs]
  exact strictMono_stabilityPsi hs ht

/-- Range containment $\psi_s(t) \in [0, 1]$ for $s \in [1, 2]$ and
$t \in [0, \Lambda(s) - 1]$. -/
theorem stabilityPsi_mem_Icc {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht : t ∈ Icc 0 (stabilityLambda s - 1)) : stabilityPsi s t ∈ Icc 0 1 :=
  ⟨stabilityPsi_nonneg hs ht.1, stabilityPsi_le_one hs ht.2⟩

/-- Exact image $\psi_s([0, \Lambda(s) - 1]) = [0, 1]$ for $s \in [1, 2]$. -/
theorem image_stabilityPsi_Icc {s : ℝ} (hs : s ∈ Icc 1 2) :
    stabilityPsi s '' Icc 0 (stabilityLambda s - 1) = Icc 0 1 := by
  have hle : 0 ≤ stabilityLambda s - 1 := by linarith [two_le_stabilityLambda s hs]
  rw [(continuousOn_stabilityPsi hs).image_Icc_of_monotoneOn hle
    (strictMonoOn_stabilityPsi hs).monotoneOn, stabilityPsi_zero hs, stabilityPsi_endpoint hs]

/-- Two-sided derivative $\psi_s'(t) = \min\{1, \max(s - t, \psi_s(t))\}$ at every point
$t \in [0, \Lambda(s) - 1]$ for $s \in [1, 2]$. -/
theorem hasDerivAt_stabilityPsi {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht : t ∈ Icc 0 (stabilityLambda s - 1)) :
    HasDerivAt (stabilityPsi s) (min 1 (max (s - t) (stabilityPsi s t))) t := by
  refine (hasDerivAt_stabilityPsi_piecewise hs t).congr_deriv ?_
  by_cases hs2 : s = 2
  · subst hs2
    rw [stabilityLambda_two] at ht
    simp only [↓reduceIte, stabilityPsi_two]
    have hle : 1 ≤ 2 - t := by linarith [ht.2]
    exact (min_eq_left (hle.trans (le_max_left _ _))).symm
  · have hs_ico : s ∈ Ico 1 2 := ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩
    by_cases ht1 : t ≤ s - 1
    · simp only [hs2, ↓reduceIte, ht1]
      have hle : 1 ≤ s - t := by linarith
      exact (min_eq_left (hle.trans (le_max_left _ _))).symm
    · have ht1_lt : s - 1 < t := not_le.mp ht1
      by_cases ht2 : t ≤ stabilityCut s
      · simp only [hs2, ↓reduceIte, ht1, ht2]
        rw [stabilityPsi_of_mem_mid ht1_lt.le ht2, stabilityPsi_mid_formula]
        have hst_le : s - t ≤ 1 := by linarith
        have hsq : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith [hs.1])
        have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * s) := Real.sqrt_nonneg _
        have hsqrt_le : Real.sqrt (2 * s) ≤ s - t + 1 := by
          rw [stabilityCut_def] at ht2
          linarith
        have hpsi_le : s - 1 / 2 - (s - t) ^ 2 / 2 ≤ s - t := by
          nlinarith
        rw [max_eq_left hpsi_le, min_eq_right hst_le]
      · have ht2_lt : stabilityCut s < t := not_le.mp ht2
        simp only [hs2, ↓reduceIte, ht1, ht2]
        rw [← stabilityPsi_of_ge_cut hs_ico ht2_lt.le]
        have hle1 : stabilityPsi s t ≤ 1 := stabilityPsi_le_one hs ht.2
        have hcut_val : s - stabilityCut s = Real.sqrt (2 * s) - 1 := by
          rw [stabilityCut_def]
          ring
        have hcut_le : stabilityPsi s (stabilityCut s) ≤ stabilityPsi s t :=
          (strictMono_stabilityPsi hs).monotone ht2_lt.le
        rw [stabilityPsi_cut hs] at hcut_le
        have hst_le : s - t ≤ stabilityPsi s t := by linarith
        rw [max_eq_right hst_le, min_eq_right hle1]

/-- Derivative within $[0, \Lambda(s) - 1]$: $\psi_s'(t) = \min\{1, \max(s - t, \psi_s(t))\}$
for every $s \in [1, 2]$ and $t \in [0, \Lambda(s) - 1]$. -/
theorem hasDerivWithinAt_stabilityPsi {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht : t ∈ Icc 0 (stabilityLambda s - 1)) :
    HasDerivWithinAt (stabilityPsi s) (min 1 (max (s - t) (stabilityPsi s t)))
      (Icc 0 (stabilityLambda s - 1)) t :=
  (hasDerivAt_stabilityPsi hs ht).hasDerivWithinAt

/-- ODE uniqueness (right-derivative form) for $\psi_s$ on $[0, \Lambda(s) - 1]$ via
$1$-Lipschitzness of $h \mapsto \min\{1, \max(s - t, h)\}$ and Grönwall's inequality. -/
theorem eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt_right {s : ℝ} {φ : ℝ → ℝ}
    (hs : s ∈ Icc 1 2)
    (hφc : ContinuousOn φ (Icc 0 (stabilityLambda s - 1)))
    (hφd : ∀ t ∈ Ico 0 (stabilityLambda s - 1),
      HasDerivWithinAt φ (min 1 (max (s - t) (φ t))) (Ici t) t)
    (hφ0 : φ 0 = 0) :
    EqOn φ (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) := by
  have hv : ∀ t : ℝ, LipschitzWith 1 (fun h : ℝ ↦ min 1 (max (s - t) h)) :=
    fun t ↦ (LipschitzWith.id.const_max (s - t)).const_min 1
  have hdist := dist_le_of_trajectories_ODE hv hφc hφd (continuousOn_stabilityPsi hs)
    (fun t ht ↦ (hasDerivAt_stabilityPsi hs (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by rw [hφ0, stabilityPsi_zero hs, dist_self])
  intro t ht
  have h0 := hdist t ht
  rw [zero_mul, dist_le_zero] at h0
  exact h0

private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {d a b t : ℝ}
    (ht : t ∈ Ico a b) (hf : HasDerivWithinAt f d (Icc a b) t) :
    HasDerivWithinAt f d (Ici t) t := by
  refine hf.mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds ht.2))) fun _ hu ↦ ⟨ht.1.trans hu.1, hu.2.le⟩

/-- ODE uniqueness for $\psi_s$ on $[0, \Lambda(s) - 1]$ from `HasDerivWithinAt` on
$[0, \Lambda(s) - 1]$ and $\varphi(0) = 0$. -/
theorem eqOn_stabilityPsi_of_hasDerivWithinAt {s : ℝ} {φ : ℝ → ℝ}
    (hs : s ∈ Icc 1 2)
    (hφd : ∀ t ∈ Icc 0 (stabilityLambda s - 1),
      HasDerivWithinAt φ (min 1 (max (s - t) (φ t))) (Icc 0 (stabilityLambda s - 1)) t)
    (hφ0 : φ 0 = 0) :
    EqOn φ (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) :=
  eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt_right hs
    (fun t ht ↦ (hφd t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hφd t (Ico_subset_Icc_self ht))) hφ0

/-- ODE uniqueness for $\psi_s$ on $[0, \Lambda(s) - 1]$ from continuity on $[0, \Lambda(s) - 1]$,
`HasDerivWithinAt` on $[0, \Lambda(s) - 1)$, and $\varphi(0) = 0$. -/
theorem eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt {s : ℝ} {φ : ℝ → ℝ}
    (hs : s ∈ Icc 1 2)
    (hφc : ContinuousOn φ (Icc 0 (stabilityLambda s - 1)))
    (hφd : ∀ t ∈ Ico 0 (stabilityLambda s - 1),
      HasDerivWithinAt φ (min 1 (max (s - t) (φ t))) (Icc 0 (stabilityLambda s - 1)) t)
    (hφ0 : φ 0 = 0) :
    EqOn φ (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) :=
  eqOn_stabilityPsi_of_continuousOn_of_hasDerivWithinAt_right hs hφc
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hφd t ht)) hφ0

/-- ODE uniqueness for $\psi_s$ on $[0, \Lambda(s) - 1]$ from continuity on $[0, \Lambda(s) - 1]$,
interior `HasDerivAt` on $(0, \Lambda(s) - 1)$, and $\varphi(0) = 0$. -/
theorem eqOn_stabilityPsi_of_continuousOn_of_hasDerivAt {s : ℝ} {φ : ℝ → ℝ}
    (hs : s ∈ Icc 1 2)
    (hφc : ContinuousOn φ (Icc 0 (stabilityLambda s - 1)))
    (hφd : ∀ t ∈ Ioo 0 (stabilityLambda s - 1),
      HasDerivAt φ (min 1 (max (s - t) (φ t))) t)
    (hφ0 : φ 0 = 0) :
    EqOn φ (stabilityPsi s) (Icc 0 (stabilityLambda s - 1)) := by
  set b : ℝ := stabilityLambda s - 1
  have hb : 0 < b := by linarith [two_le_stabilityLambda s hs]
  have hv : ∀ t : ℝ, LipschitzWith 1 (fun h : ℝ ↦ min 1 (max (s - t) h)) :=
    fun t ↦ (LipschitzWith.id.const_max (s - t)).const_min 1
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hφ0, stabilityPsi_zero hs]
  have hsub : ∀ ε ∈ Ioo 0 t, dist (φ t) (stabilityPsi s t) ≤
      dist (φ ε) (stabilityPsi s ε) * Real.exp (1 * (t - ε)) := fun ε hε ↦ by
    have hεb : Icc ε b ⊆ Icc 0 b := Icc_subset_Icc_left hε.1.le
    have hdist := dist_le_of_trajectories_ODE hv (hφc.mono hεb)
      (fun u hu ↦ (hφd u ⟨hε.1.trans_le hu.1, hu.2⟩).hasDerivWithinAt)
      ((continuousOn_stabilityPsi hs).mono hεb)
      (fun u hu ↦ (hasDerivAt_stabilityPsi hs (hεb (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      le_rfl t ⟨hε.2.le, ht.2⟩
    simpa only [NNReal.coe_one] using hdist
  have htend : Tendsto (fun ε ↦ dist (φ ε) (stabilityPsi s ε) * Real.exp (1 * (t - ε)))
      (𝓝[>] 0) (𝓝 (dist (φ 0) (stabilityPsi s 0) * Real.exp (1 * (t - 0)))) := by
    have hφ_t : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
      (hφc 0 ⟨le_rfl, hb.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hb))
    have hψ_t : Tendsto (stabilityPsi s) (𝓝[>] 0) (𝓝 (stabilityPsi s 0)) :=
      (continuous_stabilityPsi hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hexp_t : Tendsto (fun ε ↦ Real.exp (1 * (t - ε))) (𝓝[>] 0)
        (𝓝 (Real.exp (1 * (t - 0)))) :=
      (continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    exact (hφ_t.dist hψ_t).mul hexp_t
  rw [hφ0, stabilityPsi_zero hs, dist_self, zero_mul] at htend
  have hle0 : dist (φ t) (stabilityPsi s t) ≤ 0 :=
    ge_of_tendsto htend (Eventually.mono (Ioo_mem_nhdsGT ht0) hsub)
  exact dist_le_zero.mp hle0

end StabilityPsi

section Witnesses

/-- Active witness: $\Lambda(9/8) > 2$. -/
theorem stabilityLambda_nine_eighths_gt_two : 2 < stabilityLambda (9 / 8) :=
  two_lt_stabilityLambda (9 / 8) (by norm_num)

/-- Boundary sharpness witness: strict inequality $2 < \Lambda(s)$ fails at $s = 2$. -/
theorem not_two_lt_stabilityLambda_two : ¬ 2 < stabilityLambda 2 := by
  rw [stabilityLambda_two]
  norm_num

/-- Strict minimum witness at the left endpoint: $\sigma(9/8) < \sigma(1)$. -/
theorem stabilitySigma_nine_eighths_lt_one : stabilitySigma (9 / 8) < stabilitySigma 1 :=
  stabilitySigma_nine_eighths_lt 1 (by norm_num) (by norm_num)

/-- Strict minimum witness at the right endpoint: $\sigma(9/8) < \sigma(2)$. -/
theorem stabilitySigma_nine_eighths_lt_two : stabilitySigma (9 / 8) < stabilitySigma 2 :=
  stabilitySigma_nine_eighths_lt 2 (by norm_num) (by norm_num)

/-- Explicit evaluation witness $\psi_{9/8}(1/8) = 1/8$. -/
theorem stabilityPsi_nine_eighths_one_eighth : stabilityPsi (9 / 8) (1 / 8) = 1 / 8 :=
  stabilityPsi_of_le_sub_one (by norm_num)

/-- Explicit quadratic-branch witness $\psi_{9/8}(3/8) = 11/32$. -/
theorem stabilityPsi_nine_eighths_three_eighths : stabilityPsi (9 / 8) (3 / 8) = 11 / 32 := by
  have hmid := stabilityPsi_of_mem_mid (s := 9 / 8) (t := 3 / 8)
    (by norm_num) (by rw [stabilityCut_nine_eighths]; norm_num)
  rw [hmid]
  norm_num

/-- Explicit exponential-breakpoint witness $\psi_{9/8}(5/8) = 1/2$. -/
theorem stabilityPsi_nine_eighths_five_eighths : stabilityPsi (9 / 8) (5 / 8) = 1 / 2 := by
  have hcut := stabilityPsi_cut (s := 9 / 8) (by norm_num)
  rw [stabilityCut_nine_eighths] at hcut
  rw [hcut, show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-solution witness: the linear profile $t \mapsto t$ fails the $\psi_{9/8}$ IVP on
$[0, \Lambda(9/8) - 1]$. -/
theorem not_hasDerivWithinAt_id_stabilityPsi_nine_eighths :
    ¬ (∀ t ∈ Icc 0 (stabilityLambda (9 / 8) - 1),
      HasDerivWithinAt (fun u : ℝ ↦ u) (min 1 (max (9 / 8 - t) t))
        (Icc 0 (stabilityLambda (9 / 8) - 1)) t) := by
  intro h
  have heq := eqOn_stabilityPsi_of_hasDerivWithinAt (s := 9 / 8) (φ := fun u ↦ u)
    (by norm_num) h rfl
  have hmem : (3 / 8 : ℝ) ∈ Icc 0 (stabilityLambda (9 / 8) - 1) := by
    have hlt := stabilityCut_lt_stabilityLambda_sub_one (s := 9 / 8) (by norm_num)
    rw [stabilityCut_nine_eighths] at hlt
    exact ⟨by norm_num, by linarith⟩
  have hval := heq hmem
  rw [stabilityPsi_nine_eighths_three_eighths] at hval
  norm_num at hval

end Witnesses

end ODE

end
