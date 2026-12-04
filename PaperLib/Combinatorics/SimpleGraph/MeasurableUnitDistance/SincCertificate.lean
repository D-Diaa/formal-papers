module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.SincExtrema
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Certified Nonnegativity of the 3D Dual Sinc Linear-Programming Kernel

This module defines the three-dimensional Fourier-analytic linear-programming dual sinc
certificate kernel `PaperLib.Real.threeDimDualSincKernel` and proves its global nonnegativity
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with degree-8
Taylor upper bounds for `Real.cos`, symmetric polynomial error bounds for `Real.sin` and
`Real.cos` on `[-4 / 5, 4 / 5]`, positivity for large arguments, and sharpness of the
constant term `17 / 200`.

## Main declarations

* `PaperLib.Real.cos_le_taylor8`, `PaperLib.Real.abs_sin_sub_taylor5_le`,
  `PaperLib.Real.abs_cos_sub_taylor6_le`: degree-8 Taylor upper bound on `[0, ∞)` and symmetric
  `1 / 20000` error bounds for degree-5 sine and degree-6 cosine Taylor approximations on
  `|u| ≤ 4 / 5`.
* `PaperLib.Real.threeDimDualSincKernel`, `PaperLib.Real.threeDimDualSincKernel_def`,
  `PaperLib.Real.threeDimDualSincKernel_zero`, `PaperLib.Real.threeDimDualSincKernel_neg`,
  `PaperLib.Real.continuous_threeDimDualSincKernel`: definition and basic algebraic/topological API.
* `PaperLib.Real.threeDimDualSincKernel_nonneg`: global nonnegativity
  `0 ≤ PaperLib.Real.threeDimDualSincKernel r` for all `r : ℝ`.
* `PaperLib.Real.threeDimDualSincKernel_apply_large`,
  `PaperLib.Real.not_threeDimDualSincKernel_nonneg_of_drop_constant`: positive asymptotic witness
  for `19 ≤ r` and sharpness witness showing that dropping `17 / 200` makes the kernel negative
  near `r = 9 / 2`.
-/

public section

open Set Real

namespace PaperLib.Real

/-! ### Degree-8 Taylor bound and symmetric small-angle error estimates -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hcont : Continuous f) (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ f v := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact hf' t ht.le
  simpa [hf0] using hmono (mem_Ici.mpr le_rfl) hv hv

/-- Degree-8 Taylor upper bound
`cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320` for `0 ≤ v`. -/
theorem cos_le_taylor8 {v : ℝ} (hv : 0 ≤ v) :
    cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320 := by
  have hd : ∀ t, HasDerivAt
      (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
      (sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
    intro t
    convert (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
      ((hasDerivAt_pow 8 t).div_const 40320)).sub (hasDerivAt_cos t) using 1
    norm_num
    ring
  have hnn := nonneg_of_hasDerivAt_nonneg (by fun_prop) hd (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (taylor7_le_sin ht)) hv
  linarith

/-- Symmetric degree-5 Taylor error bound for `Real.sin` on `|u| ≤ 4 / 5`. -/
theorem abs_sin_sub_taylor5_le {u : ℝ} (hu : |u| ≤ 4 / 5) :
    |sin u - (u - u ^ 3 / 6 + u ^ 5 / 120)| ≤ 1 / 20000 := by
  have hnonneg : ∀ {v : ℝ}, 0 ≤ v → v ≤ 4 / 5 →
      |sin v - (v - v ^ 3 / 6 + v ^ 5 / 120)| ≤ 1 / 20000 := by
    intro v hv0 hv45
    have hhi : sin v ≤ v - v ^ 3 / 6 + v ^ 5 / 120 := sin_le_taylor5 hv0
    have hlo : v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 ≤ sin v := taylor7_le_sin hv0
    have hpow : v ^ 7 ≤ (4 / 5 : ℝ) ^ 7 := by gcongr
    have : v ^ 7 / 5040 ≤ 1 / 20000 := by
      linarith [show (4 / 5 : ℝ) ^ 7 / 5040 ≤ 1 / 20000 by norm_num]
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 u with hu0 | hu0
  · exact hnonneg hu0 ((le_abs_self u).trans hu)
  · have hv0 : 0 ≤ -u := neg_nonneg.mpr hu0
    have hv45 : -u ≤ 4 / 5 := by
      have hneg : -u = |u| := (abs_of_nonpos hu0).symm
      linarith
    have hneg_eq : sin u - (u - u ^ 3 / 6 + u ^ 5 / 120) =
        -(sin (-u) - (-u - (-u) ^ 3 / 6 + (-u) ^ 5 / 120)) := by
      rw [sin_neg]
      ring
    rw [hneg_eq, abs_neg]
    exact hnonneg hv0 hv45

/-- Symmetric degree-6 Taylor error bound for `Real.cos` on `|u| ≤ 4 / 5`. -/
theorem abs_cos_sub_taylor6_le {u : ℝ} (hu : |u| ≤ 4 / 5) :
    |cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)| ≤ 1 / 20000 := by
  let v : ℝ := |u|
  have hv0 : 0 ≤ v := abs_nonneg u
  have hlo : 1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 ≤ cos v := taylor6_le_cos hv0
  have hhi : cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320 :=
    cos_le_taylor8 hv0
  have hpow : v ^ 8 ≤ (4 / 5 : ℝ) ^ 8 := by gcongr
  have herr : v ^ 8 / 40320 ≤ 1 / 20000 := by
    linarith [show (4 / 5 : ℝ) ^ 8 / 40320 ≤ 1 / 20000 by norm_num]
  have hv2 : v ^ 2 = u ^ 2 := sq_abs u
  have hv4 : v ^ 4 = u ^ 4 := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [hv2]
      _ = u ^ 4 := by ring
  have hv6 : v ^ 6 = u ^ 6 := by
    calc
      v ^ 6 = (v ^ 2) ^ 3 := by ring
      _ = (u ^ 2) ^ 3 := by rw [hv2]
      _ = u ^ 6 := by ring
  have hcos : cos v = cos u := cos_abs u
  rw [hcos, hv2, hv4, hv6] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

/-! ### The 3D dual Fourier-analytic linear-programming sinc kernel -/

/-- Three-dimensional dual Fourier-analytic linear-programming sinc certificate kernel. -/
noncomputable def threeDimDualSincKernel (r : ℝ) : ℝ :=
  17 / 200 + 167 / 200 * Real.sinc r +
    16 / 200 * (2 * Real.sinc ((2 / 7 : ℝ) * r) - Real.sinc ((4 / 7 : ℝ) * r))

/-- Definitional expansion of `PaperLib.Real.threeDimDualSincKernel`. -/
theorem threeDimDualSincKernel_def (r : ℝ) :
    threeDimDualSincKernel r =
      17 / 200 + 167 / 200 * Real.sinc r +
        16 / 200 * (2 * Real.sinc ((2 / 7 : ℝ) * r) - Real.sinc ((4 / 7 : ℝ) * r)) := by
  unfold threeDimDualSincKernel
  rfl

/-- Value of `PaperLib.Real.threeDimDualSincKernel` at the origin. -/
@[simp]
theorem threeDimDualSincKernel_zero : threeDimDualSincKernel 0 = 1 := by
  rw [threeDimDualSincKernel_def]
  norm_num [sinc_zero]

/-- Evenness of `PaperLib.Real.threeDimDualSincKernel`. -/
@[simp]
theorem threeDimDualSincKernel_neg (r : ℝ) :
    threeDimDualSincKernel (-r) = threeDimDualSincKernel r := by
  rw [threeDimDualSincKernel_def, threeDimDualSincKernel_def, mul_neg, mul_neg,
    sinc_neg, sinc_neg, sinc_neg]

/-- Continuity of `PaperLib.Real.threeDimDualSincKernel`. -/
@[fun_prop]
theorem continuous_threeDimDualSincKernel : Continuous threeDimDualSincKernel := by
  unfold threeDimDualSincKernel
  fun_prop

/-! ### Numerator reduction, analytic endpoints, and second-order Taylor remainder -/

private noncomputable def dualKernelNum (r : ℝ) : ℝ :=
  17 * r + 167 * sin r + 112 * sin (2 * r / 7) - 28 * sin (4 * r / 7)

private noncomputable def dualKernelNumDeriv (r : ℝ) : ℝ :=
  17 + 167 * cos r + 32 * cos (2 * r / 7) - 16 * cos (4 * r / 7)

private noncomputable def dualKernelNumDeriv2 (r : ℝ) : ℝ :=
  -167 * sin r - (64 / 7) * sin (2 * r / 7) + (64 / 7) * sin (4 * r / 7)

private lemma threeDimDualSincKernel_eq_div {r : ℝ} (hr : r ≠ 0) :
    threeDimDualSincKernel r = dualKernelNum r / (200 * r) := by
  have h2 : (2 / 7 : ℝ) * r ≠ 0 := mul_ne_zero (by norm_num) hr
  have h4 : (4 / 7 : ℝ) * r ≠ 0 := mul_ne_zero (by norm_num) hr
  rw [threeDimDualSincKernel_def, sinc_of_ne_zero hr, sinc_of_ne_zero h2, sinc_of_ne_zero h4]
  simp only [dualKernelNum]
  field_simp [hr]
  ring

private lemma dualKernelNum_nonneg_of_Ioc_five_halves {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 5 / 2) :
    0 ≤ dualKernelNum r := by
  have h2 : 0 ≤ 2 * r / 7 := by positivity
  have h4 : 0 ≤ 4 * r / 7 := by positivity
  have hs1 : r - r ^ 3 / 6 ≤ sin r := sin_ge_sub_cube hr0.le
  have hs2 : 2 * r / 7 - (2 * r / 7) ^ 3 / 6 ≤ sin (2 * r / 7) := sin_ge_sub_cube h2
  have hs3 : sin (4 * r / 7) ≤ 4 * r / 7 := sin_le h4
  have hpoly : r * (200 - (58177 / 2058 : ℝ) * r ^ 2) ≤ dualKernelNum r := by
    simp only [dualKernelNum]
    linarith
  have hsq : r ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith
  have hfactor : 0 ≤ 200 - (58177 / 2058 : ℝ) * r ^ 2 := by
    linarith [show (0 : ℝ) ≤ 200 - (58177 / 2058 : ℝ) * (5 / 2 : ℝ) ^ 2 by norm_num]
  exact le_trans (mul_nonneg hr0.le hfactor) hpoly

private lemma dualKernelNum_pos_of_large {r : ℝ} (hr : 19 ≤ r) :
    0 < dualKernelNum r := by
  have hs1 := neg_one_le_sin r
  have hs2 := neg_one_le_sin (2 * r / 7)
  have hs3 := sin_le_one (4 * r / 7)
  simp only [dualKernelNum]
  linarith

/-- Positive asymptotic witness: `PaperLib.Real.threeDimDualSincKernel r > 0` for all
`19 ≤ r`. -/
theorem threeDimDualSincKernel_apply_large {r : ℝ} (hr : 19 ≤ r) :
    0 < threeDimDualSincKernel r := by
  have hrpos : 0 < r := by linarith
  rw [threeDimDualSincKernel_eq_div hrpos.ne']
  exact div_pos (dualKernelNum_pos_of_large hr) (by positivity)

private lemma hasDerivAt_dualKernelNum (t : ℝ) :
    HasDerivAt dualKernelNum (dualKernelNumDeriv t) t := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 17 * x) 17 t := by
    simpa using (hasDerivAt_id' t).const_mul 17
  have hd2 : HasDerivAt (fun x : ℝ ↦ 167 * sin x) (167 * cos t) t :=
    (hasDerivAt_sin t).const_mul 167
  have hd2r : HasDerivAt (fun x : ℝ ↦ 2 * x / 7) (2 / 7) t := by
    convert ((hasDerivAt_id' t).const_mul 2).div_const 7 using 1
    ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ 112 * sin (2 * x / 7)) (32 * cos (2 * t / 7)) t := by
    convert ((hasDerivAt_sin (2 * t / 7)).comp t hd2r).const_mul 112 using 1
    · ext x; rfl
    · ring
  have hd4r : HasDerivAt (fun x : ℝ ↦ 4 * x / 7) (4 / 7) t := by
    convert ((hasDerivAt_id' t).const_mul 4).div_const 7 using 1
    ring
  have hd4 : HasDerivAt (fun x : ℝ ↦ 28 * sin (4 * x / 7)) (16 * cos (4 * t / 7)) t := by
    convert ((hasDerivAt_sin (4 * t / 7)).comp t hd4r).const_mul 28 using 1
    · ext x; rfl
    · ring
  convert ((hd1.add hd2).add hd3).sub hd4 using 1
  · ext x; rfl
  · rfl

private lemma hasDerivAt_dualKernelNumDeriv (t : ℝ) :
    HasDerivAt dualKernelNumDeriv (dualKernelNumDeriv2 t) t := by
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (17 : ℝ)) 0 t := hasDerivAt_const t 17
  have hd2 : HasDerivAt (fun x : ℝ ↦ 167 * cos x) (-167 * sin t) t := by
    convert (hasDerivAt_cos t).const_mul 167 using 1
    ring
  have hd2r : HasDerivAt (fun x : ℝ ↦ 2 * x / 7) (2 / 7) t := by
    convert ((hasDerivAt_id' t).const_mul 2).div_const 7 using 1
    ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ 32 * cos (2 * x / 7))
      (-(64 / 7) * sin (2 * t / 7)) t := by
    convert ((hasDerivAt_cos (2 * t / 7)).comp t hd2r).const_mul 32 using 1
    · ext x; rfl
    · ring
  have hd4r : HasDerivAt (fun x : ℝ ↦ 4 * x / 7) (4 / 7) t := by
    convert ((hasDerivAt_id' t).const_mul 4).div_const 7 using 1
    ring
  have hd4 : HasDerivAt (fun x : ℝ ↦ 16 * cos (4 * x / 7))
      (-(64 / 7) * sin (4 * t / 7)) t := by
    convert ((hasDerivAt_cos (4 * t / 7)).comp t hd4r).const_mul 16 using 1
    · ext x; rfl
    · ring
  convert ((hd1.add hd2).add hd3).sub hd4 using 1
  · ext x; rfl
  · simp only [dualKernelNumDeriv2]; ring

private lemma neg_186_le_dualKernelNumDeriv2 (t : ℝ) :
    -186 ≤ dualKernelNumDeriv2 t := by
  have hs1 := sin_le_one t
  have hs2 := sin_le_one (2 * t / 7)
  have hs3 := neg_one_le_sin (4 * t / 7)
  simp only [dualKernelNumDeriv2]
  linarith

private lemma dualKernelNum_taylor2_lower (m r : ℝ) :
    dualKernelNum m - |dualKernelNumDeriv m| * |r - m| - 93 * (r - m) ^ 2 ≤
      dualKernelNum r := by
  let F : ℝ → ℝ := fun t ↦
    dualKernelNum t - dualKernelNum m - dualKernelNumDeriv m * (t - m) + 93 * (t - m) ^ 2
  let F' : ℝ → ℝ := fun t ↦ dualKernelNumDeriv t - dualKernelNumDeriv m + 186 * (t - m)
  have hF : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ dualKernelNumDeriv m * (x - m))
        (dualKernelNumDeriv m) t := by
      convert ((hasDerivAt_id' t).sub (hasDerivAt_const t m)).const_mul
        (dualKernelNumDeriv m) using 1
      ring
    have hsq : HasDerivAt (fun x : ℝ ↦ 93 * (x - m) ^ 2) (186 * (t - m)) t := by
      convert (((hasDerivAt_id' t).sub (hasDerivAt_const t m)).pow 2).const_mul 93 using 1
      dsimp only [Pi.sub_apply]
      ring
    convert (((hasDerivAt_dualKernelNum t).sub (hasDerivAt_const t (dualKernelNum m))).sub
      hlin).add hsq using 1
    dsimp only [F']
    ring
  have hF' : ∀ t, HasDerivAt F' (dualKernelNumDeriv2 t + 186) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ 186 * (x - m)) 186 t := by
      convert ((hasDerivAt_id' t).sub (hasDerivAt_const t m)).const_mul 186 using 1
      ring
    convert ((hasDerivAt_dualKernelNumDeriv t).sub
      (hasDerivAt_const t (dualKernelNumDeriv m))).add hlin using 1
    ring
  have hF'_mono : Monotone F' := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hF' t).differentiableAt)
    intro t
    rw [(hF' t).deriv]
    linarith [neg_186_le_dualKernelNumDeriv2 t]
  have hFm : F m = 0 := by simp [F]
  have hF'm : F' m = 0 := by simp [F']
  have hF_nonneg : 0 ≤ F r := by
    rcases le_total m r with hmr | hrm
    · have hmono : MonotoneOn F (Set.Ici m) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici m)
        · exact (continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt).continuousOn
        · exact fun t _ ↦ (hF t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hF t).deriv]
          simpa [hF'm] using hF'_mono ht.le
      simpa [hFm] using hmono (mem_Ici.mpr le_rfl) hmr hmr
    · have hanti : AntitoneOn F (Set.Iic m) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic m)
        · exact (continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt).continuousOn
        · exact fun t _ ↦ (hF t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hF t).deriv]
          simpa [hF'm] using hF'_mono ht.le
      simpa [hFm] using hanti hrm (mem_Iic.mpr le_rfl) hrm
  have hlin_abs : -(dualKernelNumDeriv m * (r - m)) ≤ |dualKernelNumDeriv m| * |r - m| := by
    rw [← abs_mul]
    exact neg_le_abs _
  dsimp only [F] at hF_nonneg
  linarith

/-! ### Certified rational trigonometry and interval verification on `[5 / 2, 19]` -/

private def piMidQ : ℚ := 355 / 113

private def uMidQ (q : ℚ) (k : ℕ) : ℚ := q - (k : ℚ) * piMidQ / 2

private def sinRadiusQ (k : ℕ) : ℚ := (k : ℚ) / 2000000 + 1 / 20000

private def polySinQ (u : ℚ) : ℚ := u - u ^ 3 / 6 + u ^ 5 / 120

private def polyCosQ (u : ℚ) : ℚ := 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720

private def sinCenterQ (q : ℚ) (k : ℕ) : ℚ :=
  let u := uMidQ q k
  if k % 4 = 0 then polySinQ u
  else if k % 4 = 1 then polyCosQ u
  else if k % 4 = 2 then -polySinQ u
  else -polyCosQ u

private def cosCenterQ (q : ℚ) (k : ℕ) : ℚ :=
  let u := uMidQ q k
  if k % 4 = 0 then polyCosQ u
  else if k % 4 = 1 then -polySinQ u
  else if k % 4 = 2 then -polyCosQ u
  else polySinQ u

private def sinApproxLo (q : ℚ) (k : ℕ) : ℚ := sinCenterQ q k - sinRadiusQ k

private def sinApproxHi (q : ℚ) (k : ℕ) : ℚ := sinCenterQ q k + sinRadiusQ k

private def cosApproxLo (q : ℚ) (k : ℕ) : ℚ := cosCenterQ q k - sinRadiusQ k

private def cosApproxHi (q : ℚ) (k : ℕ) : ℚ := cosCenterQ q k + sinRadiusQ k

private lemma abs_piMidQ_sub_pi_le : |(piMidQ : ℝ) - π| ≤ 1 / 1000000 := by
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < 3.141593 := pi_lt_d6
  have hq_lo : (3.141592 : ℝ) < (piMidQ : ℝ) := by norm_num [piMidQ]
  have hq_hi : (piMidQ : ℝ) < 3.141593 := by norm_num [piMidQ]
  rw [abs_le]
  constructor <;> linarith

private lemma sin_quarter_turn (u : ℝ) (k : ℕ) :
    sin (u + (k : ℝ) * (π / 2)) =
      if k % 4 = 0 then sin u
      else if k % 4 = 1 then cos u
      else if k % 4 = 2 then -sin u
      else -cos u := by
  have hk : (k : ℝ) = (k % 4 : ℕ) + 4 * (k / 4 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 4).symm
  have harg : u + (k : ℝ) * (π / 2) =
      (u + (k % 4 : ℕ) * (π / 2)) + (k / 4 : ℕ) * (2 * π) := by
    rw [hk]
    ring
  rw [harg, sin_add_nat_mul_two_pi]
  have hm : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp only [h, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte]
  · simp only [h, Nat.cast_one, one_mul, sin_add_pi_div_two, one_ne_zero, ↓reduceIte]
  · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [show u + (2 : ℝ) * (π / 2) = u + π by ring, sin_add_pi]
  · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [show u + (3 : ℝ) * (π / 2) = (u + π / 2) + π by ring, sin_add_pi, sin_add_pi_div_two]

private lemma cos_quarter_turn (u : ℝ) (k : ℕ) :
    cos (u + (k : ℝ) * (π / 2)) =
      if k % 4 = 0 then cos u
      else if k % 4 = 1 then -sin u
      else if k % 4 = 2 then -cos u
      else sin u := by
  have hk : (k : ℝ) = (k % 4 : ℕ) + 4 * (k / 4 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 4).symm
  have harg : u + (k : ℝ) * (π / 2) =
      (u + (k % 4 : ℕ) * (π / 2)) + (k / 4 : ℕ) * (2 * π) := by
    rw [hk]
    ring
  rw [harg, cos_add_nat_mul_two_pi]
  have hm : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp only [h, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte]
  · simp only [h, Nat.cast_one, one_mul, cos_add_pi_div_two, one_ne_zero, ↓reduceIte]
  · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [show u + (2 : ℝ) * (π / 2) = u + π by ring, cos_add_pi]
  · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [show u + (3 : ℝ) * (π / 2) = (u + π / 2) + π by ring, cos_add_pi, cos_add_pi_div_two,
      neg_neg]

private lemma abs_sin_sub_sinCenterQ_le {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    |sin (q : ℝ) - (sinCenterQ q k : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
  let u : ℝ := (q : ℝ) - (k : ℝ) * (π / 2)
  have huMid : |(uMidQ q k : ℝ)| ≤ 4 / 5 := by
    simpa [Rat.cast_abs] using (Rat.cast_le (K := ℝ)).mpr hu
  have hdu : |u - (uMidQ q k : ℝ)| ≤ (k : ℝ) / 2000000 := by
    have hdiff : u - (uMidQ q k : ℝ) = (k : ℝ) * ((piMidQ : ℝ) - π) / 2 := by
      simp only [u, uMidQ]
      push_cast
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : (k : ℝ) * |(piMidQ : ℝ) - π| ≤ (k : ℝ) * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left abs_piMidQ_sub_pi_le (Nat.cast_nonneg k)
    linarith
  have hsin_err : |sin u - (polySinQ (uMidQ q k) : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
    have h1 := (abs_sin_sub_sin_le u (uMidQ q k : ℝ)).trans hdu
    have h2 : |sin (uMidQ q k : ℝ) - (polySinQ (uMidQ q k) : ℝ)| ≤ 1 / 20000 := by
      simpa [polySinQ] using abs_sin_sub_taylor5_le huMid
    have htri := (abs_sub_le (sin u) (sin (uMidQ q k : ℝ)) (polySinQ (uMidQ q k) : ℝ)).trans
      (add_le_add h1 h2)
    simpa [sinRadiusQ] using htri
  have hcos_err : |cos u - (polyCosQ (uMidQ q k) : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
    have h1 := (abs_cos_sub_cos_le u (uMidQ q k : ℝ)).trans hdu
    have h2 : |cos (uMidQ q k : ℝ) - (polyCosQ (uMidQ q k) : ℝ)| ≤ 1 / 20000 := by
      simpa [polyCosQ] using abs_cos_sub_taylor6_le huMid
    have htri := (abs_sub_le (cos u) (cos (uMidQ q k : ℝ)) (polyCosQ (uMidQ q k) : ℝ)).trans
      (add_le_add h1 h2)
    simpa [sinRadiusQ] using htri
  have hq : (q : ℝ) = u + (k : ℝ) * (π / 2) := by
    dsimp [u]
    ring
  rw [hq, sin_quarter_turn]
  have hm : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simpa [sinCenterQ, h] using hsin_err
  · simpa [sinCenterQ, h] using hcos_err
  · simp only [sinCenterQ, h, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    rw [show (-sin u - -(polySinQ (uMidQ q k) : ℝ)) = -(sin u - (polySinQ (uMidQ q k) : ℝ)) by ring,
      abs_neg]
    exact hsin_err
  · simp only [sinCenterQ, h, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    rw [show (-cos u - -(polyCosQ (uMidQ q k) : ℝ)) = -(cos u - (polyCosQ (uMidQ q k) : ℝ)) by ring,
      abs_neg]
    exact hcos_err

private lemma abs_cos_sub_cosCenterQ_le {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    |cos (q : ℝ) - (cosCenterQ q k : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
  let u : ℝ := (q : ℝ) - (k : ℝ) * (π / 2)
  have huMid : |(uMidQ q k : ℝ)| ≤ 4 / 5 := by
    simpa [Rat.cast_abs] using (Rat.cast_le (K := ℝ)).mpr hu
  have hdu : |u - (uMidQ q k : ℝ)| ≤ (k : ℝ) / 2000000 := by
    have hdiff : u - (uMidQ q k : ℝ) = (k : ℝ) * ((piMidQ : ℝ) - π) / 2 := by
      simp only [u, uMidQ]
      push_cast
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : (k : ℝ) * |(piMidQ : ℝ) - π| ≤ (k : ℝ) * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left abs_piMidQ_sub_pi_le (Nat.cast_nonneg k)
    linarith
  have hsin_err : |sin u - (polySinQ (uMidQ q k) : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
    have h1 := (abs_sin_sub_sin_le u (uMidQ q k : ℝ)).trans hdu
    have h2 : |sin (uMidQ q k : ℝ) - (polySinQ (uMidQ q k) : ℝ)| ≤ 1 / 20000 := by
      simpa [polySinQ] using abs_sin_sub_taylor5_le huMid
    have htri := (abs_sub_le (sin u) (sin (uMidQ q k : ℝ)) (polySinQ (uMidQ q k) : ℝ)).trans
      (add_le_add h1 h2)
    simpa [sinRadiusQ] using htri
  have hcos_err : |cos u - (polyCosQ (uMidQ q k) : ℝ)| ≤ (sinRadiusQ k : ℝ) := by
    have h1 := (abs_cos_sub_cos_le u (uMidQ q k : ℝ)).trans hdu
    have h2 : |cos (uMidQ q k : ℝ) - (polyCosQ (uMidQ q k) : ℝ)| ≤ 1 / 20000 := by
      simpa [polyCosQ] using abs_cos_sub_taylor6_le huMid
    have htri := (abs_sub_le (cos u) (cos (uMidQ q k : ℝ)) (polyCosQ (uMidQ q k) : ℝ)).trans
      (add_le_add h1 h2)
    simpa [sinRadiusQ] using htri
  have hq : (q : ℝ) = u + (k : ℝ) * (π / 2) := by
    dsimp [u]
    ring
  rw [hq, cos_quarter_turn]
  have hm : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simpa [cosCenterQ, h] using hcos_err
  · simp only [cosCenterQ, h, one_ne_zero, ↓reduceIte]
    push_cast
    rw [show (-sin u - -(polySinQ (uMidQ q k) : ℝ)) = -(sin u - (polySinQ (uMidQ q k) : ℝ)) by ring,
      abs_neg]
    exact hsin_err
  · simp only [cosCenterQ, h, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    rw [show (-cos u - -(polyCosQ (uMidQ q k) : ℝ)) = -(cos u - (polyCosQ (uMidQ q k) : ℝ)) by ring,
      abs_neg]
    exact hcos_err
  · simpa [cosCenterQ, h] using hsin_err

private lemma sinApproxLo_le_sin {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    (sinApproxLo q k : ℝ) ≤ sin (q : ℝ) := by
  have h := (abs_le.mp (abs_sin_sub_sinCenterQ_le hu)).1
  simp only [sinApproxLo]
  push_cast
  linarith

private lemma sin_le_sinApproxHi {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    sin (q : ℝ) ≤ (sinApproxHi q k : ℝ) := by
  have h := (abs_le.mp (abs_sin_sub_sinCenterQ_le hu)).2
  simp only [sinApproxHi]
  push_cast
  linarith

private lemma cosApproxLo_le_cos {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    (cosApproxLo q k : ℝ) ≤ cos (q : ℝ) := by
  have h := (abs_le.mp (abs_cos_sub_cosCenterQ_le hu)).1
  simp only [cosApproxLo]
  push_cast
  linarith

private lemma cos_le_cosApproxHi {q : ℚ} {k : ℕ} (hu : |uMidQ q k| ≤ 4 / 5) :
    cos (q : ℝ) ≤ (cosApproxHi q k : ℝ) := by
  have h := (abs_le.mp (abs_cos_sub_cosCenterQ_le hu)).2
  simp only [cosApproxHi]
  push_cast
  linarith

private lemma dualKernelNum_nonneg_of_mid_bounds {m h : ℚ} {k1 k2 k3 : ℕ}
    (hh : 0 ≤ h) (hu1 : |uMidQ m k1| ≤ 4 / 5)
    (hu2 : |uMidQ (2 * m / 7) k2| ≤ 4 / 5) (hu3 : |uMidQ (4 * m / 7) k3| ≤ 4 / 5)
    (hpos : 0 <
      (17 * m + 167 * sinApproxLo m k1 + 112 * sinApproxLo (2 * m / 7) k2 -
        28 * sinApproxHi (4 * m / 7) k3) -
      max |17 + 167 * cosApproxLo m k1 + 32 * cosApproxLo (2 * m / 7) k2 -
        16 * cosApproxHi (4 * m / 7) k3|
        |17 + 167 * cosApproxHi m k1 + 32 * cosApproxHi (2 * m / 7) k2 -
        16 * cosApproxLo (4 * m / 7) k3| * h -
      93 * h ^ 2)
    {r : ℝ} (hdist : |r - (m : ℝ)| ≤ (h : ℝ)) :
    0 ≤ dualKernelNum r := by
  let gLo : ℚ :=
    17 * m + 167 * sinApproxLo m k1 + 112 * sinApproxLo (2 * m / 7) k2 -
      28 * sinApproxHi (4 * m / 7) k3
  let gpLo : ℚ :=
    17 + 167 * cosApproxLo m k1 + 32 * cosApproxLo (2 * m / 7) k2 -
      16 * cosApproxHi (4 * m / 7) k3
  let gpHi : ℚ :=
    17 + 167 * cosApproxHi m k1 + 32 * cosApproxHi (2 * m / 7) k2 -
      16 * cosApproxLo (4 * m / 7) k3
  have hs1 := sinApproxLo_le_sin hu1
  have hs2 : (sinApproxLo (2 * m / 7) k2 : ℝ) ≤ sin (2 * (m : ℝ) / 7) := by
    have hq : ((2 * m / 7 : ℚ) : ℝ) = 2 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using sinApproxLo_le_sin hu2
  have hs3 : sin (4 * (m : ℝ) / 7) ≤ (sinApproxHi (4 * m / 7) k3 : ℝ) := by
    have hq : ((4 * m / 7 : ℚ) : ℝ) = 4 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using sin_le_sinApproxHi hu3
  have hc1_lo := cosApproxLo_le_cos hu1
  have hc2_lo : (cosApproxLo (2 * m / 7) k2 : ℝ) ≤ cos (2 * (m : ℝ) / 7) := by
    have hq : ((2 * m / 7 : ℚ) : ℝ) = 2 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using cosApproxLo_le_cos hu2
  have hc3_hi : cos (4 * (m : ℝ) / 7) ≤ (cosApproxHi (4 * m / 7) k3 : ℝ) := by
    have hq : ((4 * m / 7 : ℚ) : ℝ) = 4 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using cos_le_cosApproxHi hu3
  have hc1_hi := cos_le_cosApproxHi hu1
  have hc2_hi : cos (2 * (m : ℝ) / 7) ≤ (cosApproxHi (2 * m / 7) k2 : ℝ) := by
    have hq : ((2 * m / 7 : ℚ) : ℝ) = 2 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using cos_le_cosApproxHi hu2
  have hc3_lo : (cosApproxLo (4 * m / 7) k3 : ℝ) ≤ cos (4 * (m : ℝ) / 7) := by
    have hq : ((4 * m / 7 : ℚ) : ℝ) = 4 * (m : ℝ) / 7 := by push_cast; rfl
    simpa [hq] using cosApproxLo_le_cos hu3
  have hg : (gLo : ℝ) ≤ dualKernelNum (m : ℝ) := by
    have hcast : (gLo : ℝ) = 17 * (m : ℝ) + 167 * (sinApproxLo m k1 : ℝ) +
        112 * (sinApproxLo (2 * m / 7) k2 : ℝ) - 28 * (sinApproxHi (4 * m / 7) k3 : ℝ) := by
      dsimp only [gLo]
      push_cast
      rfl
    rw [hcast]
    dsimp only [dualKernelNum]
    linarith
  have hgp_lo : (gpLo : ℝ) ≤ dualKernelNumDeriv (m : ℝ) := by
    have hcast : (gpLo : ℝ) = 17 + 167 * (cosApproxLo m k1 : ℝ) +
        32 * (cosApproxLo (2 * m / 7) k2 : ℝ) - 16 * (cosApproxHi (4 * m / 7) k3 : ℝ) := by
      dsimp only [gpLo]
      push_cast
      rfl
    rw [hcast]
    dsimp only [dualKernelNumDeriv]
    linarith
  have hgp_hi : dualKernelNumDeriv (m : ℝ) ≤ (gpHi : ℝ) := by
    have hcast : (gpHi : ℝ) = 17 + 167 * (cosApproxHi m k1 : ℝ) +
        32 * (cosApproxHi (2 * m / 7) k2 : ℝ) - 16 * (cosApproxLo (4 * m / 7) k3 : ℝ) := by
      dsimp only [gpHi]
      push_cast
      rfl
    rw [hcast]
    dsimp only [dualKernelNumDeriv]
    linarith
  have hgp_abs : |dualKernelNumDeriv (m : ℝ)| ≤ (max |gpLo| |gpHi| : ℝ) := by
    rw [abs_le]
    have h1 : -(max |gpLo| |gpHi| : ℝ) ≤ (gpLo : ℝ) := by
      have : -(max |gpLo| |gpHi| : ℚ) ≤ gpLo :=
        neg_le.mpr ((neg_le_abs gpLo).trans (le_max_left _ _))
      exact_mod_cast this
    have h2 : (gpHi : ℝ) ≤ (max |gpLo| |gpHi| : ℝ) := by
      have : gpHi ≤ max |gpLo| |gpHi| := (le_abs_self gpHi).trans (le_max_right _ _)
      exact_mod_cast this
    constructor <;> linarith
  have hh0 : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  have hquad : |dualKernelNumDeriv (m : ℝ)| * |r - (m : ℝ)| ≤
      (max |gpLo| |gpHi| : ℝ) * (h : ℝ) :=
    mul_le_mul hgp_abs hdist (abs_nonneg _) (by positivity)
  have hsq : (r - (m : ℝ)) ^ 2 ≤ (h : ℝ) ^ 2 := by
    nlinarith [abs_nonneg (r - (m : ℝ)), abs_le.mp hdist, sq_abs (r - (m : ℝ))]
  have hposR : (0 : ℝ) < (gLo : ℝ) - (max |gpLo| |gpHi| : ℝ) * (h : ℝ) - 93 * (h : ℝ) ^ 2 := by
    have hpos' : (0 : ℝ) < ((gLo - max |gpLo| |gpHi| * h - 93 * h ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hpos
    push_cast at hpos'
    exact hpos'
  have htay := dualKernelNum_taylor2_lower (m : ℝ) r
  linarith

private def certProp (a b : ℚ) (k1 k2 k3 : ℕ) : Prop :=
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let gLo : ℚ :=
    17 * m + 167 * sinApproxLo m k1 + 112 * sinApproxLo (2 * m / 7) k2 -
      28 * sinApproxHi (4 * m / 7) k3
  let gpLo : ℚ :=
    17 + 167 * cosApproxLo m k1 + 32 * cosApproxLo (2 * m / 7) k2 -
      16 * cosApproxHi (4 * m / 7) k3
  let gpHi : ℚ :=
    17 + 167 * cosApproxHi m k1 + 32 * cosApproxHi (2 * m / 7) k2 -
      16 * cosApproxLo (4 * m / 7) k3
  a ≤ b ∧ |uMidQ m k1| ≤ 4 / 5 ∧ |uMidQ (2 * m / 7) k2| ≤ 4 / 5 ∧
    |uMidQ (4 * m / 7) k3| ≤ 4 / 5 ∧ 0 < gLo - max |gpLo| |gpHi| * h - 93 * h ^ 2

private lemma dualKernelNum_nonneg_of_certProp {a b : ℚ} {k1 k2 k3 : ℕ}
    (hc : certProp a b k1 k2 k3) {r : ℝ} (ha : (a : ℝ) ≤ r) (hb : r ≤ (b : ℝ)) :
    0 ≤ dualKernelNum r := by
  dsimp only [certProp] at hc
  rcases hc with ⟨hab, hu1, hu2, hu3, hpos⟩
  have hh : 0 ≤ (b - a) / 2 := by linarith
  have hdist : |r - (((a + b) / 2 : ℚ) : ℝ)| ≤ (((b - a) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  exact dualKernelNum_nonneg_of_mid_bounds hh hu1 hu2 hu3 hpos hdist

private lemma cert_0 : certProp (5 / 2) (15 / 4) 2 1 1 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_1 : certProp (15 / 4) (21 / 5) 3 1 1 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_2 : certProp (21 / 5) (91 / 20) 3 1 2 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_3 : certProp (91 / 20) (49 / 10) 3 1 2 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_4 : certProp (49 / 10) (111 / 20) 3 1 2 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_5 : certProp (111 / 20) (38 / 5) 4 1 2 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_6 : certProp (38 / 5) (201 / 20) 6 2 3 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_7 : certProp (201 / 20) (54 / 5) 7 2 4 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_8 : certProp (54 / 5) (58 / 5) 7 2 4 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_9 : certProp (58 / 5) (25 / 2) 8 2 4 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_10 : certProp (25 / 2) (159 / 10) 9 3 5 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_11 : certProp (159 / 10) (67 / 4) 10 3 6 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_12 : certProp (67 / 4) (88 / 5) 11 3 6 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_13 : certProp (88 / 5) (187 / 10) 12 3 7 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma cert_14 : certProp (187 / 10) (459 / 20) 13 4 8 := by
  simp only [certProp, sinApproxLo, sinApproxHi, cosApproxLo, cosApproxHi, sinCenterQ,
    cosCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
  norm_num

private lemma dualKernelNum_nonneg_of_middle {r : ℝ} (hr0 : 5 / 2 ≤ r) (hr1 : r ≤ 19) :
    0 ≤ dualKernelNum r := by
  by_cases h1 : r ≤ 15 / 4
  · exact dualKernelNum_nonneg_of_certProp cert_0 (by norm_num; exact hr0) (by norm_num; exact h1)
  by_cases h2 : r ≤ 21 / 5
  · exact dualKernelNum_nonneg_of_certProp cert_1 (by norm_num; linarith) (by norm_num; exact h2)
  by_cases h3 : r ≤ 91 / 20
  · exact dualKernelNum_nonneg_of_certProp cert_2 (by norm_num; linarith) (by norm_num; exact h3)
  by_cases h4 : r ≤ 49 / 10
  · exact dualKernelNum_nonneg_of_certProp cert_3 (by norm_num; linarith) (by norm_num; exact h4)
  by_cases h5 : r ≤ 111 / 20
  · exact dualKernelNum_nonneg_of_certProp cert_4 (by norm_num; linarith) (by norm_num; exact h5)
  by_cases h6 : r ≤ 38 / 5
  · exact dualKernelNum_nonneg_of_certProp cert_5 (by norm_num; linarith) (by norm_num; exact h6)
  by_cases h7 : r ≤ 201 / 20
  · exact dualKernelNum_nonneg_of_certProp cert_6 (by norm_num; linarith) (by norm_num; exact h7)
  by_cases h8 : r ≤ 54 / 5
  · exact dualKernelNum_nonneg_of_certProp cert_7 (by norm_num; linarith) (by norm_num; exact h8)
  by_cases h9 : r ≤ 58 / 5
  · exact dualKernelNum_nonneg_of_certProp cert_8 (by norm_num; linarith) (by norm_num; exact h9)
  by_cases h10 : r ≤ 25 / 2
  · exact dualKernelNum_nonneg_of_certProp cert_9 (by norm_num; linarith) (by norm_num; exact h10)
  by_cases h11 : r ≤ 159 / 10
  · exact dualKernelNum_nonneg_of_certProp cert_10 (by norm_num; linarith) (by norm_num; exact h11)
  by_cases h12 : r ≤ 67 / 4
  · exact dualKernelNum_nonneg_of_certProp cert_11 (by norm_num; linarith) (by norm_num; exact h12)
  by_cases h13 : r ≤ 88 / 5
  · exact dualKernelNum_nonneg_of_certProp cert_12 (by norm_num; linarith) (by norm_num; exact h13)
  by_cases h14 : r ≤ 187 / 10
  · exact dualKernelNum_nonneg_of_certProp cert_13 (by norm_num; linarith) (by norm_num; exact h14)
  exact dualKernelNum_nonneg_of_certProp cert_14 (by norm_num; linarith) (by norm_num; linarith)

/-! ### Main global nonnegativity theorem and sharpness witness -/

private lemma threeDimDualSincKernel_nonneg_pos {r : ℝ} (hr : 0 < r) :
    0 ≤ threeDimDualSincKernel r := by
  rw [threeDimDualSincKernel_eq_div hr.ne']
  refine div_nonneg ?_ (by positivity)
  by_cases h52 : r ≤ 5 / 2
  · exact dualKernelNum_nonneg_of_Ioc_five_halves hr h52
  · by_cases h19 : r ≤ 19
    · exact dualKernelNum_nonneg_of_middle (by linarith) h19
    · exact (dualKernelNum_pos_of_large (by linarith)).le

/-- Global nonnegativity of the 3D dual Fourier-analytic sinc kernel:
`0 ≤ PaperLib.Real.threeDimDualSincKernel r` for every `r : ℝ`. -/
theorem threeDimDualSincKernel_nonneg (r : ℝ) : 0 ≤ threeDimDualSincKernel r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [← threeDimDualSincKernel_neg]
    exact threeDimDualSincKernel_nonneg_pos (neg_pos.mpr hr)
  · simp
  · exact threeDimDualSincKernel_nonneg_pos hr

/-- Sharpness witness: dropping the constant term `17 / 200` makes
`PaperLib.Real.threeDimDualSincKernel r - 17 / 200` strictly negative at `r = 9 / 2`. -/
theorem not_threeDimDualSincKernel_nonneg_of_drop_constant :
    ∃ r : ℝ, threeDimDualSincKernel r - 17 / 200 < 0 := by
  refine ⟨(9 / 2 : ℚ), ?_⟩
  have hne : ((9 / 2 : ℚ) : ℝ) ≠ 0 := by norm_num
  rw [threeDimDualSincKernel_eq_div hne]
  have hs1 : sin ((9 / 2 : ℚ) : ℝ) ≤ (sinApproxHi (9 / 2) 3 : ℝ) := by
    refine sin_le_sinApproxHi ?_
    simp only [uMidQ, piMidQ]
    norm_num
  have hs2 : sin ((9 / 7 : ℚ) : ℝ) ≤ (sinApproxHi (9 / 7) 1 : ℝ) := by
    refine sin_le_sinApproxHi ?_
    simp only [uMidQ, piMidQ]
    norm_num
  have hs3 : (sinApproxLo (18 / 7) 2 : ℝ) ≤ sin ((18 / 7 : ℚ) : ℝ) := by
    refine sinApproxLo_le_sin ?_
    simp only [uMidQ, piMidQ]
    norm_num
  have hnum : (167 * sinApproxHi (9 / 2) 3 + 112 * sinApproxHi (9 / 7) 1 -
      28 * sinApproxLo (18 / 7) 2 : ℚ) < 0 := by
    simp only [sinApproxLo, sinApproxHi, sinCenterQ, sinRadiusQ, polySinQ, polyCosQ, uMidQ, piMidQ]
    norm_num
  have hnumR : 167 * (sinApproxHi (9 / 2) 3 : ℝ) + 112 * (sinApproxHi (9 / 7) 1 : ℝ) -
      28 * (sinApproxLo (18 / 7) 2 : ℝ) < 0 := by exact_mod_cast hnum
  have hlt : dualKernelNum ((9 / 2 : ℚ) : ℝ) - 17 * ((9 / 2 : ℚ) : ℝ) < 0 := by
    simp only [dualKernelNum]
    have hr2 : 2 * ((9 / 2 : ℚ) : ℝ) / 7 = ((9 / 7 : ℚ) : ℝ) := by norm_num
    have hr4 : 4 * ((9 / 2 : ℚ) : ℝ) / 7 = ((18 / 7 : ℚ) : ℝ) := by norm_num
    rw [hr2, hr4]
    linarith
  have heq : dualKernelNum ((9 / 2 : ℚ) : ℝ) / (200 * ((9 / 2 : ℚ) : ℝ)) - 17 / 200 =
      (dualKernelNum ((9 / 2 : ℚ) : ℝ) - 17 * ((9 / 2 : ℚ) : ℝ)) /
        (200 * ((9 / 2 : ℚ) : ℝ)) := by
    field_simp
  rw [heq]
  exact div_neg_of_neg_of_pos hlt (by norm_num)

end PaperLib.Real
