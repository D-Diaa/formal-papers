/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiSmooth

/-!
# Smooth Multi-Parameter Quasiconformal Deformations of the Unit Disk

For any positive dimension $M \in \mathbb{N}$, this module constructs a $C^1$-smooth
$M$-parameter family of global $C^1$-diffeomorphisms $\psi_t \colon \mathbb{C} \simeq_t \mathbb{C}$
($t \in B(0, \varepsilon_0) \subset \mathbb{R}^M$) satisfying:

* $\psi_t$ preserves every circle $\{|z| = r\}$ (in particular $\mathbb{D}$,
  $\overline{\mathbb{D}}$, and $\partial \mathbb{D}$), equals the identity on $\{|z| \le 1/2\}$
  and $\{|z| \ge 3/2\}$ as well as on the lower half-plane $\{\mathrm{Im} z \le 0\}$, and
  has strictly positive Jacobian determinant everywhere;
* the Beltrami coefficients
  $\nu_t(z) = (\bar{\partial}\psi_t / \partial\psi_t)(z) \mathbf{1}_{\mathbb{D}}(z)$ vanish on
  $\{|z| \le 1/2\} \cup \{|z| \ge 1\}$, satisfy $\|\nu_t\|_\infty \le 1/2$, and depend uniformly
  $C^1$ on $t$ with a uniform quadratic Taylor bound;
* **Möbius boundary rigidity**: if two parameters $s, t \in B(0, \varepsilon_0)$ have boundary
  restrictions on $\partial \mathbb{D}$ related by a disk Möbius automorphism
  $m \in \mathrm{Aut}(\mathbb{D})$, then $m = \mathrm{id}$ and $s = t$.

## Main declarations

* `PaperLib.Dynamics.exists_diskDeform_family`
-/

public section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace PaperLib.Dynamics

section DiskDeformation

private noncomputable def polyBump (u : ℝ) : ℝ :=
  if |u| < 1 then (1 - u ^ 2) ^ 3 else 0

private noncomputable def polyBumpDeriv (u : ℝ) : ℝ :=
  if |u| < 1 then -6 * u * (1 - u ^ 2) ^ 2 else 0

private lemma polyBump_zero : polyBump 0 = 1 := by
  simp [polyBump]

private lemma polyBump_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : polyBump u = 0 := by
  simp [polyBump, not_lt.mpr hu]

private lemma hasDerivAt_polyBump (u : ℝ) : HasDerivAt polyBump (polyBumpDeriv u) u := by
  by_cases hlt : |u| < 1
  · have hev : polyBump =ᶠ[𝓝 u] fun x : ℝ ↦ (1 - x ^ 2) ^ 3 := by
      have hopen : IsOpen { x : ℝ | |x| < 1 } := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      simp [polyBump, hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 3) (-6 * u * (1 - u ^ 2) ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
      have h2 := h1.pow 3
      convert h2 using 1
      ring
    simpa [polyBumpDeriv, hlt] using hd.congr_of_eventuallyEq hev
  · by_cases hgt : 1 < |u|
    · have hev : polyBump =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
        have hopen : IsOpen { x : ℝ | 1 < |x| } := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with x hx
        simp [polyBump, not_lt.mpr hx.le]
      simpa [polyBumpDeriv, hlt] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hval : polyBump u = 0 := by simp [polyBump, hlt]
      have hdv : polyBumpDeriv u = 0 := by simp [polyBumpDeriv, hlt]
      rw [hdv, hasDerivAt_iff_isLittleO]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min 1 (c / 27) := lt_min one_pos (by positivity)
      filter_upwards [Metric.ball_mem_nhds u hδ] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hx1 : |x - u| < 1 := hx.trans_le (min_le_left _ _)
      have hxc : |x - u| < c / 27 := hx.trans_le (min_le_right _ _)
      rw [hval, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hxa : |x| < 1
      · simp only [polyBump, hxa, ↓reduceIte]
        have hu2 : u ^ 2 = 1 := by
          have := sq_abs u
          rw [habs, one_pow] at this
          exact this.symm
        have hfac : 1 - x ^ 2 = -(x - u) * (x + u) := by linear_combination -hu2
        have hsum : |x + u| ≤ 3 := by
          have : |x + u| = |(x - u) + 2 * u| := by ring_nf
          rw [this]
          calc |(x - u) + 2 * u| ≤ |x - u| + |2 * u| := abs_add_le _ _
            _ = |x - u| + 2 * |u| := by rw [abs_mul, abs_two]
            _ ≤ 1 + 2 * 1 := by rw [habs]; linarith
            _ = 3 := by norm_num
        have h1 : |(1 - x ^ 2) ^ 3| = |x - u| ^ 3 * |x + u| ^ 3 := by
          rw [hfac, abs_pow, abs_mul, abs_neg, mul_pow]
        rw [h1]
        have h3 : |x + u| ^ 3 ≤ 27 := by
          have : |x + u| ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsum 3
          linarith
        have h2 : |x - u| ^ 2 ≤ |x - u| := by
          nlinarith [abs_nonneg (x - u)]
        have h4 : |x - u| ^ 3 ≤ (c / 27) * |x - u| := by
          have hsq : |x - u| ^ 2 ≤ (c / 27) * 1 := by nlinarith [abs_nonneg (x - u)]
          have : |x - u| ^ 3 = |x - u| ^ 2 * |x - u| := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        calc |x - u| ^ 3 * |x + u| ^ 3 ≤ ((c / 27) * |x - u|) * 27 :=
              mul_le_mul h4 h3 (by positivity) (by positivity)
          _ = c * |x - u| := by ring
      · simp only [polyBump, hxa, ↓reduceIte, abs_zero]
        exact mul_nonneg hc.le (abs_nonneg _)

private lemma continuous_polyBumpDeriv : Continuous polyBumpDeriv := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hlt : |u| < 1
  · have hev : polyBumpDeriv =ᶠ[𝓝 u] fun x : ℝ ↦ -6 * x * (1 - x ^ 2) ^ 2 := by
      have hopen : IsOpen { x : ℝ | |x| < 1 } := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      simp [polyBumpDeriv, hx]
    have hc : ContinuousAt (fun x : ℝ ↦ -6 * x * (1 - x ^ 2) ^ 2) u := by fun_prop
    exact hc.congr hev.symm
  · by_cases hgt : 1 < |u|
    · have hev : polyBumpDeriv =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
        have hopen : IsOpen { x : ℝ | 1 < |x| } := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with x hx
        simp [polyBumpDeriv, not_lt.mpr hx.le]
      exact continuousAt_const.congr hev.symm
    · have habs : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hval : polyBumpDeriv u = 0 := by simp [polyBumpDeriv, hlt]
      rw [ContinuousAt, hval, Metric.tendsto_nhds]
      intro ε hε
      have hcont_f : ContinuousAt (fun x : ℝ ↦ -6 * x * (1 - x ^ 2) ^ 2) u := by fun_prop
      have hf0 : -6 * u * (1 - u ^ 2) ^ 2 = 0 := by
        have hu2 : u ^ 2 = 1 := by
          have := sq_abs u
          rw [habs, one_pow] at this
          exact this.symm
        rw [hu2]; ring
      have hev := (Metric.tendsto_nhds.mp (hcont_f.tendsto.trans (by rw [hf0]))) ε hε
      filter_upwards [hev] with x hx
      by_cases hxa : |x| < 1
      · simpa [polyBumpDeriv, hxa] using hx
      · simpa [polyBumpDeriv, hxa] using hε

private lemma contDiff_one_polyBump : ContDiff ℝ 1 polyBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_polyBump u).differentiableAt, ?_⟩
  have hEq : deriv polyBump = polyBumpDeriv := funext fun u ↦ (hasDerivAt_polyBump u).deriv
  rw [hEq]
  exact continuous_polyBumpDeriv

/-- Center of the `j`-th angular bump in `(-1, 1)` for `j : Fin M`. -/
private noncomputable def bumpCenter (M : ℕ) (j : Fin M) : ℝ :=
  -1 + (2 * (j : ℝ) + 1) / (M : ℝ)

/-- Half-width of each angular bump in `(-1, 1)`. -/
private noncomputable def bumpHalfWidth (M : ℕ) : ℝ :=
  1 / (2 * (M : ℝ))

/-- `j`-th smooth scalar phase function `β_j(z)` on `ℂ`, supported in
`{z | 1/2 < ‖z‖ < 3/2 ∧ 0 < z.im}`. -/
private noncomputable def phaseBasis (M : ℕ) (j : Fin M) (z : ℂ) : ℝ :=
  if 0 < z.im then
    polyBump (2 * (‖z‖ - 1)) * polyBump ((z.re / ‖z‖ - bumpCenter M j) / bumpHalfWidth M)
  else 0

private lemma abs_bumpCenter_lt_one {M : ℕ} (hM : 0 < M) (j : Fin M) :
    |bumpCenter M j| < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hj_lt : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  rw [abs_lt, bumpCenter]
  constructor
  · have : (0 : ℝ) < (2 * (j : ℝ) + 1) / (M : ℝ) := by positivity
    linarith
  · have : (2 * (j : ℝ) + 1) / (M : ℝ) < 2 := by
      rw [div_lt_iff₀ hMpos]
      linarith
    linarith

private lemma abs_bumpCenter_add_halfWidth_lt_one {M : ℕ} (hM : 0 < M) (j : Fin M) :
    |bumpCenter M j| + bumpHalfWidth M < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hj_lt : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  rw [bumpCenter, bumpHalfWidth]
  have hlow : -1 + 1 / (2 * (M : ℝ)) < -1 + (2 * (j : ℝ) + 1) / (M : ℝ) := by
    have : 1 / (2 * (M : ℝ)) < (2 * (j : ℝ) + 1) / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hMpos]
      nlinarith
    linarith
  have hhigh : -1 + (2 * (j : ℝ) + 1) / (M : ℝ) < 1 - 1 / (2 * (M : ℝ)) := by
    have : (2 * (j : ℝ) + 1) / (M : ℝ) + 1 / (2 * (M : ℝ)) < 2 := by
      have h1 : (2 * (j : ℝ) + 1) / (M : ℝ) + 1 / (2 * (M : ℝ)) =
          (4 * (j : ℝ) + 3) / (2 * (M : ℝ)) := by field_simp; ring
      rw [h1, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have habs : |-1 + (2 * (j : ℝ) + 1) / (M : ℝ)| < 1 - 1 / (2 * (M : ℝ)) := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private lemma phaseBasis_eq_zero_of_norm_le_half (M : ℕ) (j : Fin M) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) : phaseBasis M j z = 0 := by
  unfold phaseBasis
  split_ifs with h
  · have h1 : 1 ≤ |2 * (‖z‖ - 1)| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [polyBump_eq_zero_of_one_le h1, zero_mul]
  · rfl

private lemma phaseBasis_eq_zero_of_three_half_le_norm (M : ℕ) (j : Fin M) {z : ℂ}
    (hz : 3 / 2 ≤ ‖z‖) : phaseBasis M j z = 0 := by
  unfold phaseBasis
  split_ifs with h
  · have h1 : 1 ≤ |2 * (‖z‖ - 1)| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [polyBump_eq_zero_of_one_le h1, zero_mul]
  · rfl

private lemma phaseBasis_eq_zero_of_im_nonpos (M : ℕ) (j : Fin M) {z : ℂ}
    (hz : z.im ≤ 0) : phaseBasis M j z = 0 := by
  simp [phaseBasis, not_lt.mpr hz]

private lemma contDiff_one_phaseBasis {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ContDiff ℝ 1 (phaseBasis M j) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδpos : 0 < bumpHalfWidth M := by unfold bumpHalfWidth; positivity
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hnorm_small : ‖z‖ < 1 / 2
  · have hev : phaseBasis M j =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hnorm_small] with w hw
      exact phaseBasis_eq_zero_of_norm_le_half M j hw.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases him : 0 < z.im
    · have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at him
      have hev : phaseBasis M j =ᶠ[𝓝 z] fun w : ℂ ↦
          polyBump (2 * (‖w‖ - 1)) *
            polyBump ((w.re / ‖w‖ - bumpCenter M j) / bumpHalfWidth M) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with w hw
        simp [phaseBasis, hw]
      have hnorm_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ ‖w‖) z :=
        (contDiffAt_norm ℝ hz_ne).of_le le_top
      have hre_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ w.re) z :=
        Complex.reCLM.contDiff.contDiffAt
      have h1 : ContDiffAt ℝ 1 (fun w : ℂ ↦ polyBump (2 * (‖w‖ - 1))) z :=
        contDiff_one_polyBump.contDiffAt.comp z
          (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))
      have h2 : ContDiffAt ℝ 1
          (fun w : ℂ ↦ polyBump ((w.re / ‖w‖ - bumpCenter M j) / bumpHalfWidth M)) z :=
        contDiff_one_polyBump.contDiffAt.comp z
          (((hre_cd.div hnorm_cd (norm_ne_zero_iff.mpr hz_ne)).sub contDiffAt_const).div
            contDiffAt_const hδpos.ne')
      exact (h1.mul h2).congr_of_eventuallyEq hev
    · -- `‖z‖ ≥ 1 / 2` and `z.im ≤ 0`: near `z`, `|w.re / ‖w‖|` exceeds the angular bump support,
      -- so `phaseBasis M j` is identically `0` on a neighborhood of `z`!
      push Not at hnorm_small him
      have hα_lt : |bumpCenter M j| + bumpHalfWidth M < 1 :=
        abs_bumpCenter_add_halfWidth_lt_one hM j
      have hopen : IsOpen { w : ℂ | 1 / 4 < ‖w‖ ∧
          w.im < ‖w‖ * Real.sqrt (1 - (|bumpCenter M j| + bumpHalfWidth M) ^ 2) } :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt Complex.continuous_im (continuous_norm.mul continuous_const))
      have hz_mem : z ∈ { w : ℂ | 1 / 4 < ‖w‖ ∧
          w.im < ‖w‖ * Real.sqrt (1 - (|bumpCenter M j| + bumpHalfWidth M) ^ 2) } := by
        refine ⟨by linarith, ?_⟩
        have hsq_pos : 0 < 1 - (|bumpCenter M j| + bumpHalfWidth M) ^ 2 := by
          nlinarith [abs_nonneg (bumpCenter M j), hδpos]
        have hmul_pos : 0 < ‖z‖ * Real.sqrt (1 - (|bumpCenter M j| + bumpHalfWidth M) ^ 2) :=
          mul_pos (by linarith) (Real.sqrt_pos.mpr hsq_pos)
        linarith
      have hev : phaseBasis M j =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hz_mem] with w ⟨hw_norm, hw_im⟩
        unfold phaseBasis
        split_ifs with hw_pos
        · have hwn0 : 0 < ‖w‖ := by linarith
          set A : ℝ := |bumpCenter M j| + bumpHalfWidth M
          have hA_nonneg : 0 ≤ A := add_nonneg (abs_nonneg _) hδpos.le
          have hA_lt1 : A < 1 := hα_lt
          have hsq_eq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
            have := Complex.normSq_apply w
            rw [Complex.normSq_eq_norm_sq] at this
            linarith
          have him_sq : w.im ^ 2 < ‖w‖ ^ 2 * (1 - A ^ 2) := by
            have h1 : w.im ^ 2 < (‖w‖ * Real.sqrt (1 - A ^ 2)) ^ 2 := by
              nlinarith [hw_pos, hw_im]
            rw [mul_pow, Real.sq_sqrt (by nlinarith)] at h1
            exact h1
          have hre_sq : (‖w‖ * A) ^ 2 < w.re ^ 2 := by
            rw [mul_pow]
            nlinarith
          have hre_gt : ‖w‖ * A < |w.re| := by
            have h1 : (‖w‖ * A) ^ 2 < |w.re| ^ 2 := by simpa [sq_abs] using hre_sq
            nlinarith [mul_nonneg hwn0.le hA_nonneg, abs_nonneg w.re]
          have hdiv_gt : A < |w.re / ‖w‖| := by
            rw [abs_div, abs_of_pos hwn0, lt_div_iff₀ hwn0]
            linarith
          have hdist : bumpHalfWidth M ≤ |w.re / ‖w‖ - bumpCenter M j| := by
            have htri : |w.re / ‖w‖| ≤ |w.re / ‖w‖ - bumpCenter M j| + |bumpCenter M j| := by
              simpa [sub_add_cancel] using abs_add_le (w.re / ‖w‖ - bumpCenter M j) (bumpCenter M j)
            linarith
          have hge1 : 1 ≤ |(w.re / ‖w‖ - bumpCenter M j) / bumpHalfWidth M| := by
            rw [abs_div, abs_of_pos hδpos, one_le_div hδpos]
            exact hdist
          rw [polyBump_eq_zero_of_one_le hge1, mul_zero]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Peak point on `sphere 0 1` for the `j`-th angular bump. -/
private noncomputable def peakPt (M : ℕ) (j : Fin M) : ℂ :=
  ⟨bumpCenter M j, Real.sqrt (1 - bumpCenter M j ^ 2)⟩

private lemma peakPt_mem_sphere {M : ℕ} (hM : 0 < M) (j : Fin M) :
    peakPt M j ∈ Metric.sphere (0 : ℂ) 1 := by
  have hc := abs_bumpCenter_lt_one hM j
  have h1 : 0 ≤ 1 - bumpCenter M j ^ 2 := by
    have : bumpCenter M j ^ 2 < 1 := by
      nlinarith [sq_abs (bumpCenter M j), abs_nonneg (bumpCenter M j)]
    linarith
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖peakPt M j‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change bumpCenter M j * bumpCenter M j +
      Real.sqrt (1 - bumpCenter M j ^ 2) * Real.sqrt (1 - bumpCenter M j ^ 2) = 1
    rw [← sq, ← sq, Real.sq_sqrt h1]
    ring
  nlinarith [norm_nonneg (peakPt M j)]

private lemma phaseBasis_peakPt {M : ℕ} (hM : 0 < M) (i j : Fin M) :
    phaseBasis M i (peakPt M j) = if i = j then 1 else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδpos : 0 < bumpHalfWidth M := by unfold bumpHalfWidth; positivity
  have hnorm : ‖peakPt M j‖ = 1 := by simpa [Metric.mem_sphere] using peakPt_mem_sphere hM j
  have hc := abs_bumpCenter_lt_one hM j
  have him : 0 < (peakPt M j).im := by
    change 0 < Real.sqrt (1 - bumpCenter M j ^ 2)
    refine Real.sqrt_pos.mpr ?_
    have : bumpCenter M j ^ 2 < 1 := by
      nlinarith [sq_abs (bumpCenter M j), abs_nonneg (bumpCenter M j)]
    linarith
  have hre : (peakPt M j).re = bumpCenter M j := rfl
  unfold phaseBasis
  rw [ite_eq_left him, hnorm, sub_self, mul_zero, polyBump_zero, one_mul, hre, div_one]
  split_ifs with hij
  · subst hij
    rw [sub_self, zero_div, polyBump_zero]
  · refine polyBump_eq_zero_of_one_le ?_
    rw [abs_div, abs_of_pos hδpos, one_le_div hδpos]
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    have hdiff : bumpCenter M j - bumpCenter M i =
        (2 * ((j : ℝ) - (i : ℝ))) / (M : ℝ) := by
      unfold bumpCenter; field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hMpos, abs_mul, abs_of_pos two_pos, bumpHalfWidth]
    have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    rw [div_le_div_iff₀ (by positivity) hMpos]
    nlinarith

private lemma mobius_eq_id_of_fix_three {u : Circle} {a : Complex.UnitDisc}
    (h1 : (u : ℂ) * (((1 : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * 1)) = 1)
    (hm1 : (u : ℂ) * (((-1 : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (-1))) = -1)
    (hmi : (u : ℂ) * (((-I : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (-I))) = -I) :
    (u : ℂ) = 1 ∧ (a : ℂ) = 0 := by
  have ha_lt : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hden1 : (1 : ℂ) - conj (a : ℂ) * 1 ≠ 0 := by
    intro h0
    have heq : conj (a : ℂ) = 1 := by linear_combination -h0
    have hnorm : ‖conj (a : ℂ)‖ = 1 := by rw [heq, norm_one]
    rw [Complex.norm_conj] at hnorm
    linarith
  have hdenm1 : (1 : ℂ) - conj (a : ℂ) * (-1) ≠ 0 := by
    intro h0
    have heq : conj (a : ℂ) = -1 := by linear_combination h0
    have hnorm : ‖conj (a : ℂ)‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [Complex.norm_conj] at hnorm
    linarith
  have hdenmi : (1 : ℂ) - conj (a : ℂ) * (-I) ≠ 0 := by
    intro h0
    have heq : conj (a : ℂ) * (-I) = 1 := by linear_combination -h0
    have hnorm : ‖conj (a : ℂ) * (-I)‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_I, mul_one] at hnorm
    linarith
  have eq1 : (u : ℂ) * (1 - (a : ℂ)) = 1 - conj (a : ℂ) := by
    have h1' : (u : ℂ) * (1 - (a : ℂ)) / (1 - conj (a : ℂ) * 1) = 1 := by
      rw [mul_div_assoc]; exact h1
    have h1'' := (div_eq_iff hden1).mp h1'
    linear_combination h1''
  have eqm1 : (u : ℂ) * (1 + (a : ℂ)) = 1 + conj (a : ℂ) := by
    have hm1' : (u : ℂ) * (-1 - (a : ℂ)) / (1 - conj (a : ℂ) * (-1)) = -1 := by
      rw [mul_div_assoc]; exact hm1
    have hm1'' := (div_eq_iff hdenm1).mp hm1'
    linear_combination -hm1''
  have hu : (u : ℂ) = 1 := by
    have h2u : (2 : ℂ) * (u : ℂ) = 2 := by linear_combination eq1 + eqm1
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa using h2u)
  have hconj : conj (a : ℂ) = (a : ℂ) := by
    rw [hu, one_mul] at eq1
    linear_combination eq1
  have eqmi : (-I - (a : ℂ)) = -I * (1 - conj (a : ℂ) * (-I)) := by
    rw [hu, one_mul] at hmi
    exact (div_eq_iff hdenmi).mp hmi
  rw [hconj] at eqmi
  have ha0 : (a : ℂ) = 0 := by
    have h2a : (2 : ℂ) * (a : ℂ) = 0 := by
      linear_combination -eqmi + (a : ℂ) * Complex.I_sq
    exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero
  exact ⟨hu, ha0⟩

/-- Wirtinger derivatives of `z ↦ z * exp (I * α z)` for a real-valued `C¹` function `α : ℂ → ℝ`. -/
private lemma wirtinger_mul_exp_I_real {α : ℂ → ℝ} (hα : ContDiff ℝ 1 α) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ w * Complex.exp (I * (α w : ℂ))) z =
      Complex.exp (I * (α z : ℂ)) *
        (1 + I * z * planarWirtingerDeriv (fun w ↦ (α w : ℂ)) z) ∧
    planarWirtingerDerivBar (fun w ↦ w * Complex.exp (I * (α w : ℂ))) z =
      Complex.exp (I * (α z : ℂ)) *
        (I * z * planarWirtingerDerivBar (fun w ↦ (α w : ℂ)) z) := by
  let g : ℂ → ℂ := fun w ↦ (α w : ℂ)
  have hg_diff : DifferentiableAt ℝ g z :=
    (Complex.ofRealCLM.differentiableAt).comp z (hα.differentiable one_ne_zero z)
  have hI_diff : DifferentiableAt ℝ (fun w ↦ I * g w) z :=
    (differentiableAt_const I).mul hg_diff
  have hexp_diff : DifferentiableAt ℝ (fun w ↦ Complex.exp (I * g w)) z :=
    ((Complex.hasDerivAt_exp (I * g z)).differentiableAt.restrictScalars ℝ).comp z hI_diff
  have hfd_exp : HasFDerivAt (fun w ↦ Complex.exp (I * g w))
      ((Complex.exp (I * g z) * I) • fderiv ℝ g z) z := by
    have h1 : HasFDerivAt (fun w ↦ I * g w) (I • fderiv ℝ g z) z := by
      have h' := (hg_diff.hasFDerivAt).const_mul I
      have heq : (I • fderiv ℝ g z) = I • fderiv ℝ g z := rfl
      simpa [heq] using h'
    have h2 : HasFDerivAt Complex.exp
        (Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ) (I * g z) := by
      convert (Complex.hasDerivAt_exp (I * g z)).hasFDerivAt.restrictScalars ℝ using 1
      ext v
      simp [smul_eq_mul, mul_comm]
    have h3 : HasFDerivAt (fun w ↦ Complex.exp (I * g w))
        ((Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ).comp (I • fderiv ℝ g z)) z :=
      h2.comp z h1
    have heq : (Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ).comp (I • fderiv ℝ g z) =
        (Complex.exp (I * g z) * I) • fderiv ℝ g z := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      ring
    rwa [heq] at h3
  have hfd_mul : HasFDerivAt (fun w ↦ w * Complex.exp (I * g w))
      (Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ +
        (z * Complex.exp (I * g z) * I) • fderiv ℝ g z) z := by
    have h : HasFDerivAt (fun w ↦ w * Complex.exp (I * g w))
        (z • ((Complex.exp (I * g z) * I) • fderiv ℝ g z) +
          Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).mul hfd_exp
    have heq : z • ((Complex.exp (I * g z) * I) • fderiv ℝ g z) +
        Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ =
        Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ +
          (z * Complex.exp (I * g z) * I) • fderiv ℝ g z := by
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rwa [heq] at h
  have hfd_eq : fderiv ℝ (fun w ↦ w * Complex.exp (I * g w)) z =
      Complex.exp (I * g z) • ContinuousLinearMap.id ℝ ℂ +
        (z * Complex.exp (I * g z) * I) • fderiv ℝ g z := hfd_mul.fderiv
  constructor
  · rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- **Multi-parameter smooth disk deformation family**: for every `M > 0`, there exist `ε₀ > 0`,
`C₁ > 0`, global `C¹`-diffeomorphisms `ψ t : ℂ ≃ₜ ℂ`, Beltrami coefficients `ν t : ℂ → ℂ`,
and continuous linear maps `dν t z : (Fin M → ℝ) →L[ℝ] ℂ` satisfying all regularity, uniform `C¹`
dependence, support, and Möbius boundary rigidity properties needed for Sullivan's proof. -/
theorem exists_diskDeform_family (M : ℕ) (hM : 0 < M) :
    ∃ (ε₀ C₁ : ℝ) (ψ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ)) (ν : (Fin M → ℝ) → ℂ → ℂ)
      (dν : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ)),
      0 < ε₀ ∧ 0 < C₁ ∧
      ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀,
        ContDiff ℝ 1 (ψ t : ℂ → ℂ) ∧
        ContDiff ℝ 1 ((ψ t).symm : ℂ → ℂ) ∧
        (∀ z : ℂ, 0 < complexJacobian (ψ t) z) ∧
        (∀ z : ℂ, ‖ψ t z‖ = ‖z‖) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ψ t z = z) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          planarWirtingerDerivBar (ψ t) z = ν t z * planarWirtingerDeriv (ψ t) z) ∧
        Measurable (ν t) ∧
        (∀ z : ℂ, (z ∉ Metric.ball (0 : ℂ) 1 ∨ z ∈ Metric.ball (0 : ℂ) (1 / 2)) → ν t z = 0) ∧
        (∀ z : ℂ, ‖ν t z‖ ≤ 1 / 2) ∧
        (∀ v : Fin M → ℝ, Measurable (fun z ↦ dν t z v)) ∧
        (∀ z : ℂ, (z ∉ Metric.ball (0 : ℂ) 1 ∨ z ∈ Metric.ball (0 : ℂ) (1 / 2)) → dν t z = 0) ∧
        (∀ z : ℂ, ‖dν t z‖ ≤ C₁)) ∧
      (∀ s ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ z : ℂ,
        ‖ν s z - ν t z - dν t z (s - t)‖ ≤ C₁ * ‖s - t‖ ^ 2 ∧
        ‖dν s z - dν t z‖ ≤ C₁ * ‖s - t‖) ∧
      (∀ s ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀,
        ∀ (u : Circle) (a : Complex.UnitDisc),
          (∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
            (u : ℂ) * ((ψ s ζ - (a : ℂ)) / (1 - conj (a : ℂ) * ψ s ζ)) = ψ t ζ) →
          s = t) := by
  classical
  -- Basis functions `β j = phaseBasis M j` and their Wirtinger coefficients `A j, B j`.
  let β : Fin M → ℂ → ℝ := fun j ↦ phaseBasis M j
  have hβ_cd : ∀ j, ContDiff ℝ 1 (β j) := fun j ↦ contDiff_one_phaseBasis hM j
  let A : Fin M → ℂ → ℂ := fun j z ↦ I * z * planarWirtingerDeriv (fun w ↦ (β j w : ℂ)) z
  let B : Fin M → ℂ → ℂ := fun j z ↦ I * z * planarWirtingerDerivBar (fun w ↦ (β j w : ℂ)) z
  have hA_cont : ∀ j, Continuous (A j) := fun j ↦ by
    have hfd_cont : Continuous (fun z ↦ fderiv ℝ (fun w ↦ (β j w : ℂ)) z) :=
      (Complex.ofRealCLM.contDiff.comp (hβ_cd j)).continuous_fderiv one_ne_zero
    have h1 : Continuous (fun z ↦ planarWirtingerDeriv (fun w ↦ (β j w : ℂ)) z) := by
      have : (fun z ↦ planarWirtingerDeriv (fun w ↦ (β j w : ℂ)) z) =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ (β j w : ℂ)) z 1 -
            I * fderiv ℝ (fun w ↦ (β j w : ℂ)) z I) := by
        ext z; exact planarWirtingerDeriv_eq_fderiv _ z
      rw [this]
      exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).sub
        (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
    exact (continuous_const.mul continuous_id).mul h1
  have hB_cont : ∀ j, Continuous (B j) := fun j ↦ by
    have hfd_cont : Continuous (fun z ↦ fderiv ℝ (fun w ↦ (β j w : ℂ)) z) :=
      (Complex.ofRealCLM.contDiff.comp (hβ_cd j)).continuous_fderiv one_ne_zero
    have h1 : Continuous (fun z ↦ planarWirtingerDerivBar (fun w ↦ (β j w : ℂ)) z) := by
      have : (fun z ↦ planarWirtingerDerivBar (fun w ↦ (β j w : ℂ)) z) =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ (β j w : ℂ)) z 1 +
            I * fderiv ℝ (fun w ↦ (β j w : ℂ)) z I) := by
        ext z; exact planarWirtingerDerivBar_eq_fderiv _ z
      rw [this]
      exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).add
        (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
    exact (continuous_const.mul continuous_id).mul h1
  have hAB_zero_small : ∀ j (z : ℂ), z ∈ Metric.ball (0 : ℂ) (1 / 2) → A j z = 0 ∧ B j z = 0 := by
    intro j z hz
    have hev : (fun w ↦ (β j w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp [β, phaseBasis_eq_zero_of_norm_le_half M j hw.le]
    have h1 : planarWirtingerDeriv (fun w ↦ (β j w : ℂ)) z = 0 := by
      rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_eq_fderiv, fderiv_const_apply]; simp
    have h2 : planarWirtingerDerivBar (fun w ↦ (β j w : ℂ)) z = 0 := by
      rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_eq_fderiv, fderiv_const_apply]; simp
    simp [A, B, h1, h2]
  have hAB_zero_large : ∀ j (z : ℂ), 2 < ‖z‖ → A j z = 0 ∧ B j z = 0 := by
    intro j z hz
    have hev : (fun w ↦ (β j w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      have hw32 : (3 / 2 : ℝ) ≤ ‖w‖ := by linarith
      simp [β, phaseBasis_eq_zero_of_three_half_le_norm M j hw32]
    have h1 : planarWirtingerDeriv (fun w ↦ (β j w : ℂ)) z = 0 := by
      rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_eq_fderiv, fderiv_const_apply]; simp
    have h2 : planarWirtingerDerivBar (fun w ↦ (β j w : ℂ)) z = 0 := by
      rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_eq_fderiv, fderiv_const_apply]; simp
    simp [A, B, h1, h2]
  -- Uniform bound `K ≥ 1` on `∑ j, (‖A j z‖ + ‖B j z‖)` over all `z ∈ ℂ`.
  have hex_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, (∑ j : Fin M, ‖A j z‖) ≤ K ∧
      (∑ j : Fin M, ‖B j z‖) ≤ K := by
    have hcont_sum : Continuous (fun z : ℂ ↦ ∑ j : Fin M, (‖A j z‖ + ‖B j z‖)) := by
      induction (Finset.univ : Finset (Fin M)) using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact ((hA_cont a).norm.add (hB_cont a).norm).add ih
    obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      hcont_sum.continuousOn
    refine ⟨max 1 K₀, le_max_left _ _, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ ≤ 2
    · have hle := hK₀ z (mem_closedBall_zero_iff.mpr hz)
      have hnn : 0 ≤ ∑ j : Fin M, (‖A j z‖ + ‖B j z‖) :=
        Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_add_distrib] at hle
      have hA_nn : 0 ≤ ∑ j : Fin M, ‖A j z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hB_nn : 0 ≤ ∑ j : Fin M, ‖B j z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact ⟨by linarith [le_max_right (1 : ℝ) K₀], by linarith [le_max_right (1 : ℝ) K₀]⟩
    · push Not at hz
      have hA0 : ∑ j : Fin M, ‖A j z‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(hAB_zero_large j z hz).1, norm_zero]
      have hB0 : ∑ j : Fin M, ‖B j z‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(hAB_zero_large j z hz).2, norm_zero]
      rw [hA0, hB0]
      exact ⟨by linarith [le_max_left (1 : ℝ) K₀], by linarith [le_max_left (1 : ℝ) K₀]⟩
  obtain ⟨K, hK1, hK⟩ := hex_bound
  let ε₀ : ℝ := min 1 (1 / (8 * K))
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_K : ε₀ * K ≤ 1 / 8 := by
    have hle : ε₀ ≤ 1 / (8 * K) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ K)
    have hK0 : K ≠ 0 := by linarith
    calc ε₀ * K ≤ (1 / (8 * K)) * K := this
      _ = 1 / 8 := by field_simp
  -- Linear forms `aLin z t = ∑ j, (t j : ℂ) * A j z` and `bLin z t = ∑ j, (t j : ℂ) * B j z`.
  let aLin : ℂ → (Fin M → ℝ) →L[ℝ] ℂ := fun z ↦
    ∑ j : Fin M, (A j z) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  let bLin : ℂ → (Fin M → ℝ) →L[ℝ] ℂ := fun z ↦
    ∑ j : Fin M, (B j z) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  have haLin_apply : ∀ z t, aLin z t = ∑ j : Fin M, (t j : ℂ) * A j z := fun z t ↦ by
    simp [aLin, smul_eq_mul, mul_comm]
  have hbLin_apply : ∀ z t, bLin z t = ∑ j : Fin M, (t j : ℂ) * B j z := fun z t ↦ by
    simp [bLin, smul_eq_mul, mul_comm]
  have haLin_norm : ∀ z t, ‖aLin z t‖ ≤ K * ‖t‖ := fun z t ↦ by
    rw [haLin_apply]
    calc ‖∑ j : Fin M, (t j : ℂ) * A j z‖
        ≤ ∑ j : Fin M, ‖(t j : ℂ) * A j z‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin M, ‖t‖ * ‖A j z‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
      _ = ‖t‖ * ∑ j : Fin M, ‖A j z‖ := by rw [← Finset.mul_sum]
      _ ≤ ‖t‖ * K := mul_le_mul_of_nonneg_left (hK z).1 (norm_nonneg _)
      _ = K * ‖t‖ := mul_comm _ _
  have hbLin_norm : ∀ z t, ‖bLin z t‖ ≤ K * ‖t‖ := fun z t ↦ by
    rw [hbLin_apply]
    calc ‖∑ j : Fin M, (t j : ℂ) * B j z‖
        ≤ ∑ j : Fin M, ‖(t j : ℂ) * B j z‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin M, ‖t‖ * ‖B j z‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
      _ = ‖t‖ * ∑ j : Fin M, ‖B j z‖ := by rw [← Finset.mul_sum]
      _ ≤ ‖t‖ * K := mul_le_mul_of_nonneg_left (hK z).2 (norm_nonneg _)
      _ = K * ‖t‖ := mul_comm _ _
  have haLin_op : ∀ z, ‖aLin z‖ ≤ K := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun t ↦ haLin_norm z t
  have hbLin_op : ∀ z, ‖bLin z‖ ≤ K := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun t ↦ hbLin_norm z t
  -- Raw map `ψFun t z = z * exp (I * ∑ j, t j * β j z)`.
  let αFun : (Fin M → ℝ) → ℂ → ℝ := fun t z ↦ ∑ j : Fin M, t j * β j z
  let ψFun : (Fin M → ℝ) → ℂ → ℂ := fun t z ↦ z * Complex.exp (I * (αFun t z : ℂ))
  have hα_cd : ∀ t, ContDiff ℝ 1 (αFun t) := fun t ↦
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hβ_cd j)
  have hψFun_cd : ∀ t, ContDiff ℝ 1 (ψFun t) := fun t ↦
    contDiff_id.mul ((((Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hα_cd t))))
  have hψFun_wirt : ∀ t z,
      planarWirtingerDeriv (ψFun t) z = Complex.exp (I * (αFun t z : ℂ)) * (1 + aLin z t) ∧
      planarWirtingerDerivBar (ψFun t) z = Complex.exp (I * (αFun t z : ℂ)) * (bLin z t) := by
    intro t z
    obtain ⟨h1, h2⟩ := wirtinger_mul_exp_I_real (hα_cd t) z
    have hfd_sum : fderiv ℝ (fun w ↦ (αFun t w : ℂ)) z =
        ∑ j : Fin M, (t j : ℂ) • fderiv ℝ (fun w ↦ (β j w : ℂ)) z := by
      have hfun : (fun w ↦ (αFun t w : ℂ)) = fun w ↦ ∑ j : Fin M, (t j : ℂ) * (β j w : ℂ) := by
        ext w; simp [αFun, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hfun]
      have hhas : HasFDerivAt (fun w ↦ ∑ j : Fin M, (t j : ℂ) * (β j w : ℂ))
          (∑ j : Fin M, (t j : ℂ) • fderiv ℝ (fun w ↦ (β j w : ℂ)) z) z := by
        refine HasFDerivAt.fun_sum fun j _ ↦ ?_
        have hd : DifferentiableAt ℝ (fun w ↦ (β j w : ℂ)) z :=
          (Complex.ofRealCLM.differentiableAt).comp z ((hβ_cd j).differentiable one_ne_zero z)
        exact hd.hasFDerivAt.const_mul (t j : ℂ)
      exact hhas.fderiv
    have hdw1 : I * z * planarWirtingerDeriv (fun w ↦ (αFun t w : ℂ)) z = aLin z t := by
      rw [planarWirtingerDeriv_eq_fderiv, hfd_sum, haLin_apply]
      simp only [sum_apply, smul_apply, smul_eq_mul, A, planarWirtingerDeriv_eq_fderiv]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdw2 : I * z * planarWirtingerDerivBar (fun w ↦ (αFun t w : ℂ)) z = bLin z t := by
      rw [planarWirtingerDerivBar_eq_fderiv, hfd_sum, hbLin_apply]
      simp only [sum_apply, smul_apply, smul_eq_mul, B, planarWirtingerDerivBar_eq_fderiv]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdw1] at h1
    rw [hdw2] at h2
    exact ⟨h1, h2⟩
  -- For `t ∈ ball 0 ε₀`, `‖aLin z t‖ < 1/8`, `‖bLin z t‖ < 1/8`, `‖1 + aLin z t‖ > 7/8`,
  -- and `complexJacobian (ψFun t) z > 0`.
  have hsmall_ab : ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ z : ℂ,
      ‖aLin z t‖ ≤ 1 / 8 ∧ ‖bLin z t‖ ≤ 1 / 8 ∧ 7 / 8 ≤ ‖1 + aLin z t‖ ∧
      ‖1 + aLin z t‖ ≤ 9 / 8 := by
    intro t ht z
    rw [Metric.mem_ball, dist_zero_right] at ht
    have ha : ‖aLin z t‖ ≤ 1 / 8 :=
      (haLin_norm z t).trans ((mul_le_mul_of_nonneg_left ht.le (by linarith)).trans
        (by linarith [hε₀_K]))
    have hb : ‖bLin z t‖ ≤ 1 / 8 :=
      (hbLin_norm z t).trans ((mul_le_mul_of_nonneg_left ht.le (by linarith)).trans
        (by linarith [hε₀_K]))
    have hlow : 7 / 8 ≤ ‖1 + aLin z t‖ := by
      have htri : (1 : ℝ) - ‖aLin z t‖ ≤ ‖1 + aLin z t‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-aLin z t)
        simpa [sub_neg_eq_add, norm_neg, norm_one] using this
      linarith
    have hhigh : ‖1 + aLin z t‖ ≤ 9 / 8 := by
      calc ‖1 + aLin z t‖ ≤ ‖(1 : ℂ)‖ + ‖aLin z t‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 8 := by rw [norm_one]; linarith
        _ = 9 / 8 := by norm_num
    exact ⟨ha, hb, hlow, hhigh⟩
  have hjac_pos : ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ z : ℂ,
      0 < complexJacobian (ψFun t) z := by
    intro t ht z
    obtain ⟨_, hb, hlow, _⟩ := hsmall_ab t ht z
    obtain ⟨hw1, hw2⟩ := hψFun_wirt t z
    have hexp_norm : ‖Complex.exp (I * (αFun t z : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [complexJacobian_apply, hw1, hw2, norm_mul, norm_mul, hexp_norm, one_mul, one_mul]
    nlinarith [norm_nonneg (bLin z t)]
  -- Build global `C¹`-diffeomorphism `ψ t : ℂ ≃ₜ ℂ` for `t ∈ ball 0 ε₀` (and `refl` outside).
  have hex_homeo : ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀,
      ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = ψFun t ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
    intro t ht
    refine homeomorph_of_contDiff_pos_det_tendsto_sub (hψFun_cd t) (fun z ↦ ?_) ?_
    · rw [det_fderiv_eq_complexJacobian_sb]
      exact hjac_pos t ht z
    · rw [← Metric.cobounded_eq_cocompact]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
        (i := (2 : ℝ)) trivial] with z hz
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hα0 : αFun t z = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [β]
          rw [phaseBasis_eq_zero_of_three_half_le_norm M j (by linarith), mul_zero]
      simp [ψFun, hα0]
  let ψ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ) := fun t ↦
    if ht : t = 0 then Homeomorph.refl ℂ
    else if htb : t ∈ Metric.ball (0 : Fin M → ℝ) ε₀ then (hex_homeo t htb).choose
    else Homeomorph.refl ℂ
  have hψ_coe : ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀, (ψ t : ℂ → ℂ) = ψFun t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ψ, ↓reduceDIte]
      ext z
      simp [ψFun, αFun]
    · simp only [ψ, ht0, ↓reduceDIte, ht]
      exact (hex_homeo t ht).choose_spec.1
  have hψ_symm_cd : ∀ t ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ContDiff ℝ 1 ((ψ t).symm : ℂ → ℂ) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ψ, ↓reduceDIte]
      exact contDiff_id
    · simp only [ψ, ht0, ↓reduceDIte, ht]
      exact (hex_homeo t ht).choose_spec.2
  -- Define Beltrami coefficients `ν t z` and their Fréchet derivatives `dν t z`.
  let ν : (Fin M → ℝ) → ℂ → ℂ := fun t z ↦
    if z ∈ Metric.ball (0 : ℂ) 1 then bLin z t / (1 + aLin z t) else 0
  let dν : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ) := fun t z ↦
    if z ∈ Metric.ball (0 : ℂ) 1 then
      ((1 + aLin z t) ^ 2)⁻¹ • ((1 + aLin z t) • bLin z - (bLin z t) • aLin z)
    else 0
  let C₁ : ℝ := 100 * K ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨ε₀, C₁, ψ, ν, dν, hε₀_pos, hC₁_pos, by simp [ψ], ?_, ?_, ?_⟩
  · -- Properties of `ψ t`, `ν t`, `dν t` for `t ∈ ball 0 ε₀`.
    intro t ht
    have hcoe := hψ_coe t ht
    refine ⟨hcoe ▸ hψFun_cd t, hψ_symm_cd t ht, fun z ↦ hcoe ▸ hjac_pos t ht z, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [hcoe]
      simp only [ψFun, norm_mul]
      rw [mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    · intro z hz
      rw [hcoe]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hα0 : αFun t z = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [β]
          rw [phaseBasis_eq_zero_of_norm_le_half M j hz.le, mul_zero]
      simp [ψFun, hα0]
    · intro z hz
      rw [hcoe]
      obtain ⟨hw1, hw2⟩ := hψFun_wirt t z
      obtain ⟨_, _, hlow, _⟩ := hsmall_ab t ht z
      have hden : 1 + aLin z t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [hw1, hw2]
      simp only [ν, hz, ↓reduceIte]
      field_simp [hden]
    · -- `Measurable (ν t)`
      refine Measurable.ite Metric.isOpen_ball.measurableSet ?_ measurable_const
      have ha_m : Measurable (fun z ↦ aLin z t) := by
        have : (fun z ↦ aLin z t) = fun z ↦ ∑ j : Fin M, (t j : ℂ) * A j z :=
          funext fun z ↦ haLin_apply z t
        rw [this]
        have hcont : Continuous (fun z ↦ ∑ j : Fin M, (t j : ℂ) * A j z) :=
          by fun_prop
        exact hcont.measurable
      have hb_m : Measurable (fun z ↦ bLin z t) := by
        have : (fun z ↦ bLin z t) = fun z ↦ ∑ j : Fin M, (t j : ℂ) * B j z :=
          funext fun z ↦ hbLin_apply z t
        rw [this]
        have hcont : Continuous (fun z ↦ ∑ j : Fin M, (t j : ℂ) * B j z) :=
          by fun_prop
        exact hcont.measurable
      exact hb_m.div (measurable_const.add ha_m)
    · intro z hz
      rcases hz with hout | hin
      · dsimp only [ν]; rw [ite_eq_right hout]
      · simp only [ν]
        split_ifs
        · have hb0 : bLin z t = 0 := by
            rw [hbLin_apply]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [(hAB_zero_small j z hin).2, mul_zero]
          rw [hb0, zero_div]
        · rfl
    · intro z
      simp only [ν]
      split_ifs
      · obtain ⟨_, hb, hlow, _⟩ := hsmall_ab t ht z
        rw [norm_div]
        rw [div_le_iff₀ (by linarith)]
        linarith
      · norm_num
    · intro v
      have hfun : (fun z ↦ dν t z v) = fun z ↦
          if z ∈ Metric.ball (0 : ℂ) 1 then
            ((1 + aLin z t) ^ 2)⁻¹ * ((1 + aLin z t) * bLin z v - bLin z t * aLin z v)
          else 0 := by
        ext z
        simp only [dν]
        split_ifs <;> simp [smul_eq_mul]
      rw [hfun]
      refine Measurable.ite Metric.isOpen_ball.measurableSet ?_ measurable_const
      have hca : ∀ w, Continuous (fun z ↦ aLin z w) := fun w ↦ by
        have : (fun z ↦ aLin z w) = fun z ↦ ∑ j : Fin M, (w j : ℂ) * A j z :=
          funext fun z ↦ haLin_apply z w
        rw [this]
        fun_prop
      have hcb : ∀ w, Continuous (fun z ↦ bLin z w) := fun w ↦ by
        have : (fun z ↦ bLin z w) = fun z ↦ ∑ j : Fin M, (w j : ℂ) * B j z :=
          funext fun z ↦ hbLin_apply z w
        rw [this]
        fun_prop
      exact (((continuous_const.add (hca t)).pow 2).measurable.inv).mul
        (((continuous_const.add (hca t)).mul (hcb v)).sub ((hcb t).mul (hca v))).measurable
    · intro z hz
      rcases hz with hout | hin
      · dsimp only [dν]; rw [ite_eq_right hout]
      · simp only [dν]
        split_ifs
        · ext v
          have ha0 : aLin z v = 0 := by
            rw [haLin_apply]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [(hAB_zero_small j z hin).1, mul_zero]
          have hb0 : bLin z v = 0 := by
            rw [hbLin_apply]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [(hAB_zero_small j z hin).2, mul_zero]
          simp [ha0, hb0]
        · rfl
    · intro z
      simp only [dν]
      split_ifs
      · obtain ⟨_, hb, hlow, hhigh⟩ := hsmall_ab t ht z
        refine ContinuousLinearMap.opNorm_le_bound _ hC₁_pos.le fun v ↦ ?_
        simp only [smul_apply, sub_apply, smul_eq_mul]
        rw [norm_mul, norm_inv, norm_pow]
        have hnum : ‖(1 + aLin z t) * bLin z v - bLin z t * aLin z v‖ ≤ 2 * K * ‖v‖ := by
          calc ‖(1 + aLin z t) * bLin z v - bLin z t * aLin z v‖
              ≤ ‖(1 + aLin z t) * bLin z v‖ + ‖bLin z t * aLin z v‖ := norm_sub_le _ _
            _ = ‖1 + aLin z t‖ * ‖bLin z v‖ + ‖bLin z t‖ * ‖aLin z v‖ := by rw [norm_mul, norm_mul]
            _ ≤ (9 / 8) * (K * ‖v‖) + (1 / 8) * (K * ‖v‖) :=
                add_le_add (mul_le_mul hhigh (hbLin_norm z v) (norm_nonneg _) (by norm_num))
                  (mul_le_mul hb (haLin_norm z v) (norm_nonneg _) (by norm_num))
            _ = (5 / 4) * K * ‖v‖ := by ring
            _ ≤ 2 * K * ‖v‖ := by nlinarith [norm_nonneg v]
        have hden : (7 / 8 : ℝ) ^ 2 ≤ ‖1 + aLin z t‖ ^ 2 := by nlinarith
        have hinv : (‖1 + aLin z t‖ ^ 2)⁻¹ ≤ ((7 / 8 : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by norm_num) hden
        calc (‖1 + aLin z t‖ ^ 2)⁻¹ * ‖(1 + aLin z t) * bLin z v - bLin z t * aLin z v‖
            ≤ ((7 / 8 : ℝ) ^ 2)⁻¹ * (2 * K * ‖v‖) :=
              mul_le_mul hinv hnum (norm_nonneg _) (by positivity)
          _ = ((7 / 8 : ℝ) ^ 2)⁻¹ * (2 * K) * ‖v‖ := by ring
          _ ≤ (100 * K ^ 2) * ‖v‖ := by
              have hK2 : K ≤ K ^ 2 := by nlinarith [hK1]
              have hcoef : ((7 / 8 : ℝ) ^ 2)⁻¹ * (2 * K) ≤ 100 * K ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg v)
      · simp [hC₁_pos.le]
  · -- Uniform quadratic Taylor remainder and Lipschitz derivative bounds on `ball 0 ε₀`.
    intro s hs t ht z
    simp only [ν, dν]
    split_ifs with hz
    · obtain ⟨_, hbt, hlow_t, hhigh_t⟩ := hsmall_ab t ht z
      obtain ⟨_, hbs, hlow_s, hhigh_s⟩ := hsmall_ab s hs z
      have hden_s : 1 + aLin z s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hden_t : 1 + aLin z t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      set as := aLin z s
      set at_ := aLin z t
      set bs := bLin z s
      set bt := bLin z t
      set da := aLin z (s - t)
      set db := bLin z (s - t)
      have hda_eq : as - at_ = da := (map_sub (aLin z) s t).symm
      have hdb_eq : bs - bt = db := (map_sub (bLin z) s t).symm
      have hda_le : ‖da‖ ≤ K * ‖s - t‖ := haLin_norm z (s - t)
      have hdb_le : ‖db‖ ≤ K * ‖s - t‖ := hbLin_norm z (s - t)
      constructor
      · -- Exact rational identity for the Taylor remainder.
        have hid : bs / (1 + as) - bt / (1 + at_) -
            (((1 + at_) ^ 2)⁻¹ • ((1 + at_) • bLin z - bt • aLin z)) (s - t) =
            -(da * ((1 + at_) * db - bt * da)) / ((1 + as) * (1 + at_) ^ 2) := by
          simp only [smul_apply, sub_apply, smul_eq_mul]
          have has_eq : as = at_ + da := by linear_combination hda_eq
          have hbs_eq : bs = bt + db := by linear_combination hdb_eq
          rw [has_eq] at hden_s ⊢
          rw [hbs_eq]
          change (bt + db) / (1 + (at_ + da)) - bt / (1 + at_) -
              ((1 + at_) ^ 2)⁻¹ * ((1 + at_) * db - bt * da) =
              -(da * ((1 + at_) * db - bt * da)) / ((1 + (at_ + da)) * (1 + at_) ^ 2)
          field_simp [hden_s, hden_t]
          ring
        rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_pow]
        have hnum1 : ‖(1 + at_) * db - bt * da‖ ≤ 2 * K * ‖s - t‖ := by
          calc ‖(1 + at_) * db - bt * da‖
              ≤ ‖(1 + at_) * db‖ + ‖bt * da‖ := norm_sub_le _ _
            _ = ‖1 + at_‖ * ‖db‖ + ‖bt‖ * ‖da‖ := by rw [norm_mul, norm_mul]
            _ ≤ (9 / 8) * (K * ‖s - t‖) + (1 / 8) * (K * ‖s - t‖) :=
                add_le_add (mul_le_mul hhigh_t hdb_le (norm_nonneg _) (by norm_num))
                  (mul_le_mul hbt hda_le (norm_nonneg _) (by norm_num))
            _ = (5 / 4) * K * ‖s - t‖ := by ring
            _ ≤ 2 * K * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
        have hnum : ‖da‖ * ‖(1 + at_) * db - bt * da‖ ≤ 2 * K ^ 2 * ‖s - t‖ ^ 2 := by
          calc ‖da‖ * ‖(1 + at_) * db - bt * da‖
              ≤ (K * ‖s - t‖) * (2 * K * ‖s - t‖) :=
                mul_le_mul hda_le hnum1 (norm_nonneg _) (by positivity)
            _ = 2 * K ^ 2 * ‖s - t‖ ^ 2 := by ring
        have hden_ge : (7 / 8 : ℝ) ^ 3 ≤ ‖1 + as‖ * ‖1 + at_‖ ^ 2 := by
          have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖1 + at_‖ ^ 2 := by nlinarith
          have : (7 / 8 : ℝ) ^ 3 = (7 / 8) * (7 / 8) ^ 2 := by ring
          rw [this]
          exact mul_le_mul hlow_s hsq (by norm_num) (by linarith)
        rw [div_le_iff₀ (by positivity)]
        have hst2 : 0 ≤ K ^ 2 * ‖s - t‖ ^ 2 := by positivity
        calc ‖da‖ * ‖(1 + at_) * db - bt * da‖
            ≤ 2 * (K ^ 2 * ‖s - t‖ ^ 2) := by linarith
          _ ≤ 100 * (7 / 8 : ℝ) ^ 3 * (K ^ 2 * ‖s - t‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) hst2
          _ = C₁ * ‖s - t‖ ^ 2 * (7 / 8 : ℝ) ^ 3 := by dsimp only [C₁]; ring
          _ ≤ C₁ * ‖s - t‖ ^ 2 * (‖1 + as‖ * ‖1 + at_‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      · -- Operator-norm Lipschitz bound for `dν s z - dν t z`.
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [sub_apply, smul_apply, smul_eq_mul]
        set av := aLin z v
        set bv := bLin z v
        have hav : ‖av‖ ≤ K * ‖v‖ := haLin_norm z v
        have hbv : ‖bv‖ ≤ K * ‖v‖ := hbLin_norm z v
        have hid2 : ((1 + as) ^ 2)⁻¹ * ((1 + as) * bv - bs * av) -
            ((1 + at_) ^ 2)⁻¹ * ((1 + at_) * bv - bt * av) =
            (-da * (1 + as) * (1 + at_) * bv +
              ((1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)) * av) /
              ((1 + as) ^ 2 * (1 + at_) ^ 2) := by
          have has_eq : as = at_ + da := by linear_combination hda_eq
          have hbs_eq : bs = bt + db := by linear_combination hdb_eq
          rw [has_eq] at hden_s ⊢
          rw [hbs_eq]
          field_simp [hden_s, hden_t]
          ring
        rw [hid2, norm_div, norm_mul, norm_pow, norm_pow]
        have ht1 : ‖-da * (1 + as) * (1 + at_) * bv‖ ≤ 2 * K ^ 2 * ‖s - t‖ * ‖v‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg]
          have hprod1 : ‖1 + as‖ * ‖1 + at_‖ ≤ 2 := by nlinarith
          have h1 : ‖da‖ * ‖1 + as‖ * ‖1 + at_‖ ≤ 2 * K * ‖s - t‖ := by
            calc ‖da‖ * ‖1 + as‖ * ‖1 + at_‖ = ‖da‖ * (‖1 + as‖ * ‖1 + at_‖) := by ring
              _ ≤ (K * ‖s - t‖) * 2 := mul_le_mul hda_le hprod1 (by positivity) (by positivity)
              _ = 2 * K * ‖s - t‖ := by ring
          calc ‖da‖ * ‖1 + as‖ * ‖1 + at_‖ * ‖bv‖
              ≤ (2 * K * ‖s - t‖) * (K * ‖v‖) :=
                mul_le_mul h1 hbv (norm_nonneg _) (by positivity)
            _ = 2 * K ^ 2 * ‖s - t‖ * ‖v‖ := by ring
        have ht2 : ‖((1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)) * av‖ ≤
            4 * K ^ 2 * ‖s - t‖ * ‖v‖ := by
          rw [norm_mul]
          have h2a : ‖(1 + at_) ^ 2 * (-db)‖ ≤ 2 * K * ‖s - t‖ := by
            rw [norm_mul, norm_pow, norm_neg]
            have hsq : ‖1 + at_‖ ^ 2 ≤ 2 := by nlinarith
            calc ‖1 + at_‖ ^ 2 * ‖db‖ ≤ 2 * (K * ‖s - t‖) :=
                  mul_le_mul hsq hdb_le (norm_nonneg _) (by norm_num)
              _ = 2 * K * ‖s - t‖ := by ring
          have h2b : ‖bt * da * (2 + as + at_)‖ ≤ 2 * K * ‖s - t‖ := by
            rw [norm_mul, norm_mul]
            have hsum_le : ‖2 + as + at_‖ ≤ 3 := by
              have hEq : (2 : ℂ) + as + at_ = (1 + as) + (1 + at_) := by ring
              rw [hEq]
              calc ‖(1 + as) + (1 + at_)‖ ≤ ‖1 + as‖ + ‖1 + at_‖ := norm_add_le _ _
                _ ≤ 9 / 8 + 9 / 8 := add_le_add hhigh_s hhigh_t
                _ ≤ 3 := by norm_num
            have hprod : ‖bt‖ * ‖da‖ ≤ (1 / 8) * (K * ‖s - t‖) :=
              mul_le_mul hbt hda_le (norm_nonneg _) (by norm_num)
            calc ‖bt‖ * ‖da‖ * ‖2 + as + at_‖ ≤ ((1 / 8) * (K * ‖s - t‖)) * 3 :=
                  mul_le_mul hprod hsum_le (norm_nonneg _) (by positivity)
              _ ≤ 2 * K * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
          have hsum : ‖(1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)‖ ≤ 4 * K * ‖s - t‖ := by
            calc _ ≤ ‖(1 + at_) ^ 2 * (-db)‖ + ‖bt * da * (2 + as + at_)‖ := norm_add_le _ _
              _ ≤ 2 * K * ‖s - t‖ + 2 * K * ‖s - t‖ := add_le_add h2a h2b
              _ = 4 * K * ‖s - t‖ := by ring
          calc _ ≤ (4 * K * ‖s - t‖) * (K * ‖v‖) :=
                mul_le_mul hsum hav (norm_nonneg _) (by positivity)
            _ = 4 * K ^ 2 * ‖s - t‖ * ‖v‖ := by ring
        have hnum : ‖-da * (1 + as) * (1 + at_) * bv +
            ((1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)) * av‖ ≤
            6 * K ^ 2 * ‖s - t‖ * ‖v‖ := by
          calc _ ≤ ‖-da * (1 + as) * (1 + at_) * bv‖ +
                ‖((1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)) * av‖ := norm_add_le _ _
            _ ≤ 2 * K ^ 2 * ‖s - t‖ * ‖v‖ + 4 * K ^ 2 * ‖s - t‖ * ‖v‖ := add_le_add ht1 ht2
            _ = 6 * K ^ 2 * ‖s - t‖ * ‖v‖ := by ring
        have hden_ge : (7 / 8 : ℝ) ^ 4 ≤ ‖1 + as‖ ^ 2 * ‖1 + at_‖ ^ 2 := by
          have hs2 : (7 / 8 : ℝ) ^ 2 ≤ ‖1 + as‖ ^ 2 := by nlinarith
          have ht2' : (7 / 8 : ℝ) ^ 2 ≤ ‖1 + at_‖ ^ 2 := by nlinarith
          have : (7 / 8 : ℝ) ^ 4 = (7 / 8) ^ 2 * (7 / 8) ^ 2 := by ring
          rw [this]
          exact mul_le_mul hs2 ht2' (by norm_num) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ K ^ 2 * ‖s - t‖ * ‖v‖ := by positivity
        calc ‖-da * (1 + as) * (1 + at_) * bv +
              ((1 + at_) ^ 2 * (-db) + bt * da * (2 + as + at_)) * av‖
            ≤ 6 * (K ^ 2 * ‖s - t‖ * ‖v‖) := by linarith
          _ ≤ 100 * (7 / 8 : ℝ) ^ 4 * (K ^ 2 * ‖s - t‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = C₁ * ‖s - t‖ * ‖v‖ * (7 / 8 : ℝ) ^ 4 := by dsimp only [C₁]; ring
          _ ≤ C₁ * ‖s - t‖ * ‖v‖ * (‖1 + as‖ ^ 2 * ‖1 + at_‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
    · simp [hC₁_pos.le, mul_nonneg, norm_nonneg]
  · -- Möbius boundary rigidity.
    intro s hs t ht u a hmob
    have hfix_im : ∀ w ∈ Metric.ball (0 : Fin M → ℝ) ε₀, ∀ z : ℂ, z.im ≤ 0 → ψ w z = z := by
      intro w hw z hz
      rw [hψ_coe w hw]
      have hα0 : αFun w z = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [show β j z = 0 from phaseBasis_eq_zero_of_im_nonpos M j hz, mul_zero]
      simp [ψFun, hα0]
    have h1 : (u : ℂ) * (((1 : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * 1)) = 1 := by
      have hm := hmob 1 (by simp)
      rwa [hfix_im s hs 1 (by simp), hfix_im t ht 1 (by simp)] at hm
    have hm1 : (u : ℂ) * (((-1 : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (-1))) = -1 := by
      have hm := hmob (-1) (by simp)
      rwa [hfix_im s hs (-1) (by simp), hfix_im t ht (-1) (by simp)] at hm
    have hmi : (u : ℂ) * (((-I : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (-I))) = -I := by
      have hm := hmob (-I) (by simp)
      rwa [hfix_im s hs (-I) (by simp), hfix_im t ht (-I) (by simp)] at hm
    obtain ⟨hu1, ha0⟩ := mobius_eq_id_of_fix_three h1 hm1 hmi
    ext j
    have hm_j := hmob (peakPt M j) (peakPt_mem_sphere hM j)
    rw [hu1, ha0] at hm_j
    simp only [sub_zero, map_zero, zero_mul, div_one, one_mul] at hm_j
    rw [hψ_coe s hs, hψ_coe t ht] at hm_j
    have hα_peak : ∀ w : Fin M → ℝ, αFun w (peakPt M j) = w j := fun w ↦ by
      simp [αFun, β, phaseBasis_peakPt hM]
    simp only [ψFun, hα_peak] at hm_j
    have hpk_ne : peakPt M j ≠ 0 := by
      intro h0
      have h1' := peakPt_mem_sphere hM j
      rw [h0, Metric.mem_sphere, dist_self] at h1'
      norm_num at h1'
    have hexp_eq : Complex.exp (I * (s j : ℂ)) = Complex.exp (I * (t j : ℂ)) :=
      mul_left_cancel₀ hpk_ne hm_j
    have hexp_sub : Complex.exp (((s j - t j : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      simpa [mul_comm] using hexp_eq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_sub
    have hre : s j - t j = (k : ℝ) * (2 * Real.pi) := by
      have h1' : (((s j - t j : ℝ) : ℂ) * I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm,
          mul_comm] using hk
      have h2' := mul_right_cancel₀ Complex.I_ne_zero h1'
      exact Complex.ofReal_injective h2'
    have hs_lt : |s j| < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact ((Real.norm_eq_abs (s j) ▸ norm_le_pi_norm s j).trans_lt hs).trans_le hε₀_le1
    have ht_lt : |t j| < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ((Real.norm_eq_abs (t j) ▸ norm_le_pi_norm t j).trans_lt ht).trans_le hε₀_le1
    have hdiff_lt : |s j - t j| < 2 := by
      calc |s j - t j| ≤ |s j| + |t j| := abs_sub _ _
        _ < 1 + 1 := add_lt_add hs_lt ht_lt
        _ = 2 := by norm_num
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff_lt
    have hk0 : k = 0 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have habs_lt : |(k : ℝ)| < 1 := by
        by_contra hge
        push Not at hge
        have h1 : (6 : ℝ) ≤ |(k : ℝ)| * (2 * Real.pi) := by nlinarith only [hge, hpi]
        linarith only [h1, hdiff_lt]
      have hki : |k| < 1 := by exact_mod_cast habs_lt
      have h12 := abs_lt.mp hki
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hre
    exact sub_eq_zero.mp hre

end DiskDeformation

end PaperLib.Dynamics
