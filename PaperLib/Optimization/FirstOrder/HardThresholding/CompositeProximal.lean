/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Hard Thresholding and Composite $\ell_0$ / $\ell_1 + \ell_0$ Proximal Regularization

This module develops scalar and coordinatewise Euclidean hard thresholding
(`PaperLib.Real.hardThreshold`, `PaperLib.EuclideanSpace.hardThreshold`) and composite
$\ell_1 + \ell_0$ soft–hard thresholding (`PaperLib.Real.softHardThreshold`,
`PaperLib.EuclideanSpace.softHardThreshold`), together with exact global minimizer
characterizations for scalar, unweighted, and diagonal-weighted $\ell_0$ and $\ell_1 + \ell_0$
quadratic proximal objectives.

## Main declarations

- `PaperLib.Real.hardThreshold`, `PaperLib.Real.hardThreshold_def`,
  `PaperLib.Real.hardThreshold_neg`, `PaperLib.Real.hardThreshold_of_abs_le`,
  `PaperLib.Real.hardThreshold_of_lt_abs`, `PaperLib.Real.hardThreshold_eq_zero_iff`,
  `PaperLib.Real.abs_hardThreshold_le_abs`, `PaperLib.Real.hardThreshold_idempotent`: scalar
  magnitude hard-thresholding operator $H_\tau(u)$.
- `PaperLib.Real.l0Proximal_gap`, `PaperLib.Real.isMinOn_l0Proximal_iff`,
  `PaperLib.Real.isMinOn_l0Proximal_hardThreshold`: exact scalar $\ell_0$ proximal optimality.
- `PaperLib.Real.softHardThreshold`, `PaperLib.Real.softHardThreshold_def`,
  `PaperLib.Real.softHardThreshold_neg`,
  `PaperLib.Real.softHardThreshold_eq_hardThreshold_comp_softThreshold`,
  `PaperLib.Real.l1L0Proximal_gap`, `PaperLib.Real.isMinOn_l1L0Proximal_iff`,
  `PaperLib.Real.isMinOn_l1L0Proximal_softHardThreshold`: composite $\ell_1 + \ell_0$ soft–hard
  thresholding and exact scalar optimality.
- `PaperLib.EuclideanSpace.hardThreshold`, `PaperLib.EuclideanSpace.softHardThreshold`,
  `PaperLib.EuclideanSpace.isMinOn_weightedL0Proximal_iff`,
  `PaperLib.EuclideanSpace.isMinOn_weightedL0Proximal_hardThreshold`,
  `PaperLib.EuclideanSpace.isMinOn_l1L0Proximal_iff`,
  `PaperLib.EuclideanSpace.isMinOn_l1L0Proximal_softHardThreshold`: coordinatewise Euclidean
  operators and exact diagonal-weighted $\ell_0$ and weighted $\ell_1 + \ell_0$ proximal optimality
  on `EuclideanSpace ℝ ι`.
-/

public section

/-! ### 1. Scalar hard thresholding and $\ell_0$ proximal optimality -/

section RealAPI

open Real

namespace PaperLib.Real

/-- Scalar hard-thresholding operator $H_\tau(u) = u$ if $\tau < |u|$ and $0$ otherwise. -/
@[expose] noncomputable def hardThreshold (τ u : ℝ) : ℝ :=
  if τ < |u| then u else 0

/-- Definitional equality for `PaperLib.Real.hardThreshold`. -/
lemma hardThreshold_def (τ u : ℝ) :
    hardThreshold τ u = if τ < |u| then u else 0 := rfl

/-- Scalar hard thresholding maps $0$ to $0$ whenever $0 \le \tau$. -/
@[simp, grind =]
lemma hardThreshold_zero_right {τ : ℝ} (hτ : 0 ≤ τ) : hardThreshold τ 0 = 0 := by
  rw [hardThreshold_def, abs_zero, ite_eq_right (not_lt.mpr hτ)]

/-- Scalar hard thresholding is odd in its input $u$. -/
@[simp, grind =]
lemma hardThreshold_neg (τ u : ℝ) : hardThreshold τ (-u) = -hardThreshold τ u := by
  rw [hardThreshold_def, hardThreshold_def, abs_neg]
  split_ifs <;> ring

/-- Deadzone branch of `PaperLib.Real.hardThreshold`: if $|u| \le \tau$, then $H_\tau(u) = 0$. -/
lemma hardThreshold_of_abs_le {τ u : ℝ} (hu : |u| ≤ τ) : hardThreshold τ u = 0 := by
  rw [hardThreshold_def, ite_eq_right (not_lt.mpr hu)]

/-- Active branch of `PaperLib.Real.hardThreshold`: if $\tau < |u|$, then $H_\tau(u) = u$. -/
lemma hardThreshold_of_lt_abs {τ u : ℝ} (hu : τ < |u|) : hardThreshold τ u = u := by
  rw [hardThreshold_def, ite_eq_left hu]

/-- Exact vanishing characterization of `PaperLib.Real.hardThreshold` for nonnegative
thresholds. -/
theorem hardThreshold_eq_zero_iff {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    hardThreshold τ u = 0 ↔ |u| ≤ τ := by
  rw [hardThreshold_def]
  split_ifs with h
  · constructor
    · intro hu0; rw [hu0, abs_zero] at h; linarith
    · intro hle; exact absurd h (not_lt.mpr hle)
  · exact iff_of_true rfl (not_lt.mp h)

/-- Scalar hard thresholding never increases magnitude: $|H_\tau(u)| \le |u|$. -/
theorem abs_hardThreshold_le_abs (τ u : ℝ) : |hardThreshold τ u| ≤ |u| := by
  rw [hardThreshold_def]
  split_ifs <;> simp

/-- Scalar hard thresholding is idempotent for every $\tau, u \in \mathbb{R}$. -/
@[simp, grind =]
theorem hardThreshold_idempotent (τ u : ℝ) :
    hardThreshold τ (hardThreshold τ u) = hardThreshold τ u := by
  by_cases h : τ < |u|
  · rw [hardThreshold_of_lt_abs h, hardThreshold_of_lt_abs h]
  · rw [hardThreshold_of_abs_le (not_lt.mp h), hardThreshold_def]
    split_ifs <;> rfl

/-- Scalar $\ell_0$ proximal optimality inequality: for $0 \le \alpha$ and $u, x \in \mathbb{R}$,
`hardThreshold (Real.sqrt (2 * α)) u` attains objective value at most that of any competitor $x$
for $x' \mapsto \frac{1}{2}(x' - u)^2 + \alpha\,\mathbf{1}_{x' \ne 0}$. -/
theorem l0Proximal_gap {α : ℝ} (hα : 0 ≤ α) (u x : ℝ) :
    ((1 / 2 : ℝ) * (hardThreshold (Real.sqrt (2 * α)) u - u) ^ 2 +
        if hardThreshold (Real.sqrt (2 * α)) u = 0 then 0 else α) ≤
      (1 / 2 : ℝ) * (x - u) ^ 2 + if x = 0 then 0 else α := by
  classical
  have hsq : (Real.sqrt (2 * α)) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  rcases le_or_gt |u| (Real.sqrt (2 * α)) with hle | hgt
  · rw [hardThreshold_of_abs_le hle, ite_eq_left rfl, zero_sub, neg_sq]
    have hu_sq : u ^ 2 ≤ 2 * α := by
      rw [← sq_abs u, ← hsq]
      exact pow_le_pow_left₀ (abs_nonneg u) hle 2
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hsq_x : 0 ≤ (1 / 2 : ℝ) * (x - u) ^ 2 := by positivity
      linarith
  · have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, abs_zero] at hgt
      linarith [Real.sqrt_nonneg (2 * α)]
    rw [hardThreshold_of_lt_abs hgt, sub_self, sq, mul_zero, mul_zero, zero_add, ite_eq_right hu_ne]
    have hu_sq : 2 * α < u ^ 2 := by
      rw [← sq_abs u, ← hsq]
      exact pow_lt_pow_left₀ hgt (Real.sqrt_nonneg (2 * α)) two_ne_zero
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, zero_sub, neg_sq]
      linarith
    · simp only [hx, ↓reduceIte]
      have hsq_x : 0 ≤ (1 / 2 : ℝ) * (x - u) ^ 2 := by positivity
      linarith

/-- Necessary and sufficient characterization of global minimizers for the scalar $\ell_0$
proximal objective $x \mapsto \frac{1}{2}(x - u)^2 + \alpha\,\mathbf{1}_{x \ne 0}$ when
$0 \le \alpha$. -/
theorem isMinOn_l0Proximal_iff {α : ℝ} (hα : 0 ≤ α) (u x : ℝ) :
    IsMinOn (fun x' : ℝ ↦ (1 / 2 : ℝ) * (x' - u) ^ 2 + if x' = 0 then 0 else α)
        Set.univ x ↔
      (Real.sqrt (2 * α) < |u| → x = u) ∧
      (|u| < Real.sqrt (2 * α) → x = 0) ∧
      (x = 0 ∨ x = u) := by
  classical
  have hsq : (Real.sqrt (2 * α)) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  set obj : ℝ → ℝ := fun x' ↦ (1 / 2 : ℝ) * (x' - u) ^ 2 + if x' = 0 then 0 else α
  constructor
  · intro hmin
    have h0 : obj x ≤ obj 0 := hmin (Set.mem_univ (0 : ℝ))
    have hu : obj x ≤ obj u := hmin (Set.mem_univ u)
    dsimp only [obj] at h0 hu
    by_cases hx : x = 0
    · refine ⟨fun hlt ↦ ?_, fun _ ↦ hx, Or.inl hx⟩
      exfalso
      have hu_ne : u ≠ 0 := fun hu0 ↦ by
        rw [hu0, abs_zero] at hlt
        linarith [Real.sqrt_nonneg (2 * α)]
      have hobj_0 : (1 / 2 : ℝ) * (0 - u) ^ 2 + (if (0 : ℝ) = 0 then 0 else α) =
          (1 / 2 : ℝ) * u ^ 2 := by simp
      have hobj_u : (1 / 2 : ℝ) * (u - u) ^ 2 + (if u = 0 then 0 else α) = α := by
        simp [hu_ne]
      rw [hx, hobj_0, hobj_u] at hu
      have hu_sq : 2 * α < u ^ 2 := by
        rw [← sq_abs u, ← hsq]
        exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg (2 * α)) two_ne_zero
      linarith
    · have hu_x : x = u := by
        rw [ite_eq_right hx] at hu
        by_cases hu0 : u = 0
        · have hobj_u0 : (1 / 2 : ℝ) * (0 - 0) ^ 2 + (if (0 : ℝ) = 0 then 0 else α) = 0 := by
            simp
          rw [hu0, hobj_u0, sub_zero] at hu
          have hx_sq : x ^ 2 ≤ 0 := by linarith
          exfalso
          exact hx (sq_eq_zero_iff.mp (le_antisymm hx_sq (sq_nonneg x)))
        · have hobj_u : (1 / 2 : ℝ) * (u - u) ^ 2 + (if u = 0 then 0 else α) = α := by
            simp [hu0]
          rw [hobj_u] at hu
          have hsq_eq : (x - u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg (x - u))
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
      refine ⟨fun _ ↦ hu_x, fun hlt ↦ ?_, Or.inr hu_x⟩
      exfalso
      have hobj_0 : (1 / 2 : ℝ) * (0 - u) ^ 2 + (if (0 : ℝ) = 0 then 0 else α) =
          (1 / 2 : ℝ) * u ^ 2 := by simp
      rw [ite_eq_right hx, hu_x, sub_self, zero_pow two_ne_zero, mul_zero, zero_add, hobj_0] at h0
      have hu_sq : u ^ 2 < 2 * α := by
        rw [← sq_abs u, ← hsq]
        exact pow_lt_pow_left₀ hlt (abs_nonneg u) two_ne_zero
      linarith
  · rintro ⟨hgt, hlt, hmem⟩ y _
    change obj x ≤ obj y
    rcases lt_trichotomy |u| (Real.sqrt (2 * α)) with h_lt | h_eq | h_gt
    · rw [hlt h_lt, ← hardThreshold_of_abs_le h_lt.le]
      exact l0Proximal_gap hα u y
    · have hmin_u : (1 / 2 : ℝ) * u ^ 2 = α := by
        have hsq_u : u ^ 2 = 2 * α := by
          rw [← sq_abs u, h_eq, hsq]
        linarith
      have hval_x : obj x = α := by
        dsimp only [obj]
        rcases hmem with hx0 | hxu
        · rw [hx0]; simpa [ite_eq_left rfl] using hmin_u
        · rw [hxu]
          by_cases hu0 : u = 0
          · simp [hu0, ← hmin_u]
          · simp [hu0]
      rw [hval_x]
      dsimp only [obj]
      by_cases hy : y = 0
      · simp [hy]; linarith
      · simp only [hy, ↓reduceIte]
        have hsq_y : 0 ≤ (1 / 2 : ℝ) * (y - u) ^ 2 := by positivity
        linarith
    · rw [hgt h_gt, ← hardThreshold_of_lt_abs h_gt]
      exact l0Proximal_gap hα u y

/-- `PaperLib.Real.hardThreshold (Real.sqrt (2 * α)) u` globally minimizes the scalar $\ell_0$
proximal objective for every $0 \le \alpha$ and $u \in \mathbb{R}$. -/
theorem isMinOn_l0Proximal_hardThreshold {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    IsMinOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - u) ^ 2 + if x = 0 then 0 else α) Set.univ
      (hardThreshold (Real.sqrt (2 * α)) u) :=
  fun y _ ↦ l0Proximal_gap hα u y

/-- Off the boundary tie $|u| = \sqrt{2\alpha}$,
`PaperLib.Real.hardThreshold (Real.sqrt (2 * α)) u` is the unique global minimizer of the scalar
$\ell_0$ proximal objective. -/
theorem eq_hardThreshold_of_isMinOn_l0Proximal_ne {α : ℝ} (hα : 0 ≤ α) {u x : ℝ}
    (hne : |u| ≠ Real.sqrt (2 * α))
    (hmin : IsMinOn (fun x' : ℝ ↦ (1 / 2 : ℝ) * (x' - u) ^ 2 + if x' = 0 then 0 else α)
      Set.univ x) :
    x = hardThreshold (Real.sqrt (2 * α)) u := by
  obtain ⟨hgt, hlt, _⟩ := (isMinOn_l0Proximal_iff hα u x).mp hmin
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hardThreshold_of_abs_le h.le]; exact hlt h
  · rw [hardThreshold_of_lt_abs h]; exact hgt h

/-! ### 2. Scalar composite $\ell_1 + \ell_0$ soft–hard thresholding -/

/-- Composite $\ell_1 + \ell_0$ scalar soft–hard thresholding operator: applies
`Real.softThreshold θ v` when `θ + √(2 α) < |v|`, and `0` otherwise. -/
@[expose] noncomputable def softHardThreshold (θ α v : ℝ) : ℝ :=
  if θ + Real.sqrt (2 * α) < |v| then softThreshold θ v else 0

/-- Definitional equality for `PaperLib.Real.softHardThreshold`. -/
lemma softHardThreshold_def (θ α v : ℝ) :
    softHardThreshold θ α v = if θ + Real.sqrt (2 * α) < |v| then softThreshold θ v else 0 := rfl

/-- Scalar soft–hard thresholding is odd in $v$. -/
@[simp, grind =]
lemma softHardThreshold_neg (θ α v : ℝ) :
    softHardThreshold θ α (-v) = -softHardThreshold θ α v := by
  rw [softHardThreshold_def, softHardThreshold_def, abs_neg, softThreshold_neg]
  split_ifs <;> ring

/-- At $\ell_1$ threshold $\theta = 0$, `softHardThreshold 0 α` reduces to `hardThreshold √(2α)`. -/
@[simp, grind =]
lemma softHardThreshold_zero_left (α v : ℝ) :
    softHardThreshold 0 α v = hardThreshold (Real.sqrt (2 * α)) v := by
  rw [softHardThreshold_def, hardThreshold_def, zero_add, softThreshold_zero_left]

/-- Scalar soft–hard thresholding maps $0$ to $0$ whenever $0 \le \theta$. -/
@[simp, grind =]
lemma softHardThreshold_zero_right {θ : ℝ} (hθ : 0 ≤ θ) (α : ℝ) :
    softHardThreshold θ α 0 = 0 := by
  rw [softHardThreshold_def, abs_zero, ite_eq_right]
  linarith [Real.sqrt_nonneg (2 * α)]

/-- Deadzone branch of `PaperLib.Real.softHardThreshold`: if $|v| \le \theta + \sqrt{2\alpha}$,
then `softHardThreshold θ α v = 0`. -/
lemma softHardThreshold_of_abs_le {θ α v : ℝ} (hv : |v| ≤ θ + Real.sqrt (2 * α)) :
    softHardThreshold θ α v = 0 := by
  rw [softHardThreshold_def, ite_eq_right (not_lt.mpr hv)]

/-- Active branch of `PaperLib.Real.softHardThreshold`: if $\theta + \sqrt{2\alpha} < |v|$, then
`softHardThreshold θ α v = softThreshold θ v`. -/
lemma softHardThreshold_of_lt_abs {θ α v : ℝ} (hv : θ + Real.sqrt (2 * α) < |v|) :
    softHardThreshold θ α v = softThreshold θ v := by
  rw [softHardThreshold_def, ite_eq_left hv]

/-- For $0 \le \theta$ and $0 \le \alpha$, composite soft–hard thresholding factors exactly as
hard thresholding after soft thresholding: `softHardThreshold θ α v =
hardThreshold (√(2α)) (softThreshold θ v)`. -/
theorem softHardThreshold_eq_hardThreshold_comp_softThreshold {θ α : ℝ} (hθ : 0 ≤ θ)
    (_hα : 0 ≤ α) (v : ℝ) :
    softHardThreshold θ α v = hardThreshold (Real.sqrt (2 * α)) (softThreshold θ v) := by
  rw [softHardThreshold_def, hardThreshold_def, abs_softThreshold hθ]
  have hsqrt : 0 ≤ Real.sqrt (2 * α) := Real.sqrt_nonneg (2 * α)
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    rw [max_eq_left (by linarith)]; linarith
  · exfalso; apply h1
    rcases le_or_gt (|v| - θ) 0 with hle | hgt
    · rw [max_eq_right hle] at h2; linarith
    · rw [max_eq_left hgt.le] at h2; linarith
  · rfl

/-- Composite $\ell_1 + \ell_0$ quadratic proximal gap against `softThreshold θ v`, adding the
common $\ell_0$ penalty terms to `Real.proximal_gap_softThreshold` to obtain a quadratic slack
$\frac{1}{2}(x - S_\theta(v))^2$ against every competitor $x \in \mathbb{R}$. -/
theorem l1L0Proximal_gap {θ α : ℝ} (hθ : 0 ≤ θ) (_hα : 0 ≤ α) (v x : ℝ) :
    (1 / 2 : ℝ) * (softThreshold θ v - v) ^ 2 + θ * |softThreshold θ v| +
        (if x = 0 then 0 else α) + (1 / 2 : ℝ) * (x - softThreshold θ v) ^ 2 +
        (if softThreshold θ v = 0 then 0 else α) ≤
      (1 / 2 : ℝ) * (x - v) ^ 2 + θ * |x| + (if x = 0 then 0 else α) +
        (if softThreshold θ v = 0 then 0 else α) := by
  have hgap := proximal_gap_softThreshold hθ v x
  have heq : (softThreshold θ v - v) ^ 2 = (v - softThreshold θ v) ^ 2 := by ring
  rw [heq]
  linarith

private lemma l1L0_active_val {θ α v : ℝ} (hθ : 0 ≤ θ) (hv : θ < |v|) :
    (1 / 2 : ℝ) * (softThreshold θ v - v) ^ 2 + θ * |softThreshold θ v| + α =
      (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * (|v| - θ) ^ 2 + α := by
  have hsub : |softThreshold θ v - v| = θ := by
    rcases lt_abs.mp hv with hpos | hneg
    · rw [softThreshold_of_ge hθ hpos.le, sub_sub_cancel_left, abs_neg, abs_of_nonneg hθ]
    · rw [softThreshold_of_le_neg hθ (by linarith), add_sub_cancel_left, abs_of_nonneg hθ]
  have hsq1 : (softThreshold θ v - v) ^ 2 = θ ^ 2 := by
    rw [← sq_abs (softThreshold θ v - v), hsub]
  have habs_s : |softThreshold θ v| = |v| - θ := by
    rw [abs_softThreshold hθ, max_eq_left (by linarith)]
  have hsq_v : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  rw [hsq1, habs_s, hsq_v]
  ring

/-- Necessary and sufficient characterization of global minimizers for the composite scalar
$\ell_1 + \ell_0$ proximal objective $x \mapsto \frac{1}{2}(x - v)^2 + \theta |x| +
\alpha\,\mathbf{1}_{x \ne 0}$ when $0 \le \theta$ and $0 \le \alpha$. -/
theorem isMinOn_l1L0Proximal_iff {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 0 ≤ α) (v x : ℝ) :
    IsMinOn (fun x' : ℝ ↦ (1 / 2 : ℝ) * (x' - v) ^ 2 + θ * |x'| + if x' = 0 then 0 else α)
        Set.univ x ↔
      (θ + Real.sqrt (2 * α) < |v| → x = softThreshold θ v) ∧
      (|v| < θ + Real.sqrt (2 * α) → x = 0) ∧
      (x = 0 ∨ x = softThreshold θ v) := by
  classical
  have hsq_a : (Real.sqrt (2 * α)) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * α) := Real.sqrt_nonneg (2 * α)
  set obj : ℝ → ℝ := fun x' ↦ (1 / 2 : ℝ) * (x' - v) ^ 2 + θ * |x'| + if x' = 0 then 0 else α
  have hobj_0 : obj 0 = (1 / 2 : ℝ) * v ^ 2 := by
    simp [obj]
  constructor
  · intro hmin
    have hle0 : obj x ≤ obj 0 := hmin (Set.mem_univ (0 : ℝ))
    rcases le_or_gt |v| θ with hv_le | hv_gt
    · have hs0 : softThreshold θ v = 0 := softThreshold_of_abs_le hv_le
      have hx0 : x = 0 := by
        by_contra hx
        have hgap := proximal_gap_softThreshold hθ v x
        rw [hs0, sub_zero, abs_zero, mul_zero, add_zero, sub_zero] at hgap
        have hx_pos : 0 < (1 / 2 : ℝ) * x ^ 2 := by positivity
        have hite_x : (if x = 0 then (0 : ℝ) else α) = α := ite_eq_right hx
        have hsq_1 : (v - 0) ^ 2 = v ^ 2 := by ring
        have hsq_2 : (v - x) ^ 2 = (x - v) ^ 2 := by ring
        have hle_gap : (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * x ^ 2 ≤
            (1 / 2 : ℝ) * (x - v) ^ 2 + θ * |x| := by
          linarith [hsq_1, hsq_2]
        have hstrict : obj 0 < obj x := by
          dsimp only [obj]
          rw [ite_eq_left rfl, hite_x]
          simp only [zero_sub, neg_sq, abs_zero, mul_zero, add_zero]
          linarith
        linarith
      refine ⟨fun hlt ↦ ?_, fun _ ↦ hx0, Or.inl hx0⟩
      exfalso
      linarith
    · have hs_ne : softThreshold θ v ≠ 0 := by
        intro h0
        rw [softThreshold_eq_zero_iff hθ] at h0
        linarith
      have hobj_s : obj (softThreshold θ v) =
          (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * (|v| - θ) ^ 2 + α := by
        simp only [obj, ite_eq_right hs_ne]
        exact l1L0_active_val hθ hv_gt
      have huniq_nz : ∀ y : ℝ, y ≠ 0 →
          obj (softThreshold θ v) + (1 / 2 : ℝ) * (y - softThreshold θ v) ^ 2 ≤ obj y := by
        intro y hy
        simp only [obj, ite_eq_right hs_ne, ite_eq_right hy]
        have hgap := proximal_gap_softThreshold hθ v y
        have hsq1 : (v - softThreshold θ v) ^ 2 = (softThreshold θ v - v) ^ 2 := by ring
        have hsq2 : (v - y) ^ 2 = (y - v) ^ 2 := by ring
        rw [hsq1, hsq2] at hgap
        linarith
      have hx_mem : x = 0 ∨ x = softThreshold θ v := by
        by_cases hx : x = 0
        · exact Or.inl hx
        · right
          have hgap_x := huniq_nz x hx
          have hles : obj x ≤ obj (softThreshold θ v) := hmin (Set.mem_univ (softThreshold θ v))
          have hsq0 : (x - softThreshold θ v) ^ 2 ≤ 0 := by linarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_, hx_mem⟩
      · rcases hx_mem with rfl | hxs
        · exfalso
          have hles : obj 0 ≤ obj (softThreshold θ v) := hmin (Set.mem_univ (softThreshold θ v))
          have hdiff : Real.sqrt (2 * α) < |v| - θ := by linarith
          have hsq_diff : 2 * α < (|v| - θ) ^ 2 := by
            rw [← hsq_a]
            exact pow_lt_pow_left₀ hdiff hsqrt_nn two_ne_zero
          linarith
        · exact hxs
      · rcases hx_mem with hx0 | rfl
        · exact hx0
        · exfalso
          have hdiff : |v| - θ < Real.sqrt (2 * α) := by linarith
          have hsq_diff : (|v| - θ) ^ 2 < 2 * α := by
            rw [← hsq_a]
            exact pow_lt_pow_left₀ hdiff (by linarith) two_ne_zero
          linarith
  · rintro ⟨hgt, hlt, hmem⟩ y _
    change obj x ≤ obj y
    have hcomp_s : ∀ z : ℝ, z ≠ 0 →
        obj (softThreshold θ v) + (1 / 2 : ℝ) * (z - softThreshold θ v) ^ 2 ≤ obj z := by
      intro z hz
      simp only [obj, ite_eq_right hz]
      have hgap := proximal_gap_softThreshold hθ v z
      have hsq1 : (v - softThreshold θ v) ^ 2 = (softThreshold θ v - v) ^ 2 := by ring
      have hsq2 : (v - z) ^ 2 = (z - v) ^ 2 := by ring
      rw [hsq1, hsq2] at hgap
      by_cases hs0 : softThreshold θ v = 0
      · rw [hs0] at hgap ⊢
        simp only [zero_sub, neg_sq, abs_zero, mul_zero, add_zero, sub_zero] at hgap
        simp only [zero_sub, neg_sq, abs_zero, mul_zero, add_zero, sub_zero, ↓reduceIte]
        linarith [hα]
      · simp only [ite_eq_right hs0]
        linarith [hα]
    rcases lt_trichotomy |v| (θ + Real.sqrt (2 * α)) with h_lt | h_eq | h_gt
    · rw [hlt h_lt, hobj_0]
      by_cases hy : y = 0
      · rw [hy, hobj_0]
      · rcases le_or_gt |v| θ with hv_le | hv_gt
        · have hs0 : softThreshold θ v = 0 := softThreshold_of_abs_le hv_le
          have hy_pos : 0 ≤ (1 / 2 : ℝ) * y ^ 2 := by positivity
          have hc := hcomp_s y hy
          rw [hs0, hobj_0] at hc
          linarith
        · have hs_ne : softThreshold θ v ≠ 0 := by
            intro h0; rw [softThreshold_eq_zero_iff hθ] at h0; linarith
          have hobj_s : obj (softThreshold θ v) =
              (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * (|v| - θ) ^ 2 + α := by
            simp only [obj, ite_eq_right hs_ne]
            exact l1L0_active_val hθ hv_gt
          have hsq_diff : (|v| - θ) ^ 2 < 2 * α := by
            have h1 : -Real.sqrt (2 * α) ≤ |v| - θ := by linarith [abs_nonneg v]
            have h2 : |(|v| - θ)| < Real.sqrt (2 * α) := abs_lt.mpr ⟨by linarith, by linarith⟩
            rw [← sq_abs (|v| - θ), ← hsq_a]
            exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
          have hy_nn : 0 ≤ (1 / 2 : ℝ) * (y - softThreshold θ v) ^ 2 := by positivity
          linarith [hcomp_s y hy]
    · have hmin_val : obj x = (1 / 2 : ℝ) * v ^ 2 := by
        rcases hmem with rfl | rfl
        · exact hobj_0
        · by_cases hs0 : softThreshold θ v = 0
          · rw [hs0, hobj_0]
          · have hv_gt : θ < |v| := by
              by_contra hle
              exact hs0 (softThreshold_of_abs_le (not_lt.mp hle))
            simp only [obj, ite_eq_right hs0]
            rw [l1L0_active_val hθ hv_gt]
            have hsq_diff : (|v| - θ) ^ 2 = 2 * α := by
              rw [show |v| - θ = Real.sqrt (2 * α) by linarith, hsq_a]
            linarith
      rw [hmin_val]
      by_cases hy : y = 0
      · rw [hy, hobj_0]
      · have hobj_s_le : (1 / 2 : ℝ) * v ^ 2 ≤ obj (softThreshold θ v) := by
          by_cases hs0 : softThreshold θ v = 0
          · rw [hs0, hobj_0]
          · have hv_gt : θ < |v| := by
              by_contra hle
              exact hs0 (softThreshold_of_abs_le (not_lt.mp hle))
            simp only [obj, ite_eq_right hs0]
            rw [l1L0_active_val hθ hv_gt]
            have hsq_diff : (|v| - θ) ^ 2 = 2 * α := by
              rw [show |v| - θ = Real.sqrt (2 * α) by linarith, hsq_a]
            linarith
        have hy_nn : 0 ≤ (1 / 2 : ℝ) * (y - softThreshold θ v) ^ 2 := by positivity
        linarith [hcomp_s y hy]
    · have hv_gt : θ < |v| := by linarith
      have hs_ne : softThreshold θ v ≠ 0 := by
        intro h0
        rw [softThreshold_eq_zero_iff hθ] at h0
        linarith
      have hobj_s : obj (softThreshold θ v) =
          (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * (|v| - θ) ^ 2 + α := by
        simp only [obj, ite_eq_right hs_ne]
        exact l1L0_active_val hθ hv_gt
      have hsq_diff : 2 * α < (|v| - θ) ^ 2 := by
        rw [← hsq_a]
        exact pow_lt_pow_left₀ (by linarith) hsqrt_nn two_ne_zero
      rw [hgt h_gt]
      by_cases hy : y = 0
      · rw [hy, hobj_0]
        linarith
      · have hy_nn : 0 ≤ (1 / 2 : ℝ) * (y - softThreshold θ v) ^ 2 := by positivity
        linarith [hcomp_s y hy]

/-- `PaperLib.Real.softHardThreshold θ α v` globally minimizes the composite scalar
$\ell_1 + \ell_0$ proximal objective for every $0 \le \theta$, $0 \le \alpha$, and
$v \in \mathbb{R}$. -/
theorem isMinOn_l1L0Proximal_softHardThreshold {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 0 ≤ α) (v : ℝ) :
    IsMinOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - v) ^ 2 + θ * |x| + if x = 0 then 0 else α)
      Set.univ (softHardThreshold θ α v) := by
  rw [isMinOn_l1L0Proximal_iff hθ hα v (softHardThreshold θ α v)]
  refine ⟨fun h ↦ softHardThreshold_of_lt_abs h, fun h ↦ softHardThreshold_of_abs_le h.le, ?_⟩
  rw [softHardThreshold_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Off the boundary tie $|v| = \theta + \sqrt{2\alpha}$, `PaperLib.Real.softHardThreshold θ α v`
is the unique global minimizer of the composite scalar $\ell_1 + \ell_0$ proximal objective. -/
theorem eq_softHardThreshold_of_isMinOn_l1L0Proximal_ne {θ α : ℝ} (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    {v x : ℝ} (hne : |v| ≠ θ + Real.sqrt (2 * α))
    (hmin : IsMinOn (fun x' : ℝ ↦ (1 / 2 : ℝ) * (x' - v) ^ 2 + θ * |x'| +
      if x' = 0 then 0 else α) Set.univ x) :
    x = softHardThreshold θ α v := by
  obtain ⟨hgt, hlt, _⟩ := (isMinOn_l1L0Proximal_iff hθ hα v x).mp hmin
  rcases lt_or_gt_of_ne hne with h | h
  · rw [softHardThreshold_of_abs_le h.le]; exact hlt h
  · rw [softHardThreshold_of_lt_abs h]; exact hgt h

end PaperLib.Real

end RealAPI

/-! ### 3. Coordinatewise Euclidean hard and soft–hard thresholding -/

section EuclideanSpaceAPI

open EuclideanSpace

namespace PaperLib.EuclideanSpace

section Pointwise

variable {ι : Type*}

/-- Coordinatewise Euclidean hard-thresholding operator $(H_\tau(u))_i = H_{\tau_i}(u_i)$
on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def hardThreshold (τ : ι → ℝ) (u : _root_.EuclideanSpace ℝ ι) :
    _root_.EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ PaperLib.Real.hardThreshold (τ i) (u i))

/-- Definitional equality for `PaperLib.EuclideanSpace.hardThreshold`. -/
lemma hardThreshold_def (τ : ι → ℝ) (u : _root_.EuclideanSpace ℝ ι) :
    hardThreshold τ u = WithLp.toLp 2 (fun i ↦ PaperLib.Real.hardThreshold (τ i) (u i)) := rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.hardThreshold`. -/
@[simp, grind =]
lemma hardThreshold_apply (τ : ι → ℝ) (u : _root_.EuclideanSpace ℝ ι) (i : ι) :
    (hardThreshold τ u) i = PaperLib.Real.hardThreshold (τ i) (u i) := rfl

/-- Coordinatewise hard thresholding is odd in its vector argument. -/
@[simp, grind =]
lemma hardThreshold_neg (τ : ι → ℝ) (u : _root_.EuclideanSpace ℝ ι) :
    hardThreshold τ (-u) = -hardThreshold τ u := by
  ext i
  exact PaperLib.Real.hardThreshold_neg (τ i) (u i)

/-- Coordinatewise hard thresholding maps `0` to `0` when all thresholds are nonnegative. -/
lemma hardThreshold_zero_right_of_nonneg {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    hardThreshold τ (0 : _root_.EuclideanSpace ℝ ι) = 0 := by
  ext i
  exact PaperLib.Real.hardThreshold_zero_right (hτ i)

/-- Coordinatewise Euclidean soft–hard thresholding operator
$(SH_{\theta, \alpha}(v))_i = SH_{\theta_i, \alpha_i}(v_i)$ on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def softHardThreshold (θ α : ι → ℝ) (v : _root_.EuclideanSpace ℝ ι) :
    _root_.EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ PaperLib.Real.softHardThreshold (θ i) (α i) (v i))

/-- Definitional equality for `PaperLib.EuclideanSpace.softHardThreshold`. -/
lemma softHardThreshold_def (θ α : ι → ℝ) (v : _root_.EuclideanSpace ℝ ι) :
    softHardThreshold θ α v =
      WithLp.toLp 2 (fun i ↦ PaperLib.Real.softHardThreshold (θ i) (α i) (v i)) := rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.softHardThreshold`. -/
@[simp, grind =]
lemma softHardThreshold_apply (θ α : ι → ℝ) (v : _root_.EuclideanSpace ℝ ι) (i : ι) :
    (softHardThreshold θ α v) i = PaperLib.Real.softHardThreshold (θ i) (α i) (v i) := rfl

/-- Coordinatewise soft–hard thresholding is odd in its vector argument. -/
@[simp, grind =]
lemma softHardThreshold_neg (θ α : ι → ℝ) (v : _root_.EuclideanSpace ℝ ι) :
    softHardThreshold θ α (-v) = -softHardThreshold θ α v := by
  ext i
  exact PaperLib.Real.softHardThreshold_neg (θ i) (α i) (v i)

/-- Coordinatewise soft–hard thresholding maps `0` to `0` when `0 ≤ θ i` for all `i`. -/
lemma softHardThreshold_zero_right_of_nonneg {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (α : ι → ℝ) :
    softHardThreshold θ α (0 : _root_.EuclideanSpace ℝ ι) = 0 := by
  ext i
  exact PaperLib.Real.softHardThreshold_zero_right (hθ i) (α i)

end Pointwise

section FiniteDimensional

variable {ι : Type*} [Fintype ι]

/-- Hard thresholding never increases the $\ell_0$ support cardinality for nonnegative
thresholds. -/
theorem l0Norm_hardThreshold_le {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (u : _root_.EuclideanSpace ℝ ι) :
    l0Norm (hardThreshold τ u) ≤ l0Norm u := by
  classical
  rw [l0Norm_def, l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, fun hu0 ↦ hi.2 (by
    rw [hardThreshold_apply, hu0, PaperLib.Real.hardThreshold_zero_right (hτ i)])⟩

/-- Composite soft–hard thresholding never increases the $\ell_0$ support cardinality when
`0 ≤ θ i` for all `i`. -/
theorem l0Norm_softHardThreshold_le {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (α : ι → ℝ)
    (v : _root_.EuclideanSpace ℝ ι) :
    l0Norm (softHardThreshold θ α v) ≤ l0Norm v := by
  classical
  rw [l0Norm_def, l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, fun hv0 ↦ hi.2 (by
    rw [softHardThreshold_apply, hv0, PaperLib.Real.softHardThreshold_zero_right (hθ i) (α i)])⟩

private lemma l0Norm_eq_sum_ite (x : _root_.EuclideanSpace ℝ ι) :
    (l0Norm x : ℝ) = ∑ i : ι, if x i = 0 then (0 : ℝ) else 1 := by
  classical
  rw [l0Norm_def, show (Finset.univ.filter fun i : ι ↦ x i ≠ 0) =
      Finset.univ.filter (fun i : ι ↦ ¬ x i = 0) from rfl,
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = 0 <;> simp [h]

private lemma weightedL0Obj_eq_sum {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (b : ι → ℝ) (lam0 : ℝ)
    (x : _root_.EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * (∑ i : ι, c i * (x i) ^ 2) - (∑ i : ι, b i * x i) + lam0 * (l0Norm x : ℝ) =
      ∑ i : ι, c i * ((1 / 2 : ℝ) * (x i - b i / c i) ^ 2 +
          if x i = 0 then 0 else lam0 / c i) -
        (1 / 2 : ℝ) * ∑ i : ι, (b i) ^ 2 / c i := by
  classical
  simp only [l0Norm_eq_sum_ite, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : c i ≠ 0 := hc i
  by_cases hxi : x i = 0
  · simp only [hxi, ↓reduceIte, mul_zero, sub_zero, add_zero, zero_sub, neg_sq]
    field_simp [hci]
    ring
  · simp only [hxi, ↓reduceIte]
    field_simp [hci]
    ring

/-- Exact global minimizer characterization for the diagonal-weighted Euclidean $\ell_0$ proximal
objective $x \mapsto \frac{1}{2} \sum_i c_i x_i^2 - \sum_i b_i x_i + \lambda_0 \|x\|_0$ with
$c_i > 0$ and $\lambda_0 \ge 0$. -/
theorem isMinOn_weightedL0Proximal_iff {c b : ι → ℝ} (hc : ∀ i, 0 < c i)
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (x : _root_.EuclideanSpace ℝ ι) :
    IsMinOn (fun z : _root_.EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * (∑ i : ι, c i * (z i) ^ 2) - (∑ i : ι, b i * z i) + lam0 * (l0Norm z : ℝ))
        Set.univ x ↔
      ∀ i : ι,
        (Real.sqrt (2 * (lam0 / c i)) < |b i / c i| → x i = b i / c i) ∧
        (|b i / c i| < Real.sqrt (2 * (lam0 / c i)) → x i = 0) ∧
        (x i = 0 ∨ x i = b i / c i) := by
  classical
  set obj : _root_.EuclideanSpace ℝ ι → ℝ := fun z ↦
    (1 / 2 : ℝ) * (∑ i : ι, c i * (z i) ^ 2) - (∑ i : ι, b i * z i) + lam0 * (l0Norm z : ℝ)
  set term : ι → ℝ → ℝ := fun i t ↦
    (1 / 2 : ℝ) * (t - b i / c i) ^ 2 + if t = 0 then 0 else lam0 / c i
  have hrew : ∀ z : _root_.EuclideanSpace ℝ ι,
      obj z = (∑ i : ι, c i * term i (z i)) - (1 / 2 : ℝ) * ∑ i : ι, (b i) ^ 2 / c i :=
    fun z ↦ weightedL0Obj_eq_sum (fun i ↦ (hc i).ne') b lam0 z
  constructor
  · intro hmin i
    refine (PaperLib.Real.isMinOn_l0Proximal_iff (div_nonneg hlam0 (hc i).le)
      (b i / c i) (x i)).mp ?_
    intro t _
    let z : _root_.EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update (fun j ↦ x j) i t)
    have hle := hmin (Set.mem_univ z)
    change obj x ≤ obj z at hle
    rw [hrew x, hrew z] at hle
    have hdiff : ∑ j : ι, c j * term j (z j) - ∑ j : ι, c j * term j (x j) =
        c i * (term i t - term i (x i)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [z, Function.update_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [z]
      ring
    have hmul_nn : 0 ≤ c i * (term i t - term i (x i)) := by linarith
    have hle_diff : 0 ≤ term i t - term i (x i) := nonneg_of_mul_nonneg_right hmul_nn (hc i)
    exact sub_nonneg.mp hle_diff
  · intro hcoord z _
    change obj x ≤ obj z
    rw [hrew x, hrew z]
    refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    have hmin_i := (PaperLib.Real.isMinOn_l0Proximal_iff (div_nonneg hlam0 (hc i).le)
      (b i / c i) (x i)).mpr (hcoord i)
    exact mul_le_mul_of_nonneg_left (hmin_i (Set.mem_univ (z i))) (hc i).le

/-- Coordinatewise hard thresholding globally minimizes the diagonal-weighted Euclidean $\ell_0$
proximal objective $x \mapsto \frac{1}{2}\sum_i c_i x_i^2 - \sum_i b_i x_i + \lambda_0 \|x\|_0$
when $c_i > 0$ and $\lambda_0 \ge 0$. -/
theorem isMinOn_weightedL0Proximal_hardThreshold {c b : ι → ℝ} (hc : ∀ i, 0 < c i)
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    IsMinOn (fun z : _root_.EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * (∑ i : ι, c i * (z i) ^ 2) - (∑ i : ι, b i * z i) + lam0 * (l0Norm z : ℝ))
      Set.univ
      (hardThreshold (fun i ↦ Real.sqrt (2 * lam0 / c i))
        (WithLp.toLp 2 (fun i ↦ b i / c i))) := by
  rw [isMinOn_weightedL0Proximal_iff hc hlam0]
  intro i
  have hsqrt_eq : Real.sqrt (2 * lam0 / c i) = Real.sqrt (2 * (lam0 / c i)) := by
    rw [mul_div_assoc]
  rw [hardThreshold_apply, PiLp.toLp_apply, hsqrt_eq]
  exact (PaperLib.Real.isMinOn_l0Proximal_iff (div_nonneg hlam0 (hc i).le) (b i / c i)
    (PaperLib.Real.hardThreshold (Real.sqrt (2 * (lam0 / c i))) (b i / c i))).mp
    (PaperLib.Real.isMinOn_l0Proximal_hardThreshold (div_nonneg hlam0 (hc i).le) (b i / c i))

/-- Unweighted Euclidean $\ell_0$ proximal optimality: for $0 \le \alpha$ and
$v \in \mathbb{R}^\iota$, `PaperLib.EuclideanSpace.hardThreshold (fun _ ↦ Real.sqrt (2 * α)) v`
globally minimizes $x \mapsto \frac{1}{2}\|x - v\|_2^2 + \alpha \|x\|_0$. -/
theorem isMinOn_l0Proximal_hardThreshold {α : ℝ} (hα : 0 ≤ α) (v : _root_.EuclideanSpace ℝ ι) :
    IsMinOn (fun x : _root_.EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x - v‖ ^ 2 + α * (l0Norm x : ℝ))
      Set.univ (hardThreshold (fun _ ↦ Real.sqrt (2 * α)) v) := by
  intro x _
  change (1 / 2 : ℝ) * ‖hardThreshold (fun _ ↦ Real.sqrt (2 * α)) v - v‖ ^ 2 +
      α * (l0Norm (hardThreshold (fun _ ↦ Real.sqrt (2 * α)) v) : ℝ) ≤
    (1 / 2 : ℝ) * ‖x - v‖ ^ 2 + α * (l0Norm x : ℝ)
  rw [_root_.EuclideanSpace.real_norm_sq_eq, _root_.EuclideanSpace.real_norm_sq_eq,
    l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgap := PaperLib.Real.l0Proximal_gap hα (v i) (x i)
  have h1 : α * (if (hardThreshold (fun _ ↦ Real.sqrt (2 * α)) v) i = 0 then (0 : ℝ) else 1) =
      if PaperLib.Real.hardThreshold (Real.sqrt (2 * α)) (v i) = 0 then 0 else α := by
    rw [hardThreshold_apply]
    split_ifs <;> ring
  have h2 : α * (if x i = 0 then (0 : ℝ) else 1) = if x i = 0 then 0 else α := by
    split_ifs <;> ring
  rw [h1, h2]
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, hardThreshold_apply] using hgap

private lemma l1L0Obj_eq_sum (w : ι → ℝ) (lam0 : ℝ) (v x : _root_.EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ‖x - v‖ ^ 2 + (∑ i : ι, w i * |x i|) + lam0 * (l0Norm x : ℝ) =
      ∑ i : ι, ((1 / 2 : ℝ) * (x i - v i) ^ 2 + w i * |x i| +
        if x i = 0 then 0 else lam0) := by
  classical
  rw [_root_.EuclideanSpace.real_norm_sq_eq, l0Norm_eq_sum_ite, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = 0 <;> simp [hxi]

/-- Exact global minimizer characterization for the weighted composite Euclidean $\ell_1 + \ell_0$
proximal objective $x \mapsto \frac{1}{2}\|x - v\|_2^2 + \sum_i w_i |x_i| + \lambda_0 \|x\|_0$
with $0 \le w_i$ and $0 \le \lambda_0$. -/
theorem isMinOn_l1L0Proximal_iff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (v x : _root_.EuclideanSpace ℝ ι) :
    IsMinOn (fun z : _root_.EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (∑ i : ι, w i * |z i|) + lam0 * (l0Norm z : ℝ))
        Set.univ x ↔
      ∀ i : ι,
        (w i + Real.sqrt (2 * lam0) < |v i| → x i = Real.softThreshold (w i) (v i)) ∧
        (|v i| < w i + Real.sqrt (2 * lam0) → x i = 0) ∧
        (x i = 0 ∨ x i = Real.softThreshold (w i) (v i)) := by
  classical
  set obj : _root_.EuclideanSpace ℝ ι → ℝ := fun z ↦
    (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (∑ i : ι, w i * |z i|) + lam0 * (l0Norm z : ℝ)
  set term : ι → ℝ → ℝ := fun i t ↦
    (1 / 2 : ℝ) * (t - v i) ^ 2 + w i * |t| + if t = 0 then 0 else lam0
  constructor
  · intro hmin i
    refine (PaperLib.Real.isMinOn_l1L0Proximal_iff (hw i) hlam0 (v i) (x i)).mp ?_
    intro t _
    let z : _root_.EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update (fun j ↦ x j) i t)
    have hle := hmin (Set.mem_univ z)
    change obj x ≤ obj z at hle
    have hx_sum : obj x = ∑ j : ι, term j (x j) := l1L0Obj_eq_sum w lam0 v x
    have hz_sum : obj z = ∑ j : ι, term j (z j) := l1L0Obj_eq_sum w lam0 v z
    rw [hx_sum, hz_sum] at hle
    have hdiff : ∑ j : ι, term j (z j) - ∑ j : ι, term j (x j) = term i t - term i (x i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [z, Function.update_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [z, term]
    have hdiff_nn : 0 ≤ term i t - term i (x i) := by linarith
    exact sub_nonneg.mp hdiff_nn
  · intro hcoord z _
    change obj x ≤ obj z
    have hx_sum : obj x = ∑ j : ι, term j (x j) := l1L0Obj_eq_sum w lam0 v x
    have hz_sum : obj z = ∑ j : ι, term j (z j) := l1L0Obj_eq_sum w lam0 v z
    rw [hx_sum, hz_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmin_i := (PaperLib.Real.isMinOn_l1L0Proximal_iff (hw i) hlam0 (v i) (x i)).mpr (hcoord i)
    exact hmin_i (Set.mem_univ (z i))

/-- Coordinatewise soft–hard thresholding globally minimizes the weighted composite Euclidean
$\ell_1 + \ell_0$ proximal objective $x \mapsto \frac{1}{2}\|x - v\|_2^2 + \sum_i w_i |x_i| +
\lambda_0 \|x\|_0$ for $0 \le w_i$ and $0 \le \lambda_0$. -/
theorem isMinOn_l1L0Proximal_softHardThreshold {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (v : _root_.EuclideanSpace ℝ ι) :
    IsMinOn (fun z : _root_.EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (∑ i : ι, w i * |z i|) + lam0 * (l0Norm z : ℝ))
      Set.univ (softHardThreshold w (fun _ ↦ lam0) v) := by
  rw [isMinOn_l1L0Proximal_iff hw hlam0]
  intro i
  rw [softHardThreshold_apply]
  exact (PaperLib.Real.isMinOn_l1L0Proximal_iff (hw i) hlam0 (v i)
    (PaperLib.Real.softHardThreshold (w i) lam0 (v i))).mp
    (PaperLib.Real.isMinOn_l1L0Proximal_softHardThreshold (hw i) hlam0 (v i))

end FiniteDimensional

end PaperLib.EuclideanSpace

end EuclideanSpaceAPI
