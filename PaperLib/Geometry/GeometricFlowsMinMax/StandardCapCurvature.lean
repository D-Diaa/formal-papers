module

public import TauCeti.Geometry.RicciFlow.StandardCap.Profile
public import TauCeti.Geometry.RicciFlow.WidthComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotational Curvatures of Perelman's Standard Cap and Sharp Ricci Width Extinction

Building on `TauCeti.IsStandardCapProfile` and `TauCeti.ricciWidthProfile`, this module formalizes
the radial sectional curvature $K_{\mathrm{rad}}(f, r) = -f''(r)/f(r)$, tangential sectional
curvature $K_{\mathrm{tan}}(f, r) = (1 - f'(r)^2)/f(r)^2$, and three-dimensional rotational scalar
curvature $S_{\mathrm{cap}}(f, r) = 2(2K_{\mathrm{rad}} + K_{\mathrm{tan}})$ of Perelman's surgery
standard cap $dr^2 + f(r)^2 g_{S^2}$ together with the sharp extinction threshold
$T_{\mathrm{ext}}(w) = \frac{1}{4}((1 + \frac{w}{2\pi})^4 - 1)$ of the Ricci-flow sweepout width
comparison profile.

## Main declarations

- `TauCeti.standardCapRadialSecCurv`, `TauCeti.standardCapTangentialSecCurv`,
  `TauCeti.standardCapScalarCurv`
- `TauCeti.IsStandardCapProfile.standardCapRadialSecCurv_nonneg`,
  `TauCeti.IsStandardCapProfile.standardCapTangentialSecCurv_nonneg`,
  `TauCeti.IsStandardCapProfile.standardCapScalarCurv_nonneg`
- `TauCeti.IsStandardCapProfile.standardCapRadialSecCurv_eq_one_fourth`,
  `TauCeti.IsStandardCapProfile.standardCapTangentialSecCurv_eq_one_fourth`,
  `TauCeti.IsStandardCapProfile.standardCapScalarCurv_eq_three_halves`
- `TauCeti.IsStandardCapProfile.standardCapRadialSecCurv_eq_zero`,
  `TauCeti.IsStandardCapProfile.standardCapTangentialSecCurv_eq_one_half`,
  `TauCeti.IsStandardCapProfile.standardCapScalarCurv_eq_one`,
  `TauCeti.exists_isStandardCapProfile_curvatures`
- `TauCeti.ricciExtinctionTime`, `TauCeti.ricciWidthProfile_ricciExtinctionTime`,
  `TauCeti.ricciWidthProfile_pos_of_mem_Ico`, `TauCeti.ricciWidthProfile_neg_of_mem_Ioi`,
  `TauCeti.ricciWidth_extinction_time_le`, `TauCeti.exists_ricciWidth_attaining_ricciExtinctionTime`
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section


namespace TauCeti

section StandardCapCurvatures

/-- The **radial sectional curvature** $K_{\mathrm{rad}}(f, r) = -f''(r) / f(r)$ of
$dr^2 + f(r)^2 g_{S^2}$. -/
def standardCapRadialSecCurv (f : ℝ → ℝ) (r : ℝ) : ℝ := -deriv (deriv f) r / f r

theorem standardCapRadialSecCurv_def (f : ℝ → ℝ) (r : ℝ) :
    standardCapRadialSecCurv f r = -deriv (deriv f) r / f r := rfl

@[simp] theorem standardCapRadialSecCurv_const (c r : ℝ) :
    standardCapRadialSecCurv (fun _ ↦ c) r = 0 := by simp [standardCapRadialSecCurv_def]

@[simp, grind =] theorem standardCapRadialSecCurv_zero (r : ℝ) :
    standardCapRadialSecCurv 0 r = 0 := standardCapRadialSecCurv_const 0 r

/-- The **tangential sectional curvature** $K_{\mathrm{tan}}(f, r) = (1 - f'(r)^2) / f(r)^2$
of $dr^2 + f(r)^2 g_{S^2}$. -/
def standardCapTangentialSecCurv (f : ℝ → ℝ) (r : ℝ) : ℝ := (1 - deriv f r ^ 2) / f r ^ 2

theorem standardCapTangentialSecCurv_def (f : ℝ → ℝ) (r : ℝ) :
    standardCapTangentialSecCurv f r = (1 - deriv f r ^ 2) / f r ^ 2 := rfl

@[simp] theorem standardCapTangentialSecCurv_const (c r : ℝ) :
    standardCapTangentialSecCurv (fun _ ↦ c) r = 1 / c ^ 2 := by
  simp [standardCapTangentialSecCurv_def]

@[simp, grind =] theorem standardCapTangentialSecCurv_zero (r : ℝ) :
    standardCapTangentialSecCurv 0 r = 0 :=
  (standardCapTangentialSecCurv_const 0 r).trans (by simp)

/-- The **three-dimensional rotational scalar curvature**
$S_{\mathrm{cap}}(f, r) = 2(2 K_{\mathrm{rad}}(f, r) + K_{\mathrm{tan}}(f, r))$. -/
def standardCapScalarCurv (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (2 * standardCapRadialSecCurv f r + standardCapTangentialSecCurv f r)

theorem standardCapScalarCurv_def (f : ℝ → ℝ) (r : ℝ) :
    standardCapScalarCurv f r =
      2 * (2 * standardCapRadialSecCurv f r + standardCapTangentialSecCurv f r) := rfl

@[simp] theorem standardCapScalarCurv_const (c r : ℝ) :
    standardCapScalarCurv (fun _ ↦ c) r = 2 / c ^ 2 := by
  rw [standardCapScalarCurv_def, standardCapRadialSecCurv_const,
    standardCapTangentialSecCurv_const]; ring

@[simp, grind =] theorem standardCapScalarCurv_zero (r : ℝ) :
    standardCapScalarCurv 0 r = 0 := (standardCapScalarCurv_const 0 r).trans (by simp)

private theorem deriv_on_spherical_tip {f : ℝ → ℝ} {r₀ r : ℝ}
    (htip : ∀ s ∈ Set.Ico 0 r₀, f s = 2 * Real.sin (s / 2)) (hr : r ∈ Set.Ioo 0 r₀) :
    f r = 2 * Real.sin (r / 2) ∧ deriv f r = Real.cos (r / 2) ∧
      deriv (deriv f) r = -(1 / 2 : ℝ) * Real.sin (r / 2) := by
  have hev : f =ᶠ[𝓝 r] fun s ↦ 2 * Real.sin (s / 2) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs using htip s ⟨hs.1.le, hs.2⟩
  have hd1 (s : ℝ) : deriv (fun t : ℝ ↦ 2 * Real.sin (t / 2)) s = Real.cos (s / 2) := by
    rw [((((hasDerivAt_id' s).div_const 2).sin).const_mul 2).deriv]; ring
  have hev' : deriv f =ᶠ[𝓝 r] fun s ↦ Real.cos (s / 2) := by
    filter_upwards [hev.deriv] with s hs using hs.trans (hd1 s)
  refine ⟨htip r ⟨hr.1.le, hr.2⟩, hev.deriv_eq.trans (hd1 r), ?_⟩
  rw [hev'.deriv_eq, (((hasDerivAt_id' r).div_const 2).cos).deriv]; ring

namespace IsStandardCapProfile

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
include hf

/-- For every $r > 0$, $K_{\mathrm{rad}}(f, r) \ge 0$. -/
theorem standardCapRadialSecCurv_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ standardCapRadialSecCurv f r :=
  div_nonneg (neg_nonneg.mpr (hf.deriv_deriv_nonpos hr.le)) (hf.apply_pos hr).le

/-- For every $r > 0$, $K_{\mathrm{tan}}(f, r) \ge 0$. -/
theorem standardCapTangentialSecCurv_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ standardCapTangentialSecCurv f r := by
  have hsq : deriv f r ^ 2 ≤ 1 := by nlinarith [hf.deriv_nonneg hr.le, hf.deriv_le_one hr.le]
  exact div_nonneg (sub_nonneg.mpr hsq) (sq_pos_of_pos (hf.apply_pos hr)).le

/-- For every $r > 0$, $S_{\mathrm{cap}}(f, r) \ge 0$. -/
theorem standardCapScalarCurv_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ standardCapScalarCurv f r := by
  rw [standardCapScalarCurv_def]
  linarith [hf.standardCapRadialSecCurv_nonneg hr, hf.standardCapTangentialSecCurv_nonneg hr]

/-- On the spherical tip $(0, r_0)$, $K_{\mathrm{rad}}(f, r) = 1 / 4$. -/
theorem standardCapRadialSecCurv_eq_one_fourth {r₀ r : ℝ}
    (htip : ∀ s ∈ Set.Ico 0 r₀, f s = 2 * Real.sin (s / 2)) (hr : r ∈ Set.Ioo 0 r₀) :
    standardCapRadialSecCurv f r = 1 / 4 := by
  obtain ⟨hf_eq, _, hf''⟩ := deriv_on_spherical_tip htip hr
  have hsin : Real.sin (r / 2) ≠ 0 := by linarith [hf_eq ▸ hf.apply_pos hr.1]
  rw [standardCapRadialSecCurv_def, hf_eq, hf'']; field_simp; ring

/-- On the spherical tip $(0, r_0)$, $K_{\mathrm{tan}}(f, r) = 1 / 4$. -/
theorem standardCapTangentialSecCurv_eq_one_fourth {r₀ r : ℝ}
    (htip : ∀ s ∈ Set.Ico 0 r₀, f s = 2 * Real.sin (s / 2)) (hr : r ∈ Set.Ioo 0 r₀) :
    standardCapTangentialSecCurv f r = 1 / 4 := by
  obtain ⟨hf_eq, hf', _⟩ := deriv_on_spherical_tip htip hr
  have hsin : Real.sin (r / 2) ≠ 0 := by linarith [hf_eq ▸ hf.apply_pos hr.1]
  have htrig : 1 - Real.cos (r / 2) ^ 2 = Real.sin (r / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (r / 2)]
  rw [standardCapTangentialSecCurv_def, hf_eq, hf', htrig]; field_simp; ring

/-- On the spherical tip $(0, r_0)$, $S_{\mathrm{cap}}(f, r) = 3 / 2$. -/
theorem standardCapScalarCurv_eq_three_halves {r₀ r : ℝ}
    (htip : ∀ s ∈ Set.Ico 0 r₀, f s = 2 * Real.sin (s / 2)) (hr : r ∈ Set.Ioo 0 r₀) :
    standardCapScalarCurv f r = 3 / 2 := by
  rw [standardCapScalarCurv_def, hf.standardCapRadialSecCurv_eq_one_fourth htip hr,
    hf.standardCapTangentialSecCurv_eq_one_fourth htip hr]; norm_num

omit hf in
/-- On the cylindrical neck $r > \max(0, R)$ where $f = \sqrt{2}$, $K_{\mathrm{rad}}(f, r) = 0$. -/
theorem standardCapRadialSecCurv_eq_zero {R r : ℝ}
    (hneck : ∀ s, R ≤ s → f s = Real.sqrt 2) (hr : r ∈ Set.Ioi (max 0 R)) :
    standardCapRadialSecCurv f r = 0 := by
  have hev : f =ᶠ[𝓝 r] fun _ ↦ Real.sqrt 2 := by
    filter_upwards [Ioi_mem_nhds ((le_max_right 0 R).trans_lt hr)] with s hs using hneck s hs.le
  have hev' : deriv f =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev.deriv] with s hs using hs.trans (deriv_const s (Real.sqrt 2))
  rw [standardCapRadialSecCurv_def, hev'.deriv_eq, deriv_const]; simp

omit hf in
/-- On the cylindrical neck $r > \max(0, R)$, $K_{\mathrm{tan}}(f, r) = 1 / 2$. -/
theorem standardCapTangentialSecCurv_eq_one_half {R r : ℝ}
    (hneck : ∀ s, R ≤ s → f s = Real.sqrt 2) (hr : r ∈ Set.Ioi (max 0 R)) :
    standardCapTangentialSecCurv f r = 1 / 2 := by
  have hRr : R < r := (le_max_right 0 R).trans_lt hr
  have hev : f =ᶠ[𝓝 r] fun _ ↦ Real.sqrt 2 := by
    filter_upwards [Ioi_mem_nhds hRr] with s hs using hneck s hs.le
  rw [standardCapTangentialSecCurv_def, hneck r hRr.le, hev.deriv_eq, deriv_const,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

omit hf in
/-- On the cylindrical neck $r > \max(0, R)$ where $f = \sqrt{2}$, $S_{\mathrm{cap}}(f, r) = 1$. -/
theorem standardCapScalarCurv_eq_one {R r : ℝ}
    (hneck : ∀ s, R ≤ s → f s = Real.sqrt 2) (hr : r ∈ Set.Ioi (max 0 R)) :
    standardCapScalarCurv f r = 1 := by
  rw [standardCapScalarCurv_def, standardCapRadialSecCurv_eq_zero hneck hr,
    standardCapTangentialSecCurv_eq_one_half hneck hr]; norm_num

end IsStandardCapProfile

/-- Non-vacuity witness: there exists a standard cap profile $f$ realizing global curvature
nonnegativity and exact spherical-tip and cylindrical-neck curvatures. -/
theorem exists_isStandardCapProfile_curvatures :
    ∃ (f : ℝ → ℝ) (r₀ : ℝ) (R : ℝ),
      IsStandardCapProfile f ∧ 0 < r₀ ∧
      (∀ r > 0, 0 ≤ standardCapRadialSecCurv f r ∧
        0 ≤ standardCapTangentialSecCurv f r ∧ 0 ≤ standardCapScalarCurv f r) ∧
      (∀ r ∈ Set.Ioo 0 r₀, standardCapRadialSecCurv f r = 1 / 4 ∧
        standardCapTangentialSecCurv f r = 1 / 4 ∧ standardCapScalarCurv f r = 3 / 2) ∧
      (∀ r ∈ Set.Ioi (max 0 R), standardCapRadialSecCurv f r = 0 ∧
        standardCapTangentialSecCurv f r = 1 / 2 ∧ standardCapScalarCurv f r = 1) := by
  obtain ⟨f, hf⟩ := exists_isStandardCapProfile
  obtain ⟨r₀, hr₀, htip⟩ := hf.exists_eq_two_mul_sin
  obtain ⟨R, hneck⟩ := hf.exists_eq_sqrt_two
  exact ⟨f, r₀, R, hf, hr₀,
    fun _ hr ↦ ⟨hf.standardCapRadialSecCurv_nonneg hr,
      hf.standardCapTangentialSecCurv_nonneg hr, hf.standardCapScalarCurv_nonneg hr⟩,
    fun _ hr ↦ ⟨hf.standardCapRadialSecCurv_eq_one_fourth htip hr,
      hf.standardCapTangentialSecCurv_eq_one_fourth htip hr,
      hf.standardCapScalarCurv_eq_three_halves htip hr⟩,
    fun _ hr ↦ ⟨IsStandardCapProfile.standardCapRadialSecCurv_eq_zero hneck hr,
      IsStandardCapProfile.standardCapTangentialSecCurv_eq_one_half hneck hr,
      IsStandardCapProfile.standardCapScalarCurv_eq_one hneck hr⟩⟩

end StandardCapCurvatures

section RicciWidthExtinction

/-- The **sharp Ricci-flow width extinction time**
$T_{\mathrm{ext}}(w) = \frac{1}{4}((1 + \frac{w}{2\pi})^4 - 1)$. -/
def ricciExtinctionTime (w : ℝ) : ℝ := ((1 + w / (2 * Real.pi)) ^ 4 - 1) / 4

theorem ricciExtinctionTime_def (w : ℝ) :
    ricciExtinctionTime w = ((1 + w / (2 * Real.pi)) ^ 4 - 1) / 4 := rfl

@[simp, grind =] theorem ricciExtinctionTime_zero : ricciExtinctionTime 0 = 0 := by
  simp [ricciExtinctionTime_def]

/-- For $w \ge 0$, $T_{\mathrm{ext}}(w) \ge 0$. -/
theorem ricciExtinctionTime_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ ricciExtinctionTime w := by
  rw [ricciExtinctionTime_def]
  have hdiv : 0 ≤ w / (2 * Real.pi) := by positivity
  have hpow : 1 ≤ (1 + w / (2 * Real.pi)) ^ 4 := by
    simpa using pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right hdiv) 4
  linarith

/-- For $w \ge 0$, $T_{\mathrm{ext}}(w) > 0 \iff w > 0$. -/
theorem ricciExtinctionTime_pos_iff {w : ℝ} (hw : 0 ≤ w) :
    0 < ricciExtinctionTime w ↔ 0 < w := by
  rw [ricciExtinctionTime_def]
  refine ⟨fun hT ↦ hw.eq_or_lt.elim (fun h0 ↦ by subst h0; simp at hT) id, fun hwpos ↦ ?_⟩
  have hq : 1 < 1 + w / (2 * Real.pi) := lt_add_of_pos_right 1 (div_pos hwpos (by positivity))
  have hpow : 1 < (1 + w / (2 * Real.pi)) ^ 4 := by
    simpa using pow_lt_pow_left₀ hq zero_le_one (by norm_num : (4 : ℕ) ≠ 0)
  linarith

private theorem mul_ricciWidthProfile_eq_sub_rpow {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    (1 + 4 * t) ^ (-3 / 4 : ℝ) * ricciWidthProfile w t =
      2 * Real.pi *
        ((1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) - (1 + 4 * t) ^ (1 / 4 : ℝ)) := by
  have hq : 0 ≤ 1 + w / (2 * Real.pi) := by positivity
  have hrpow : (1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) = 1 + w / (2 * Real.pi) := by
    rw [show 1 + 4 * ricciExtinctionTime w = (1 + w / (2 * Real.pi)) ^ 4 by
      rw [ricciExtinctionTime_def]; ring, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hq]; norm_num
  rw [mul_ricciWidthProfile w ht, hrpow]
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp; ring

/-- **Exact vanishing at $T_{\mathrm{ext}}(w)$**: for $w \ge 0$, $W_w(T_{\mathrm{ext}}(w)) = 0$. -/
@[simp] theorem ricciWidthProfile_ricciExtinctionTime {w : ℝ} (hw : 0 ≤ w) :
    ricciWidthProfile w (ricciExtinctionTime w) = 0 := by
  have h := mul_ricciWidthProfile_eq_sub_rpow hw (ricciExtinctionTime_nonneg hw)
  rw [sub_self, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (Real.rpow_pos_of_pos (by linarith [ricciExtinctionTime_nonneg hw]) _).ne'

/-- **Strict positivity before $T_{\mathrm{ext}}(w)$**: $W_w(t) > 0$ on $[0, T_{\mathrm{ext}})$. -/
theorem ricciWidthProfile_pos_of_mem_Ico {w t : ℝ} (hw : 0 ≤ w)
    (ht : t ∈ Set.Ico 0 (ricciExtinctionTime w)) :
    0 < ricciWidthProfile w t := by
  have h := mul_ricciWidthProfile_eq_sub_rpow hw ht.1
  have hlt : (1 + 4 * t) ^ (1 / 4 : ℝ) < (1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
  have hpos : 0 < 2 * Real.pi *
      ((1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) - (1 + 4 * t) ^ (1 / 4 : ℝ)) :=
    mul_pos (by positivity) (sub_pos.mpr hlt)
  have hf : 0 < (1 + 4 * t) ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith [ht.1]) _
  nlinarith

/-- **Strict negativity after $T_{\mathrm{ext}}(w)$**: $W_w(t) < 0$ for $t > T_{\mathrm{ext}}$. -/
theorem ricciWidthProfile_neg_of_mem_Ioi {w t : ℝ} (hw : 0 ≤ w)
    (ht : t ∈ Set.Ioi (ricciExtinctionTime w)) :
    ricciWidthProfile w t < 0 := by
  have hT := ricciExtinctionTime_nonneg hw
  have ht0 : 0 ≤ t := hT.trans (Set.mem_Ioi.mp ht).le
  have h := mul_ricciWidthProfile_eq_sub_rpow hw ht0
  have hgt : (1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) < (1 + 4 * t) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by linarith [Set.mem_Ioi.mp ht]) (by norm_num)
  have hneg : 2 * Real.pi *
      ((1 + 4 * ricciExtinctionTime w) ^ (1 / 4 : ℝ) - (1 + 4 * t) ^ (1 / 4 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)
  have hf : 0 < (1 + 4 * t) ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith [ht0]) _
  nlinarith

/-- **Sharp upper extinction bound**: any continuous $W : [0, T] \to [0, \infty)$ ($T \ge 0$) with
$W(0) \le w$ satisfying the upper forward width inequality on $[0, T)$ obeys
$T \le T_{\mathrm{ext}}(w)$. -/
theorem ricciWidth_extinction_time_le {W : ℝ → ℝ} {T w : ℝ} (hT : 0 ≤ T)
    (hW : ContinuousOn W (Set.Icc 0 T)) (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ W t)
    (hinit : W 0 ≤ w)
    (hforward : ∀ t ∈ Set.Ico 0 T, ∀ η > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → t + h ≤ T →
      (W (t + h) - W t) / h ≤ -2 * Real.pi + 3 * W t / (1 + 4 * t) + η) :
    T ≤ ricciExtinctionTime w := by
  have hw : 0 ≤ w := (hnonneg 0 ⟨le_rfl, hT⟩).trans hinit
  have hWT := le_ricciWidthProfile_of_forward_le (w := w) le_rfl hW
    (by rwa [ricciWidthProfile_zero]) hforward T ⟨hT, le_rfl⟩
  have h0WT : 0 ≤ ricciWidthProfile w T := (hnonneg T ⟨hT, le_rfl⟩).trans hWT
  by_contra! hgt
  linarith [ricciWidthProfile_neg_of_mem_Ioi hw hgt]

/-- Sharpness and non-vacuity witness: for $w > 0$, $W = W_w$ on $[0, T_{\mathrm{ext}}(w)]$
satisfies all hypotheses of `TauCeti.ricciWidth_extinction_time_le` and attains
$T = T_{\mathrm{ext}}(w) > 0$. -/
theorem exists_ricciWidth_attaining_ricciExtinctionTime {w : ℝ} (hw : 0 < w) :
    ∃ (W : ℝ → ℝ) (T : ℝ),
      0 < T ∧ T = ricciExtinctionTime w ∧ ContinuousOn W (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ W t) ∧ W 0 = w ∧ W T = 0 ∧
      (∀ t ∈ Set.Ico 0 T, ∀ η > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → t + h ≤ T →
        (W (t + h) - W t) / h ≤ -2 * Real.pi + 3 * W t / (1 + 4 * t) + η) := by
  set T := ricciExtinctionTime w
  refine ⟨ricciWidthProfile w, T, (ricciExtinctionTime_pos_iff hw.le).mpr hw, rfl,
    fun _ ht ↦ (hasDerivAt_ricciWidthProfile w ht.1).continuousAt.continuousWithinAt, ?_,
    ricciWidthProfile_zero w, ricciWidthProfile_ricciExtinctionTime hw.le, ?_⟩
  · intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact (ricciWidthProfile_ricciExtinctionTime hw.le).ge
    · exact (ricciWidthProfile_pos_of_mem_Ico hw.le ⟨ht.1, hlt⟩).le
  · intro t ht η hη
    have hev := (hasDerivAt_ricciWidthProfile w ht.1).tendsto_slope_zero_right.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hη))
    obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ, hδ, fun h hh0 hhδ _ ↦ ?_⟩
    have hball : h ∈ Metric.ball (0 : ℝ) δ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]
    have hsl := hbound ⟨hball, hh0⟩
    simpa only [Set.mem_ofPred_eq, smul_eq_mul, inv_mul_eq_div] using hsl.le

end RicciWidthExtinction

end TauCeti

end
