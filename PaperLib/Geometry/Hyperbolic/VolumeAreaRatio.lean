module

public import PaperLib.Geometry.Hyperbolic.ModifiedQuermassintegral

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Geodesic-Ball Volume-to-Area Ratio and Monotonicity Profiles

Analytic theory of hyperbolic geodesic sphere area $|S(r)| = \omega_{n-1} \sinh^{n-1} r$, ball
volume $|B(r)| = \omega_{n-1} \int_0^r \sinh^{n-1} t \, dt$, inverse radius maps on $[0, \infty)$,
and the volume-to-area ratio $g_n(r) = |B(r)| / |S(r)|$.

## Main declarations
* `hypSphereArea`, `hypBallVolume`, `hypBallRadiusOfVolume`, `hypBallRadiusOfArea`.
* `hypVolAreaRatio`, `hypVolAreaRatioDeriv`, `sinh_pow_mul_hypVolAreaRatio`,
  `hasDerivAt_sinh_pow_mul_hypVolAreaRatio`, `tendsto_hypVolAreaRatio_div_sinh_zero`,
  `tendsto_hypVolAreaRatio_div_sinh_nhdsWithin_zero`, `hasDerivAt_hypVolAreaRatio`,
  `continuous_hypVolAreaRatio`, `continuous_hypVolAreaRatioDeriv`,
  `sinh_div_add_one_le_hypVolAreaRatio`, `hypVolAreaRatioDeriv_le_div_sinh`,
  `hypVolAreaRatioDeriv_sq_le_div_sinh_sq`, `hasDerivAt_sinh_pow_mul_hypVolAreaRatio_sq`,
  `hasDerivAt_hypVolAreaRatio_mul_one_add_deriv`, `strictMonoOn_hypVolAreaRatio_mul_one_add_deriv`,
  `hasDerivAt_sinh_pow_mul_hypVolAreaRatio_mul_deriv`, `integral_sinh_pow_mul_radialEnergy`.
* `hypVolAreaRatio_lt_sinh_div_cosh`, `hypVolAreaRatio_le_sinh_div_cosh`,
  `hypVolAreaRatioDeriv_pos`, `strictMonoOn_hypVolAreaRatio`, `hypVolAreaRatio_lt_inv_sub_one`,
  `hypVolAreaRatio_lt_rational_bound`, `hypVolAreaRatio_le_rational_bound`,
  `hasDerivAt_hypVolAreaRatioDeriv`, `strictAntiOn_hypVolAreaRatioDeriv`,
  `antitoneOn_hypVolAreaRatioDeriv`, `concaveOn_hypVolAreaRatio`, `hypVolAreaRatioDeriv_le_inv_nat`,
  `hypVolAreaRatioDeriv_lt_inv_nat`, `tendsto_hypVolAreaRatio_atTop`,
  `tendsto_hypVolAreaRatioDeriv_nhdsWithin_zero`, `tendsto_hypVolAreaRatioDeriv_atTop`,
  `tendsto_sinh_sq_mul_hypVolAreaRatioDeriv_atTop`.
* `hypCothVolAreaRatio`, `strictMonoOn_hypCothVolAreaRatio`, `monotoneOn_hypCothVolAreaRatio`,
  `inv_nat_le_hypCothVolAreaRatio`, `hypCothVolAreaRatio_lt_inv_sub_one`,
  `hypCothVolAreaRatio_le_inv_sub_one`, `hypSinhCoshLogDerivRatio`, `hypSinhCoshLogDerivRatio_two`,
  `strictMonoOn_hypSinhCoshLogDerivRatio`, `monotoneOn_hypSinhCoshLogDerivRatio`,
  `one_le_hypSinhCoshLogDerivRatio`, `continuousOn_hypSinhCoshLogDerivRatio`,
  `tendsto_hypSinhCoshLogDerivRatio_atTop_of_ge_four`, `hypSinhCoshLogDerivRatio_lt`,
  `hypSinhCoshLogDerivRatio_le`, `tendsto_hypSinhCoshLogDerivRatio_three_atTop`,
  `strictMonoOn_sinh_sq_mul_deriv_div_ratio`, `strictMonoOn_hypSphereArea_rpow_mul_deriv_div`,
  `monotoneOn_hypSphereArea_mul_deriv_div`, `strictMonoOn_hypSphereArea_mul_deriv_div`,
  `hypSphereArea_mul_deriv_div_two`.
* `hypVolAreaRatio_one`, `tendsto_hypVolAreaRatio_one_atTop`, `hypVolAreaRatio_two`,
  `hypVolAreaRatio_two_eq_tanh_half`, `hypVolAreaRatioDeriv_two`, `hypVolAreaRatio_three`,
  `hypVolAreaRatioDeriv_three`, `hypVolAreaRatio_four`, `hypVolAreaRatioDeriv_four`.
-/

@[expose] public section
open PaperLib.Geometry.Hyperbolic
namespace TauCeti.Hyperbolic
open Filter MeasureTheory Set
open scoped Topology

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := tendsto_atTop_mono' atTop
  (by filter_upwards [eventually_ge_atTop 0] with x hx; exact Real.self_le_sinh_iff.mpr hx)
  tendsto_id

private lemma tendsto_coth_atTop :
    Tendsto (fun r : ℝ ↦ Real.cosh r / Real.sinh r) atTop (𝓝 1) := by
  simpa [Real.tanh_eq_sinh_div_cosh] using (Real.tendsto_tanh_atTop.inv₀ one_ne_zero)

private lemma cast_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma cast_sub_three_pos {n : ℕ} (hn : 4 ≤ n) : (0 : ℝ) < (n : ℝ) - 3 := by
  have : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma hasDerivAt_integral_sinh_pow (k : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, Real.sinh t ^ k) (Real.sinh r ^ k) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable 0 r)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).stronglyMeasurableAtFilter volume _)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).continuousAt)

private lemma hasDerivAt_sinh_pow (k : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ Real.sinh x ^ k) ((k : ℝ) * Real.sinh r ^ (k - 1) * Real.cosh r) r :=
  (Real.hasDerivAt_sinh r).pow k

private lemma integral_sinh_pow_pos (k : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ t in (0 : ℝ)..r, Real.sinh t ^ k :=
  intervalIntegral.integral_pos hr
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).continuousOn
    (fun _ ht ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1.le) k)
    ⟨r, ⟨hr.le, le_rfl⟩, pow_pos (Real.sinh_pos_iff.mpr hr) k⟩

private lemma sinh_pow_succ_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.sinh x ^ n = Real.sinh x ^ (n - 1) * Real.sinh x := by
  rw [← pow_succ, Nat.sub_add_cancel hn]

/-! ### Geodesic sphere area, geodesic ball volume, and bijective inverse radii -/

/-- Surface area $|S(r)| = \omega_{n-1} \sinh^{n-1} r$ of a geodesic sphere in $\mathbb{H}^n$. -/
noncomputable def hypSphereArea (n : ℕ) (r : ℝ) : ℝ :=
  unitSphereArea (n - 1) * Real.sinh r ^ (n - 1)

theorem hypSphereArea_def (n : ℕ) (r : ℝ) :
    hypSphereArea n r = unitSphereArea (n - 1) * Real.sinh r ^ (n - 1) := rfl

@[simp, grind =] theorem hypSphereArea_zero {n : ℕ} (hn : 2 ≤ n) : hypSphereArea n 0 = 0 := by
  rw [hypSphereArea_def, Real.sinh_zero, zero_pow (by omega), mul_zero]

theorem hypSphereArea_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < hypSphereArea n r :=
  mul_pos (unitSphereArea_pos (n - 1)) (pow_pos (Real.sinh_pos_iff.mpr hr) _)

theorem hypSphereArea_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypSphereArea n r :=
  mul_nonneg (unitSphereArea_pos (n - 1)).le (pow_nonneg (Real.sinh_nonneg_iff.mpr hr) _)

theorem continuous_hypSphereArea (n : ℕ) : Continuous (hypSphereArea n) := by
  change Continuous fun r ↦ unitSphereArea (n - 1) * Real.sinh r ^ (n - 1); fun_prop

/-- Derivative of `hypSphereArea n` at any `r : ℝ` for `2 ≤ n`. -/
theorem hasDerivAt_hypSphereArea {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : HasDerivAt (hypSphereArea n)
    (((n : ℝ) - 1) * unitSphereArea (n - 1) * Real.sinh r ^ (n - 2) * Real.cosh r) r := by
  have h := (hasDerivAt_sinh_pow (n - 1) r).const_mul (unitSphereArea (n - 1))
  rw [show n - 1 - 1 = n - 2 by omega, cast_sub_one (by omega)] at h
  change HasDerivAt (fun x ↦ unitSphereArea (n - 1) * Real.sinh x ^ (n - 1)) _ r
  convert h using 1; ring

/-- Strict monotonicity of `hypSphereArea n` on `[0, ∞)` for `2 ≤ n`. -/
theorem strictMonoOn_hypSphereArea {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (hypSphereArea n) (Ici 0) := fun _ hr₁ _ _ hlt ↦ mul_lt_mul_of_pos_left
  (pow_lt_pow_left₀ (Real.sinh_strictMono hlt) (Real.sinh_nonneg_iff.mpr hr₁) (by omega))
  (unitSphereArea_pos (n - 1))

theorem tendsto_hypSphereArea_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (hypSphereArea n) atTop atTop :=
  ((tendsto_pow_atTop (by omega : n - 1 ≠ 0)).comp tendsto_sinh_atTop).const_mul_atTop
    (unitSphereArea_pos (n - 1))

/-- Unique radial inversion for `hypSphereArea n` on `[0, ∞)` when `2 ≤ n`. -/
theorem exists_hypSphereArea_eq {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    ∃! r : ℝ, 0 ≤ r ∧ hypSphereArea n r = y := by
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp (tendsto_hypSphereArea_atTop hn) y).exists_forall_of_atTop
  have hmem : y ∈ Icc (hypSphereArea n 0) (hypSphereArea n (max R 0)) := by
    rw [hypSphereArea_zero hn]; exact ⟨hy, hR (max R 0) (le_max_left R 0)⟩
  obtain ⟨r, hrm, hr⟩ :=
    intermediate_value_Icc (le_max_right R 0) (continuous_hypSphereArea n).continuousOn hmem
  exact ⟨r, ⟨hrm.1, hr⟩, fun r' ⟨hr', heq⟩ ↦
    (strictMonoOn_hypSphereArea hn).injOn hr' hrm.1 (heq.trans hr.symm)⟩

/-- Volume $|B(r)| = \omega_{n-1} \int_0^r \sinh^{n-1} t \, dt$ in $\mathbb{H}^n$. -/
noncomputable def hypBallVolume (n : ℕ) (r : ℝ) : ℝ :=
  hypBallQuermass (unitSphereArea (n - 1)) (n - 1) 0 r

theorem hypBallVolume_def (n : ℕ) (r : ℝ) :
    hypBallVolume n r = hypBallQuermass (unitSphereArea (n - 1)) (n - 1) 0 r := rfl

@[simp, grind =] theorem hypBallVolume_zero (n : ℕ) : hypBallVolume n 0 = 0 := by
  simp [hypBallVolume_def]

theorem hypBallVolume_eq_integral (n : ℕ) (r : ℝ) :
    hypBallVolume n r = unitSphereArea (n - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) := by
  simp [hypBallVolume_def, hypBallQuermass_def]

/-- Co-area derivative identity $|B(r)|' = |S(r)|$ at every `r : ℝ`. -/
theorem hasDerivAt_hypBallVolume (n : ℕ) (r : ℝ) :
    HasDerivAt (hypBallVolume n) (hypSphereArea n r) r := by
  have h := hasDerivAt_hypBallQuermass (unitSphereArea (n - 1)) (n - 1) 0 r
  simp only [Nat.sub_zero, pow_zero, mul_one] at h; exact h

theorem strictMonoOn_hypBallVolume (n : ℕ) : StrictMonoOn (hypBallVolume n) (Ici 0) :=
  strictMonoOn_hypBallQuermass (unitSphereArea_pos (n - 1)) (n - 1) 0

theorem hypBallVolume_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < hypBallVolume n r :=
  hypBallQuermass_pos (unitSphereArea_pos (n - 1)) (n - 1) 0 hr

theorem hypBallVolume_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypBallVolume n r :=
  hypBallQuermass_nonneg (unitSphereArea_pos (n - 1)) (n - 1) 0 hr

theorem tendsto_hypBallVolume_atTop (n : ℕ) : Tendsto (hypBallVolume n) atTop atTop :=
  hypBallQuermass_tendsto_atTop (unitSphereArea_pos (n - 1)) (n - 1) 0

theorem exists_hypBallVolume_eq (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∃! r : ℝ, 0 ≤ r ∧ hypBallVolume n r = y :=
  exists_hypBallQuermass_eq (unitSphereArea_pos (n - 1)) (n - 1) 0 hy

/-- Inverse volume-radius function $I_0^{-1}(v)$ on `[0, ∞)`, extended by `0` for `v < 0`. -/
noncomputable def hypBallRadiusOfVolume (n : ℕ) (v : ℝ) : ℝ :=
  if hv : 0 ≤ v then Classical.choose (exists_hypBallVolume_eq n hv).exists else 0

theorem hypBallRadiusOfVolume_def (n : ℕ) (v : ℝ) : hypBallRadiusOfVolume n v =
    if hv : 0 ≤ v then Classical.choose (exists_hypBallVolume_eq n hv).exists else 0 := rfl

theorem hypBallRadiusOfVolume_nonneg (n : ℕ) (v : ℝ) : 0 ≤ hypBallRadiusOfVolume n v := by
  rw [hypBallRadiusOfVolume_def]; split_ifs with hv
  · exact (Classical.choose_spec (exists_hypBallVolume_eq n hv).exists).1
  · exact le_rfl

theorem hypBallVolume_hypBallRadiusOfVolume (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    hypBallVolume n (hypBallRadiusOfVolume n v) = v := by
  rw [hypBallRadiusOfVolume_def, dite_eq_left hv]
  exact (Classical.choose_spec (exists_hypBallVolume_eq n hv).exists).2

theorem hypBallRadiusOfVolume_hypBallVolume (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    hypBallRadiusOfVolume n (hypBallVolume n r) = r :=
  (strictMonoOn_hypBallVolume n).injOn (hypBallRadiusOfVolume_nonneg n _) hr
    (hypBallVolume_hypBallRadiusOfVolume n (hypBallVolume_nonneg n hr))

@[simp] theorem hypBallRadiusOfVolume_zero (n : ℕ) : hypBallRadiusOfVolume n 0 = 0 := by
  simpa only [hypBallVolume_zero] using hypBallRadiusOfVolume_hypBallVolume n le_rfl

theorem strictMonoOn_hypBallRadiusOfVolume (n : ℕ) :
    StrictMonoOn (hypBallRadiusOfVolume n) (Ici 0) := fun v₁ hv₁ v₂ hv₂ hlt ↦ by
  rw [← (strictMonoOn_hypBallVolume n).lt_iff_lt (hypBallRadiusOfVolume_nonneg n v₁)
    (hypBallRadiusOfVolume_nonneg n v₂), hypBallVolume_hypBallRadiusOfVolume n hv₁,
    hypBallVolume_hypBallRadiusOfVolume n hv₂]
  exact hlt

/-- Inverse area-radius function $I_1^{-1}(a)$ for `2 ≤ n` and `0 ≤ a`, extended by `0`. -/
noncomputable def hypBallRadiusOfArea (n : ℕ) (a : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 0 ≤ a then Classical.choose (exists_hypSphereArea_eq h.1 h.2).exists else 0

theorem hypBallRadiusOfArea_def (n : ℕ) (a : ℝ) : hypBallRadiusOfArea n a =
    if h : 2 ≤ n ∧ 0 ≤ a then Classical.choose (exists_hypSphereArea_eq h.1 h.2).exists else 0 :=
  rfl

theorem hypBallRadiusOfArea_nonneg (n : ℕ) (a : ℝ) : 0 ≤ hypBallRadiusOfArea n a := by
  rw [hypBallRadiusOfArea_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_hypSphereArea_eq h.1 h.2).exists).1
  · exact le_rfl

theorem hypSphereArea_hypBallRadiusOfArea {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    hypSphereArea n (hypBallRadiusOfArea n a) = a := by
  rw [hypBallRadiusOfArea_def, dite_eq_left ⟨hn, ha⟩]
  exact (Classical.choose_spec (exists_hypSphereArea_eq hn ha).exists).2

theorem hypBallRadiusOfArea_hypSphereArea {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypBallRadiusOfArea n (hypSphereArea n r) = r :=
  (strictMonoOn_hypSphereArea hn).injOn (hypBallRadiusOfArea_nonneg n _) hr
    (hypSphereArea_hypBallRadiusOfArea hn (hypSphereArea_nonneg n hr))

@[simp] theorem hypBallRadiusOfArea_zero {n : ℕ} (hn : 2 ≤ n) :
    hypBallRadiusOfArea n 0 = 0 := by
  simpa only [hypSphereArea_zero hn] using hypBallRadiusOfArea_hypSphereArea hn le_rfl

theorem strictMonoOn_hypBallRadiusOfArea {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (hypBallRadiusOfArea n) (Ici 0) := fun a₁ ha₁ a₂ ha₂ hlt ↦ by
  rw [← (strictMonoOn_hypSphereArea hn).lt_iff_lt (hypBallRadiusOfArea_nonneg n a₁)
    (hypBallRadiusOfArea_nonneg n a₂), hypSphereArea_hypBallRadiusOfArea hn ha₁,
    hypSphereArea_hypBallRadiusOfArea hn ha₂]
  exact hlt

theorem tendsto_hypBallRadiusOfArea_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (hypBallRadiusOfArea n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun R ↦ ⟨hypSphereArea n (max R 0), fun a ha ↦ ?_⟩
  have h0 := hypSphereArea_nonneg n (le_max_right R 0)
  refine (le_max_left R 0).trans ?_
  rw [← hypBallRadiusOfArea_hypSphereArea hn (le_max_right R 0)]
  exact (strictMonoOn_hypBallRadiusOfArea hn).monotoneOn h0 (h0.trans ha) ha

/-! ### Volume-to-area ratio `g_n(r)`, derivative `g_n'(r)`, and radial ODEs -/

/-- Volume-to-area ratio $g_n(r) = \sinh^{-(n-1)} r \int_0^r \sinh^{n-1} t \, dt$, with
$g_n(0) = 0$. -/
noncomputable def hypVolAreaRatio (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else (∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) / Real.sinh r ^ (n - 1)

theorem hypVolAreaRatio_def (n : ℕ) (r : ℝ) : hypVolAreaRatio n r =
    if r = 0 then 0 else
      (∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) / Real.sinh r ^ (n - 1) := rfl

@[simp, grind =] theorem hypVolAreaRatio_zero (n : ℕ) : hypVolAreaRatio n 0 = 0 := by
  simp [hypVolAreaRatio_def]

theorem hypVolAreaRatio_of_ne_zero (n : ℕ) {r : ℝ} (hr : r ≠ 0) : hypVolAreaRatio n r =
    (∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) / Real.sinh r ^ (n - 1) := by
  rw [hypVolAreaRatio_def, ite_eq_right hr]

theorem hypVolAreaRatio_eq_div_of_ge_two {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : hypVolAreaRatio n r =
    (∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) / Real.sinh r ^ (n - 1) := by
  by_cases hr : r = 0
  · subst hr; simp [zero_pow (by omega : n - 1 ≠ 0)]
  · exact hypVolAreaRatio_of_ne_zero n hr

theorem hypVolAreaRatio_eq_hypBallVolume_div_hypSphereArea (n : ℕ) {r : ℝ} (hr : 0 < r) :
    hypVolAreaRatio n r = hypBallVolume n r / hypSphereArea n r := by
  rw [hypVolAreaRatio_of_ne_zero n hr.ne', hypBallVolume_eq_integral, hypSphereArea_def,
    mul_div_mul_left _ _ (unitSphereArea_pos (n - 1)).ne']

theorem hypVolAreaRatio_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < hypVolAreaRatio n r := by
  rw [hypVolAreaRatio_of_ne_zero n hr.ne']
  exact div_pos (integral_sinh_pow_pos (n - 1) hr) (pow_pos (Real.sinh_pos_iff.mpr hr) _)

theorem hypVolAreaRatio_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypVolAreaRatio n r :=
  hr.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (hypVolAreaRatio_pos n h).le

/-- Oddness $g_n(-r) = -g_n(r)$ for every `n : ℕ` and `r : ℝ`. -/
theorem hypVolAreaRatio_neg (n : ℕ) (r : ℝ) :
    hypVolAreaRatio n (-r) = -hypVolAreaRatio n r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hypVolAreaRatio_of_ne_zero n (neg_ne_zero.mpr hr), hypVolAreaRatio_of_ne_zero n hr]
    have hpow : ∀ x : ℝ, (-x) ^ (n - 1) = (-1 : ℝ) ^ (n - 1) * x ^ (n - 1) :=
      fun x ↦ by rw [neg_eq_neg_one_mul, mul_pow]
    have hsub : ∫ t in (0 : ℝ)..r, Real.sinh (-t) ^ (n - 1) =
        (-1 : ℝ) ^ (n - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.sinh_neg, hpow]
    have h1 : ∫ t in (0 : ℝ)..(-r), Real.sinh t ^ (n - 1) =
        -((-1 : ℝ) ^ (n - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) := by
      rw [← hsub, intervalIntegral.integral_comp_neg (fun t ↦ Real.sinh t ^ (n - 1)), neg_zero,
        intervalIntegral.integral_symm]
    rw [h1, Real.sinh_neg, hpow (Real.sinh r)]
    field_simp [pow_ne_zero (n - 1) (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Derivative $g_n'(r) = 1 - (n - 1) \coth r \, g_n(r)$, with $g_n'(0) = 1 / n$. -/
noncomputable def hypVolAreaRatioDeriv (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then 1 / (n : ℝ)
  else 1 - ((n : ℝ) - 1) * Real.cosh r * hypVolAreaRatio n r / Real.sinh r

theorem hypVolAreaRatioDeriv_def (n : ℕ) (r : ℝ) : hypVolAreaRatioDeriv n r =
    if r = 0 then 1 / (n : ℝ)
    else 1 - ((n : ℝ) - 1) * Real.cosh r * hypVolAreaRatio n r / Real.sinh r := rfl

@[simp, grind =] theorem hypVolAreaRatioDeriv_zero (n : ℕ) :
    hypVolAreaRatioDeriv n 0 = 1 / (n : ℝ) := by simp [hypVolAreaRatioDeriv_def]

theorem hypVolAreaRatioDeriv_of_ne_zero (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hypVolAreaRatioDeriv n r =
      1 - ((n : ℝ) - 1) * Real.cosh r * hypVolAreaRatio n r / Real.sinh r := by
  rw [hypVolAreaRatioDeriv_def, ite_eq_right hr]

/-- Clearing-of-denominators identity and fundamental radial ODE
$(\sinh^{n-1} r \, g_n)' = \sinh^{n-1} r$. -/
theorem sinh_pow_mul_hypVolAreaRatio (n : ℕ) (r : ℝ) :
    Real.sinh r ^ (n - 1) * hypVolAreaRatio n r = ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [hypVolAreaRatio_of_ne_zero n hr,
      mul_div_cancel₀ _ (pow_ne_zero _ (Real.sinh_ne_zero.mpr hr))]

theorem hasDerivAt_sinh_pow_mul_hypVolAreaRatio (n : ℕ) (r : ℝ) : HasDerivAt
    (fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s) (Real.sinh r ^ (n - 1)) r := by
  rw [show (fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s) =
      fun s ↦ ∫ t in (0 : ℝ)..s, Real.sinh t ^ (n - 1) from
    funext (sinh_pow_mul_hypVolAreaRatio n)]
  exact hasDerivAt_integral_sinh_pow (n - 1) r

private lemma integral_sinh_pow_mul_cosh {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) * Real.cosh t = Real.sinh r ^ n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x ↦ Real.sinh x ^ n / (n : ℝ)) (Real.sinh t ^ (n - 1) * Real.cosh t) t :=
    fun t _ ↦ by
      convert (hasDerivAt_sinh_pow n t).div_const (n : ℝ) using 1; field_simp [hn_pos.ne']
  have hint : IntervalIntegrable (fun t ↦ Real.sinh t ^ (n - 1) * Real.cosh t) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ (n - 1) * Real.cosh t).intervalIntegrable
      0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.sinh_zero, zero_pow (by omega : n ≠ 0), zero_div, sub_zero]

private lemma hypVolAreaRatio_div_sinh_bounds {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    1 / ((n : ℝ) * Real.cosh r) ≤ hypVolAreaRatio n r / Real.sinh r ∧
      hypVolAreaRatio n r / Real.sinh r ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hint1 : IntervalIntegrable (fun t ↦ Real.sinh t ^ (n - 1)) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ (n - 1)).intervalIntegrable 0 r
  have hint2 : IntervalIntegrable (fun t ↦ Real.sinh t ^ (n - 1) * Real.cosh t) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ (n - 1) * Real.cosh t).intervalIntegrable
      0 r
  have hup : ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) ≤ Real.sinh r ^ n / (n : ℝ) := by
    rw [← integral_sinh_pow_mul_cosh hn r]
    exact intervalIntegral.integral_mono_on hr.le hint1 hint2 fun t ht ↦
      le_mul_of_one_le_right (pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) _) (Real.one_le_cosh t)
  have hlo : Real.sinh r ^ n / (n : ℝ) ≤
      Real.cosh r * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) := by
    rw [← integral_sinh_pow_mul_cosh hn r, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr.le hint2 (hint1.const_mul _) fun t ht ↦ by
      rw [mul_comm (Real.cosh r)]
      exact mul_le_mul_of_nonneg_left (Real.cosh_strictMonoOn.monotoneOn ht.1 hr.le ht.2)
        (pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) _)
  rw [hypVolAreaRatio_of_ne_zero n hr.ne', div_div, ← pow_succ, Nat.sub_add_cancel hn]
  have hsp : 0 < Real.sinh r ^ n := pow_pos (Real.sinh_pos_iff.mpr hr) n
  refine ⟨(div_le_div_iff₀ (mul_pos hn_pos (Real.cosh_pos r)) hsp).mpr
    (by linarith [(div_le_iff₀ hn_pos).mp hlo]), ?_⟩
  rw [div_le_div_iff₀ hsp hn_pos, one_mul]; exact (le_div_iff₀ hn_pos).mp hup

/-- Limit $\lim_{r \to 0} g_n(r) / \sinh r = 1 / n$ for `1 ≤ n`. -/
theorem tendsto_hypVolAreaRatio_div_sinh_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r ↦ hypVolAreaRatio n r / Real.sinh r) (𝓝[≠] 0) (𝓝 (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcont : ContinuousAt (fun r : ℝ ↦ 1 / ((n : ℝ) * Real.cosh r)) 0 :=
    continuousAt_const.div (continuousAt_const.mul Real.continuous_cosh.continuousAt)
      (by simp [hn_pos.ne'])
  have hlow_lim :
      Tendsto (fun r : ℝ ↦ 1 / ((n : ℝ) * Real.cosh r)) (𝓝[≠] 0) (𝓝 (1 / (n : ℝ))) := by
    simpa [Real.cosh_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · simpa [Real.cosh_neg, hypVolAreaRatio_neg, Real.sinh_neg, neg_div_neg_eq] using
        (hypVolAreaRatio_div_sinh_bounds hn (neg_pos.mpr hlt)).1
    · exact (hypVolAreaRatio_div_sinh_bounds hn hgt).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · simpa [hypVolAreaRatio_neg, Real.sinh_neg, neg_div_neg_eq] using
        (hypVolAreaRatio_div_sinh_bounds hn (neg_pos.mpr hlt)).2
    · exact (hypVolAreaRatio_div_sinh_bounds hn hgt).2

theorem tendsto_hypVolAreaRatio_div_sinh_nhdsWithin_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r ↦ hypVolAreaRatio n r / Real.sinh r) (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) :=
  (tendsto_hypVolAreaRatio_div_sinh_zero hn).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Exact derivative of `hypVolAreaRatio n` at every real radius `r` for `1 ≤ n`. -/
theorem hasDerivAt_hypVolAreaRatio {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    HasDerivAt (hypVolAreaRatio n) (hypVolAreaRatioDeriv n r) r := by
  by_cases hr : r = 0
  · subst hr; rw [hypVolAreaRatioDeriv_zero, hasDerivAt_iff_tendsto_slope]
    have hsinh : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.cosh_zero, Real.sinh_zero, div_eq_inv_mul] using
        (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    have hprod := (tendsto_hypVolAreaRatio_div_sinh_zero hn).mul hsinh
    rw [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, hypVolAreaRatio_zero, sub_zero]
    field_simp [Real.sinh_ne_zero.mpr ht, ht]
  · have hsp : Real.sinh r ^ (n - 1) ≠ 0 := pow_ne_zero _ (Real.sinh_ne_zero.mpr hr)
    have hderiv_at : HasDerivAt (fun x ↦ (∫ t in (0 : ℝ)..x, Real.sinh t ^ (n - 1)) /
        Real.sinh x ^ (n - 1)) (hypVolAreaRatioDeriv n r) r := by
      convert (hasDerivAt_integral_sinh_pow (n - 1) r).div (hasDerivAt_sinh_pow (n - 1) r) hsp
        using 1
      rw [hypVolAreaRatioDeriv_of_ne_zero n hr, hypVolAreaRatio_of_ne_zero n hr, cast_sub_one hn]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have hsplit : Real.sinh r ^ (n - 1) = Real.sinh r ^ (n - 2) * Real.sinh r := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        rw [show n - 1 - 1 = n - 2 by omega]
        field_simp [Real.sinh_ne_zero.mpr hr, hsp]; rw [hsplit]; ring
    refine hderiv_at.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx; exact hypVolAreaRatio_of_ne_zero n hx

theorem continuous_hypVolAreaRatio {n : ℕ} (hn : 1 ≤ n) : Continuous (hypVolAreaRatio n) :=
  Differentiable.continuous fun r ↦ (hasDerivAt_hypVolAreaRatio hn r).differentiableAt

/-- Continuity of `hypVolAreaRatioDeriv n` on `ℝ` for `1 ≤ n`. -/
theorem continuous_hypVolAreaRatioDeriv {n : ℕ} (hn : 1 ≤ n) :
    Continuous (hypVolAreaRatioDeriv n) := continuous_iff_continuousAt.mpr fun r ↦ by
  by_cases hr : r = 0
  · subst hr; rw [continuousAt_iff_punctured_nhds, hypVolAreaRatioDeriv_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlim : Tendsto
        (fun x : ℝ ↦ 1 - ((n : ℝ) - 1) * Real.cosh x * (hypVolAreaRatio n x / Real.sinh x))
        (𝓝[≠] 0) (𝓝 (1 - ((n : ℝ) - 1) * 1 * (1 / (n : ℝ)))) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul
        ((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by rw [Real.cosh_zero]))).mul (tendsto_hypVolAreaRatio_div_sinh_zero hn))
    rw [show 1 - ((n : ℝ) - 1) * 1 * (1 / (n : ℝ)) = 1 / (n : ℝ) by
      field_simp [hn_pos.ne']; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hypVolAreaRatioDeriv_of_ne_zero n hx, mul_div_assoc]
  · have hcont : ContinuousAt
        (fun x ↦ 1 - ((n : ℝ) - 1) * Real.cosh x * hypVolAreaRatio n x / Real.sinh x) r :=
      continuousAt_const.sub (((continuousAt_const.mul Real.continuous_cosh.continuousAt).mul
        (continuous_hypVolAreaRatio hn).continuousAt).div
          Real.continuous_sinh.continuousAt (Real.sinh_ne_zero.mpr hr))
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    exact (hypVolAreaRatioDeriv_of_ne_zero n hx).symm

theorem tendsto_hypVolAreaRatioDeriv_nhdsWithin_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (hypVolAreaRatioDeriv n) (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) := by
  simpa [hypVolAreaRatioDeriv_zero] using
    (continuous_hypVolAreaRatioDeriv hn).continuousAt (x := 0).tendsto.mono_left
      nhdsWithin_le_nhds

private lemma lower_of_deriv_nonneg {n : ℕ} (hn : 2 ≤ n) (G D : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hderiv : ∀ s ∈ Icc 0 r, HasDerivAt (fun x ↦
      Real.sinh x ^ (n - 1) * hypVolAreaRatio n x - Real.sinh x ^ (n - 1) * G x) (D s) s)
    (hD : ∀ s ∈ Ioo 0 r, 0 ≤ D s) : G r ≤ hypVolAreaRatio n r := by
  have hge := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hD s (by rwa [interior_Icc] at hs)) ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
  dsimp only at hge
  rw [Real.sinh_zero, zero_pow (by omega : n - 1 ≠ 0), zero_mul, zero_mul, sub_zero] at hge
  exact le_of_mul_le_mul_left (sub_nonneg.mp hge) (pow_pos (Real.sinh_pos_iff.mpr hr) _)

private lemma upper_of_deriv_neg {n : ℕ} (hn : 2 ≤ n) (G D : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hderiv : ∀ s ∈ Icc 0 r, HasDerivAt (fun x ↦
      Real.sinh x ^ (n - 1) * hypVolAreaRatio n x - Real.sinh x ^ (n - 1) * G x) (D s) s)
    (hD : ∀ s ∈ Ioo 0 r, D s < 0) : hypVolAreaRatio n r < G r := by
  have hlt := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 r)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hD s (by rwa [interior_Icc] at hs)) ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
  dsimp only at hlt
  rw [Real.sinh_zero, zero_pow (by omega : n - 1 ≠ 0), zero_mul, zero_mul, sub_zero] at hlt
  exact lt_of_mul_lt_mul_left (sub_neg.mp hlt) (pow_pos (Real.sinh_pos_iff.mpr hr) _).le

/-- Sharp lower bound $g_n(r) \ge \frac{\sinh r}{(n - 1)\cosh r + 1}$ for `2 ≤ n`, `0 < r`. -/
theorem sinh_div_add_one_le_hypVolAreaRatio {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    Real.sinh r / (((n : ℝ) - 1) * Real.cosh r + 1) ≤ hypVolAreaRatio n r := by
  have hn1 : 1 ≤ n := by omega
  have hn1_pos := cast_sub_one_pos hn
  have hden_pos : ∀ s : ℝ, 0 < ((n : ℝ) - 1) * Real.cosh s + 1 := fun s ↦ by
    have := Real.cosh_pos s; positivity
  refine lower_of_deriv_nonneg hn (fun x ↦ Real.sinh x / (((n : ℝ) - 1) * Real.cosh x + 1))
    (fun s ↦ (((n : ℝ) - 2) * Real.sinh s ^ (n - 1) * (Real.cosh s - 1)) /
      (((n : ℝ) - 1) * Real.cosh s + 1) ^ 2) hr (fun s _ ↦ ?_) (fun s hs ↦ ?_)
  · have hden_d : HasDerivAt (fun x ↦ ((n : ℝ) - 1) * Real.cosh x + 1)
        (((n : ℝ) - 1) * Real.sinh s) s := by
      simpa using ((Real.hasDerivAt_cosh s).const_mul ((n : ℝ) - 1)).add_const 1
    rw [show (fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x -
        Real.sinh x ^ (n - 1) * (Real.sinh x / (((n : ℝ) - 1) * Real.cosh x + 1))) =
        fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x -
          Real.sinh x ^ n / (((n : ℝ) - 1) * Real.cosh x + 1) from
      funext fun x ↦ by rw [← mul_div_assoc, ← sinh_pow_succ_sub_one hn1 x]]
    convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n s).sub
      ((hasDerivAt_sinh_pow n s).div hden_d (hden_pos s).ne') using 1
    field_simp [(hden_pos s).ne']; rw [sinh_pow_succ_sub_one hn1 s]; ring_nf
    rw [Real.cosh_sq s]; ring
  · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    exact div_nonneg
      (mul_nonneg (mul_nonneg hn2 (pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1.le) _))
        (sub_nonneg.mpr (Real.one_le_cosh s))) (sq_nonneg _)

theorem hypVolAreaRatioDeriv_le_div_sinh {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    hypVolAreaRatioDeriv n r ≤ hypVolAreaRatio n r / Real.sinh r := by
  have hden_pos : 0 < ((n : ℝ) - 1) * Real.cosh r + 1 := by
    have := cast_sub_one_pos hn; have := Real.cosh_pos r; positivity
  have hlb := (div_le_iff₀ hden_pos).mp (sinh_div_add_one_le_hypVolAreaRatio hn hr)
  rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne', sub_le_iff_le_add, ← add_div,
    le_div_iff₀ (Real.sinh_pos_iff.mpr hr)]
  linarith

theorem hypVolAreaRatioDeriv_sq_le_div_sinh_sq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (hderiv_nn : 0 ≤ hypVolAreaRatioDeriv n r) :
    hypVolAreaRatioDeriv n r ^ 2 ≤ hypVolAreaRatio n r ^ 2 / Real.sinh r ^ 2 := by
  rw [← div_pow]; exact pow_le_pow_left₀ hderiv_nn (hypVolAreaRatioDeriv_le_div_sinh hn hr) 2

/-- Radial ODE $(\sinh^{n-1} r \, g_n(r)^2)' = \sinh^{n-1} r \, g_n(r)(1 + g_n'(r))$. -/
theorem hasDerivAt_sinh_pow_mul_hypVolAreaRatio_sq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s ^ 2)
      (Real.sinh r ^ (n - 1) * hypVolAreaRatio n r * (1 + hypVolAreaRatioDeriv n r)) r := by
  rw [show (fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s ^ 2) =
      fun s ↦ (Real.sinh s ^ (n - 1) * hypVolAreaRatio n s) * hypVolAreaRatio n s from
    funext fun s ↦ by ring]
  convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n r).mul (hasDerivAt_hypVolAreaRatio hn r)
    using 1; ring

/-! ### Second derivative, concavity, sharp upper bounds, and asymptotic limits -/

/-- Second derivative $g_n''(r) = \frac{n - 1}{\sinh^2 r}(g_n(r) - \sinh r \cosh r \, g_n'(r))$. -/
theorem hasDerivAt_hypVolAreaRatioDeriv {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (hypVolAreaRatioDeriv n) (((n : ℝ) - 1) * (hypVolAreaRatio n r / Real.sinh r ^ 2 -
      Real.cosh r * hypVolAreaRatioDeriv n r / Real.sinh r)) r := by
  have hs := Real.sinh_ne_zero.mpr hr
  have hnum : HasDerivAt (fun s ↦ ((n : ℝ) - 1) * Real.cosh s * hypVolAreaRatio n s)
      (((n : ℝ) - 1) * (Real.sinh r * hypVolAreaRatio n r +
        Real.cosh r * hypVolAreaRatioDeriv n r)) r := by
    convert ((Real.hasDerivAt_cosh r).const_mul ((n : ℝ) - 1)).mul
      (hasDerivAt_hypVolAreaRatio hn r) using 1; ring
  have hderiv_at : HasDerivAt
      (fun s ↦ 1 - ((n : ℝ) - 1) * Real.cosh s * hypVolAreaRatio n s / Real.sinh s)
      (((n : ℝ) - 1) * (hypVolAreaRatio n r / Real.sinh r ^ 2 -
        Real.cosh r * hypVolAreaRatioDeriv n r / Real.sinh r)) r := by
    convert (hasDerivAt_const r 1).sub (hnum.div (Real.hasDerivAt_sinh r) hs) using 1
    field_simp [hs]; rw [Real.cosh_sq r]; ring
  refine hderiv_at.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hr] with x hx; exact hypVolAreaRatioDeriv_of_ne_zero n hx

/-- Radial derivative $(g_n(1 + g_n'))' = 2 (g_n')^2 + (n - 1) g_n^2 / \sinh^2 r$. -/
theorem hasDerivAt_hypVolAreaRatio_mul_one_add_deriv {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ hypVolAreaRatio n s * (1 + hypVolAreaRatioDeriv n s))
      (2 * hypVolAreaRatioDeriv n r ^ 2 +
        ((n : ℝ) - 1) * hypVolAreaRatio n r ^ 2 / Real.sinh r ^ 2) r := by
  convert (hasDerivAt_hypVolAreaRatio hn r).mul
    ((hasDerivAt_const r 1).add (hasDerivAt_hypVolAreaRatioDeriv hn hr.ne')) using 1
  simp only [Pi.add_apply, zero_add]; rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne']
  field_simp [(Real.sinh_pos_iff.mpr hr).ne']; ring

theorem strictMonoOn_hypVolAreaRatio_mul_one_add_deriv {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun s ↦ hypVolAreaRatio n s * (1 + hypVolAreaRatioDeriv n s)) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun r ↦
      2 * hypVolAreaRatioDeriv n r ^ 2 +
        ((n : ℝ) - 1) * hypVolAreaRatio n r ^ 2 / Real.sinh r ^ 2) (convex_Ici 0)
    ((continuous_hypVolAreaRatio hn).mul
      (continuous_const.add (continuous_hypVolAreaRatioDeriv hn))).continuousOn
    (fun r hr ↦ (hasDerivAt_hypVolAreaRatio_mul_one_add_deriv hn
      (by rwa [interior_Ici, mem_Ioi] at hr)).hasDerivWithinAt)
    (fun r hr ↦ ?_)
  rw [interior_Ici, mem_Ioi] at hr
  have hg := hypVolAreaRatio_pos n hr; have hs := Real.sinh_pos_iff.mpr hr
  rcases hn.eq_or_lt with rfl | hn2
  · rw [show hypVolAreaRatioDeriv 1 r = 1 by simp [hypVolAreaRatioDeriv_of_ne_zero 1 hr.ne']]
    norm_num
  · have hn1_pos := cast_sub_one_pos hn2; positivity

/-- Divergence identity and radial Dirichlet energy identity for geodesic balls in
$\mathbb{H}^n$. -/
theorem hasDerivAt_sinh_pow_mul_hypVolAreaRatio_mul_deriv {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s * hypVolAreaRatioDeriv n s)
      (Real.sinh r ^ (n - 1) * (hypVolAreaRatioDeriv n r ^ 2 +
        ((n : ℝ) - 1) * hypVolAreaRatio n r ^ 2 / Real.sinh r ^ 2)) r := by
  convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n r).mul
    (hasDerivAt_hypVolAreaRatioDeriv hn hr.ne') using 1
  rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne']
  field_simp [(Real.sinh_pos_iff.mpr hr).ne']; ring

theorem integral_sinh_pow_mul_radialEnergy {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    unitSphereArea (n - 1) * (∫ t in (0 : ℝ)..R, Real.sinh t ^ (n - 1) *
      (hypVolAreaRatioDeriv n t ^ 2 +
        ((n : ℝ) - 1) * hypVolAreaRatio n t ^ 2 / Real.sinh t ^ 2)) =
      hypVolAreaRatioDeriv n R * hypBallVolume n R := by
  have hn1 : 1 ≤ n := by omega
  let F : ℝ → ℝ :=
    fun s ↦ Real.sinh s ^ (n - 1) * hypVolAreaRatio n s * hypVolAreaRatioDeriv n s
  let f : ℝ → ℝ := fun t ↦ Real.sinh t ^ (n - 1) *
    (hypVolAreaRatioDeriv n t ^ 2 + ((n : ℝ) - 1) * hypVolAreaRatio n t ^ 2 / Real.sinh t ^ 2)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rw [continuousAt_iff_punctured_nhds]
      have hf0 : f 0 = 0 := by simp [f, Real.sinh_zero, zero_pow (by omega : n - 1 ≠ 0)]
      have hsp0 : Tendsto (fun x : ℝ ↦ Real.sinh x ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ Real.sinh x ^ (n - 1)) 0 :=
          (Real.continuous_sinh.pow (n - 1)).continuousAt
        simpa [Real.sinh_zero, zero_pow (by omega : n - 1 ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have hd_lim : Tendsto (fun x ↦ hypVolAreaRatioDeriv n x ^ 2) (𝓝[≠] 0)
          (𝓝 ((1 / (n : ℝ)) ^ 2)) := by
        have hc := (continuous_hypVolAreaRatioDeriv hn1).continuousAt (x := 0).tendsto.pow 2
        rw [hypVolAreaRatioDeriv_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
      have hmul := hsp0.mul (hd_lim.add ((tendsto_const_nhds (x := ((n : ℝ) - 1))).mul
        ((tendsto_hypVolAreaRatio_div_sinh_zero hn1).pow 2)))
      rw [zero_mul] at hmul; rw [hf0]; refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _; dsimp only [f]; rw [div_pow, mul_div_assoc]
    · exact (Real.continuous_sinh.pow (n - 1)).continuousAt.mul
        (((continuous_hypVolAreaRatioDeriv hn1).continuousAt.pow 2).add
          ((continuousAt_const.mul ((continuous_hypVolAreaRatio hn1).continuousAt.pow 2)).div
            (Real.continuous_sinh.pow 2).continuousAt
            (pow_ne_zero 2 (Real.sinh_ne_zero.mpr ht0))))
  have hF_cont : Continuous F :=
    ((Real.continuous_sinh.pow (n - 1)).mul (continuous_hypVolAreaRatio hn1)).mul
      (continuous_hypVolAreaRatioDeriv hn1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont.continuousOn
    (fun t ht ↦ hasDerivAt_sinh_pow_mul_hypVolAreaRatio_mul_deriv hn1 ht.1)
    (hf_cont.intervalIntegrable 0 R)
  rw [hftc, show F 0 = 0 by simp [F], sub_zero]; dsimp only [F]
  rw [hypBallVolume_eq_integral, ← sinh_pow_mul_hypVolAreaRatio n R]; ring

/-- Sharp upper bound $g_n(r) < \frac{\sinh r}{(n - 1)\cosh r}$ for `2 ≤ n` and `0 < r`. -/
theorem hypVolAreaRatio_lt_sinh_div_cosh {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    hypVolAreaRatio n r < Real.sinh r / (((n : ℝ) - 1) * Real.cosh r) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos := cast_sub_one_pos hn
  refine upper_of_deriv_neg hn (fun x ↦ Real.sinh x / (((n : ℝ) - 1) * Real.cosh x))
    (fun s ↦ -Real.sinh s ^ (n - 1) / (((n : ℝ) - 1) * Real.cosh s ^ 2)) hr
    (fun s _ ↦ ?_) (fun s hs ↦ ?_)
  · rw [show (fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x -
        Real.sinh x ^ (n - 1) * (Real.sinh x / (((n : ℝ) - 1) * Real.cosh x))) =
        fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x -
          Real.sinh x ^ n / (((n : ℝ) - 1) * Real.cosh x) from
      funext fun x ↦ by rw [← mul_div_assoc, ← sinh_pow_succ_sub_one hn1 x]]
    convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n s).sub
      ((hasDerivAt_sinh_pow n s).div ((Real.hasDerivAt_cosh s).const_mul ((n : ℝ) - 1))
        (mul_pos hn_pos (Real.cosh_pos s)).ne') using 1
    field_simp [hn_pos.ne', (Real.cosh_pos s).ne']
    rw [sinh_pow_succ_sub_one hn1 s, Real.cosh_sq s]; ring
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (Real.sinh_pos_iff.mpr hs.1) _))
      (mul_pos hn_pos (sq_pos_of_pos (Real.cosh_pos s)))

theorem hypVolAreaRatio_le_sinh_div_cosh {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypVolAreaRatio n r ≤ Real.sinh r / (((n : ℝ) - 1) * Real.cosh r) :=
  hr.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (hypVolAreaRatio_lt_sinh_div_cosh hn h).le

theorem hypVolAreaRatioDeriv_pos {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    0 < hypVolAreaRatioDeriv n r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [hypVolAreaRatioDeriv_zero]
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  · rw [hypVolAreaRatioDeriv_of_ne_zero n hr_pos.ne', sub_pos,
      div_lt_one (Real.sinh_pos_iff.mpr hr_pos)]
    linarith [(lt_div_iff₀ (mul_pos (cast_sub_one_pos hn) (Real.cosh_pos r))).mp
      (hypVolAreaRatio_lt_sinh_div_cosh hn hr_pos)]

theorem strictMonoOn_hypVolAreaRatio {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (hypVolAreaRatio n) (Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuous_hypVolAreaRatio (by omega)).continuousOn
    (fun r _ ↦ (hasDerivAt_hypVolAreaRatio (by omega) r).hasDerivWithinAt)
    (fun r hr ↦ hypVolAreaRatioDeriv_pos hn (interior_subset hr))

theorem hypVolAreaRatio_lt_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypVolAreaRatio n r < 1 / ((n : ℝ) - 1) := by
  have hn_pos := cast_sub_one_pos hn
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [hn_pos]
  · refine (hypVolAreaRatio_lt_sinh_div_cosh hn hr_pos).trans ?_
    rw [div_lt_div_iff₀ (mul_pos hn_pos (Real.cosh_pos r)) hn_pos, one_mul]
    nlinarith [Real.sinh_lt_cosh r]

/-- Sharp rational upper bound $g_n(r) < \frac{\sinh r \cosh r}{(n - 1)\sinh^2 r + n}$. -/
theorem hypVolAreaRatio_lt_rational_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    hypVolAreaRatio n r <
      Real.sinh r * Real.cosh r / (((n : ℝ) - 1) * Real.sinh r ^ 2 + (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn1_pos := cast_sub_one_pos hn
  have hden_pos : ∀ s : ℝ, 0 < ((n : ℝ) - 1) * Real.sinh s ^ 2 + (n : ℝ) := fun s ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  refine upper_of_deriv_neg hn
    (fun x ↦ Real.sinh x * Real.cosh x / (((n : ℝ) - 1) * Real.sinh x ^ 2 + (n : ℝ)))
    (fun s ↦ -2 * Real.sinh s ^ (n - 1) * Real.sinh s ^ 2 /
      (((n : ℝ) - 1) * Real.sinh s ^ 2 + (n : ℝ)) ^ 2) hr (fun s _ ↦ ?_) (fun s hs ↦ ?_)
  · have hden_d : HasDerivAt (fun x ↦ ((n : ℝ) - 1) * Real.sinh x ^ 2 + (n : ℝ))
        (2 * ((n : ℝ) - 1) * Real.sinh s * Real.cosh s) s := by
      convert (((hasDerivAt_sinh_pow 2 s).const_mul ((n : ℝ) - 1)).add_const (n : ℝ)) using 1
      simp; ring
    rw [show (fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x - Real.sinh x ^ (n - 1) *
        (Real.sinh x * Real.cosh x / (((n : ℝ) - 1) * Real.sinh x ^ 2 + (n : ℝ)))) =
        fun x ↦ Real.sinh x ^ (n - 1) * hypVolAreaRatio n x -
          Real.sinh x ^ n * Real.cosh x / (((n : ℝ) - 1) * Real.sinh x ^ 2 + (n : ℝ)) from
      funext fun x ↦ by rw [← mul_div_assoc, ← mul_assoc, ← sinh_pow_succ_sub_one hn1 x]]
    convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n s).sub
      (((hasDerivAt_sinh_pow n s).mul (Real.hasDerivAt_cosh s)).div hden_d (hden_pos s).ne')
      using 1
    simp only [Pi.mul_apply]; field_simp [(hden_pos s).ne']
    rw [sinh_pow_succ_sub_one hn1 s]; ring_nf; rw [Real.cosh_sq s]; ring
  · have hs_pos : 0 < Real.sinh s ^ (n - 1) * Real.sinh s ^ 2 := mul_pos
      (pow_pos (Real.sinh_pos_iff.mpr hs.1) _) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hs.1))
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (hden_pos s))

theorem hypVolAreaRatio_le_rational_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypVolAreaRatio n r ≤
      Real.sinh r * Real.cosh r / (((n : ℝ) - 1) * Real.sinh r ^ 2 + (n : ℝ)) :=
  hr.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (hypVolAreaRatio_lt_rational_bound hn h).le

private lemma hypVolAreaRatioDeriv2_neg {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ((n : ℝ) - 1) * (hypVolAreaRatio n r / Real.sinh r ^ 2 -
      Real.cosh r * hypVolAreaRatioDeriv n r / Real.sinh r) < 0 := by
  have hs_pos := Real.sinh_pos_iff.mpr hr; have hn_pos := cast_sub_one_pos hn
  have hden_pos : 0 < ((n : ℝ) - 1) * Real.sinh r ^ 2 + (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hrat := (lt_div_iff₀ hden_pos).mp (hypVolAreaRatio_lt_rational_bound hn hr)
  rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne',
    show hypVolAreaRatio n r / Real.sinh r ^ 2 - Real.cosh r *
      (1 - ((n : ℝ) - 1) * Real.cosh r * hypVolAreaRatio n r / Real.sinh r) / Real.sinh r =
      (hypVolAreaRatio n r * (((n : ℝ) - 1) * Real.sinh r ^ 2 + (n : ℝ)) -
        Real.sinh r * Real.cosh r) / Real.sinh r ^ 2 by
      field_simp [hs_pos.ne']; ring_nf; rw [Real.cosh_sq r]; ring]
  exact mul_neg_of_pos_of_neg hn_pos
    (div_neg_of_neg_of_pos (sub_neg.mpr hrat) (sq_pos_of_pos hs_pos))

/-- Strict antitonicity of `hypVolAreaRatioDeriv n` and concavity of `hypVolAreaRatio n`. -/
theorem strictAntiOn_hypVolAreaRatioDeriv {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (hypVolAreaRatioDeriv n) (Ici 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_hypVolAreaRatioDeriv (by omega)).continuousOn
    (fun r hr ↦ (hasDerivAt_hypVolAreaRatioDeriv (by omega)
      (by rw [interior_Ici, mem_Ioi] at hr; exact hr.ne')).hasDerivWithinAt)
    (fun r hr ↦ hypVolAreaRatioDeriv2_neg hn (by rwa [interior_Ici, mem_Ioi] at hr))

theorem antitoneOn_hypVolAreaRatioDeriv {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (hypVolAreaRatioDeriv n) (Ici 0) :=
  (strictAntiOn_hypVolAreaRatioDeriv hn).antitoneOn

theorem concaveOn_hypVolAreaRatio {n : ℕ} (hn : 2 ≤ n) :
    ConcaveOn ℝ (Ici 0) (hypVolAreaRatio n) := by
  have hn1 : 1 ≤ n := by omega
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuous_hypVolAreaRatio hn1).continuousOn
    (fun r _ ↦ (hasDerivAt_hypVolAreaRatio hn1 r).differentiableAt.differentiableWithinAt)
    fun x hx y hy hxy ↦ ?_
  rw [(hasDerivAt_hypVolAreaRatio hn1 x).deriv, (hasDerivAt_hypVolAreaRatio hn1 y).deriv]
  exact antitoneOn_hypVolAreaRatioDeriv hn (interior_subset hx) (interior_subset hy) hxy

theorem hypVolAreaRatioDeriv_le_inv_nat {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypVolAreaRatioDeriv n r ≤ 1 / (n : ℝ) := by
  simpa only [hypVolAreaRatioDeriv_zero] using antitoneOn_hypVolAreaRatioDeriv hn le_rfl hr hr

theorem hypVolAreaRatioDeriv_lt_inv_nat {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    hypVolAreaRatioDeriv n r < 1 / (n : ℝ) := by
  simpa only [hypVolAreaRatioDeriv_zero] using
    strictAntiOn_hypVolAreaRatioDeriv hn le_rfl hr.le hr

private lemma tendsto_div_atTop_of_deriv {f f' g g' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ≥ 1, HasDerivAt f (f' x) x) (hg : ∀ x ≥ 1, HasDerivAt g (g' x) x)
    (hg_pos : ∀ x ≥ 1, 0 < g x) (hg'_pos : ∀ x ≥ 1, 0 < g' x)
    (hg_top : Tendsto g atTop atTop) (hlim : Tendsto (fun x ↦ f' x / g' x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε; obtain ⟨M, hM⟩ := hlim (ε / 2) (half_pos hε)
  let M₀ : ℝ := max M 1; have hM₀1 : 1 ≤ M₀ := le_max_right M 1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop hg_top :
    Tendsto (fun x ↦ (f M₀ - L * g M₀) / g x) atTop (𝓝 0)) (ε / 2) (half_pos hε)
  refine ⟨max M₀ N + 1, fun x hx ↦ ?_⟩
  have hx_gt : M₀ < x := lt_of_le_of_lt (le_max_left M₀ N) (by linarith)
  have hgx := hg_pos x (hM₀1.trans hx_gt.le)
  have hsub : 0 < g x - g M₀ := sub_pos.mpr
    (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc M₀ x)
      (fun t ht ↦ (hg t (hM₀1.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (hM₀1.trans (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht ↦ hg'_pos t (hM₀1.trans (interior_subset ht).1)) ⟨le_rfl, hx_gt.le⟩
      ⟨hx_gt.le, le_rfl⟩ hx_gt)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hx_gt
    (fun t ht ↦ (hf t (hM₀1.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t (hM₀1.trans ht.1.le)) g g'
    (fun t ht ↦ (hg t (hM₀1.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg t (hM₀1.trans ht.1.le))
  have hquot : (f x - f M₀) / (g x - g M₀) = f' c / g' c := by
    rw [div_eq_div_iff hsub.ne' (hg'_pos c (hM₀1.trans hc.1.le)).ne']; linarith
  have hc_dist : |f' c / g' c - L| < ε / 2 := by
    simpa [Real.dist_eq] using hM c ((le_max_left M 1).trans hc.1.le)
  have hN_dist : |(f M₀ - L * g M₀) / g x| < ε / 2 := by
    have h := hN x (le_trans (le_max_right M₀ N) (by linarith))
    rwa [Real.dist_eq, sub_zero] at h
  rw [Real.dist_eq, show f x / g x - L = ((g x - g M₀) / g x) *
      ((f x - f M₀) / (g x - g M₀) - L) + (f M₀ - L * g M₀) / g x by
    field_simp [hgx.ne', hsub.ne']; ring, hquot]
  have hfrac_le : (g x - g M₀) / g x ≤ 1 := (div_le_one hgx).mpr (by linarith [hg_pos M₀ hM₀1])
  calc |(g x - g M₀) / g x * (f' c / g' c - L) + (f M₀ - L * g M₀) / g x|
      ≤ (g x - g M₀) / g x * |f' c / g' c - L| + |(f M₀ - L * g M₀) / g x| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg hsub.le hgx.le)]
    _ ≤ 1 * |f' c / g' c - L| + |(f M₀ - L * g M₀) / g x| := by gcongr
    _ < ε / 2 + ε / 2 := by rw [one_mul]; linarith
    _ = ε := add_halves ε

/-- Asymptotic limits $\lim_{r \to \infty} g_n(r) = 1 / (n - 1)$ and
$\lim_{r \to \infty} g_n'(r) = 0$. -/
theorem tendsto_hypVolAreaRatio_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (hypVolAreaRatio n) atTop (𝓝 (1 / ((n : ℝ) - 1))) := by
  have hn_pos := cast_sub_one_pos hn
  have hlim : Tendsto (fun r ↦ Real.sinh r ^ (n - 1) /
      (((n - 1 : ℕ) : ℝ) * Real.sinh r ^ (n - 1 - 1) * Real.cosh r))
      atTop (𝓝 (1 / ((n : ℝ) - 1))) := by
    refine (Real.tendsto_tanh_atTop.div_const ((n : ℝ) - 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hs := (Real.sinh_pos_iff.mpr hr).ne'
    have hsp : Real.sinh r ^ (n - 1) = Real.sinh r ^ (n - 1 - 1) * Real.sinh r := by
      rw [← pow_succ, show n - 1 - 1 + 1 = n - 1 by omega]
    rw [Real.tanh_eq_sinh_div_cosh, cast_sub_one (by omega), hsp]
    field_simp [hs, (Real.cosh_pos r).ne', hn_pos.ne', pow_ne_zero (n - 1 - 1) hs]
  refine (tendsto_div_atTop_of_deriv (fun r _ ↦ hasDerivAt_integral_sinh_pow (n - 1) r)
    (fun r _ ↦ hasDerivAt_sinh_pow (n - 1) r)
    (fun r hr ↦ pow_pos (Real.sinh_pos_iff.mpr (by linarith)) _)
    (fun r hr ↦ by
      have := Real.sinh_pos_iff.mpr (by linarith : 0 < r); have := Real.cosh_pos r
      rw [cast_sub_one (by omega)]; positivity)
    ((tendsto_pow_atTop (by omega : n - 1 ≠ 0)).comp tendsto_sinh_atTop) hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (hypVolAreaRatio_of_ne_zero n hr.ne').symm

theorem tendsto_hypVolAreaRatioDeriv_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (hypVolAreaRatioDeriv n) atTop (𝓝 0) := by
  have hn_pos := cast_sub_one_pos hn
  have hlim :
      Tendsto (fun r ↦ 1 - ((n : ℝ) - 1) * (Real.cosh r / Real.sinh r) * hypVolAreaRatio n r)
        atTop (𝓝 (1 - ((n : ℝ) - 1) * 1 * (1 / ((n : ℝ) - 1)))) :=
    tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul tendsto_coth_atTop).mul (tendsto_hypVolAreaRatio_atTop hn))
  rw [show 1 - ((n : ℝ) - 1) * 1 * (1 / ((n : ℝ) - 1)) = 0 by field_simp [hn_pos.ne']; ring]
    at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne']; ring

/-- Higher-order limit $\lim_{r \to \infty} \sinh^2 r \, g_n'(r) = 1 / (n - 3)$ for `4 ≤ n`. -/
theorem tendsto_sinh_sq_mul_hypVolAreaRatioDeriv_atTop {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (fun r ↦ Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r) atTop
      (𝓝 (1 / ((n : ℝ) - 3))) := by
  have hn3_pos := cast_sub_three_pos hn; have hn1 : 1 ≤ n := by omega
  have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  let f : ℝ → ℝ := fun r ↦ Real.sinh r ^ n / Real.cosh r -
    ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)
  let f' : ℝ → ℝ := fun r ↦ Real.sinh r ^ (n - 1) / Real.cosh r ^ 2
  have hf_deriv : ∀ r ≥ 1, HasDerivAt f (f' r) r := fun r _ ↦ by
    convert ((hasDerivAt_sinh_pow n r).div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne').sub
      ((hasDerivAt_integral_sinh_pow (n - 1) r).const_mul ((n : ℝ) - 1)) using 1
    dsimp only [f']; field_simp [(Real.cosh_pos r).ne']
    rw [sinh_pow_succ_sub_one hn1 r, Real.cosh_sq r]; ring
  have hlim_ratio : Tendsto
      (fun r ↦ f' r / (((n - 3 : ℕ) : ℝ) * Real.sinh r ^ (n - 3 - 1) * Real.cosh r))
      atTop (𝓝 (1 / ((n : ℝ) - 3))) := by
    have htanh3 : Tendsto (fun r ↦ Real.tanh r ^ 3 / ((n : ℝ) - 3)) atTop
        (𝓝 (1 / ((n : ℝ) - 3))) := by
      simpa [one_pow] using (Real.tendsto_tanh_atTop.pow 3).div_const ((n : ℝ) - 3)
    refine htanh3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hs := (Real.sinh_pos_iff.mpr hr).ne'
    have hsp : Real.sinh r ^ (n - 1) = Real.sinh r ^ (n - 3 - 1) * Real.sinh r ^ 3 := by
      rw [← pow_add, show n - 3 - 1 + 3 = n - 1 by omega]
    dsimp only [f']; rw [Real.tanh_eq_sinh_div_cosh, hcast3, hsp]
    field_simp [hs, (Real.cosh_pos r).ne', hn3_pos.ne', pow_ne_zero (n - 3 - 1) hs]
  have hmul := tendsto_coth_atTop.mul (tendsto_div_atTop_of_deriv hf_deriv
    (fun r _ ↦ hasDerivAt_sinh_pow (n - 3) r)
    (fun r hr ↦ pow_pos (Real.sinh_pos_iff.mpr (by linarith)) _)
    (fun r hr ↦ by
      have := Real.sinh_pos_iff.mpr (by linarith : 0 < r); have := Real.cosh_pos r
      rw [hcast3]; positivity)
    ((tendsto_pow_atTop (by omega : n - 3 ≠ 0)).comp tendsto_sinh_atTop) hlim_ratio)
  rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs := (Real.sinh_pos_iff.mpr hr).ne'
  have hsp2 : Real.sinh r ^ (n - 1) = Real.sinh r ^ (n - 3) * Real.sinh r ^ 2 := by
    rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
  dsimp only [f]; rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne',
    ← sinh_pow_mul_hypVolAreaRatio n r]
  field_simp [hs, (Real.cosh_pos r).ne', pow_ne_zero (n - 3) hs]
  rw [sinh_pow_succ_sub_one hn1 r, hsp2]; ring

/-! ### Monotonicity of weighted volume-to-area ratios and scaled quotients -/

/-- Weighted ratio $\coth r \, g_n(r)$ for $r \neq 0$, extended continuously by $1 / n$ at `0`. -/
noncomputable def hypCothVolAreaRatio (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then 1 / (n : ℝ) else Real.cosh r * hypVolAreaRatio n r / Real.sinh r

theorem hypCothVolAreaRatio_def (n : ℕ) (r : ℝ) : hypCothVolAreaRatio n r =
    if r = 0 then 1 / (n : ℝ) else Real.cosh r * hypVolAreaRatio n r / Real.sinh r := rfl

@[simp, grind =] theorem hypCothVolAreaRatio_zero (n : ℕ) :
    hypCothVolAreaRatio n 0 = 1 / (n : ℝ) := by simp [hypCothVolAreaRatio_def]

theorem hypCothVolAreaRatio_of_ne_zero (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hypCothVolAreaRatio n r = Real.cosh r * hypVolAreaRatio n r / Real.sinh r := by
  rw [hypCothVolAreaRatio_def, ite_eq_right hr]

private lemma hypCothVolAreaRatio_eq_sub_deriv {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    hypCothVolAreaRatio n r = (1 - hypVolAreaRatioDeriv n r) / ((n : ℝ) - 1) := by
  have hn_pos := cast_sub_one_pos hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  by_cases hr : r = 0
  · subst hr; rw [hypCothVolAreaRatio_zero, hypVolAreaRatioDeriv_zero]
    field_simp [hn_pos.ne', hn0]
  · rw [hypCothVolAreaRatio_of_ne_zero n hr, hypVolAreaRatioDeriv_of_ne_zero n hr]
    field_simp [hn_pos.ne', Real.sinh_ne_zero.mpr hr]; ring

theorem strictMonoOn_hypCothVolAreaRatio {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (hypCothVolAreaRatio n) (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  rw [hypCothVolAreaRatio_eq_sub_deriv hn r₁, hypCothVolAreaRatio_eq_sub_deriv hn r₂]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left (strictAntiOn_hypVolAreaRatioDeriv hn hr₁ hr₂ hlt) 1) (cast_sub_one_pos hn)

theorem monotoneOn_hypCothVolAreaRatio {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (hypCothVolAreaRatio n) (Ici 0) :=
  (strictMonoOn_hypCothVolAreaRatio hn).monotoneOn

theorem inv_nat_le_hypCothVolAreaRatio {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    1 / (n : ℝ) ≤ hypCothVolAreaRatio n r := by
  simpa only [hypCothVolAreaRatio_zero] using monotoneOn_hypCothVolAreaRatio hn le_rfl hr hr

theorem hypCothVolAreaRatio_lt_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypCothVolAreaRatio n r < 1 / ((n : ℝ) - 1) := by
  rw [hypCothVolAreaRatio_eq_sub_deriv hn r]
  exact div_lt_div_of_pos_right (sub_lt_self 1 (hypVolAreaRatioDeriv_pos hn hr))
    (cast_sub_one_pos hn)

theorem hypCothVolAreaRatio_le_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypCothVolAreaRatio n r ≤ 1 / ((n : ℝ) - 1) :=
  (hypCothVolAreaRatio_lt_inv_sub_one hn hr).le

/-- Logarithmic-derivative ratio $\sinh r \cosh r \, g_n'(r) / g_n(r)$, with value `1` at `0`. -/
noncomputable def hypSinhCoshLogDerivRatio (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sinh r * Real.cosh r * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r

theorem hypSinhCoshLogDerivRatio_def (n : ℕ) (r : ℝ) : hypSinhCoshLogDerivRatio n r =
    if r = 0 then 1
    else Real.sinh r * Real.cosh r * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r := rfl

@[simp, grind =] theorem hypSinhCoshLogDerivRatio_zero (n : ℕ) :
    hypSinhCoshLogDerivRatio n 0 = 1 := by simp [hypSinhCoshLogDerivRatio_def]

theorem hypSinhCoshLogDerivRatio_of_ne_zero (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hypSinhCoshLogDerivRatio n r =
      Real.sinh r * Real.cosh r * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r := by
  rw [hypSinhCoshLogDerivRatio_def, ite_eq_right hr]

/-- Continuity of `hypSinhCoshLogDerivRatio n` on `[0, ∞)` for `2 ≤ n`. -/
theorem continuousOn_hypSinhCoshLogDerivRatio {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (hypSinhCoshLogDerivRatio n) (Ici 0) := fun r hr ↦ by
  have hn1 : 1 ≤ n := by omega
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto (hypSinhCoshLogDerivRatio n) (𝓝[>] 0) (𝓝 (hypSinhCoshLogDerivRatio n 0))
    rw [hypSinhCoshLogDerivRatio_zero]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcosh0 : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
      simpa [Real.cosh_zero] using
        (Real.continuous_cosh.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds)
    have hlim : Tendsto (fun x : ℝ ↦
        Real.cosh x * hypVolAreaRatioDeriv n x / (hypVolAreaRatio n x / Real.sinh x))
        (𝓝[>] 0) (𝓝 (1 * (1 / (n : ℝ)) / (1 / (n : ℝ)))) :=
      (hcosh0.mul (tendsto_hypVolAreaRatioDeriv_nhdsWithin_zero hn1)).div
        (tendsto_hypVolAreaRatio_div_sinh_nhdsWithin_zero hn1) (by positivity)
    rw [show 1 * (1 / (n : ℝ)) / (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne']] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hypSinhCoshLogDerivRatio_of_ne_zero n hx.ne']
    field_simp [(Real.sinh_pos_iff.mpr hx).ne', (hypVolAreaRatio_pos n hx).ne']
  · refine ((((Real.continuous_sinh.continuousAt.mul Real.continuous_cosh.continuousAt).mul
      (continuous_hypVolAreaRatioDeriv hn1).continuousAt).div
        (continuous_hypVolAreaRatio hn1).continuousAt (hypVolAreaRatio_pos n hr_pos).ne').congr
          ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds hr_pos.ne'] with x hx
    exact (hypSinhCoshLogDerivRatio_of_ne_zero n hx).symm

/-! ### Explicit low-dimensional closed forms (`n = 1, 2, 3, 4`) -/

/-- Closed forms in dimensions `n = 1` and `n = 2`. -/
theorem hypVolAreaRatio_one (r : ℝ) : hypVolAreaRatio 1 r = r := by
  by_cases hr : r = 0 <;> simp [hr, hypVolAreaRatio_of_ne_zero]

theorem tendsto_hypVolAreaRatio_one_atTop : Tendsto (hypVolAreaRatio 1) atTop atTop := by
  rw [show hypVolAreaRatio 1 = id from funext hypVolAreaRatio_one]; exact tendsto_id

theorem hypVolAreaRatio_two {r : ℝ} (hr : r ≠ 0) :
    hypVolAreaRatio 2 r = (Real.cosh r - 1) / Real.sinh r := by
  rw [hypVolAreaRatio_of_ne_zero 2 hr]; simp only [Nat.reduceSub, pow_one]
  simpa [Real.cosh_zero] using congrArg (· / Real.sinh r)
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.cosh) (f' := Real.sinh)
      (fun t _ ↦ Real.hasDerivAt_cosh t) (Real.continuous_sinh.intervalIntegrable 0 r))

theorem hypVolAreaRatio_two_eq_tanh_half (r : ℝ) : hypVolAreaRatio 2 r = Real.tanh (r / 2) := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hypVolAreaRatio_two hr, Real.tanh_eq_sinh_div_cosh]
    have h2s := Real.sinh_two_mul (r / 2); have h2c := Real.cosh_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2s h2c; rw [h2s, h2c]
    field_simp [Real.sinh_ne_zero.mpr (div_ne_zero hr two_ne_zero), (Real.cosh_pos _).ne']
    ring_nf; rw [Real.cosh_sq (r * (1 / 2))]; ring

theorem hypVolAreaRatioDeriv_two {r : ℝ} (hr : r ≠ 0) :
    hypVolAreaRatioDeriv 2 r = (Real.cosh r - 1) / Real.sinh r ^ 2 := by
  rw [hypVolAreaRatioDeriv_of_ne_zero 2 hr, hypVolAreaRatio_two hr]
  norm_num; field_simp [Real.sinh_ne_zero.mpr hr]; ring_nf; rw [Real.cosh_sq r]; ring

/-- Closed forms in dimensions `n = 3` and `n = 4`. -/
theorem hypVolAreaRatio_three {r : ℝ} (hr : r ≠ 0) :
    hypVolAreaRatio 3 r = (Real.sinh r * Real.cosh r - r) / (2 * Real.sinh r ^ 2) := by
  rw [hypVolAreaRatio_of_ne_zero 3 hr]
  have hint : ∫ t in (0 : ℝ)..r, Real.sinh t ^ 2 = (Real.sinh r * Real.cosh r - r) / 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun x ↦ (Real.sinh x * Real.cosh x - x) / 2) (Real.sinh t ^ 2) t :=
      fun t _ ↦ by
        have h0 : HasDerivAt (fun x ↦ Real.sinh x * Real.cosh x - x)
            (Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1) t :=
          ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub (hasDerivAt_id t)
        convert h0.div_const 2 using 1; rw [← sq, ← sq, Real.cosh_sq t]; ring
    simpa [Real.sinh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sinh.pow 2).intervalIntegrable 0 r)
  simp only [Nat.reduceSub, hint, div_div, mul_comm (2 : ℝ)]

theorem hypVolAreaRatioDeriv_three {r : ℝ} (hr : r ≠ 0) :
    hypVolAreaRatioDeriv 3 r = (r * Real.cosh r - Real.sinh r) / Real.sinh r ^ 3 := by
  rw [hypVolAreaRatioDeriv_of_ne_zero 3 hr, hypVolAreaRatio_three hr]
  norm_num; field_simp [Real.sinh_ne_zero.mpr hr]; ring_nf; rw [Real.cosh_sq r]; ring

theorem hypVolAreaRatio_four (r : ℝ) :
    hypVolAreaRatio 4 r = Real.sinh r * (Real.cosh r + 2) / (3 * (Real.cosh r + 1) ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [hypVolAreaRatio_of_ne_zero 4 hr]
    have hint : ∫ t in (0 : ℝ)..r, Real.sinh t ^ 3 =
        (Real.cosh r - 1) ^ 2 * (Real.cosh r + 2) / 3 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt
          (fun x ↦ (Real.cosh x - 1) ^ 2 * (Real.cosh x + 2) / 3) (Real.sinh t ^ 3) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun x ↦ (Real.cosh x - 1) ^ 2)
              (2 * (Real.cosh t - 1) * Real.sinh t) t := by
            convert ((Real.hasDerivAt_cosh t).sub_const 1).pow 2 using 1; simp
          convert (h1.mul ((Real.hasDerivAt_cosh t).add_const 2)).div_const 3 using 1
          rw [show Real.sinh t ^ 3 = Real.sinh t ^ 2 * Real.sinh t by ring,
            show Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 by rw [Real.cosh_sq t]; ring]; ring
      simpa [Real.cosh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_sinh.pow 3).intervalIntegrable 0 r)
    simp only [Nat.reduceSub, hint]
    field_simp [Real.sinh_ne_zero.mpr hr, (by linarith [Real.cosh_pos r] : Real.cosh r + 1 ≠ 0)]
    rw [show Real.sinh r ^ 4 = (Real.sinh r ^ 2) ^ 2 by ring,
      show Real.sinh r ^ 2 = Real.cosh r ^ 2 - 1 by rw [Real.cosh_sq r]; ring]; ring

theorem hypVolAreaRatioDeriv_four (r : ℝ) :
    hypVolAreaRatioDeriv 4 r = 1 / (Real.cosh r + 1) ^ 2 := by
  by_cases hr : r = 0
  · subst hr; rw [hypVolAreaRatioDeriv_zero, Real.cosh_zero]; norm_num
  · rw [hypVolAreaRatioDeriv_of_ne_zero 4 hr, hypVolAreaRatio_four r]
    norm_num; field_simp [Real.sinh_ne_zero.mpr hr,
      (by linarith [Real.cosh_pos r] : Real.cosh r + 1 ≠ 0)]; ring

/-! ### Monotonicity and asymptotics of `hypSinhCoshLogDerivRatio` and scaled quotients -/

/-- Closed form in dimension `n = 2`: $\sinh r \cosh r \, g_2'(r) / g_2(r) = \cosh r$. -/
theorem hypSinhCoshLogDerivRatio_two {r : ℝ} (hr : 0 ≤ r) :
    hypSinhCoshLogDerivRatio 2 r = Real.cosh r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [hypSinhCoshLogDerivRatio_of_ne_zero 2 hr_pos.ne', hypVolAreaRatio_two hr_pos.ne',
      hypVolAreaRatioDeriv_two hr_pos.ne']
    field_simp [(Real.sinh_pos_iff.mpr hr_pos).ne',
      sub_ne_zero.mpr (Real.one_lt_cosh.mpr hr_pos.ne').ne']

private noncomputable def radQ (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 4 +
    2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) * Real.sinh s ^ 2 + (n : ℝ) ^ 2

private lemma radQ_pos {n : ℕ} (hn : 3 ≤ n) (s : ℝ) : 0 < radQ n s := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : (0 : ℝ) < (n : ℝ) ^ 2 - 3 * (n : ℝ) + 4 := by nlinarith
  dsimp only [radQ]; positivity

private lemma radical_strict_lower_bound {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    2 * Real.sinh r * Real.cosh r /
        (((n : ℝ) + 1) * Real.sinh r ^ 2 + (n : ℝ) + Real.sqrt (radQ n r)) <
      hypVolAreaRatio n r := by
  have hn1 : 1 ≤ n := by omega
  have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
  let A : ℝ → ℝ := fun s ↦ Real.sqrt (radQ n s)
  have hA_pos : ∀ s : ℝ, 0 < A s := fun s ↦ Real.sqrt_pos.mpr (radQ_pos hn s)
  let B : ℝ → ℝ := fun s ↦ ((n : ℝ) + 1) * Real.sinh s ^ 2 + (n : ℝ) + A s
  have hB_pos : ∀ s : ℝ, 0 < B s := fun s ↦ by dsimp only [B]; have := hA_pos s; positivity
  let φ : ℝ → ℝ := fun s ↦
    Real.sinh s ^ (n - 1) * hypVolAreaRatio n s - 2 * Real.sinh s ^ n * Real.cosh s / B s
  have hderiv : ∀ s ∈ Icc 0 r, HasDerivAt φ
      (4 * Real.sinh s ^ (n - 1) * Real.sinh s ^ 2 * Real.cosh s ^ 2 *
        (((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 2 + ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) -
          ((n : ℝ) - 3) * A s) / (A s * B s ^ 2)) s := fun s _ ↦ by
    have hQ_d : HasDerivAt (radQ n) ((4 * ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 3 +
        4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) * Real.sinh s) * Real.cosh s) s := by
      change HasDerivAt (fun x ↦ ((n : ℝ) - 3) ^ 2 * Real.sinh x ^ 4 +
          2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) * Real.sinh x ^ 2 + (n : ℝ) ^ 2) _ s
      convert (((hasDerivAt_sinh_pow 4 s).const_mul (((n : ℝ) - 3) ^ 2)).add
        ((hasDerivAt_sinh_pow 2 s).const_mul (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4)))).add_const
        ((n : ℝ) ^ 2) using 1; norm_num; ring
    have hA_d : HasDerivAt A ((2 * ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 3 +
        2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) * Real.sinh s) * Real.cosh s / A s) s := by
      have hs_eq : Real.sqrt (radQ n s) = A s := rfl
      convert HasDerivAt.sqrt hQ_d (radQ_pos hn s).ne' using 1
      rw [hs_eq]; field_simp [(hA_pos s).ne']; ring
    have hB_d : HasDerivAt B (2 * ((n : ℝ) + 1) * Real.sinh s * Real.cosh s +
        (2 * ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 3 +
          2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) * Real.sinh s) * Real.cosh s / A s) s := by
      convert (((hasDerivAt_sinh_pow 2 s).const_mul ((n : ℝ) + 1)).add_const (n : ℝ)).add hA_d
        using 1; norm_num; ring
    have hnum_d : HasDerivAt (fun x ↦ 2 * Real.sinh x ^ n * Real.cosh x)
        (2 * (((n : ℝ) * Real.sinh s ^ (n - 1) * Real.cosh s) * Real.cosh s +
          Real.sinh s ^ n * Real.sinh s)) s := by
      convert ((hasDerivAt_sinh_pow n s).const_mul 2).mul (Real.hasDerivAt_cosh s) using 1; ring
    convert (hasDerivAt_sinh_pow_mul_hypVolAreaRatio n s).sub
      (hnum_d.div hB_d (hB_pos s).ne') using 1
    have hAsq : A s ^ 2 = radQ n s := Real.sq_sqrt (radQ_pos hn s).le
    have hA3 : A s ^ 3 = A s * radQ n s := by rw [pow_succ', hAsq]
    field_simp [(hA_pos s).ne', (hB_pos s).ne']; rw [sinh_pow_succ_sub_one hn1 s]
    dsimp only [B]; ring_nf; rw [hAsq, hA3]; dsimp only [radQ]; ring_nf; rw [Real.cosh_sq s]; ring
  have hstrict : StrictMonoOn φ (Icc 0 r) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 r)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; have hst := Real.sinh_pos_iff.mpr hs.1
        have hdiff_pos : 0 < ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 2 +
            ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) - ((n : ℝ) - 3) * A s := by
          have hlhs : 0 < ((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 2 +
              ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) := by nlinarith
          have hsq : (((n : ℝ) - 3) * A s) ^ 2 < (((n : ℝ) - 3) ^ 2 * Real.sinh s ^ 2 +
              ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (radQ_pos hn s).le]; dsimp only [radQ]
            nlinarith [show ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) ^ 2 -
              ((n : ℝ) - 3) ^ 2 * (n : ℝ) ^ 2 = 8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) by ring]
          have hlt := abs_lt_of_sq_lt_sq hsq hlhs.le
          rw [abs_of_nonneg (mul_nonneg hn3 (hA_pos s).le)] at hlt; linarith
        exact div_pos (by positivity) (mul_pos (hA_pos s) (sq_pos_of_pos (hB_pos s))))
  have hφ0 : φ 0 = 0 := by simp [φ, zero_pow (by omega : n ≠ 0)]
  have hmul : Real.sinh r ^ (n - 1) * (2 * Real.sinh r * Real.cosh r / B r) <
      Real.sinh r ^ (n - 1) * hypVolAreaRatio n r := by
    rw [← mul_div_assoc, show Real.sinh r ^ (n - 1) * (2 * Real.sinh r * Real.cosh r) =
      2 * Real.sinh r ^ n * Real.cosh r by rw [sinh_pow_succ_sub_one hn1 r]; ring]
    exact sub_pos.mp (hφ0 ▸ hstrict ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr)
  exact lt_of_mul_lt_mul_left hmul (pow_pos (Real.sinh_pos_iff.mpr hr) _).le

private lemma hypSinhCoshLogDerivRatio_deriv_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hypSinhCoshLogDerivRatio n)
      (((((n : ℝ) + 1) * Real.sinh r ^ 2 + (n : ℝ)) * hypVolAreaRatio n r -
          Real.sinh r * Real.cosh r) / hypVolAreaRatio n r ^ 2 -
        2 * ((n : ℝ) - 1) * Real.sinh r * Real.cosh r) r ∧
      0 < ((((n : ℝ) + 1) * Real.sinh r ^ 2 + (n : ℝ)) * hypVolAreaRatio n r -
          Real.sinh r * Real.cosh r) / hypVolAreaRatio n r ^ 2 -
        2 * ((n : ℝ) - 1) * Real.sinh r * Real.cosh r := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hs_pos := Real.sinh_pos_iff.mpr hr; have hc_pos := Real.cosh_pos r
  have hg_pos := hypVolAreaRatio_pos n hr
  have hderiv : HasDerivAt (hypSinhCoshLogDerivRatio n)
      (((((n : ℝ) + 1) * Real.sinh r ^ 2 + (n : ℝ)) * hypVolAreaRatio n r -
          Real.sinh r * Real.cosh r) / hypVolAreaRatio n r ^ 2 -
        2 * ((n : ℝ) - 1) * Real.sinh r * Real.cosh r) r := by
    have h2 : HasDerivAt (fun x ↦ ((n : ℝ) - 1) * (Real.sinh x ^ 2 + 1))
        (2 * ((n : ℝ) - 1) * Real.sinh r * Real.cosh r) r := by
      convert (((hasDerivAt_sinh_pow 2 r).add_const 1).const_mul ((n : ℝ) - 1)) using 1
      norm_num; ring
    have hsub : HasDerivAt
        (fun x ↦ Real.sinh x * Real.cosh x / hypVolAreaRatio n x -
          ((n : ℝ) - 1) * (Real.sinh x ^ 2 + 1))
        (((((n : ℝ) + 1) * Real.sinh r ^ 2 + (n : ℝ)) * hypVolAreaRatio n r -
            Real.sinh r * Real.cosh r) / hypVolAreaRatio n r ^ 2 -
          2 * ((n : ℝ) - 1) * Real.sinh r * Real.cosh r) r := by
      convert (((Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_cosh r)).div
        (hasDerivAt_hypVolAreaRatio hn1 r) hg_pos.ne').sub h2 using 1
      rw [hypVolAreaRatioDeriv_of_ne_zero n hr.ne']; simp only [Pi.mul_apply]
      field_simp [hs_pos.ne', hg_pos.ne']; ring_nf; rw [Real.cosh_sq r]; ring
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with x hx
    rw [hypSinhCoshLogDerivRatio_of_ne_zero n hx, hypVolAreaRatioDeriv_of_ne_zero n hx]
    have hgx : hypVolAreaRatio n x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have := hypVolAreaRatio_pos n (neg_pos.mpr hlt)
        rw [hypVolAreaRatio_neg] at this; linarith
      · exact (hypVolAreaRatio_pos n hgt).ne'
    field_simp [Real.sinh_ne_zero.mpr hx, hgx]; ring_nf; rw [Real.cosh_sq x]; ring
  refine ⟨hderiv, ?_⟩
  rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hg_pos)]
  set s := Real.sinh r; set c := Real.cosh r; set g := hypVolAreaRatio n r
  set K : ℝ := ((n : ℝ) + 1) * s ^ 2 + (n : ℝ); set A : ℝ := Real.sqrt (radQ n r)
  have hAsq : A ^ 2 = radQ n r := Real.sq_sqrt (radQ_pos hn r).le
  have hKA_diff : K ^ 2 - A ^ 2 = 8 * ((n : ℝ) - 1) * s ^ 2 * c ^ 2 := by
    dsimp only [K, radQ] at hAsq ⊢; rw [hAsq, Real.cosh_sq r]; ring
  have hKA_pos : 0 < K + A := by
    have := Real.sqrt_pos.mpr (radQ_pos hn r); dsimp only [K]; positivity
  have hn1_pos := cast_sub_one_pos hn2
  have hroot_lo : (K - A) / (4 * ((n : ℝ) - 1) * s * c) < g := by
    rw [show (K - A) / (4 * ((n : ℝ) - 1) * s * c) = 2 * s * c / (K + A) by
      rw [div_eq_div_iff (by positivity) hKA_pos.ne']; linear_combination hKA_diff]
    exact radical_strict_lower_bound hn hr
  have hroot_hi : g < (K + A) / (4 * ((n : ℝ) - 1) * s * c) := by
    have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hmid : s / (((n : ℝ) - 1) * c) < K / (4 * ((n : ℝ) - 1) * s * c) := by
      rw [show s / (((n : ℝ) - 1) * c) = 4 * s ^ 2 / (4 * ((n : ℝ) - 1) * s * c) by
        field_simp [hs_pos.ne', hc_pos.ne', hn1_pos.ne']]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      dsimp only [K]; nlinarith [sq_pos_of_pos hs_pos]
    exact ((hypVolAreaRatio_lt_sinh_div_cosh hn2 hr).trans hmid).trans
      (div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr (radQ_pos hn r)]) (by positivity))
  have hfact : K * g - s * c - 2 * ((n : ℝ) - 1) * s * c * g ^ 2 =
      2 * ((n : ℝ) - 1) * s * c * (g - (K - A) / (4 * ((n : ℝ) - 1) * s * c)) *
        ((K + A) / (4 * ((n : ℝ) - 1) * s * c) - g) := by
    set u := 4 * ((n : ℝ) - 1) * s * c * g
    calc K * g - s * c - 2 * ((n : ℝ) - 1) * s * c * g ^ 2
        = (-u ^ 2 + 2 * K * u - 8 * ((n : ℝ) - 1) * s ^ 2 * c ^ 2) /
            (8 * ((n : ℝ) - 1) * s * c) := by
          dsimp only [u]; field_simp [hn1_pos.ne', hs_pos.ne', hc_pos.ne']; ring
      _ = (u - (K - A)) * ((K + A) - u) / (8 * ((n : ℝ) - 1) * s * c) := by
          rw [← hKA_diff]; ring
      _ = 2 * ((n : ℝ) - 1) * s * c * (g - (K - A) / (4 * ((n : ℝ) - 1) * s * c)) *
            ((K + A) / (4 * ((n : ℝ) - 1) * s * c) - g) := by
          dsimp only [u]; field_simp [hn1_pos.ne', hs_pos.ne', hc_pos.ne']; ring
  have hpos_prod : 0 < 2 * ((n : ℝ) - 1) * s * c *
      (g - (K - A) / (4 * ((n : ℝ) - 1) * s * c)) *
      ((K + A) / (4 * ((n : ℝ) - 1) * s * c) - g) := by
    have := sub_pos.mpr hroot_lo; have := sub_pos.mpr hroot_hi; positivity
  linarith

/-- Strict monotonicity, bounds, and asymptotics of `hypSinhCoshLogDerivRatio n`. -/
theorem strictMonoOn_hypSinhCoshLogDerivRatio {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (hypSinhCoshLogDerivRatio n) (Ici 0) := by
  rcases hn.eq_or_lt with rfl | hn3
  · intro r₁ hr₁ r₂ hr₂ hlt
    rw [hypSinhCoshLogDerivRatio_two hr₁, hypSinhCoshLogDerivRatio_two hr₂]
    exact Real.cosh_strictMonoOn hr₁ hr₂ hlt
  · exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (continuousOn_hypSinhCoshLogDerivRatio hn)
      (fun r hr ↦ (hypSinhCoshLogDerivRatio_deriv_pos hn3
        (by rwa [interior_Ici, mem_Ioi] at hr)).1.hasDerivWithinAt)
      (fun r hr ↦ (hypSinhCoshLogDerivRatio_deriv_pos hn3
        (by rwa [interior_Ici, mem_Ioi] at hr)).2)

theorem monotoneOn_hypSinhCoshLogDerivRatio {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (hypSinhCoshLogDerivRatio n) (Ici 0) :=
  (strictMonoOn_hypSinhCoshLogDerivRatio hn).monotoneOn

theorem one_le_hypSinhCoshLogDerivRatio {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ hypSinhCoshLogDerivRatio n r := by
  simpa only [hypSinhCoshLogDerivRatio_zero] using
    monotoneOn_hypSinhCoshLogDerivRatio hn le_rfl hr hr

theorem tendsto_hypSinhCoshLogDerivRatio_atTop_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (hypSinhCoshLogDerivRatio n) atTop (𝓝 (((n : ℝ) - 1) / ((n : ℝ) - 3))) := by
  have hn1_pos := cast_sub_one_pos (by omega : 2 ≤ n); have hn3_pos := cast_sub_three_pos hn
  have hlim : Tendsto
      (fun r ↦ (Real.cosh r / Real.sinh r) *
        (Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r) / hypVolAreaRatio n r)
      atTop (𝓝 (1 * (1 / ((n : ℝ) - 3)) / (1 / ((n : ℝ) - 1)))) :=
    (tendsto_coth_atTop.mul (tendsto_sinh_sq_mul_hypVolAreaRatioDeriv_atTop hn)).div
      (tendsto_hypVolAreaRatio_atTop (by omega)) (by positivity)
  rw [show 1 * (1 / ((n : ℝ) - 3)) / (1 / ((n : ℝ) - 1)) = ((n : ℝ) - 1) / ((n : ℝ) - 3) by
    field_simp [hn1_pos.ne', hn3_pos.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hypSinhCoshLogDerivRatio_of_ne_zero n hr.ne']; field_simp [(Real.sinh_pos_iff.mpr hr).ne']

theorem hypSinhCoshLogDerivRatio_lt {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypSinhCoshLogDerivRatio n r < ((n : ℝ) - 1) / ((n : ℝ) - 3) := by
  have hmono := strictMonoOn_hypSinhCoshLogDerivRatio (by omega : 2 ≤ n)
  have hle : hypSinhCoshLogDerivRatio n (r + 1) ≤ ((n : ℝ) - 1) / ((n : ℝ) - 3) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_hypSinhCoshLogDerivRatio_atTop_of_ge_four hn)
      (by filter_upwards [eventually_ge_atTop (r + 1)] with t ht
          exact hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ht)
  exact (hmono hr (mem_Ici.mpr (by linarith)) (by linarith)).trans_le hle

theorem hypSinhCoshLogDerivRatio_le {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    hypSinhCoshLogDerivRatio n r ≤ ((n : ℝ) - 1) / ((n : ℝ) - 3) :=
  (hypSinhCoshLogDerivRatio_lt hn hr).le

theorem tendsto_hypSinhCoshLogDerivRatio_three_atTop :
    Tendsto (hypSinhCoshLogDerivRatio 3) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-2) (tendsto_id.const_mul_atTop two_pos))
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr_pos : 0 < r := by linarith
  have hs_pos := Real.sinh_pos_iff.mpr hr_pos; have hc_pos := Real.cosh_pos r
  have hnum_pos : 0 < Real.sinh r * Real.cosh r - r := by
    have h := hypVolAreaRatio_pos 3 hr_pos; rw [hypVolAreaRatio_three hr_pos.ne'] at h
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  rw [hypSinhCoshLogDerivRatio_of_ne_zero 3 hr_pos.ne', hypVolAreaRatio_three hr_pos.ne',
    hypVolAreaRatioDeriv_three hr_pos.ne', show Real.sinh r * Real.cosh r *
      ((r * Real.cosh r - Real.sinh r) / Real.sinh r ^ 3) /
      ((Real.sinh r * Real.cosh r - r) / (2 * Real.sinh r ^ 2)) =
      2 * Real.cosh r * (r * Real.cosh r - Real.sinh r) / (Real.sinh r * Real.cosh r - r) by
      field_simp [hs_pos.ne', hnum_pos.ne'], le_div_iff₀ hnum_pos]
  dsimp only [id]; have hsc := Real.sinh_lt_cosh r
  have hnum2 : 0 ≤ (r - 1) * Real.cosh r - Real.sinh r := by nlinarith
  nlinarith [Real.one_le_cosh r]

/-- Monotonicity of scaled sphere-area quotients $|S(r)|^\alpha g_n'(r) / g_n(r)$ on `(0, ∞)`. -/
theorem strictMonoOn_sinh_sq_mul_deriv_div_ratio {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun r ↦ Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r)
      (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  have hrew : ∀ r > 0, Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r =
      hypSinhCoshLogDerivRatio n r * Real.tanh r := fun r hr ↦ by
    rw [hypSinhCoshLogDerivRatio_of_ne_zero n hr.ne', Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos r).ne', (hypVolAreaRatio_pos n hr).ne']
  dsimp only; rw [hrew r₁ hr₁, hrew r₂ hr₂]
  exact mul_lt_mul'' (strictMonoOn_hypSinhCoshLogDerivRatio hn hr₁.le hr₂.le hlt)
    (Real.tanh_strictMono hlt) (zero_le_one.trans (one_le_hypSinhCoshLogDerivRatio hn hr₁.le))
    (Real.tanh_nonneg hr₁.le)

theorem strictMonoOn_hypSphereArea_rpow_mul_deriv_div {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun r ↦ hypSphereArea n r ^ (2 / ((n : ℝ) - 1)) *
      (hypVolAreaRatioDeriv n r / hypVolAreaRatio n r)) (Ioi 0) := by
  have hn1_pos := cast_sub_one_pos hn
  have hrew : ∀ r > 0, hypSphereArea n r ^ (2 / ((n : ℝ) - 1)) *
      (hypVolAreaRatioDeriv n r / hypVolAreaRatio n r) =
      unitSphereArea (n - 1) ^ (2 / ((n : ℝ) - 1)) *
        (Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r) := fun r hr ↦ by
    rw [hypSphereArea_def, Real.mul_rpow (unitSphereArea_pos (n - 1)).le
      (pow_nonneg (Real.sinh_pos_iff.mpr hr).le _), ← Real.rpow_natCast (Real.sinh r) (n - 1),
      ← Real.rpow_mul (Real.sinh_pos_iff.mpr hr).le, cast_sub_one (by omega),
      mul_div_cancel₀ 2 hn1_pos.ne', Real.rpow_two]; ring
  intro r₁ hr₁ r₂ hr₂ hlt; dsimp only; rw [hrew r₁ hr₁, hrew r₂ hr₂]
  exact mul_lt_mul_of_pos_left (strictMonoOn_sinh_sq_mul_deriv_div_ratio hn hr₁ hr₂ hlt)
    (Real.rpow_pos_of_pos (unitSphereArea_pos (n - 1)) _)

theorem hypSphereArea_mul_deriv_div_two {r : ℝ} (hr : 0 < r) :
    hypSphereArea 2 r * (hypVolAreaRatioDeriv 2 r / hypVolAreaRatio 2 r) = unitSphereArea 1 := by
  rw [hypSphereArea_def, hypVolAreaRatio_two hr.ne', hypVolAreaRatioDeriv_two hr.ne']
  simp only [Nat.reduceSub, pow_one]
  field_simp [(Real.sinh_pos_iff.mpr hr).ne', sub_ne_zero.mpr (Real.one_lt_cosh.mpr hr.ne').ne']

theorem strictMonoOn_hypSphereArea_mul_deriv_div {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn
      (fun r ↦ hypSphereArea n r * (hypVolAreaRatioDeriv n r / hypVolAreaRatio n r)) (Ioi 0) :=
  fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hrew : ∀ r > 0, hypSphereArea n r * (hypVolAreaRatioDeriv n r / hypVolAreaRatio n r) =
        unitSphereArea (n - 1) * (Real.sinh r ^ (n - 3) *
          (Real.sinh r ^ 2 * hypVolAreaRatioDeriv n r / hypVolAreaRatio n r)) := fun r _ ↦ by
      have hsp : Real.sinh r ^ (n - 1) = Real.sinh r ^ (n - 3) * Real.sinh r ^ 2 := by
        rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
      rw [hypSphereArea_def, hsp]; ring
    dsimp only; rw [hrew r₁ hr₁, hrew r₂ hr₂]
    refine mul_lt_mul_of_pos_left ?_ (unitSphereArea_pos (n - 1))
    have hq_pos : 0 < Real.sinh r₁ ^ 2 * hypVolAreaRatioDeriv n r₁ / hypVolAreaRatio n r₁ :=
      div_pos (mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr hr₁))
        (hypVolAreaRatioDeriv_pos (by omega) hr₁.le)) (hypVolAreaRatio_pos n hr₁)
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ (Real.sinh_pos_iff.mpr hr₁).le (Real.sinh_strictMono hlt).le _)
      (strictMonoOn_sinh_sq_mul_deriv_div_ratio (by omega) hr₁ hr₂ hlt)
      hq_pos.le (pow_pos (Real.sinh_pos_iff.mpr hr₂) (n - 3))

theorem monotoneOn_hypSphereArea_mul_deriv_div {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn
      (fun r ↦ hypSphereArea n r * (hypVolAreaRatioDeriv n r / hypVolAreaRatio n r)) (Ioi 0) := by
  rcases hn.eq_or_lt with rfl | hn3
  · intro r₁ hr₁ r₂ hr₂ _
    dsimp only; rw [hypSphereArea_mul_deriv_div_two hr₁, hypSphereArea_mul_deriv_div_two hr₂]
  · exact (strictMonoOn_hypSphereArea_mul_deriv_div hn3).monotoneOn

end TauCeti.Hyperbolic
end
