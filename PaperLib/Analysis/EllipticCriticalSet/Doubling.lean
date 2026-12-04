module

public import PaperLib.Analysis.EllipticCriticalSet.Basic
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalized Ball Oscillation Doubling and Quantitative Unique Continuation

This module develops scale-normalized and contained-subball $L^2$-oscillation doubling predicates
on Euclidean space and proves quantitative unique continuation from oscillation doubling alone:

1. **Normalized ball and contained-subball $L^2$-oscillation doubling**:
   `HasNormalizedBallL2DoublingOn`, `HasSubballL2DoublingOn`, and the totalized-value-safe
   frequency conversion `doublingFreqOfConst`.
2. **Ball-average equivalence, affine rescaling, and non-vacuity witnesses**:
   Euclidean ball volume doubling `volume_real_ball_two_mul`, ball-average characterizations
   `setAverage_ball_two_mul_sub_sq_le_iff` and `hasNormalizedBallL2DoublingOn_iff_setAverage`,
   frequency/domain monotonicity, affine rescaling `setIntegral_ball_comp_add_smul` and
   `hasNormalizedBallL2DoublingOn_comp_add_smul_iff`, subball-to-normalized conversion
   `HasSubballL2DoublingOn.hasNormalizedBallL2DoublingOn`, affine positive witnesses, and
   radial-hinge counterexamples.
3. **Unique-continuation propagation of constancy and oscillation positivity**:
   dyadic constancy propagation `eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero`, non-constancy
   equivalence `exists_ne_on_ball_two_mul_iff_four_mul_of_hasNormalizedBallL2DoublingOn`, strict
   oscillation positivity `setIntegral_ball_sub_sq_pos_of_hasNormalizedBallL2DoublingOn`, and
   derivative non-constancy `exists_ne_on_ball_iff_exists_fderiv_ne_zero` on real normed spaces.

## Main declarations

- `HasNormalizedBallL2DoublingOn`, `HasSubballL2DoublingOn`, `doublingFreqOfConst`.
- `volume_real_ball_two_mul`, `setAverage_ball_two_mul_sub_sq_le_iff`,
  `hasNormalizedBallL2DoublingOn_iff_setAverage`, `setIntegral_ball_comp_add_smul`,
  `hasNormalizedBallL2DoublingOn_comp_add_smul_iff`.
- `doublingFreqOfConst_nonneg`, `doublingFreqOfConst_eq_zero_iff`,
  `four_rpow_doublingFreqOfConst`, `le_two_rpow_add_two_mul_doublingFreqOfConst`,
  `HasSubballL2DoublingOn.hasNormalizedBallL2DoublingOn`.
- `hasNormalizedBallL2DoublingOn_inner_add_const`, `hasSubballL2DoublingOn_inner_add_const`,
  `exists_nontrivial_hasSubballL2DoublingOn`, `not_hasNormalizedBallL2DoublingOn_radial_hinge`,
  `not_hasSubballL2DoublingOn_radial_hinge`.
- `eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero`,
  `exists_ne_on_ball_two_mul_iff_four_mul_of_hasNormalizedBallL2DoublingOn`,
  `setIntegral_ball_sub_sq_pos_of_hasNormalizedBallL2DoublingOn`,
  `exists_ne_on_ball_iff_exists_fderiv_ne_zero`.
-/

@[expose] public section

section NormalizedAndSubballDoubling

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Normalized $L^2$-oscillation doubling bound at $(x_0, r_0)$ with frequency parameter $N_0$:
$r_0 > 0$, $N_0 \ge 0$, and for every center $x \in B_{2 r_0}(x_0)$ and radius $r \in (0, r_0)$,
$\int_{B_{2 r}(x)} (u(y) - u(x))^2 \, dy \le 2^{d + 2 N_0} \int_{B_r(x)} (u(y) - u(x))^2 \, dy$. -/
def HasNormalizedBallL2DoublingOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ N₀ : ℝ) : Prop :=
  0 < r₀ ∧ 0 ≤ N₀ ∧
    ∀ x ∈ ball x₀ (2 * r₀), ∀ r ∈ Ioo 0 r₀,
      (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤
        (2 : ℝ) ^ (d + 2 * N₀) * (∫ y in ball x r, (u y - u x) ^ 2)

/-- Definitional equality for `HasNormalizedBallL2DoublingOn`. -/
theorem hasNormalizedBallL2DoublingOn_def (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ N₀ : ℝ) :
    HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ =
      (0 < r₀ ∧ 0 ≤ N₀ ∧
        ∀ x ∈ ball x₀ (2 * r₀), ∀ r ∈ Ioo 0 r₀,
          (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤
            (2 : ℝ) ^ (d + 2 * N₀) * (∫ y in ball x r, (u y - u x) ^ 2)) := rfl

/-- Characterization of `HasNormalizedBallL2DoublingOn` by $r_0 > 0$, $N_0 \ge 0$, and solid-ball
$L^2$-oscillation doubling on subballs centered in $B_{2 r_0}(x_0)$. -/
@[simp, grind =]
theorem hasNormalizedBallL2DoublingOn_iff {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ N₀ : ℝ} :
    HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ ↔
      0 < r₀ ∧ 0 ≤ N₀ ∧
        ∀ x ∈ ball x₀ (2 * r₀), ∀ r ∈ Ioo 0 r₀,
          (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤
            (2 : ℝ) ^ (d + 2 * N₀) * (∫ y in ball x r, (u y - u x) ^ 2) := Iff.rfl

/-- Contained-subball $L^2$-oscillation doubling on a subset $U \subseteq \mathbb{R}^d$ with
doubling constant $D_0 > 0$: whenever $x \in U$, $r > 0$, and $B_{2 r}(x) \subseteq U$,
$\int_{B_{2 r}(x)} (u(y) - u(x))^2 \, dy \le D_0 \int_{B_r(x)} (u(y) - u(x))^2 \, dy$. -/
def HasSubballL2DoublingOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (D₀ : ℝ) : Prop :=
  0 < D₀ ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → ball x (2 * r) ⊆ U →
    (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤ D₀ * ∫ y in ball x r, (u y - u x) ^ 2

/-- Definitional equality for `HasSubballL2DoublingOn`. -/
theorem hasSubballL2DoublingOn_def (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (D₀ : ℝ) :
    HasSubballL2DoublingOn u U D₀ =
      (0 < D₀ ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → ball x (2 * r) ⊆ U →
        (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤ D₀ * ∫ y in ball x r, (u y - u x) ^ 2) := rfl

/-- Characterization of `HasSubballL2DoublingOn` by $D_0 > 0$ and solid-ball $L^2$-oscillation
doubling on all subballs $B_{2 r}(x) \subseteq U$ centered in $U$. -/
@[simp, grind =]
theorem hasSubballL2DoublingOn_iff {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {D₀ : ℝ} :
    HasSubballL2DoublingOn u U D₀ ↔
      0 < D₀ ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → ball x (2 * r) ⊆ U →
        (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤ D₀ * ∫ y in ball x r, (u y - u x) ^ 2 :=
  Iff.rfl

/-- Converted nonnegative frequency parameter $N(D_0) = \frac{\log(\max(1, D_0))}{2 \log 2}$
associated with a solid-ball doubling constant $D_0 \in \mathbb{R}$. -/
noncomputable def doublingFreqOfConst (D₀ : ℝ) : ℝ :=
  Real.log (max 1 D₀) / (2 * Real.log 2)

/-- Definitional equality for `doublingFreqOfConst`. -/
theorem doublingFreqOfConst_def (D₀ : ℝ) :
    doublingFreqOfConst D₀ = Real.log (max 1 D₀) / (2 * Real.log 2) := rfl

private lemma volume_real_euclideanBall_pos (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne

/-- Doubling the radius of a Euclidean ball in $\mathbb{R}^d$ multiplies its real Lebesgue measure
by $2^d$. -/
theorem volume_real_ball_two_mul (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume.real (ball x (2 * r)) = (2 : ℝ) ^ d * volume.real (ball x r) := by
  have hvol : volume (ball x (2 * r)) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball x r) := by
    rw [Measure.addHaar_ball_mul_of_pos volume x zero_lt_two r,
      Measure.addHaar_ball_center volume x r, finrank_euclideanSpace_fin]
  simp only [Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) d)]

/-- Equivalence between normalized ball-average $L^2$ doubling with factor $4^{N_0}$ and solid-ball
$L^2$ doubling with factor $2^{d + 2 N_0}$ at any positive radius $r > 0$. -/
@[simp]
theorem setAverage_ball_two_mul_sub_sq_le_iff (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (N₀ : ℝ) :
    (⨍ y in ball x (2 * r), (u y - u x) ^ 2) ≤
      (4 : ℝ) ^ N₀ * (⨍ y in ball x r, (u y - u x) ^ 2) ↔
      (∫ y in ball x (2 * r), (u y - u x) ^ 2) ≤
        (2 : ℝ) ^ (d + 2 * N₀) * (∫ y in ball x r, (u y - u x) ^ 2) := by
  have hv_pos : 0 < volume.real (ball x r) := volume_real_euclideanBall_pos x hr
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos zero_lt_two d
  have hpow : (2 : ℝ) ^ d * (4 : ℝ) ^ N₀ = (2 : ℝ) ^ ((d : ℝ) + 2 * N₀) := by
    have h4 : (4 : ℝ) ^ N₀ = (2 : ℝ) ^ (2 * N₀) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add zero_lt_two]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volume_real_ball_two_mul x r, mul_inv]
  set I₂ : ℝ := ∫ y in ball x (2 * r), (u y - u x) ^ 2
  set I₁ : ℝ := ∫ y in ball x r, (u y - u x) ^ 2
  set V : ℝ := volume.real (ball x r)
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (mul_pos h2d_pos hv_pos).le
    have hlhs : (2 : ℝ) ^ d * V * (((2 : ℝ) ^ d)⁻¹ * V⁻¹ * I₂) = I₂ := by
      field_simp [h2d_pos.ne', hv_pos.ne']
    have hrhs : (2 : ℝ) ^ d * V * ((4 : ℝ) ^ N₀ * (V⁻¹ * I₁)) =
        (2 : ℝ) ^ ((d : ℝ) + 2 * N₀) * I₁ := by
      rw [← hpow]; field_simp [hv_pos.ne']
    rwa [hlhs, hrhs] at hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr (mul_pos h2d_pos hv_pos)).le
    have hlhs : ((2 : ℝ) ^ d * V)⁻¹ * I₂ = ((2 : ℝ) ^ d)⁻¹ * V⁻¹ * I₂ := by rw [mul_inv]
    have hrhs : ((2 : ℝ) ^ d * V)⁻¹ * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀) * I₁) =
        (4 : ℝ) ^ N₀ * (V⁻¹ * I₁) := by
      rw [← hpow, mul_inv]; field_simp [h2d_pos.ne', hv_pos.ne']
    rwa [hlhs, hrhs] at hmul

/-- Equivalence between `HasNormalizedBallL2DoublingOn` and scale-normalized ball-average doubling
with factor $4^{N_0}$. -/
theorem hasNormalizedBallL2DoublingOn_iff_setAverage {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ N₀ : ℝ} :
    HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ ↔
      0 < r₀ ∧ 0 ≤ N₀ ∧
        ∀ x ∈ ball x₀ (2 * r₀), ∀ r ∈ Ioo 0 r₀,
          (⨍ y in ball x (2 * r), (u y - u x) ^ 2) ≤
            (4 : ℝ) ^ N₀ * (⨍ y in ball x r, (u y - u x) ^ 2) := by
  rw [hasNormalizedBallL2DoublingOn_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall₂_congr fun r hr ↦ (setAverage_ball_two_mul_sub_sq_le_iff u x hr.1 N₀).symm

/-- Frequency-parameter monotonicity of `HasNormalizedBallL2DoublingOn`. -/
theorem HasNormalizedBallL2DoublingOn.mono_freq {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ N₀ N₁ : ℝ}
    (h : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hle : N₀ ≤ N₁) :
    HasNormalizedBallL2DoublingOn u x₀ r₀ N₁ := by
  refine ⟨h.1, h.2.1.trans hle, fun x hx r hr ↦ (h.2.2 x hx r hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    (integral_nonneg fun y ↦ sq_nonneg (u y - u x))

/-- Subball-shrinking monotonicity of `HasNormalizedBallL2DoublingOn`. -/
theorem HasNormalizedBallL2DoublingOn.mono_ball {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} {r₀ r₁ N₀ : ℝ}
    (h : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₀) (hsub : ball x₁ (2 * r₁) ⊆ ball x₀ (2 * r₀)) :
    HasNormalizedBallL2DoublingOn u x₁ r₁ N₀ :=
  ⟨hr₁, h.2.1, fun x hx r hr ↦ h.2.2 x (hsub hx) r ⟨hr.1, hr.2.trans_le hle⟩⟩

/-- Domain restriction monotonicity of `HasSubballL2DoublingOn`. -/
theorem HasSubballL2DoublingOn.mono_set {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {D₀ : ℝ}
    (h : HasSubballL2DoublingOn u U D₀) (hsub : V ⊆ U) :
    HasSubballL2DoublingOn u V D₀ :=
  ⟨h.1, fun x hx r hr hball ↦ h.2 x (hsub hx) r hr (hball.trans hsub)⟩

/-- Doubling-constant enlargement monotonicity of `HasSubballL2DoublingOn`. -/
theorem HasSubballL2DoublingOn.mono_const {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {D₀ D₁ : ℝ}
    (h : HasSubballL2DoublingOn u U D₀) (hle : D₀ ≤ D₁) :
    HasSubballL2DoublingOn u U D₁ :=
  ⟨h.1.trans_le hle, fun x hx r hr hball ↦ (h.2 x hx r hr hball).trans
    (mul_le_mul_of_nonneg_right hle (integral_nonneg fun y ↦ sq_nonneg (u y - u x)))⟩

/-- Positive-dilation and translation change of variables on Euclidean balls:
$\int_{B_r(z)} f(x_0 + s w) \, dw = s^{-d} \int_{B_{s r}(x_0 + s z)} f(y) \, dy$ for $s > 0$. -/
theorem setIntegral_ball_comp_add_smul (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ z : EuclideanSpace ℝ (Fin d)) {s r : ℝ} (hs : 0 < s) :
    (∫ w in ball z r, f (x₀ + s • w)) =
      (s ^ d)⁻¹ * ∫ y in ball (x₀ + s • z) (s * r), f y := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator (ball (x₀ + s • z) (s * r)) f
  have hind : Set.indicator (ball z r) (fun w ↦ f (x₀ + s • w)) = fun w ↦ g (x₀ + s • w) := by
    ext w
    have hmem : x₀ + s • w ∈ ball (x₀ + s • z) (s * r) ↔ w ∈ ball z r := by
      rw [mem_ball, mem_ball, dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs, mul_lt_mul_iff_right₀ hs]
    by_cases hw : w ∈ ball z r
    · simp [g, hw, hmem.mpr hw]
    · simp [g, hw, mt hmem.mp hw]
  rw [← integral_indicator measurableSet_ball, hind,
    Measure.integral_comp_smul_of_nonneg volume (fun u ↦ g (x₀ + u)) s (hR := hs.le),
    finrank_euclideanSpace_fin, smul_eq_mul, integral_add_left_eq_self g x₀,
    integral_indicator measurableSet_ball]

/-- Exact invariance of `HasNormalizedBallL2DoublingOn` under affine rescaling
$z \mapsto c \, u(x_0 + s z) + c_0$ for $s > 0$ and $c \ne 0$. -/
theorem hasNormalizedBallL2DoublingOn_comp_add_smul_iff (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ z₀ : EuclideanSpace ℝ (Fin d)) {s r₀ c : ℝ} (hs : 0 < s) (hc : c ≠ 0) (c₀ N₀ : ℝ) :
    HasNormalizedBallL2DoublingOn (fun z ↦ c * u (x₀ + s • z) + c₀) z₀ r₀ N₀ ↔
      HasNormalizedBallL2DoublingOn u (x₀ + s • z₀) (s * r₀) N₀ := by
  have hc2 : 0 < c ^ 2 * (s ^ d)⁻¹ := mul_pos (sq_pos_of_ne_zero hc) (inv_pos.mpr (pow_pos hs d))
  have hscale : ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (∫ w in ball z r, ((c * u (x₀ + s • w) + c₀) - (c * u (x₀ + s • z) + c₀)) ^ 2) =
        (c ^ 2 * (s ^ d)⁻¹) * ∫ y in ball (x₀ + s • z) (s * r),
          (u y - u (x₀ + s • z)) ^ 2 := fun z r ↦ by
    have hfun : (fun w ↦ ((c * u (x₀ + s • w) + c₀) - (c * u (x₀ + s • z) + c₀)) ^ 2) =
        fun w ↦ c ^ 2 * (u (x₀ + s • w) - u (x₀ + s • z)) ^ 2 := by ext w; ring
    rw [hfun, setIntegral_congr_fun measurableSet_ball fun _ _ ↦ rfl, integral_const_mul,
      setIntegral_ball_comp_add_smul (fun y ↦ (u y - u (x₀ + s • z)) ^ 2) x₀ z hs, ← mul_assoc]
  rw [hasNormalizedBallL2DoublingOn_iff, hasNormalizedBallL2DoublingOn_iff]
  constructor
  · rintro ⟨hr₀, hN₀, hbd⟩
    refine ⟨mul_pos hs hr₀, hN₀, fun x hx r hr ↦ ?_⟩
    let z : EuclideanSpace ℝ (Fin d) := s⁻¹ • (x - x₀)
    have hxz : x₀ + s • z = x := by simp [z, smul_inv_smul₀ hs.ne']
    have hz : z ∈ ball z₀ (2 * r₀) := by
      rw [mem_ball, dist_eq_norm]
      have hx' : ‖x - (x₀ + s • z₀)‖ < 2 * (s * r₀) := by simpa [mem_ball, dist_eq_norm] using hx
      have hsub : z - z₀ = s⁻¹ • (x - (x₀ + s • z₀)) := by
        simp [z, smul_sub, inv_smul_smul₀ hs.ne']; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs]
      linarith
    have hr' : s⁻¹ * r ∈ Ioo 0 r₀ :=
      ⟨mul_pos (inv_pos.mpr hs) hr.1, (inv_mul_lt_iff₀ hs).mpr hr.2⟩
    have hstep := hbd z hz (s⁻¹ * r) hr'
    rw [hscale z (2 * (s⁻¹ * r)), hscale z (s⁻¹ * r), hxz] at hstep
    have hs1 : s * (2 * (s⁻¹ * r)) = 2 * r := by field_simp [hs.ne']
    have hs2 : s * (s⁻¹ * r) = r := mul_inv_cancel_left₀ hs.ne' r
    rw [hs1, hs2, ← mul_left_comm] at hstep
    exact le_of_mul_le_mul_left hstep hc2
  · rintro ⟨hsr₀, hN₀, hbd⟩
    refine ⟨pos_of_mul_pos_right hsr₀ hs.le, hN₀, fun z hz r hr ↦ ?_⟩
    have hxz : x₀ + s • z ∈ ball (x₀ + s • z₀) (2 * (s * r₀)) := by
      rw [mem_ball, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs]
      have hz' : ‖z - z₀‖ < 2 * r₀ := by simpa [mem_ball, dist_eq_norm] using hz
      nlinarith
    have hstep := hbd (x₀ + s • z) hxz (s * r) ⟨mul_pos hs hr.1, mul_lt_mul_of_pos_left hr.2 hs⟩
    rw [show 2 * (s * r) = s * (2 * r) by ring] at hstep
    rw [hscale z (2 * r), hscale z r]
    linarith [mul_le_mul_of_nonneg_left hstep hc2.le]

/-- Nonnegativity of `doublingFreqOfConst D₀` for every $D_0 \in \mathbb{R}$. -/
@[simp]
theorem doublingFreqOfConst_nonneg (D₀ : ℝ) : 0 ≤ doublingFreqOfConst D₀ := by
  rw [doublingFreqOfConst_def]
  exact div_nonneg (Real.log_nonneg (le_max_left 1 D₀))
    (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))

/-- Characterization of when `doublingFreqOfConst D₀` vanishes: $N(D_0) = 0 \iff D_0 \le 1$. -/
@[simp]
theorem doublingFreqOfConst_eq_zero_iff {D₀ : ℝ} : doublingFreqOfConst D₀ = 0 ↔ D₀ ≤ 1 := by
  have hden : (2 : ℝ) * Real.log 2 ≠ 0 := mul_ne_zero two_ne_zero (Real.log_pos one_lt_two).ne'
  have hmax_pos : (0 : ℝ) < max 1 D₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 D₀)
  rw [doublingFreqOfConst_def, div_eq_zero_iff, or_iff_left hden]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [max_eq_left h, Real.log_one]⟩
  exact (le_max_right 1 D₀).trans_eq (Real.eq_one_of_pos_of_log_eq_zero hmax_pos h)

/-- Exact inversion identity $4^{N(D_0)} = D_0$ whenever $D_0 \ge 1$. -/
theorem four_rpow_doublingFreqOfConst {D₀ : ℝ} (hD₀ : 1 ≤ D₀) :
    (4 : ℝ) ^ doublingFreqOfConst D₀ = D₀ := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_two]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), h4, doublingFreqOfConst_def,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hlog2), max_eq_right hD₀,
    Real.exp_log (zero_lt_one.trans_le hD₀)]

/-- Unconditional upper bound $D_0 \le 2^{d + 2 N(D_0)}$ for every $d \in \mathbb{N}$ and
$D_0 \in \mathbb{R}$. -/
theorem le_two_rpow_add_two_mul_doublingFreqOfConst (d : ℕ) (D₀ : ℝ) :
    D₀ ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * doublingFreqOfConst D₀) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax_pos : 0 < max 1 D₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 D₀)
  have h2N : (2 : ℝ) ^ (2 * doublingFreqOfConst D₀) = max 1 D₀ := by
    rw [Real.rpow_def_of_pos zero_lt_two, doublingFreqOfConst_def]
    have hmul : Real.log 2 * (2 * (Real.log (max 1 D₀) / (2 * Real.log 2))) =
        Real.log (max 1 D₀) := by field_simp [hlog2_pos.ne']
    rw [hmul, Real.exp_log hmax_pos]
  calc D₀ ≤ max 1 D₀ := le_max_right 1 D₀
    _ = (2 : ℝ) ^ (2 * doublingFreqOfConst D₀) := h2N.symm
    _ ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * doublingFreqOfConst D₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Any function satisfying `HasSubballL2DoublingOn` on $B_{4 r_0}(x_0)$ ($r_0 > 0$) with constant
$D_0$ satisfies `HasNormalizedBallL2DoublingOn` at $(x_0, r_0)$ with parameter
`doublingFreqOfConst D₀`. -/
theorem HasSubballL2DoublingOn.hasNormalizedBallL2DoublingOn
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ D₀ : ℝ}
    (h : HasSubballL2DoublingOn u (ball x₀ (4 * r₀)) D₀) (hr₀ : 0 < r₀) :
    HasNormalizedBallL2DoublingOn u x₀ r₀ (doublingFreqOfConst D₀) := by
  refine ⟨hr₀, doublingFreqOfConst_nonneg D₀, fun x hx r hr ↦ ?_⟩
  have hx_mem : x ∈ ball x₀ (4 * r₀) := ball_subset_ball (by linarith : 2 * r₀ ≤ 4 * r₀) hx
  have hball_sub : ball x (2 * r) ⊆ ball x₀ (4 * r₀) := fun y hy ↦ by
    rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x x₀, hr.2]
  exact (h.2 x hx_mem r hr.1 hball_sub).trans
    (mul_le_mul_of_nonneg_right (le_two_rpow_add_two_mul_doublingFreqOfConst d D₀)
      (integral_nonneg fun y ↦ sq_nonneg (u y - u x)))

private lemma setIntegral_ball_inner_add_const_sub_sq (v x : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ y in ball x ρ, ((⟪v, y⟫ + c₀) - (⟪v, x⟫ + c₀)) ^ 2) =
      ρ ^ (d + 2) * ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪v, w⟫ ^ 2 := by
  let I₀ : ℝ := ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪v, w⟫ ^ 2
  have h1 := setIntegral_ball_comp_add_smul
    (fun y ↦ ((⟪v, y⟫ + c₀) - (⟪v, x⟫ + c₀)) ^ 2) x 0 hρ (r := 1)
  rw [smul_zero, add_zero, mul_one] at h1
  have h2 : (fun w : EuclideanSpace ℝ (Fin d) ↦ ((⟪v, x + ρ • w⟫ + c₀) - (⟪v, x⟫ + c₀)) ^ 2) =
      fun w ↦ ρ ^ 2 * ⟪v, w⟫ ^ 2 := by
    ext w
    rw [add_sub_add_right_eq_sub, ← inner_sub_right, add_sub_cancel_left, inner_smul_right, mul_pow]
  rw [h2, integral_const_mul] at h1
  have hρd : ρ ^ d ≠ 0 := pow_ne_zero d hρ.ne'
  have hmul : ρ ^ d * (ρ ^ 2 * I₀) =
      ρ ^ d * ((ρ ^ d)⁻¹ * ∫ y in ball x ρ, ((⟪v, y⟫ + c₀) - (⟪v, x⟫ + c₀)) ^ 2) :=
    congrArg ((ρ ^ d) * ·) h1
  rw [← mul_assoc (ρ ^ d) (ρ ^ d)⁻¹, mul_inv_cancel₀ hρd, one_mul, ← mul_assoc, ← pow_add] at hmul
  exact hmul.symm

/-- Every affine function $u(x) = \langle v, x \rangle + c_0$ on $\mathbb{R}^d$ satisfies
`HasNormalizedBallL2DoublingOn u x₀ r₀ 1` at every center $x_0$ and radius $r_0 > 0$. -/
theorem hasNormalizedBallL2DoublingOn_inner_add_const (v x₀ : EuclideanSpace ℝ (Fin d))
    (c₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    HasNormalizedBallL2DoublingOn (fun x ↦ ⟪v, x⟫ + c₀) x₀ r₀ 1 := by
  refine ⟨hr₀, zero_le_one, fun x _ r hr ↦ ?_⟩
  rw [setIntegral_ball_inner_add_const_sub_sq v x c₀ (mul_pos zero_lt_two hr.1),
    setIntegral_ball_inner_add_const_sub_sq v x c₀ hr.1, mul_pow, ← mul_assoc]
  have hpow : ((2 : ℝ) ^ (d + 2) : ℝ) = (2 : ℝ) ^ ((d : ℝ) + 2 * 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (d + 2)]; push_cast; ring_nf
  rw [hpow]

/-- Every affine function $u(x) = \langle v, x \rangle + c_0$ on $\mathbb{R}^d$ satisfies
`HasSubballL2DoublingOn` on any subset $U \subseteq \mathbb{R}^d$ with constant $2^{d + 2}$. -/
theorem hasSubballL2DoublingOn_inner_add_const (v : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    HasSubballL2DoublingOn (fun x ↦ ⟪v, x⟫ + c₀) U ((2 : ℝ) ^ (d + 2)) := by
  refine ⟨by positivity, fun x _ r hr _ ↦ ?_⟩
  rw [setIntegral_ball_inner_add_const_sub_sq v x c₀ (mul_pos zero_lt_two hr),
    setIntegral_ball_inner_add_const_sub_sq v x c₀ hr, mul_pow, ← mul_assoc]

/-- Active non-constant witness for `HasSubballL2DoublingOn` on any nonempty ball
$B_R(x_0) \subseteq \mathbb{R}^d$ ($d \ge 1$, $R > 0$): the coordinate function
$x \mapsto \langle e_0, x \rangle$ satisfies contained-subball doubling with constant $2^{d + 2}$
and is non-constant on $B_R(x_0)$. -/
theorem exists_nontrivial_hasSubballL2DoublingOn {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      HasSubballL2DoublingOn u (ball x₀ R) ((2 : ℝ) ^ (d + 2)) ∧
      (∃ x ∈ ball x₀ R, ∃ y ∈ ball x₀ R, u x ≠ u y) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun x ↦ ⟪e₀, x⟫, ?_, x₀, mem_ball_self hR, x₀ + (R / 2) • e₀, ?_, ?_⟩
  · simpa only [add_zero] using hasSubballL2DoublingOn_inner_add_const e₀ 0 (ball x₀ R)
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hR), he₀, mul_one]
    exact half_lt_self hR
  · intro h
    dsimp only at h
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one] at h
    linarith

/-- Non-tautology witness for `HasNormalizedBallL2DoublingOn`: for $d \ge 1$, the continuous radial
hinge $u(x) = \max(0, \|x\| - 1/2)$ fails `HasNormalizedBallL2DoublingOn` at $(0, 1)$ for every
$N_0 \in \mathbb{R}$. -/
theorem not_hasNormalizedBallL2DoublingOn_radial_hinge (hd : 1 ≤ d) (N₀ : ℝ) :
    ¬ HasNormalizedBallL2DoublingOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ max 0 (‖x‖ - 1 / 2)) 0 1 N₀ := by
  intro h
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max 0 (‖x‖ - 1 / 2)
  have hu0 : u 0 = 0 := by simp [u]
  have hstep := h.2.2 0 (mem_ball_self (by norm_num)) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsmall : (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), (u y - u 0) ^ 2) = 0 := by
    have hzero : EqOn (fun y ↦ (u y - u 0) ^ 2) (fun _ ↦ (0 : ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := fun y hy ↦ by
      have huy : u y = 0 := max_eq_left (by linarith [mem_ball_zero_iff.mp hy])
      simp [huy, hu0]
    rw [setIntegral_congr_fun measurableSet_ball hzero, integral_zero]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, hsmall, mul_zero] at hstep
  let p : EuclideanSpace ℝ (Fin d) := (3 / 4 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hp_norm : ‖p‖ = 3 / 4 := by simp [p, norm_smul]
  have hp_mem : p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, hp_norm]; norm_num
  have hp_val : 0 < (u p - u 0) ^ 2 := by
    have hup : u p = 1 / 4 := by dsimp only [u]; rw [hp_norm]; norm_num
    rw [hup, hu0]; norm_num
  have hcont : Continuous (fun y ↦ (u y - u 0) ^ 2) :=
    ((continuous_const.max (continuous_norm.sub continuous_const)).sub continuous_const).pow 2
  have hint : IntegrableOn (fun y ↦ (u y - u 0) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top hcont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have huy0 : 0 ≤ u y := le_max_left _ _
    have huy1 : u y ≤ 1 := max_le zero_le_one (by linarith [mem_ball_zero_iff.mp hy])
    rw [hu0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hpos : 0 < ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (u y - u 0) ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ sq_nonneg (u y - u 0)) hint]
    let V : Set (EuclideanSpace ℝ (Fin d)) :=
      ball 0 1 ∩ {y : EuclideanSpace ℝ (Fin d) | 0 < (u y - u 0) ^ 2}
    have hV_open : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const hcont)
    have hsub : V ⊆ Function.support (fun y ↦ (u y - u 0) ^ 2) ∩ ball 0 1 :=
      fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2.ne', hy1⟩
    rw [Measure.restrict_apply' measurableSet_ball]
    exact lt_of_lt_of_le (hV_open.measure_pos volume ⟨p, hp_mem, hp_val⟩) (measure_mono hsub)
  linarith

/-- Non-tautology witness for `HasSubballL2DoublingOn`: on $B_4(0) \subseteq \mathbb{R}^d$
($d \ge 1$), the continuous radial hinge $u(x) = \max(0, \|x\| - 1/2)$ fails
`HasSubballL2DoublingOn` for every $D_0 \in \mathbb{R}$. -/
theorem not_hasSubballL2DoublingOn_radial_hinge (hd : 1 ≤ d) (D₀ : ℝ) :
    ¬ HasSubballL2DoublingOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ max 0 (‖x‖ - 1 / 2)) (ball 0 4) D₀ := by
  intro h
  have h4 : (4 : ℝ) * 1 = 4 := mul_one 4
  exact not_hasNormalizedBallL2DoublingOn_radial_hinge hd (doublingFreqOfConst D₀)
    ((h4.symm ▸ h).hasNormalizedBallL2DoublingOn zero_lt_one)

private lemma eqOn_ball_of_setIntegral_sub_sq_eq_zero {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hu : ContinuousOn u (closedBall x ρ)) (hzero : (∫ y in ball x ρ, (u y - u x) ^ 2) = 0) :
    ∀ y ∈ ball x ρ, u y = u x := by
  intro y hy
  by_contra hne
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (u z - u x) ^ 2
  have hg_cb : ContinuousOn g (closedBall x ρ) := (hu.sub continuousOn_const).pow 2
  have hg_cont : ContinuousOn g (ball x ρ) := hg_cb.mono ball_subset_closedBall
  have hint : IntegrableOn g (ball x ρ) volume :=
    (hg_cb.integrableOn_compact (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  have hgy_pos : 0 < g y := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont y hy) (g y / 2) (half_pos hgy_pos)
  let r₁ : ℝ := min δ (ρ - dist y x)
  have hr₁_pos : 0 < r₁ := lt_min hδ_pos (sub_pos.mpr (mem_ball.mp hy))
  have hsub_ball : ball y r₁ ⊆ ball x ρ := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; linarith [lt_of_lt_of_le hz (min_le_right _ _), dist_triangle z y x]
  have hpos_on : ∀ z ∈ ball y r₁, g y / 2 ≤ g z := fun z hz ↦ by
    have hlt := hδ (hsub_ball hz) (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun z ↦ sq_nonneg (u z - u x)) hint).mp hzero
  have hae_sub : g =ᵐ[volume.restrict (ball y r₁)] 0 :=
    ae_mono (Measure.restrict_mono hsub_ball le_rfl) hae
  have hne_ae : (volume.restrict (ball y r₁)) {z | g z = 0 ∧ z ∈ ball y r₁} ≠ 0 := fun h0 ↦ by
    have h1 := ae_eq_univ.mpr (hae_sub.and (ae_restrict_mem measurableSet_ball))
    exact (measure_ball_pos volume y hr₁_pos).ne'
      (by simpa [Measure.restrict_apply_univ] using (measure_congr h1).symm.trans h0)
  obtain ⟨z, hgz0, hz_mem⟩ := nonempty_of_measure_ne_zero hne_ae
  linarith [hpos_on z hz_mem]

private lemma setIntegral_ball_two_mul_eq_zero_of_eq_zero {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {r₀ r N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀)
    (hx : x ∈ ball x₀ (2 * r₀)) (hr : r ∈ Ioo 0 r₀)
    (hzero : (∫ y in ball x r, (u y - u x) ^ 2) = 0) :
    (∫ y in ball x (2 * r), (u y - u x) ^ 2) = 0 := by
  have hle := hdoub.2.2 x hx r hr
  rw [hzero, mul_zero] at hle
  exact le_antisymm hle (integral_nonneg fun y ↦ sq_nonneg (u y - u x))

private lemma eqOn_ball_two_mul_of_eqOn_ball {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {r₀ ρ N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hu : ContinuousOn u (ball x₀ (4 * r₀)))
    (hx : x ∈ ball x₀ (2 * r₀)) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ r₀)
    (heq : ∀ y ∈ ball x ρ, u y = u x) :
    ∀ y ∈ ball x (2 * ρ), u y = u x := by
  intro y hy
  have hy_lt : dist y x < 2 * ρ := mem_ball.mp hy
  let r : ℝ := max (ρ / 2) ((dist y x / 2 + ρ) / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hρ_pos) (le_max_left _ _)
  have hr_lt_ρ : r < ρ := max_lt (half_lt_self hρ_pos) (by linarith)
  have hr_mem : r ∈ Ioo 0 r₀ := ⟨hr_pos, hr_lt_ρ.trans_le hρ_le⟩
  have hy_mem : y ∈ ball x (2 * r) := by
    rw [mem_ball]; linarith [le_max_right (ρ / 2) ((dist y x / 2 + ρ) / 2)]
  have hzero_r : (∫ z in ball x r, (u z - u x) ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [heq z (ball_subset_ball hr_lt_ρ.le hz), sub_self, zero_pow two_ne_zero]
  have hzero_2r := setIntegral_ball_two_mul_eq_zero_of_eq_zero hdoub hx hr_mem hzero_r
  have hcb_sub : closedBall x (2 * r) ⊆ ball x₀ (4 * r₀) := fun z hz ↦ by
    rw [mem_closedBall] at hz; rw [mem_ball] at hx ⊢; linarith [dist_triangle z x x₀, hr_mem.2]
  exact eqOn_ball_of_setIntegral_sub_sq_eq_zero (hu.mono hcb_sub) hzero_2r y hy_mem

private lemma eqOn_ball_two_mul_rad_of_eqOn_subball {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {r₀ r N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hu : ContinuousOn u (ball x₀ (4 * r₀)))
    (hx : x ∈ ball x₀ (2 * r₀)) (hr_pos : 0 < r) (hr_le : r ≤ r₀)
    (heq_base : ∀ y ∈ ball x r, u y = u x) :
    ∀ y ∈ ball x (2 * r₀), u y = u x := by
  have hiter : ∀ k : ℕ, ∀ y ∈ ball x (min r₀ ((2 : ℝ) ^ k * r)), u y = u x := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, one_mul, min_eq_right hr_le] at hy
      exact heq_base y hy
    | succ k ih =>
      let ρ_k : ℝ := min r₀ ((2 : ℝ) ^ k * r)
      have hρ_pos : 0 < ρ_k := lt_min hdoub.1 (mul_pos (pow_pos zero_lt_two k) hr_pos)
      have hstep := eqOn_ball_two_mul_of_eqOn_ball hdoub hu hx hρ_pos (min_le_left _ _) ih
      intro y hy
      refine hstep y (ball_subset_ball ?_ hy)
      dsimp only [ρ_k]; rw [mul_min_of_nonneg _ _ zero_le_two]
      exact le_min ((min_le_left _ _).trans (by linarith [hdoub.1]))
        ((min_le_right _ _).trans_eq (by ring))
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (div_pos hr_pos hdoub.1) (by norm_num : (1 / 2 : ℝ) < 1)
  have hr₀_le : r₀ ≤ (2 : ℝ) ^ k * r := by
    have hmul := mul_lt_mul_of_pos_left ((lt_div_iff₀ hdoub.1).mp hk) (pow_pos zero_lt_two k)
    have h1 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * r₀) = r₀ := by rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  exact eqOn_ball_two_mul_of_eqOn_ball hdoub hu hx hdoub.1 le_rfl
    fun y hy ↦ hiter k y (by rwa [min_eq_left hr₀_le])

private lemma eqOn_subball_of_eqOn_ambient_ball {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ w : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hw : w ∈ ball x₀ (2 * r₀)) (heq : ∀ z ∈ ball x₀ (2 * r₀), u z = u x₀) :
    ∀ z ∈ ball w ((2 * r₀ - dist w x₀) / 2), u z = u w := fun z hz ↦ by
  have hz_in : z ∈ ball x₀ (2 * r₀) := by
    rw [mem_ball] at hw hz ⊢; linarith [dist_triangle z w x₀]
  rw [heq z hz_in, heq w hw]

/-- Unique-continuation propagation of constancy under `HasNormalizedBallL2DoublingOn`: if a
continuous function $u$ on $B_{4 r_0}(x_0)$ satisfies `HasNormalizedBallL2DoublingOn u x₀ r₀ N₀`
and has vanishing $L^2$ oscillation on some subball $B_r(x)$ with $x \in B_{2 r_0}(x_0)$ and
$0 < r \le r_0$, then $u(y) = u(x_0)$ for every $y \in B_{4 r_0}(x_0)$. -/
theorem eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} {r₀ r N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hu : ContinuousOn u (ball x₀ (4 * r₀)))
    (hx : x ∈ ball x₀ (2 * r₀)) (hr_pos : 0 < r) (hr_le : r ≤ r₀)
    (hzero : (∫ y in ball x r, (u y - u x) ^ 2) = 0) :
    ∀ y ∈ ball x₀ (4 * r₀), u y = u x₀ := by
  have hcb_r : closedBall x r ⊆ ball x₀ (4 * r₀) := fun z hz ↦ by
    rw [mem_closedBall] at hz; rw [mem_ball] at hx ⊢; linarith [dist_triangle z x x₀, hdoub.1]
  have heq_base := eqOn_ball_of_setIntegral_sub_sq_eq_zero (hu.mono hcb_r) hzero
  have heq_x_2r0 := eqOn_ball_two_mul_rad_of_eqOn_subball hdoub hu hx hr_pos hr_le heq_base
  have hx0_in_x : x₀ ∈ ball x (2 * r₀) := by rw [mem_ball, dist_comm]; exact mem_ball.mp hx
  have hux0 : u x₀ = u x := heq_x_2r0 x₀ hx0_in_x
  have hρ₁_pos : 0 < (2 * r₀ - dist x x₀) / 2 := half_pos (sub_pos.mpr (mem_ball.mp hx))
  have hρ₁_le : (2 * r₀ - dist x x₀) / 2 ≤ r₀ := by linarith [dist_nonneg (x := x) (y := x₀)]
  have heq_x0_ρ₁ : ∀ z ∈ ball x₀ ((2 * r₀ - dist x x₀) / 2), u z = u x₀ := fun z hz ↦ by
    have hz_in_x : z ∈ ball x (2 * r₀) := by
      rw [mem_ball] at hx hz ⊢; linarith [dist_triangle z x₀ x, dist_comm x x₀]
    rw [heq_x_2r0 z hz_in_x, hux0]
  have heq_x0_2r0 := eqOn_ball_two_mul_rad_of_eqOn_subball hdoub hu
    (mem_ball_self (mul_pos zero_lt_two hdoub.1)) hρ₁_pos hρ₁_le heq_x0_ρ₁
  intro y hy
  have hy_lt4 : dist y x₀ < 4 * r₀ := mem_ball.mp hy
  let w : EuclideanSpace ℝ (Fin d) := x₀ + (1 / 2 : ℝ) • (y - x₀)
  have hw_dist_x0 : dist w x₀ = dist y x₀ / 2 := by
    rw [dist_eq_norm, show w - x₀ = (1 / 2 : ℝ) • (y - x₀) from add_sub_cancel_left x₀ _,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    norm_num; ring
  have hy_dist_w : dist y w = dist y x₀ / 2 := by
    have hy_sub_w : y - w = (1 / 2 : ℝ) • (y - x₀) := by ext i; simp [w]; ring
    rw [dist_eq_norm, hy_sub_w, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]; norm_num; ring
  have hw_in_2r0 : w ∈ ball x₀ (2 * r₀) := by rw [mem_ball, hw_dist_x0]; linarith
  have hy_in_w : y ∈ ball w (2 * r₀) := by rw [mem_ball, hy_dist_w]; linarith
  have hρ₂_pos : 0 < (2 * r₀ - dist w x₀) / 2 := half_pos (sub_pos.mpr (mem_ball.mp hw_in_2r0))
  have hρ₂_le : (2 * r₀ - dist w x₀) / 2 ≤ r₀ := by linarith [dist_nonneg (x := w) (y := x₀)]
  rw [eqOn_ball_two_mul_rad_of_eqOn_subball hdoub hu hw_in_2r0 hρ₂_pos hρ₂_le
    (eqOn_subball_of_eqOn_ambient_ball hw_in_2r0 heq_x0_2r0) y hy_in_w, heq_x0_2r0 w hw_in_2r0]

/-- Non-constancy equivalence between $B_{2 r_0}(x_0)$ and $B_{4 r_0}(x_0)$ for continuous
functions satisfying `HasNormalizedBallL2DoublingOn u x₀ r₀ N₀`. -/
theorem exists_ne_on_ball_two_mul_iff_four_mul_of_hasNormalizedBallL2DoublingOn
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hu : ContinuousOn u (ball x₀ (4 * r₀))) :
    (∃ x ∈ ball x₀ (2 * r₀), ∃ y ∈ ball x₀ (2 * r₀), u x ≠ u y) ↔
      (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) := by
  have hsub : ball x₀ (2 * r₀) ⊆ ball x₀ (4 * r₀) := ball_subset_ball (by linarith [hdoub.1])
  refine ⟨fun ⟨x, hx, y, hy, hne⟩ ↦ ⟨x, hsub hx, y, hsub hy, hne⟩, ?_⟩
  rintro ⟨x₁, hx₁, y₁, hy₁, hne₁⟩
  by_contra hconst2
  push Not at hconst2
  have hx0_mem : x₀ ∈ ball x₀ (2 * r₀) := mem_ball_self (mul_pos zero_lt_two hdoub.1)
  have hzero : (∫ z in ball x₀ r₀, (u z - u x₀) ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [hconst2 z (ball_subset_ball (by linarith [hdoub.1]) hz) x₀ hx0_mem, sub_self,
        zero_pow two_ne_zero]
  have hconst4 := eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero hdoub hu hx0_mem
    hdoub.1 le_rfl hzero
  exact hne₁ ((hconst4 x₁ hx₁).trans (hconst4 y₁ hy₁).symm)

/-- Strict positivity of subball $L^2$-oscillation integrals: for any continuous function $u$ on
$B_{4 r_0}(x_0)$ that is non-constant on $B_{4 r_0}(x_0)$ and satisfies
`HasNormalizedBallL2DoublingOn u x₀ r₀ N₀`, every $x \in B_{2 r_0}(x_0)$ and $r \in (0, r_0]$
satisfies $\int_{B_r(x)} (u(y) - u(x))^2 \, dy > 0$. -/
theorem setIntegral_ball_sub_sq_pos_of_hasNormalizedBallL2DoublingOn
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} {r₀ r N₀ : ℝ}
    (hdoub : HasNormalizedBallL2DoublingOn u x₀ r₀ N₀) (hu : ContinuousOn u (ball x₀ (4 * r₀)))
    (hnonconst : ∃ p ∈ ball x₀ (4 * r₀), ∃ q ∈ ball x₀ (4 * r₀), u p ≠ u q)
    (hx : x ∈ ball x₀ (2 * r₀)) (hr_pos : 0 < r) (hr_le : r ≤ r₀) :
    0 < ∫ y in ball x r, (u y - u x) ^ 2 := by
  refine lt_of_le_of_ne (integral_nonneg fun y ↦ sq_nonneg (u y - u x)) fun h0 ↦ ?_
  obtain ⟨p, hp, q, hq, hne⟩ := hnonconst
  have hconst := eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero hdoub hu hx hr_pos hr_le h0.symm
  exact hne ((hconst p hp).trans (hconst q hq).symm)

end NormalizedAndSubballDoubling

section BallDerivativeNonconstancy

open Metric Set

/-- On any open ball $B_R(x_0)$ in a real normed space $E$, a differentiable function
$v : E \to \mathbb{R}$ is non-constant on $B_R(x_0)$ if and only if $Dv(x) \ne 0$ at some
$x \in B_R(x_0)$. -/
theorem exists_ne_on_ball_iff_exists_fderiv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → ℝ} {x₀ : E} {R : ℝ}
    (hv : DifferentiableOn ℝ v (ball x₀ R)) :
    (∃ x ∈ ball x₀ R, ∃ y ∈ ball x₀ R, v x ≠ v y) ↔ ∃ x ∈ ball x₀ R, fderiv ℝ v x ≠ 0 := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    by_contra hzero
    push Not at hzero
    have hfwithin : ∀ z ∈ ball x₀ R, fderivWithin ℝ v (ball x₀ R) z = 0 := fun z hz ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hz, hzero z hz]
    exact hne ((convex_ball x₀ R).is_const_of_fderivWithin_eq_zero hv hfwithin hx hy)
  · rintro ⟨x, hx, hfx⟩
    by_contra hconst
    push Not at hconst
    have hev : v =ᶠ[nhds x] fun _ ↦ v x :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hconst y hy x hx
    rw [hev.fderiv_eq, fderiv_const_apply] at hfx
    exact hfx rfl

end BallDerivativeNonconstancy
