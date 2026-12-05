module

public import PaperLib.Geometry.SubRiemannian.StarshapedFoliation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axially Symmetric Curvature, the Pansu Sphere, and Sub-Riemannian Comparison Balls

Sub-Riemannian geometry of axially symmetric domains in symmetric Heisenberg coordinates
`ℝ × ℝ × ℝ`:

1. **Axially symmetric curvatures**: horizontal mean curvature `axialHorizMeanCurv` and Euclidean
   principal curvatures `axialEucPrincipalCurv₁`, `axialEucPrincipalCurv₂` for profile functions
   `|z| = f(r)`, together with horizontal mean convexity for concave antitone profiles.
2. **The Pansu sphere and Pansu ball**: horizontal sub-Riemannian geodesics `pansuGeodesic`,
   profile `pansuProfile`, open bounded rotation-invariant Pansu ball `pansuBall`, constant
   horizontal mean curvature `2 / R`, Euclidean principal curvatures, exact Lebesgue volume
   `3 π² R⁴ / 16`, and exact horizontal surface area `π² R³ / 2`.
3. **Comparison balls and evolving Korányi spheres**: Korányi ball curvature `3 r / R²`, strict
   parabolic starshapedness, explicit two-sided containment with Pansu balls, Euclidean ball
   horizontal mean curvature and strict lower bound, evolving Korányi sphere level sets and
   horizontal mean curvature, and the Carnot--Carathéodory ball curvature asymptotics
   `4 / R`, `π² / (4 R)`, and `-∞`.

## Main declarations

- `Heisenberg.axialHorizMeanCurv`, `Heisenberg.axialEucPrincipalCurv₁`,
  `Heisenberg.axialEucPrincipalCurv₂`, `Heisenberg.axialEucPrincipalCurv₁_def`,
  `Heisenberg.axialEucPrincipalCurv₂_def`,
  `Heisenberg.axialHorizMeanCurv_nonneg_of_concave_antitone`.
- `Heisenberg.pansuGeodesic`, `Heisenberg.pansuGeodesic_horizontal`, `Heisenberg.pansuProfile`,
  `Heisenberg.pansuBall`, `Heisenberg.axialHorizMeanCurv_pansuProfile`,
  `Heisenberg.axialEucPrincipalCurv₁_pansuProfile`,
  `Heisenberg.axialEucPrincipalCurv₂_pansuProfile`, `Heisenberg.volume_pansuBall`,
  `Heisenberg.pansuHorizSurfaceArea`.
- `Heisenberg.koranyiBall`, `Heisenberg.koranyiProfile`,
  `Heisenberg.axialHorizMeanCurv_koranyiProfile`,
  `Heisenberg.koranyiBall_isStrictlyParabolicStarshaped`,
  `Heisenberg.pansuBall_subset_koranyiBall`, `Heisenberg.koranyiBall_subset_pansuBall`,
  `Heisenberg.eucBallProfile`, `Heisenberg.axialHorizMeanCurv_eucBallProfile`,
  `Heisenberg.axialHorizMeanCurv_eucBallProfile_ge`, `Heisenberg.koranyiFlowLevel`,
  `Heisenberg.koranyiFlowProfile`, `Heisenberg.axialHorizMeanCurv_koranyiFlowProfile`,
  `Heisenberg.ccBallCurv`, `Heisenberg.tendsto_ccBallCurv_zero`,
  `Heisenberg.ccBallCurv_pi_div`, `Heisenberg.tendsto_ccBallCurv_two_pi_div`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

noncomputable section

namespace Heisenberg

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma rpow_four_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
  rw [rpow_three_halves (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

private lemma rpow_four_one_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasDerivAt_sqrt_comp {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' r)
    (hpos : 0 < g r) : HasDerivAt (fun t ↦ √(g t)) (g' / (2 * √(g r))) r :=
  ((Real.hasDerivAt_sqrt hpos.ne').comp r hg).congr_deriv (by ring)

private abbrev pDil (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * p.1, r * p.2.1, r ^ 2 * p.2.2)

private lemma pDil_pDil (a b : ℝ) (p : ℝ × ℝ × ℝ) : pDil a (pDil b p) = pDil (a * b) p := by
  ext <;> dsimp [pDil] <;> ring

private lemma pDil_one (p : ℝ × ℝ × ℝ) : pDil 1 p = p := by simp [pDil]

private lemma pDil_inv_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    pDil r (pDil r⁻¹ p) = p := by rw [pDil_pDil, mul_inv_cancel₀ hr, pDil_one]

private lemma inv_pDil_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    pDil r⁻¹ (pDil r p) = p := by rw [pDil_pDil, inv_mul_cancel₀ hr, pDil_one]

private lemma continuous_pDil_left (p : ℝ × ℝ × ℝ) :
    Continuous (fun t : ℝ ↦ pDil t p) := by fun_prop

private lemma mem_dilation_image_iff {B : Set (ℝ × ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    {q : ℝ × ℝ × ℝ} : q ∈ (fun p : ℝ × ℝ × ℝ ↦ pDil l p) '' B ↔ pDil l⁻¹ q ∈ B :=
  ⟨by rintro ⟨p, hp, rfl⟩; rwa [inv_pDil_cancel hl.ne' p],
    fun hm ↦ ⟨pDil l⁻¹ q, hm, pDil_inv_cancel hl.ne' q⟩⟩

private lemma hasDerivAt_comp_pDil {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (p : ℝ × ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (pDil t p))
      (fderiv ℝ F (pDil r p) (p.1, p.2.1, 2 * r * p.2.2)) r := by
  have hd : HasDerivAt (fun t : ℝ ↦ pDil t p) (p.1, p.2.1, 2 * r * p.2.2) r :=
    ((hasDerivAt_id r).mul_const p.1 |>.congr_deriv (one_mul p.1)).prodMk <|
      ((hasDerivAt_id r).mul_const p.2.1 |>.congr_deriv (one_mul p.2.1)).prodMk
        (by simpa [pow_one] using (hasDerivAt_pow 2 r).mul_const p.2.2)
  exact ((hF.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hd

private lemma mul_fderiv_pDil {F : ℝ × ℝ × ℝ → ℝ} (p : ℝ × ℝ × ℝ) (r : ℝ) :
    r * fderiv ℝ F (pDil r p) (p.1, p.2.1, 2 * r * p.2.2) =
      fderiv ℝ F (pDil r p) (parabolicRadialField (pDil r p)) := by
  rw [← smul_eq_mul, ← map_smul]; congr 1
  rw [parabolicRadialField_def]; ext <;> dsimp [pDil]; ring

/-! ### 1. Axially Symmetric Horizontal Mean Curvature and Euclidean Principal Curvatures -/

section AxialCurvature


/-- Horizontal mean curvature at radius `r` of an axially symmetric surface `|z| = f(r)` in `ℍ¹`. -/
def axialHorizMeanCurv (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -((1 / 4) * r ^ 2 * deriv (deriv f) r + r⁻¹ * (deriv f r) ^ 3) /
    ((deriv f r) ^ 2 + r ^ 2 / 4) ^ ((3 : ℝ) / 2)

/-- First (meridional) Euclidean principal curvature at radius `r` of `|z| = f(r)`. -/
def axialEucPrincipalCurv₁ (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv f) r / (1 + (deriv f r) ^ 2) ^ ((3 : ℝ) / 2)

/-- Second (latitudinal) Euclidean principal curvature at radius `r` of `|z| = f(r)`. -/
def axialEucPrincipalCurv₂ (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv f r / (r * (1 + (deriv f r) ^ 2) ^ ((1 : ℝ) / 2))

lemma axialHorizMeanCurv_def (f : ℝ → ℝ) (r : ℝ) :
    axialHorizMeanCurv f r =
      -((1 / 4) * r ^ 2 * deriv (deriv f) r + r⁻¹ * (deriv f r) ^ 3) /
        ((deriv f r) ^ 2 + r ^ 2 / 4) ^ ((3 : ℝ) / 2) := rfl

lemma axialEucPrincipalCurv₁_def (f : ℝ → ℝ) (r : ℝ) :
    axialEucPrincipalCurv₁ f r =
      -deriv (deriv f) r / (1 + (deriv f r) ^ 2) ^ ((3 : ℝ) / 2) := rfl

lemma axialEucPrincipalCurv₂_def (f : ℝ → ℝ) (r : ℝ) :
    axialEucPrincipalCurv₂ f r =
      -deriv f r / (r * (1 + (deriv f r) ^ 2) ^ ((1 : ℝ) / 2)) := rfl

@[simp] lemma axialHorizMeanCurv_const (c r : ℝ) : axialHorizMeanCurv (fun _ ↦ c) r = 0 := by
  simp [axialHorizMeanCurv]

@[simp] lemma axialEucPrincipalCurv₁_const (c r : ℝ) :
    axialEucPrincipalCurv₁ (fun _ ↦ c) r = 0 := by simp [axialEucPrincipalCurv₁]

@[simp] lemma axialEucPrincipalCurv₂_const (c r : ℝ) :
    axialEucPrincipalCurv₂ (fun _ ↦ c) r = 0 := by simp [axialEucPrincipalCurv₂]

/-- Nonnegativity of `axialHorizMeanCurv` when `f'(r) ≤ 0` and `f''(r) ≤ 0` at `r > 0`. -/
theorem axialHorizMeanCurv_nonneg_of_deriv_nonpos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h1 : deriv f r ≤ 0) (h2 : deriv (deriv f) r ≤ 0) : 0 ≤ axialHorizMeanCurv f r := by
  rw [axialHorizMeanCurv_def]
  have ha := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 / 4) * r ^ 2) h2
  have hb := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
    (by nlinarith [sq_nonneg (deriv f r)] : (deriv f r) ^ 3 ≤ 0)
  exact div_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)

private lemma deriv_nonpos_of_antitoneOn {g : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : IsOpen s) (hr : r ∈ s) (hg : AntitoneOn g s) : deriv g r ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ g r
  · have hlim : Tendsto (fun t ↦ (t - r)⁻¹ * (g t - g r)) (𝓝[>] r) (𝓝 (deriv g r)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono r (show Ioi r ⊆ {r}ᶜ from fun _ hx ↦ ne_of_gt hx))).congr fun t ↦ by
        simp [slope, smul_eq_mul]
    exact le_of_tendsto hlim (by
      filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds hr), self_mem_nhdsWithin] with t hts htr
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr htr).le)
        (sub_nonpos.mpr (hg hr hts htr.le)))
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Any concave, antitone axially symmetric profile `f` on an open set `s` has nonnegative
horizontal mean curvature at every `r ∈ s` with `r > 0`. -/
theorem axialHorizMeanCurv_nonneg_of_concave_antitone {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : IsOpen s) (hr : r ∈ s) (hr0 : 0 < r) (hdiff : DifferentiableOn ℝ f s)
    (hconc : ConcaveOn ℝ s f) (hant : AntitoneOn f s) : 0 ≤ axialHorizMeanCurv f r :=
  axialHorizMeanCurv_nonneg_of_deriv_nonpos hr0 (deriv_nonpos_of_antitoneOn hs hr hant)
    (deriv_nonpos_of_antitoneOn hs hr
      (hconc.antitoneOn_deriv fun _ hx ↦ hdiff.differentiableAt (hs.mem_nhds hx)))

end AxialCurvature

/-! ### 3. The Pansu Sphere and Pansu Ball -/

section PansuSphere

/-- Sub-Riemannian horizontal geodesic of planar curvature `1 / R` joining `0` to `(0, 0, π R²)`,
whose revolution about the vertical axis generates the Pansu sphere. -/
def pansuGeodesic (R s : ℝ) : ℝ × ℝ × ℝ :=
  (R * (1 - Real.cos s), -R * Real.sin s, R ^ 2 * (s - Real.sin s) / 2)

lemma pansuGeodesic_def (R s : ℝ) :
    pansuGeodesic R s =
      (R * (1 - Real.cos s), -R * Real.sin s, R ^ 2 * (s - Real.sin s) / 2) := rfl

@[simp] lemma pansuGeodesic_zero (R : ℝ) : pansuGeodesic R 0 = (0, 0, 0) := by simp [pansuGeodesic]

@[simp] lemma pansuGeodesic_two_pi (R : ℝ) : pansuGeodesic R (2 * π) = (0, 0, π * R ^ 2) := by
  simp only [pansuGeodesic, Real.cos_two_pi, sub_self, mul_zero, Real.sin_two_pi, sub_zero]
  ext <;> ring

/-- Velocity of `pansuGeodesic R` at parameter `s`. -/
theorem hasDerivAt_pansuGeodesic (R s : ℝ) :
    HasDerivAt (pansuGeodesic R)
      (R * Real.sin s, -R * Real.cos s, R ^ 2 * (1 - Real.cos s) / 2) s := by
  have h1 : HasDerivAt (fun t ↦ R * (1 - Real.cos t)) (R * Real.sin s) s := by
    simpa using ((Real.hasDerivAt_cos s).const_sub 1).const_mul R
  have h2 : HasDerivAt (fun t ↦ -R * Real.sin t) (-R * Real.cos s) s := by
    simpa using (Real.hasDerivAt_sin s).const_mul (-R)
  have h3 : HasDerivAt (fun t ↦ R ^ 2 * (t - Real.sin t) / 2)
      (R ^ 2 * (1 - Real.cos s) / 2) s := by
    simpa using (((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).const_mul (R ^ 2)).div_const 2
  exact h1.prodMk (h2.prodMk h3)

/-- The Pansu geodesic satisfies the symmetric Heisenberg horizontality equation
`z'(s) = (x(s) y'(s) - y(s) x'(s)) / 2` and has constant horizontal speed `|R|`. -/
theorem pansuGeodesic_horizontal (R s : ℝ) :
    (deriv (pansuGeodesic R) s).2.2 =
      ((pansuGeodesic R s).1 * (deriv (pansuGeodesic R) s).2.1 -
        (pansuGeodesic R s).2.1 * (deriv (pansuGeodesic R) s).1) / 2 ∧
      (deriv (pansuGeodesic R) s).1 ^ 2 + (deriv (pansuGeodesic R) s).2.1 ^ 2 = R ^ 2 := by
  rw [(hasDerivAt_pansuGeodesic R s).deriv]; simp only [pansuGeodesic]
  have hsc := Real.sin_sq_add_cos_sq s; exact ⟨by nlinarith, by nlinarith⟩

/-- Radial profile `f_R(r) = (R² / 4) arccos(r / R) + (r / 4) √(R² - r²)` of the Pansu ball. -/
def pansuProfile (R r : ℝ) : ℝ :=
  (1 / 4) * R ^ 2 * Real.arccos (r / R) + (1 / 4) * r * √(R ^ 2 - r ^ 2)

lemma pansuProfile_def (R r : ℝ) :
    pansuProfile R r =
      (1 / 4) * R ^ 2 * Real.arccos (r / R) + (1 / 4) * r * √(R ^ 2 - r ^ 2) := rfl

@[simp] lemma pansuProfile_zero (R : ℝ) : pansuProfile R 0 = π * R ^ 2 / 8 := by
  simp [pansuProfile, Real.arccos_zero]; ring

@[simp] lemma pansuProfile_self {R : ℝ} (hR : R ≠ 0) : pansuProfile R R = 0 := by
  simp [pansuProfile, div_self hR]

/-- Parabolic scaling law `f_{l R}(l r) = l² f_R(r)` for `l > 0`. -/
theorem pansuProfile_scaling {l : ℝ} (hl : 0 < l) (R r : ℝ) :
    pansuProfile (l * R) (l * r) = l ^ 2 * pansuProfile R r := by
  simp only [pansuProfile]; rw [mul_div_mul_left _ _ hl.ne',
    show (l * R) ^ 2 - (l * r) ^ 2 = l ^ 2 * (R ^ 2 - r ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]; ring

/-- Open Pansu ball `B_P^R = {(x, y, z) | x² + y² < R², |z| < f_R(√(x² + y²))}`. -/
def pansuBall (R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 < R ^ 2 ∧ |p.2.2| < pansuProfile R √(p.1 ^ 2 + p.2.1 ^ 2)}

@[simp] lemma mem_pansuBall_iff {R : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ pansuBall R ↔
      p.1 ^ 2 + p.2.1 ^ 2 < R ^ 2 ∧ |p.2.2| < pansuProfile R √(p.1 ^ 2 + p.2.1 ^ 2) := Iff.rfl

private lemma hasDerivAt_arcsin_div {R r : ℝ} (hR : 0 < R) (hr : |r| < R) :
    HasDerivAt (fun t ↦ Real.arcsin (t / R)) (1 / √(R ^ 2 - r ^ 2)) r := by
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hdiv_lt : |r / R| < 1 := by rw [abs_div, abs_of_pos hR]; exact (div_lt_one hR).mpr hr
  have h1 : r / R ≠ 1 := fun h ↦ by rw [h, abs_one] at hdiv_lt; exact lt_irrefl _ hdiv_lt
  have h2 : r / R ≠ -1 := fun h ↦ by rw [h, abs_neg, abs_one] at hdiv_lt; exact lt_irrefl _ hdiv_lt
  refine ((Real.hasDerivAt_arcsin h2 h1).comp r ((hasDerivAt_id r).div_const R)).congr_deriv ?_
  rw [show √(1 - (r / R) ^ 2) = √(R ^ 2 - r ^ 2) / R by
    rw [show 1 - (r / R) ^ 2 = (R ^ 2 - r ^ 2) / R ^ 2 by field_simp [hR.ne'],
      Real.sqrt_div hpos.le, Real.sqrt_sq hR.le]]
  field_simp [hR.ne', (Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_arccos_div {R r : ℝ} (hR : 0 < R) (hr : |r| < R) :
    HasDerivAt (fun t ↦ Real.arccos (t / R)) (-(1 / √(R ^ 2 - r ^ 2))) r := by
  have heq : (fun t ↦ Real.arccos (t / R)) = fun t ↦ π / 2 - Real.arcsin (t / R) := by
    ext t; exact Real.arccos_eq_pi_div_two_sub_arcsin (t / R)
  rw [heq]; exact (hasDerivAt_arcsin_div hR hr).const_sub (π / 2)

/-- First derivative of `pansuProfile R` on `(-R, R)`: `f_R'(r) = -r² / (2 √(R² - r²))`. -/
theorem hasDerivAt_pansuProfile {R r : ℝ} (hR : 0 < R) (hr_abs : |r| < R) :
    HasDerivAt (pansuProfile R) (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) r := by
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have h1 := (hasDerivAt_arccos_div hR hr_abs).const_mul ((1 / 4) * R ^ 2)
  have h2 := ((hasDerivAt_id r).const_mul (1 / 4 : ℝ)).fun_mul
    (hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos)
  refine (h1.fun_add h2).congr_deriv ?_
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hsq_pos.ne']; rw [hsq]; ring

/-- Second derivative of `pansuProfile R` on `(-R, R)`:
`f_R''(r) = -r (2 R² - r²) / (2 (R² - r²)^(3/2))`. -/
theorem hasDerivAt_deriv_pansuProfile {R r : ℝ} (hR : 0 < R) (hr_abs : |r| < R) :
    HasDerivAt (deriv (pansuProfile R))
      (-r * (2 * R ^ 2 - r ^ 2) / (2 * (R ^ 2 - r ^ 2) ^ ((3 : ℝ) / 2))) r := by
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hev : deriv (pansuProfile R) =ᶠ[𝓝 r] (fun t ↦ -t ^ 2 / (2 * √(R ^ 2 - t ^ 2))) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr_abs] with t ht
    exact (hasDerivAt_pansuProfile hR ht).deriv
  have hd_den := (hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos).const_mul 2
  refine (((hasDerivAt_pow 2 r).fun_neg.fun_div hd_den (by positivity)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [rpow_three_halves hpos]
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring

/-- The Pansu sphere has constant horizontal mean curvature `2 / R` on `(0, R)`. -/
theorem axialHorizMeanCurv_pansuProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialHorizMeanCurv (pansuProfile R) r = 2 / R := by
  have hR := hr0.trans hrR; have habs : |r| < R := by rwa [abs_of_pos hr0]
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  rw [axialHorizMeanCurv_def, (hasDerivAt_pansuProfile hR habs).deriv,
    (hasDerivAt_deriv_pansuProfile hR habs).deriv,
    show (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) ^ 2 + r ^ 2 / 4 =
      r ^ 2 * R ^ 2 / (4 * (R ^ 2 - r ^ 2)) by field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    rpow_three_halves hpos,
    rpow_three_halves (by positivity : 0 < r ^ 2 * R ^ 2 / (4 * (R ^ 2 - r ^ 2))),
    Real.sqrt_div (by positivity), show r ^ 2 * R ^ 2 = (r * R) ^ 2 by ring,
    Real.sqrt_sq (by positivity), show 4 * (R ^ 2 - r ^ 2) = 2 ^ 2 * (R ^ 2 - r ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp [hr0.ne', hR.ne', hpos.ne', hsq_pos.ne']; rw [hsq]; ring

/-- First Euclidean principal curvature of the Pansu sphere at radius `r ∈ (0, R)`. -/
theorem axialEucPrincipalCurv₁_pansuProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialEucPrincipalCurv₁ (pansuProfile R) r =
      4 * r * (2 * R ^ 2 - r ^ 2) / (4 * (R ^ 2 - r ^ 2) + r ^ 4) ^ ((3 : ℝ) / 2) := by
  have hR := hr0.trans hrR; have habs : |r| < R := by rwa [abs_of_pos hr0]
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hA : 0 < 4 * (R ^ 2 - r ^ 2) + r ^ 4 := by positivity
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  rw [axialEucPrincipalCurv₁_def, (hasDerivAt_pansuProfile hR habs).deriv,
    (hasDerivAt_deriv_pansuProfile hR habs).deriv,
    show 1 + (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) ^ 2 =
      (4 * (R ^ 2 - r ^ 2) + r ^ 4) / (4 * (R ^ 2 - r ^ 2)) by
      field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    Real.div_rpow hA.le (by positivity), Real.mul_rpow (by norm_num) hpos.le,
    rpow_four_three_halves]
  have hrp := Real.rpow_pos_of_pos hpos ((3 : ℝ) / 2)
  have hArp := Real.rpow_pos_of_pos hA ((3 : ℝ) / 2)
  field_simp [hrp.ne', hArp.ne']; ring

/-- Second Euclidean principal curvature of the Pansu sphere at radius `r ∈ (0, R)`. -/
theorem axialEucPrincipalCurv₂_pansuProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialEucPrincipalCurv₂ (pansuProfile R) r =
      r / (4 * (R ^ 2 - r ^ 2) + r ^ 4) ^ ((1 : ℝ) / 2) := by
  have hR := hr0.trans hrR; have habs : |r| < R := by rwa [abs_of_pos hr0]
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hA : 0 < 4 * (R ^ 2 - r ^ 2) + r ^ 4 := by positivity
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  rw [axialEucPrincipalCurv₂_def, (hasDerivAt_pansuProfile hR habs).deriv,
    show 1 + (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) ^ 2 =
      (4 * (R ^ 2 - r ^ 2) + r ^ 4) / (4 * (R ^ 2 - r ^ 2)) by
      field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    Real.div_rpow hA.le (by positivity), Real.mul_rpow (by norm_num) hpos.le,
    rpow_four_one_half, Real.sqrt_eq_rpow]
  have hrp := Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2)
  have hArp := Real.rpow_pos_of_pos hA ((1 : ℝ) / 2)
  field_simp [hr0.ne', hrp.ne', hArp.ne']

/-- Parabolic dilation equivariance `δ_l(B_P^R) = B_P^{l R}` for `l > 0`. -/
theorem pansuBall_dilation {l : ℝ} (hl : 0 < l) (R : ℝ) :
    (fun p : ℝ × ℝ × ℝ ↦ (l * p.1, l * p.2.1, l ^ 2 * p.2.2)) '' pansuBall R =
      pansuBall (l * R) := by
  ext q; rw [mem_dilation_image_iff hl, mem_pansuBall_iff, mem_pansuBall_iff]
  have hrad : (l⁻¹ * q.1) ^ 2 + (l⁻¹ * q.2.1) ^ 2 = (l⁻¹) ^ 2 * (q.1 ^ 2 + q.2.1 ^ 2) := by ring
  have hsqrt : √((l⁻¹ * q.1) ^ 2 + (l⁻¹ * q.2.1) ^ 2) = l⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hl.le)]
  have hprof : pansuProfile (l * R) √(q.1 ^ 2 + q.2.1 ^ 2) =
      l ^ 2 * pansuProfile R (l⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2)) := by
    have := pansuProfile_scaling hl R (l⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2))
    rwa [mul_inv_cancel_left₀ hl.ne'] at this
  rw [hsqrt, hprof, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hl)), hrad]
  have hl2 := sq_pos_of_pos hl
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · have := mul_lt_mul_of_pos_left h1 hl2
    rw [show l ^ 2 * (l⁻¹ ^ 2 * (q.1 ^ 2 + q.2.1 ^ 2)) = q.1 ^ 2 + q.2.1 ^ 2 by
      field_simp [hl.ne']] at this; linarith [show l ^ 2 * R ^ 2 = (l * R) ^ 2 by ring]
  · have := mul_lt_mul_of_pos_left h2 hl2
    rwa [show l ^ 2 * (l⁻¹ ^ 2 * |q.2.2|) = |q.2.2| by field_simp [hl.ne']] at this
  · have := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos (inv_pos.mpr hl))
    rwa [show l⁻¹ ^ 2 * (l * R) ^ 2 = R ^ 2 by field_simp [hl.ne']] at this
  · have := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos (inv_pos.mpr hl))
    rwa [show l⁻¹ ^ 2 * (l ^ 2 * pansuProfile R (l⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2))) =
      pansuProfile R (l⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2)) by field_simp [hl.ne']] at this

private lemma continuous_pansuProfile (R : ℝ) : Continuous (pansuProfile R) :=
  (continuous_const.mul (Real.continuous_arccos.comp (continuous_id.div_const R))).add
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))

/-- Every Pansu ball `pansuBall R` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_pansuBall (R : ℝ) : IsOpen (pansuBall R) := by
  have hr2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2) := by fun_prop
  exact (isOpen_lt hr2 continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
      ((continuous_pansuProfile R).comp (Real.continuous_sqrt.comp hr2)))

/-- Every Pansu ball `pansuBall R` is bounded in `ℝ × ℝ × ℝ`. -/
theorem isBounded_pansuBall (R : ℝ) : Bornology.IsBounded (pansuBall R) := by
  let M : ℝ := |R| + (1 / 4) * R ^ 2 * π + (1 / 4) * R ^ 2 + 1
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; obtain ⟨h1, h2⟩ := hp
  have hx : |p.1| ≤ |R| := by rw [← sq_le_sq]; nlinarith [sq_nonneg p.2.1]
  have hy : |p.2.1| ≤ |R| := by rw [← sq_le_sq]; nlinarith [sq_nonneg p.1]
  let r : ℝ := √(p.1 ^ 2 + p.2.1 ^ 2)
  have hrR : r ≤ |R| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1.le
  have hsr : √(R ^ 2 - r ^ 2) ≤ |R| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have hprof : pansuProfile R r ≤ (1 / 4) * R ^ 2 * π + (1 / 4) * R ^ 2 := by
    rw [pansuProfile_def]
    have ha := mul_le_mul_of_nonneg_left (Real.arccos_le_pi (r / R))
      (by positivity : 0 ≤ (1 / 4) * R ^ 2)
    have hb : r * √(R ^ 2 - r ^ 2) ≤ R ^ 2 := by
      simpa [← sq, sq_abs] using mul_le_mul hrR hsr (Real.sqrt_nonneg _) (abs_nonneg R)
    linarith
  have hR2pi : 0 ≤ (1 / 4) * R ^ 2 * π := by positivity
  have hR2 : 0 ≤ (1 / 4) * R ^ 2 := by positivity
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp only [M]
  exact max_le (by linarith) (max_le (by linarith) (by linarith [abs_nonneg R]))

/-- The origin belongs to `pansuBall R` for every `R > 0`. -/
theorem zero_mem_pansuBall {R : ℝ} (hR : 0 < R) : (0 : ℝ × ℝ × ℝ) ∈ pansuBall R := by
  simp only [mem_pansuBall_iff, Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, abs_zero, pansuProfile_zero]
  exact ⟨sq_pos_of_pos hR, by positivity⟩

/-- Rotational invariance of `pansuBall R` around the vertical axis. -/
theorem pansuBall_rot_invariant (R θ : ℝ) (p : ℝ × ℝ × ℝ) :
    (p.1 * Real.cos θ - p.2.1 * Real.sin θ,
      p.1 * Real.sin θ + p.2.1 * Real.cos θ, p.2.2) ∈ pansuBall R ↔ p ∈ pansuBall R := by
  have hsq : (p.1 * Real.cos θ - p.2.1 * Real.sin θ) ^ 2 +
      (p.1 * Real.sin θ + p.2.1 * Real.cos θ) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [mem_pansuBall_iff, hsq]

private lemma pansuProfile_antitoneOn {R : ℝ} (hR : 0 < R) :
    AntitoneOn (pansuProfile R) (Icc 0 R) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R) (continuous_pansuProfile R).continuousOn ?_ ?_
  · intro r hr; rw [interior_Icc] at hr
    exact (hasDerivAt_pansuProfile hR (by
      rw [abs_of_pos hr.1]; exact hr.2)).differentiableAt.differentiableWithinAt
  · intro r hr; rw [interior_Icc] at hr
    rw [(hasDerivAt_pansuProfile hR (by rw [abs_of_pos hr.1]; exact hr.2)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity)

private lemma pansuProfile_pos_of_lt {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) :
    0 < pansuProfile R r := by
  rw [pansuProfile_def]
  have h1 : 0 < Real.arccos (r / R) := Real.arccos_pos.mpr ((div_lt_one hR).mpr hrR)
  linarith [mul_pos (by positivity : 0 < (1 / 4) * R ^ 2) h1,
    (by positivity : 0 ≤ (1 / 4) * r * √(R ^ 2 - r ^ 2))]

private lemma integral_mul_pansuProfile {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, r * pansuProfile R r = 3 * π * R ^ 4 / 64 := by
  let F : ℝ → ℝ := fun r ↦
    (1 / 4) * R ^ 2 * ((1 / 2) * (r ^ 2 - R ^ 2 / 2) * Real.arccos (r / R) -
        (1 / 4) * r * √(R ^ 2 - r ^ 2)) +
      (1 / 32) * (R ^ 4 * Real.arcsin (r / R) + r * (2 * r ^ 2 - R ^ 2) * √(R ^ 2 - r ^ 2))
  have hF_cont : ContinuousOn F (Icc 0 R) := by
    have h1 : Continuous (fun r : ℝ ↦ Real.arccos (r / R)) :=
      Real.continuous_arccos.comp (continuous_id.div_const R)
    have h2 : Continuous (fun r : ℝ ↦ Real.arcsin (r / R)) :=
      Real.continuous_arcsin.comp (continuous_id.div_const R)
    have h3 : Continuous (fun r : ℝ ↦ √(R ^ 2 - r ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    exact Continuous.continuousOn (by fun_prop)
  have hF_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt F (r * pansuProfile R r) r := fun r hr ↦ by
    have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos := Real.sqrt_pos.mpr hpos
    have habs : |r| < R := by rw [abs_of_pos hr.1]; exact hr.2
    have hsqrt := hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos
    have hd_A := ((((hasDerivAt_pow 2 r).sub_const (R ^ 2 / 2)).const_mul (1 / 2 : ℝ)).fun_mul
      (hasDerivAt_arccos_div hR habs) |>.fun_sub
      (((hasDerivAt_id r).const_mul (1 / 4 : ℝ)).fun_mul hsqrt)).const_mul ((1 / 4) * R ^ 2)
    have hd_B := (((hasDerivAt_arcsin_div hR habs).const_mul (R ^ 4)).fun_add
      (((hasDerivAt_id r).fun_mul (((hasDerivAt_pow 2 r).const_mul 2).sub_const
        (R ^ 2))).fun_mul hsqrt)).const_mul (1 / 32 : ℝ)
    refine (hd_A.fun_add hd_B).congr_deriv ?_
    rw [pansuProfile_def]
    have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hsq_pos.ne']; nlinarith [hsq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv
    ((continuous_id.mul (continuous_pansuProfile R)).intervalIntegrable 0 R)]
  simp only [F, div_self hR.ne', zero_div, Real.arccos_one, Real.arccos_zero, Real.arcsin_one,
    Real.arcsin_zero, sub_self, Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero]
  ring

/-- Exact Lebesgue volume of the Pansu ball: `|B_P^R| = 3 π² R⁴ / 16` for `R > 0`. -/
theorem volume_pansuBall {R : ℝ} (hR : 0 < R) :
    volume (pansuBall R) = ENNReal.ofReal (3 * π ^ 2 * R ^ 4 / 16) := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodAssoc.symm
  have he_mp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_prodAssoc.symm
  have hvol_eq : volume (pansuBall R) = volume (e '' pansuBall R) := by
    rw [← he_mp.measure_preimage
      (e.measurableSet_image.mpr (isOpen_pansuBall R).measurableSet).nullMeasurableSet,
      e.preimage_image]
  rw [hvol_eq, Measure.volume_eq_prod,
    Measure.prod_apply (e.measurableSet_image.mpr (isOpen_pansuBall R).measurableSet)]
  have hslice : ∀ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' (e '' pansuBall R)) =
      if q.1 ^ 2 + q.2 ^ 2 < R ^ 2 then
        ENNReal.ofReal (2 * pansuProfile R √(q.1 ^ 2 + q.2 ^ 2)) else 0 := fun q ↦ by
    by_cases hq : q.1 ^ 2 + q.2 ^ 2 < R ^ 2
    · simp only [hq, ↓reduceIte]
      have hset : Prod.mk q ⁻¹' (e '' pansuBall R) =
          Ioo (-pansuProfile R √(q.1 ^ 2 + q.2 ^ 2)) (pansuProfile R √(q.1 ^ 2 + q.2 ^ 2)) := by
        ext z; simp only [mem_preimage, mem_image, mem_pansuBall_iff, mem_Ioo, abs_lt]
        refine ⟨?_, fun hz ↦ ⟨(q.1, q.2, z), ⟨hq, hz⟩, rfl⟩⟩
        rintro ⟨⟨x, y, w⟩, ⟨_, hw⟩, hEq⟩
        have hx : x = q.1 := congrArg (fun u ↦ u.1.1) hEq
        have hy : y = q.2 := congrArg (fun u ↦ u.1.2) hEq
        have hz : w = z := congrArg Prod.snd hEq
        subst hx; subst hy; subst hz; exact hw
      rw [hset, Real.volume_Ioo]; congr 1; ring
    · simp only [hq, ↓reduceIte]
      have hset : Prod.mk q ⁻¹' (e '' pansuBall R) = ∅ := by
        ext z; simp only [mem_preimage, mem_image, mem_pansuBall_iff, mem_empty_iff_false,
          iff_false, not_exists, not_and]
        rintro ⟨x, y, w⟩ ⟨h1, _⟩ hEq
        have hx : x = q.1 := congrArg (fun u ↦ u.1.1) hEq
        have hy : y = q.2 := congrArg (fun u ↦ u.1.2) hEq
        subst hx; subst hy; exact hq h1
      rw [hset, measure_empty]
  simp_rw [hslice]; rw [← lintegral_comp_polarCoord_symm]
  have hpol : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < R ^ 2 then
        ENNReal.ofReal (2 * pansuProfile R √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))
      else 0) = Set.indicator (Ioo 0 R ×ˢ Ioo (-π) π)
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * p.1 * pansuProfile R p.1)) p := fun p hp ↦ by
    have hr0 : 0 < p.1 := hp.1
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]; nlinarith [Real.sin_sq_add_cos_sq p.2]
    rw [hsq, Real.sqrt_sq hr0.le]
    by_cases hlt : p.1 < R
    · have hlt2 : p.1 ^ 2 < R ^ 2 := by nlinarith
      have hmem : p ∈ Ioo 0 R ×ˢ Ioo (-π) π := ⟨⟨hr0, hlt⟩, hp.2⟩
      simp only [hlt2, ↓reduceIte, Set.indicator_of_mem hmem, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le]; congr 1; ring
    · have hge : ¬ p.1 ^ 2 < R ^ 2 := by push Not at hlt ⊢; nlinarith
      have hnmem : p ∉ Ioo 0 R ×ˢ Ioo (-π) π := fun h ↦ hlt h.1.2
      simp only [hge, ↓reduceIte, Set.indicator_of_notMem hnmem, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
    polarCoord_target, inter_eq_left.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hcont_f : Continuous (fun r : ℝ ↦ 2 * r * pansuProfile R r) :=
    (continuous_const.mul continuous_id).mul (continuous_pansuProfile R)
  have hprod : ∫⁻ a : ℝ × ℝ, ENNReal.ofReal (2 * a.1 * pansuProfile R a.1)
      ∂(volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo (-π) π)) =
      ∫⁻ r in Ioo 0 R, ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal (2 * r * pansuProfile R r) :=
    lintegral_prod (f := fun a : ℝ × ℝ ↦ ENNReal.ofReal (2 * a.1 * pansuProfile R a.1))
      (hcont_f.comp continuous_fst).measurable.ennreal_ofReal.aemeasurable
  rw [hprod]; simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  have hint_f : IntegrableOn (fun r : ℝ ↦ 2 * r * pansuProfile R r) (Ioo 0 R) volume :=
    (hcont_f.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 R)] (fun r : ℝ ↦ 2 * r * pansuProfile R r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (by linarith [hr.1]) (pansuProfile_pos_of_lt hR hr.1.le hr.2).le
  rw [lintegral_mul_const _ hcont_f.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hint_f hnn,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    show ∫ r in (0 : ℝ)..R, 2 * r * pansuProfile R r =
      2 * ∫ r in (0 : ℝ)..R, r * pansuProfile R r by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring,
    integral_mul_pansuProfile hR, show π - -π = 2 * π by ring, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact horizontal surface area (perimeter) of the Pansu sphere:
`∫_{0}^{R} 4 π r √(f_R'(r)² + r²/4) dr = π² R³ / 2` for `R > 0`. -/
theorem pansuHorizSurfaceArea {R : ℝ} (hR : 0 < R) :
    ∫ r in Ioo 0 R, 4 * π * r * √((deriv (pansuProfile R) r) ^ 2 + r ^ 2 / 4) =
      π ^ 2 * R ^ 3 / 2 := by
  have hcongr : EqOn (fun r ↦ 4 * π * r * √((deriv (pansuProfile R) r) ^ 2 + r ^ 2 / 4))
      (fun r ↦ 2 * π * R * (r ^ 2 / √(R ^ 2 - r ^ 2))) (Ioo 0 R) := fun r hr ↦ by
    dsimp only; have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos := Real.sqrt_pos.mpr hpos
    have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
    rw [(hasDerivAt_pansuProfile hR (by rw [abs_of_pos hr.1]; exact hr.2)).deriv,
      show (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) ^ 2 + r ^ 2 / 4 =
        (r * R) ^ 2 / (4 * (R ^ 2 - r ^ 2)) by field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith [mul_pos hr.1 hR]),
      show 4 * (R ^ 2 - r ^ 2) = 2 ^ 2 * (R ^ 2 - r ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hsq_pos.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun r ↦ (1 / 2) * R ^ 2 * Real.arcsin (r / R) - (1 / 2) * r * √(R ^ 2 - r ^ 2)
  have hG_cont : ContinuousOn G (Icc 0 R) := by
    have h1 : Continuous (fun r : ℝ ↦ Real.arcsin (r / R)) :=
      Real.continuous_arcsin.comp (continuous_id.div_const R)
    have h2 : Continuous (fun r : ℝ ↦ √(R ^ 2 - r ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    exact Continuous.continuousOn (by fun_prop)
  have hG_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt G (r ^ 2 / √(R ^ 2 - r ^ 2)) r := fun r hr ↦ by
    have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos := Real.sqrt_pos.mpr hpos
    have h1 := (hasDerivAt_arcsin_div hR (by rw [abs_of_pos hr.1]; exact hr.2)).const_mul
      ((1 / 2) * R ^ 2)
    have h2 := ((hasDerivAt_id r).const_mul (1 / 2 : ℝ)).fun_mul
      (hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos)
    refine (h1.fun_sub h2).congr_deriv ?_
    have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hsq_pos.ne']; rw [hsq]; ring
  have hint : IntervalIntegrable (fun r ↦ r ^ 2 / √(R ^ 2 - r ^ 2)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num))
    have hsub : IntervalIntegrable (fun r : ℝ ↦ (R - r) ^ (-(1 / 2 : ℝ))) volume 0 R := by
      simpa using (hbase.comp_sub_left R).symm
    have hdom : IntegrableOn (fun r : ℝ ↦ (R ^ 2 / √R) * (R - r) ^ (-(1 / 2 : ℝ)))
        (Ioo 0 R) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hsub).const_mul (R ^ 2 / √R)
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ 2 / √(R ^ 2 - r ^ 2))
        (volume.restrict (Ioo 0 R)) :=
      ((continuous_pow 2).measurable.div (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_pow 2))).measurable).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hRm : 0 < R - r := sub_pos.mpr hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hge : √R * √(R - r) ≤ √(R ^ 2 - r ^ 2) := by
      rw [← Real.sqrt_mul hR.le]; exact Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2])
    refine (div_le_div₀ (sq_nonneg R) (by nlinarith [hr.1, hr.2]) (by positivity) hge).trans_eq ?_
    rw [Real.rpow_neg hRm.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hR).ne', (Real.sqrt_pos.mpr hRm).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_cont hG_deriv hint]
  simp only [G, div_self hR.ne', zero_div, Real.arcsin_one, Real.arcsin_zero, sub_self,
    Real.sqrt_zero, mul_zero, zero_mul, sub_zero]
  ring

end PansuSphere

/-! ### 4. Korányi Ball, Euclidean Ball, Evolving Korányi Sphere, and CC-Ball Curvature -/

section ComparisonBalls

/-- Open Korányi ball `B_K(0, R) = {(x, y, z) | (x² + y²)² + 16 z² < R⁴}`. -/
def koranyiBall (R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 < R ^ 4}

@[simp] lemma mem_koranyiBall_iff {R : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ koranyiBall R ↔ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 < R ^ 4 := Iff.rfl

/-- Radial profile `f_K(r) = (1/4) √(R⁴ - r⁴)` of the Korányi ball `B_K(0, R)`. -/
def koranyiProfile (R r : ℝ) : ℝ := (1 / 4) * √(R ^ 4 - r ^ 4)

lemma koranyiProfile_def (R r : ℝ) : koranyiProfile R r = (1 / 4) * √(R ^ 4 - r ^ 4) := rfl

@[simp] lemma koranyiProfile_self (R : ℝ) : koranyiProfile R R = 0 := by simp [koranyiProfile]

/-- Level-set defining function `(x² + y²)² + 16 z² + 12 t (x² + y²) + 12 t² - R⁴` of the
Korányi sphere evolving under horizontal mean curvature flow. -/
def koranyiFlowLevel (R t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 + 12 * t * (p.1 ^ 2 + p.2.1 ^ 2) + 12 * t ^ 2 - R ^ 4

lemma koranyiFlowLevel_def (R t : ℝ) (p : ℝ × ℝ × ℝ) :
    koranyiFlowLevel R t p =
      (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 + 12 * t * (p.1 ^ 2 + p.2.1 ^ 2) +
        12 * t ^ 2 - R ^ 4 := rfl

/-- Parabolic space-time scaling of the evolving Korányi level function. -/
theorem koranyiFlowLevel_scaling (l R t : ℝ) (p : ℝ × ℝ × ℝ) :
    koranyiFlowLevel (l * R) (l ^ 2 * t) (l * p.1, l * p.2.1, l ^ 2 * p.2.2) =
      l ^ 4 * koranyiFlowLevel R t p := by simp only [koranyiFlowLevel]; ring

/-- Parabolic space-time scaling of the evolving Korányi sublevel sets:
`δ_l(B_K^t(0, R)) = B_K^{l² t}(0, l R)` for `l > 0`. -/
theorem koranyiFlowSublevel_scaling {l : ℝ} (hl : 0 < l) (R t : ℝ) :
    (fun p : ℝ × ℝ × ℝ ↦ (l * p.1, l * p.2.1, l ^ 2 * p.2.2)) ''
        {p | koranyiFlowLevel R t p < 0} =
      {p | koranyiFlowLevel (l * R) (l ^ 2 * t) p < 0} := by
  ext q; rw [mem_dilation_image_iff hl, mem_ofPred_eq, mem_ofPred_eq]
  have hsc := koranyiFlowLevel_scaling l R t (pDil l⁻¹ q)
  change koranyiFlowLevel (l * R) (l ^ 2 * t) (pDil l (pDil l⁻¹ q)) =
    l ^ 4 * koranyiFlowLevel R t (pDil l⁻¹ q) at hsc
  rw [pDil_inv_cancel hl.ne' q] at hsc; rw [hsc]
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg (pow_pos hl 4) h, fun h ↦ by nlinarith [pow_pos hl 4]⟩

/-- Radial profile `(1/4) √(R⁴ - r⁴ - 12 t r² - 12 t²)` of the evolving Korányi sphere. -/
def koranyiFlowProfile (R t r : ℝ) : ℝ :=
  (1 / 4) * √(R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2)

lemma koranyiFlowProfile_def (R t r : ℝ) :
    koranyiFlowProfile R t r = (1 / 4) * √(R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) := rfl

@[simp] lemma koranyiFlowProfile_zero_time (R r : ℝ) :
    koranyiFlowProfile R 0 r = koranyiProfile R r := by simp [koranyiFlowProfile, koranyiProfile]

private lemma hasDerivAt_koranyiFlowProfile {R t r : ℝ}
    (hQ : 0 < R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) :
    HasDerivAt (koranyiFlowProfile R t)
      (-r * (r ^ 2 + 6 * t) / (2 * √(R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2))) r := by
  have hQd := (((hasDerivAt_pow 4 r).const_sub (R ^ 4)).fun_sub
    ((hasDerivAt_pow 2 r).const_mul (12 * t))).sub_const (12 * t ^ 2)
  refine ((hasDerivAt_sqrt_comp hQd hQ).const_mul (1 / 4 : ℝ)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_deriv_koranyiFlowProfile {R t r : ℝ}
    (hQ : 0 < R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) :
    HasDerivAt (deriv (koranyiFlowProfile R t))
      (-((3 * r ^ 2 + 6 * t) * (R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) +
          2 * r ^ 2 * (r ^ 2 + 6 * t) ^ 2) /
        (2 * (R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) ^ ((3 : ℝ) / 2))) r := by
  have hsq_pos := Real.sqrt_pos.mpr hQ
  have hev : deriv (koranyiFlowProfile R t) =ᶠ[𝓝 r]
      (fun u ↦ -u * (u ^ 2 + 6 * t) / (2 * √(R ^ 4 - u ^ 4 - 12 * t * u ^ 2 - 12 * t ^ 2))) := by
    have hopen : IsOpen {u : ℝ | 0 < R ^ 4 - u ^ 4 - 12 * t * u ^ 2 - 12 * t ^ 2} :=
      isOpen_lt continuous_const (((continuous_const.sub (continuous_pow 4)).sub
        (continuous_const.mul (continuous_pow 2))).sub continuous_const)
    filter_upwards [hopen.mem_nhds hQ] with u hu; exact (hasDerivAt_koranyiFlowProfile hu).deriv
  have hd_num := ((hasDerivAt_id r).fun_neg).fun_mul ((hasDerivAt_pow 2 r).add_const (6 * t))
  have hQd := (((hasDerivAt_pow 4 r).const_sub (R ^ 4)).fun_sub
    ((hasDerivAt_pow 2 r).const_mul (12 * t))).sub_const (12 * t ^ 2)
  have hd_den := (hasDerivAt_sqrt_comp hQd hQ).const_mul 2
  refine ((hd_num.fun_div hd_den (by positivity)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rpow_three_halves hQ]
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  set Q := R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2
  set s := √Q
  have hsq : s ^ 2 = Q := Real.sq_sqrt hQ.le
  have hs0 : s ≠ 0 := hsq_pos.ne'
  have hnum : (-1 * (r ^ 2 + 6 * t) + -r * (2 * r)) * (2 * s) -
      -r * (r ^ 2 + 6 * t) * (2 * ((-(4 * r ^ 3) - 12 * t * (2 * r)) / (2 * s))) =
      -((3 * r ^ 2 + 6 * t) * Q + 2 * r ^ 2 * (r ^ 2 + 6 * t) ^ 2) * 2 / s := by
    field_simp [hs0]; rw [hsq]; ring
  rw [hnum, show (2 * s) ^ 2 = 4 * Q by rw [mul_pow, hsq]; ring]
  field_simp [hQ.ne', hs0]; ring

/-- Exact horizontal mean curvature of the evolving Korányi sphere:
`H_ℍ = (3 r² + 6 t) / (r √(R⁴ + 24 t²))` whenever `r > 0` and `R⁴ - r⁴ - 12 t r² - 12 t² > 0`. -/
theorem axialHorizMeanCurv_koranyiFlowProfile {R t r : ℝ} (hr0 : 0 < r)
    (hQ : 0 < R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2) :
    axialHorizMeanCurv (koranyiFlowProfile R t) r =
      (3 * r ^ 2 + 6 * t) / (r * √(R ^ 4 + 24 * t ^ 2)) := by
  set Q : ℝ := R ^ 4 - r ^ 4 - 12 * t * r ^ 2 - 12 * t ^ 2
  have hsum : Q + (r ^ 2 + 6 * t) ^ 2 = R ^ 4 + 24 * t ^ 2 := by dsimp [Q]; ring
  have hA : 0 < R ^ 4 + 24 * t ^ 2 := by linarith [sq_nonneg (r ^ 2 + 6 * t)]
  have hsq_Q := Real.sqrt_pos.mpr hQ; have hsq_A := Real.sqrt_pos.mpr hA
  have hsqQ : √Q ^ 2 = Q := Real.sq_sqrt hQ.le
  rw [axialHorizMeanCurv_def, (hasDerivAt_koranyiFlowProfile hQ).deriv,
    (hasDerivAt_deriv_koranyiFlowProfile hQ).deriv]
  change -((1 / 4) * r ^ 2 * (-((3 * r ^ 2 + 6 * t) * Q + 2 * r ^ 2 * (r ^ 2 + 6 * t) ^ 2) /
      (2 * Q ^ ((3 : ℝ) / 2))) + r⁻¹ * (-r * (r ^ 2 + 6 * t) / (2 * √Q)) ^ 3) /
    ((-r * (r ^ 2 + 6 * t) / (2 * √Q)) ^ 2 + r ^ 2 / 4) ^ ((3 : ℝ) / 2) =
    (3 * r ^ 2 + 6 * t) / (r * √(R ^ 4 + 24 * t ^ 2))
  have hbase : (-r * (r ^ 2 + 6 * t) / (2 * √Q)) ^ 2 + r ^ 2 / 4 =
      r ^ 2 * (R ^ 4 + 24 * t ^ 2) / (4 * Q) := by
    rw [div_pow, mul_pow, show (2 * √Q) ^ 2 = 4 * Q by rw [mul_pow, hsqQ]; ring]
    field_simp [hQ.ne']; linear_combination r ^ 2 * hsum
  have hnum : -((1 / 4) * r ^ 2 * (-((3 * r ^ 2 + 6 * t) * Q + 2 * r ^ 2 * (r ^ 2 + 6 * t) ^ 2) /
      (2 * (Q * √Q))) + r⁻¹ * (-r * (r ^ 2 + 6 * t) / (2 * √Q)) ^ 3) =
      r ^ 2 * (3 * r ^ 2 + 6 * t) * (R ^ 4 + 24 * t ^ 2) / (8 * Q * √Q) := by
    rw [div_pow, mul_pow, show (2 * √Q) ^ 3 = 8 * (Q * √Q) by
      rw [mul_pow, show √Q ^ 3 = Q * √Q by rw [pow_succ, hsqQ]]; ring]
    field_simp [hr0.ne', hQ.ne', hsq_Q.ne']
    linear_combination -r ^ 2 * (3 * r ^ 2 + 6 * t) * hsum
  have hden : (r ^ 2 * (R ^ 4 + 24 * t ^ 2) / (4 * Q)) ^ ((3 : ℝ) / 2) =
      r ^ 3 * (R ^ 4 + 24 * t ^ 2) * √(R ^ 4 + 24 * t ^ 2) / (8 * Q * √Q) := by
    rw [rpow_three_halves (by positivity : 0 < r ^ 2 * (R ^ 4 + 24 * t ^ 2) / (4 * Q)),
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le,
      show 4 * Q = 2 ^ 2 * Q by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hQ.ne', hsq_Q.ne']; ring
  rw [hbase, rpow_three_halves hQ, hnum, hden]
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hA0 : R ^ 4 + 24 * t ^ 2 ≠ 0 := hA.ne'
  rw [div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero (by norm_num) hQ0) hsq_Q.ne')]
  have hfact : r ^ 2 * (3 * r ^ 2 + 6 * t) * (R ^ 4 + 24 * t ^ 2) /
      (r ^ 3 * (R ^ 4 + 24 * t ^ 2) * √(R ^ 4 + 24 * t ^ 2)) =
      (3 * r ^ 2 + 6 * t) / (r * √(R ^ 4 + 24 * t ^ 2)) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hr0.ne') hA0) hsq_A.ne')
      (mul_ne_zero hr0.ne' hsq_A.ne')]
    ring
  exact hfact

/-- Horizontal mean curvature of the Korányi sphere: `H_ℍ = 3 r / R²` for `0 < r < R`. -/
theorem axialHorizMeanCurv_koranyiProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialHorizMeanCurv (koranyiProfile R) r = 3 * r / R ^ 2 := by
  have hR := hr0.trans hrR
  have hQ : 0 < R ^ 4 - r ^ 4 - 12 * 0 * r ^ 2 - 12 * 0 ^ 2 := by
    have : r ^ 4 < R ^ 4 := by gcongr
    linarith
  have h := axialHorizMeanCurv_koranyiFlowProfile hr0 hQ
  rw [show koranyiFlowProfile R 0 = koranyiProfile R by
    ext u; exact koranyiFlowProfile_zero_time R u] at h
  rw [h, show R ^ 4 + 24 * (0 : ℝ) ^ 2 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg R)]
  field_simp [hr0.ne', hR.ne']; ring

/-- Bounds `0 ≤ axialHorizMeanCurv (koranyiProfile R) r ≤ 3 / R` on `(0, R)`. -/
theorem axialHorizMeanCurv_koranyiProfile_bounds {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    0 ≤ axialHorizMeanCurv (koranyiProfile R) r ∧
      axialHorizMeanCurv (koranyiProfile R) r ≤ 3 / R := by
  have hR := hr0.trans hrR; rw [axialHorizMeanCurv_koranyiProfile hr0 hrR]
  exact ⟨by positivity, (div_le_div_iff₀ (sq_pos_of_pos hR) hR).mpr (by nlinarith)⟩

/-- First Euclidean principal curvature of the Korányi sphere at radius `r ∈ (0, R)`. -/
theorem axialEucPrincipalCurv₁_koranyiProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialEucPrincipalCurv₁ (koranyiProfile R) r =
      4 * r ^ 2 * (3 * R ^ 4 - r ^ 4) / (4 * (R ^ 4 - r ^ 4) + r ^ 6) ^ ((3 : ℝ) / 2) := by
  have h4 : r ^ 4 < R ^ 4 := by gcongr
  have hpos : 0 < R ^ 4 - r ^ 4 := by linarith
  have hQ : 0 < R ^ 4 - r ^ 4 - 12 * 0 * r ^ 2 - 12 * 0 ^ 2 := by linarith
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hA : 0 < 4 * (R ^ 4 - r ^ 4) + r ^ 6 := by positivity
  have hsq : √(R ^ 4 - r ^ 4) ^ 2 = R ^ 4 - r ^ 4 := Real.sq_sqrt hpos.le
  rw [show koranyiProfile R = koranyiFlowProfile R 0 by
      ext u; exact (koranyiFlowProfile_zero_time R u).symm,
    axialEucPrincipalCurv₁_def, (hasDerivAt_koranyiFlowProfile hQ).deriv,
    (hasDerivAt_deriv_koranyiFlowProfile hQ).deriv]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [show 1 + (-r * r ^ 2 / (2 * √(R ^ 4 - r ^ 4))) ^ 2 =
      (4 * (R ^ 4 - r ^ 4) + r ^ 6) / (4 * (R ^ 4 - r ^ 4)) by
      field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    Real.div_rpow hA.le (by positivity), Real.mul_rpow (by norm_num) hpos.le,
    rpow_four_three_halves]
  have hrp := Real.rpow_pos_of_pos hpos ((3 : ℝ) / 2)
  have hArp := Real.rpow_pos_of_pos hA ((3 : ℝ) / 2)
  field_simp [hrp.ne', hArp.ne']; ring

/-- Second Euclidean principal curvature of the Korányi sphere at radius `r ∈ (0, R)`. -/
theorem axialEucPrincipalCurv₂_koranyiProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialEucPrincipalCurv₂ (koranyiProfile R) r =
      r ^ 2 / (4 * (R ^ 4 - r ^ 4) + r ^ 6) ^ ((1 : ℝ) / 2) := by
  have h4 : r ^ 4 < R ^ 4 := by gcongr
  have hpos : 0 < R ^ 4 - r ^ 4 := by linarith
  have hQ : 0 < R ^ 4 - r ^ 4 - 12 * 0 * r ^ 2 - 12 * 0 ^ 2 := by linarith
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hA : 0 < 4 * (R ^ 4 - r ^ 4) + r ^ 6 := by positivity
  have hsq : √(R ^ 4 - r ^ 4) ^ 2 = R ^ 4 - r ^ 4 := Real.sq_sqrt hpos.le
  rw [show koranyiProfile R = koranyiFlowProfile R 0 by
      ext u; exact (koranyiFlowProfile_zero_time R u).symm,
    axialEucPrincipalCurv₂_def, (hasDerivAt_koranyiFlowProfile hQ).deriv]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [show 1 + (-r * r ^ 2 / (2 * √(R ^ 4 - r ^ 4))) ^ 2 =
      (4 * (R ^ 4 - r ^ 4) + r ^ 6) / (4 * (R ^ 4 - r ^ 4)) by
      field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    Real.div_rpow hA.le (by positivity), Real.mul_rpow (by norm_num) hpos.le,
    rpow_four_one_half, Real.sqrt_eq_rpow]
  have hrp := Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2)
  have hArp := Real.rpow_pos_of_pos hA ((1 : ℝ) / 2)
  field_simp [hr0.ne', hrp.ne', hArp.ne']

/-- The Korányi ball `B_K(0, R)` (`R > 0`) is strictly parabolic starshaped (also serving as a
canonical non-vacuity witness for `IsStrictlyParabolicStarshaped`). -/
theorem koranyiBall_isStrictlyParabolicStarshaped {R : ℝ} (hR : 0 < R) :
    IsStrictlyParabolicStarshaped (koranyiBall R)
      (fun p ↦ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 - R ^ 4) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 - R ^ 4
  have hF_cd : ContDiff ℝ 1 F :=
    (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).pow 2).add
      (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)) |>.sub contDiff_const
  have hBdd : Bornology.IsBounded (koranyiBall R) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R + R ^ 2 + 1, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; rw [mem_koranyiBall_iff] at hp
    have h1 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 < R ^ 4 := by nlinarith [sq_nonneg p.2.2]
    have h2 : 16 * p.2.2 ^ 2 < R ^ 4 := by nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]
    have hrad : p.1 ^ 2 + p.2.1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
    have hx : |p.1| ≤ R :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg p.2.1], by nlinarith [sq_nonneg p.2.1]⟩
    have hy : |p.2.1| ≤ R :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
    have hz : |p.2.2| ≤ R ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by nlinarith [sq_nonneg R]) (max_le (by nlinarith [sq_nonneg R]) (by linarith))
  have h0B : (0 : ℝ × ℝ × ℝ) ∈ koranyiBall R := by simp [koranyiBall, pow_pos hR 4]
  have hBeq : koranyiBall R = {p | F p < 0} := by ext p; simp [koranyiBall, F, sub_neg]
  have hBopen : IsOpen (koranyiBall R) := by
    rw [hBeq]; exact isOpen_lt hF_cd.continuous continuous_const
  have hFrEq : frontier (koranyiBall R) = {p | F p = 0} := by
    ext p; rw [hBopen.frontier_eq, Set.mem_sdiff, mem_ofPred_eq]
    refine ⟨fun ⟨hcl, hnot⟩ ↦ le_antisymm
      ((closure_minimal (fun q hq ↦ (hBeq ▸ hq).le)
        (isClosed_le hF_cd.continuous continuous_const)) hcl)
      (by by_contra hlt; push Not at hlt; exact hnot (by rw [hBeq]; exact hlt)),
      fun hFp ↦ ⟨?_, fun hm ↦ (by rw [hBeq] at hm; exact hm : F p < 0).ne hFp⟩⟩
    change p ∈ closure (koranyiBall R); rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ pDil (1 - 1 / ((n : ℝ) + 2)) p, fun n ↦ ?_, ?_⟩
    · let t : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp [t]; linarith
      have ht1 : t < 1 := by
        dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      rw [mem_koranyiBall_iff]
      have hpval : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 = R ^ 4 := by
        dsimp [F] at hFp; linarith
      rw [show ((t * p.1) ^ 2 + (t * p.2.1) ^ 2) ^ 2 + 16 * (t ^ 2 * p.2.2) ^ 2 =
          t ^ 4 * ((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) by ring, hpval]
      nlinarith [pow_lt_one₀ ht0.le ht1 (by norm_num : 4 ≠ 0), pow_pos hR 4]
    · have htlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp [add_assoc]; norm_num
        simpa using tendsto_const_nhds.sub hinv
      have hcomp := (continuous_pDil_left p).continuousAt.tendsto.comp htlim
      rwa [pDil_one] at hcomp
  refine ⟨hF_cd, hBdd, h0B, hBeq, hFrEq, fun p hp ↦ ?_⟩
  have hFp : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 = R ^ 4 := by
    rw [hFrEq] at hp; dsimp [F] at hp; linarith
  have hd2 : HasDerivAt (fun t : ℝ ↦ F (pDil t p)) (4 * R ^ 4) 1 := by
    rw [show (fun t : ℝ ↦ F (pDil t p)) = fun t : ℝ ↦ t ^ 4 * R ^ 4 - R ^ 4 by
      ext t; dsimp only [F, pDil]; rw [← hFp]; ring]
    simpa using ((hasDerivAt_pow 4 (1 : ℝ)).mul_const (R ^ 4)).sub_const (R ^ 4)
  have heq := (hasDerivAt_comp_pDil hF_cd p 1).unique hd2
  rw [pDil_one] at heq
  have hrad := mul_fderiv_pDil (F := F) p 1
  rw [one_mul, pDil_one] at hrad; rw [← hrad, heq]; positivity

/-- Explicit inclusion `pansuBall (R / 2) ⊆ koranyiBall R` for `R > 0`. -/
theorem pansuBall_subset_koranyiBall {R : ℝ} (hR : 0 < R) :
    pansuBall (R / 2) ⊆ koranyiBall R := by
  intro p hp; rw [mem_pansuBall_iff] at hp; rw [mem_koranyiBall_iff]
  have hr_lt : √(p.1 ^ 2 + p.2.1 ^ 2) < R / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R / 2)]; exact Real.sqrt_lt_sqrt (by positivity) hp.1
  have hprof_le : pansuProfile (R / 2) √(p.1 ^ 2 + p.2.1 ^ 2) ≤ π * (R / 2) ^ 2 / 8 := by
    rw [← pansuProfile_zero (R / 2)]
    exact pansuProfile_antitoneOn (half_pos hR) ⟨le_rfl, by positivity⟩
      ⟨Real.sqrt_nonneg _, hr_lt.le⟩ (Real.sqrt_nonneg _)
  have hz_lt : |p.2.2| < π * R ^ 2 / 32 := by linarith [hp.2]
  have h1 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 < R ^ 4 / 16 := by
    nlinarith [hp.1, sq_nonneg p.1, sq_nonneg p.2.1]
  have h2 : 16 * p.2.2 ^ 2 < R ^ 4 / 4 := by
    have hzp : p.2.2 ^ 2 < (π * R ^ 2 / 32) ^ 2 := by
      rw [← sq_abs p.2.2]
      exact sq_lt_sq' (by linarith [abs_nonneg p.2.2, Real.pi_pos, sq_nonneg R]) hz_lt
    have hpi2 : π ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith [pow_pos hR 4]
  linarith [pow_pos hR 4]

/-- Explicit inclusion `koranyiBall R ⊆ pansuBall (2 * R)` for `R > 0`. -/
theorem koranyiBall_subset_pansuBall {R : ℝ} (hR : 0 < R) :
    koranyiBall R ⊆ pansuBall (2 * R) := by
  intro p hp; rw [mem_koranyiBall_iff] at hp; rw [mem_pansuBall_iff]
  have hrad4 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 < R ^ 4 := by nlinarith [sq_nonneg p.2.2]
  have hrad2 : p.1 ^ 2 + p.2.1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  refine ⟨by nlinarith, ?_⟩
  have hr_le : √(p.1 ^ 2 + p.2.1 ^ 2) ≤ R := by
    rw [← Real.sqrt_sq hR.le]; exact Real.sqrt_le_sqrt hrad2.le
  have hprof_ge := pansuProfile_antitoneOn (by positivity : 0 < 2 * R)
    ⟨Real.sqrt_nonneg _, by linarith⟩ ⟨hR.le, by linarith⟩ hr_le
  have harccos : Real.arccos (R / (2 * R)) = π / 3 := by
    rw [show R / (2 * R) = 1 / 2 by field_simp [hR.ne'], ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hval : pansuProfile (2 * R) R = π * R ^ 2 / 3 + (1 / 4) * R * √(3 * R ^ 2) := by
    rw [pansuProfile_def, harccos, show (2 * R) ^ 2 - R ^ 2 = 3 * R ^ 2 by ring]; ring
  have hz_lt : |p.2.2| < R ^ 2 / 4 := by
    have hz2 : p.2.2 ^ 2 < (R ^ 2 / 4) ^ 2 := by nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]
    rw [← sq_abs p.2.2] at hz2; nlinarith [abs_nonneg p.2.2, sq_nonneg R]
  have hsqrt_nn : 0 ≤ (1 / 4) * R * √(3 * R ^ 2) := by positivity
  nlinarith [Real.pi_gt_three, sq_pos_of_pos hR]

/-- Upper hemisphere profile `f_E(r) = √(R² - r²)` of the Euclidean ball `B_E(0, R)`. -/
def eucBallProfile (R r : ℝ) : ℝ := √(R ^ 2 - r ^ 2)

lemma eucBallProfile_def (R r : ℝ) : eucBallProfile R r = √(R ^ 2 - r ^ 2) := rfl

@[simp] lemma eucBallProfile_self (R : ℝ) : eucBallProfile R R = 0 := by simp [eucBallProfile]

private lemma hasDerivAt_eucBallProfile {R r : ℝ} (hpos : 0 < R ^ 2 - r ^ 2) :
    HasDerivAt (eucBallProfile R) (-r / √(R ^ 2 - r ^ 2)) r := by
  refine (hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_deriv_eucBallProfile {R r : ℝ} (hpos : 0 < R ^ 2 - r ^ 2) :
    HasDerivAt (deriv (eucBallProfile R)) (-R ^ 2 / (R ^ 2 - r ^ 2) ^ ((3 : ℝ) / 2)) r := by
  have hsq_pos := Real.sqrt_pos.mpr hpos
  have hev : deriv (eucBallProfile R) =ᶠ[𝓝 r] (fun t ↦ -t / √(R ^ 2 - t ^ 2)) := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.sub (continuous_pow 2))).mem_nhds hpos] with t ht
    exact (hasDerivAt_eucBallProfile ht).deriv
  have hd_den := hasDerivAt_sqrt_comp ((hasDerivAt_pow 2 r).const_sub (R ^ 2)) hpos
  refine (((hasDerivAt_id r).fun_neg.fun_div hd_den hsq_pos.ne').congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [rpow_three_halves hpos]
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring

/-- Horizontal mean curvature of the Euclidean sphere `∂B_E(0, R)`:
`H_ℍ = 2 (4 + R²) / (r (4 + R² - r²)^(3/2))` for `0 < r < R`. -/
theorem axialHorizMeanCurv_eucBallProfile {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    axialHorizMeanCurv (eucBallProfile R) r =
      2 * (4 + R ^ 2) / (r * (4 + R ^ 2 - r ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hsq_pos := Real.sqrt_pos.mpr hpos; have h4pos : 0 < 4 + R ^ 2 - r ^ 2 := by linarith
  have hsq : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  rw [axialHorizMeanCurv_def, (hasDerivAt_eucBallProfile hpos).deriv,
    (hasDerivAt_deriv_eucBallProfile hpos).deriv,
    show (-r / √(R ^ 2 - r ^ 2)) ^ 2 + r ^ 2 / 4 =
      r ^ 2 * (4 + R ^ 2 - r ^ 2) / (4 * (R ^ 2 - r ^ 2)) by
      field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (sq_nonneg r) h4pos.le,
    Real.mul_rpow (by norm_num) hpos.le, rpow_four_three_halves, rpow_three_halves hpos,
    show (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; norm_num]
  have h4rp := Real.rpow_pos_of_pos h4pos ((3 : ℝ) / 2)
  field_simp [hr0.ne', hpos.ne', hsq_pos.ne', h4rp.ne']; rw [hsq]; ring

/-- Strict horizontal mean convexity lower bound `H_ℍ ≥ 2 / (R √(4 + R²))` on the Euclidean
sphere `∂B_E(0, R)` for `0 < r < R`. -/
theorem axialHorizMeanCurv_eucBallProfile_ge {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    2 / (R * √(4 + R ^ 2)) ≤ axialHorizMeanCurv (eucBallProfile R) r := by
  have hR := hr0.trans hrR
  have h4pos : 0 < 4 + R ^ 2 - r ^ 2 := by nlinarith
  have h4R : 0 < 4 + R ^ 2 := by positivity
  rw [axialHorizMeanCurv_eucBallProfile hr0 hrR]
  have hden_le : r * (4 + R ^ 2 - r ^ 2) ^ ((3 : ℝ) / 2) ≤ R * ((4 + R ^ 2) * √(4 + R ^ 2)) := by
    rw [← rpow_three_halves h4R]
    exact mul_le_mul hrR.le (Real.rpow_le_rpow h4pos.le (by nlinarith) (by norm_num))
      (Real.rpow_nonneg h4pos.le _) hR.le
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (4 + R ^ 2))
    (mul_pos hr0 (Real.rpow_pos_of_pos h4pos _)) hden_le)
  have hsqrt_pos := Real.sqrt_pos.mpr h4R
  field_simp [hR.ne', h4R.ne', hsqrt_pos.ne']; exact le_rfl

/-- Explicit horizontal mean curvature function of the Carnot--Carathéodory sphere `∂B_CC(0, R)`
parametrized by the planar geodesic curvature `c ∈ (0, 2π / R)`. -/
def ccBallCurv (R c : ℝ) : ℝ :=
  (1 / 2) * (c / (2 * Real.sin (c * R / 2))) *
    ((Real.sin (c * R) - c * R * Real.cos (c * R)) /
      (Real.sin (c * R / 2) - c * R * Real.cos (c * R / 2) / 2))

lemma ccBallCurv_def (R c : ℝ) :
    ccBallCurv R c =
      (1 / 2) * (c / (2 * Real.sin (c * R / 2))) *
        ((Real.sin (c * R) - c * R * Real.cos (c * R)) /
          (Real.sin (c * R / 2) - c * R * Real.cos (c * R / 2) / 2)) := rfl

/-- At maximal/minimal height `c = π / R`, the CC-sphere curvature equals `π² / (4 R)`. -/
theorem ccBallCurv_pi_div {R : ℝ} (hR : 0 < R) :
    ccBallCurv R (π / R) = π ^ 2 / (4 * R) := by
  rw [ccBallCurv_def, div_mul_cancel₀ _ hR.ne', Real.sin_pi, Real.cos_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  field_simp [hR.ne']; ring

private lemma tendsto_ccRatio_zero :
    Tendsto (fun θ : ℝ ↦ (Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) /
      (Real.sin θ - θ * Real.cos θ)) (𝓝[>] 0) (𝓝 8) := by
  let f : ℝ → ℝ := fun θ ↦ Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ - θ * Real.cos θ
  have hf_d : ∀ θ, HasDerivAt f (8 * θ * Real.sin θ * Real.cos θ) θ := fun θ ↦ by
    have h1 := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
    have h2 := ((hasDerivAt_id θ).const_mul 2).fun_mul
      ((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2))
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [Function.comp_apply, id_eq, Real.sin_two_mul]; ring
  have hg_d : ∀ θ, HasDerivAt g (θ * Real.sin θ) θ := fun θ ↦
    ((Real.hasDerivAt_sin θ).fun_sub
      ((hasDerivAt_id θ).fun_mul (Real.hasDerivAt_cos θ))).congr_deriv (by simp)
  have hbound : ∀ θ ∈ Ioo 0 (π / 2), 8 * Real.cos θ ≤ f θ / g θ ∧ f θ / g θ ≤ 8 := fun θ hθ ↦ by
    have hg_mono : StrictMonoOn g (Icc 0 θ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
        (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg_d x).deriv]
          exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1
            (hx.2.trans (hθ.2.trans (by linarith [Real.pi_pos]))))
    have hg_pos : 0 < g θ := by
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]; exact hg_mono ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
      (fun x ↦ 8 * x * Real.sin x * Real.cos x) hθ.1
      (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hf_d x)
      g (fun x ↦ x * Real.sin x)
      (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_d x)
    have hξ_pos : 0 < ξ * Real.sin ξ := mul_pos hξ.1 (Real.sin_pos_of_pos_of_lt_pi hξ.1
      (hξ.2.trans (hθ.2.trans (by linarith [Real.pi_pos]))))
    simp only [f, g, mul_zero, Real.sin_zero, zero_mul, sub_zero] at hratio
    have hquot : f θ / g θ = 8 * Real.cos ξ := by
      rw [div_eq_iff hg_pos.ne']; exact mul_left_cancel₀ hξ_pos.ne' (by linarith)
    rw [hquot]
    have hcos_ge := (Real.strictAntiOn_cos
      ⟨hξ.1.le, hξ.2.le.trans (hθ.2.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩ hξ.2).le
    exact ⟨by linarith, by linarith [Real.cos_le_one ξ]⟩
  have hcos_lim : Tendsto (fun θ : ℝ ↦ 8 * Real.cos θ) (𝓝[>] 0) (𝓝 8) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.cos_zero] using h.const_mul (8 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hcos_lim tendsto_const_nhds
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos Real.pi_pos)) fun θ hθ ↦ (hbound θ hθ).1)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos Real.pi_pos)) fun θ hθ ↦ (hbound θ hθ).2)

/-- Near the equator `{z = 0}` (`c → 0⁺`), the CC-sphere curvature approaches `4 / R`. -/
theorem tendsto_ccBallCurv_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (ccBallCurv R) (𝓝[>] 0) (𝓝 (4 / R)) := by
  have hθ : Tendsto (fun c : ℝ ↦ c * R / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun c : ℝ ↦ c * R / 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)), by
      filter_upwards [self_mem_nhdsWithin] with c hc; exact div_pos (mul_pos hc hR) two_pos⟩
  have hsin_div : Tendsto (fun θ : ℝ ↦ θ / Real.sin θ) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    simpa [inv_div] using (h1.mono_left (nhdsWithin_mono 0
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))).inv₀ one_ne_zero
  have hprod := (tendsto_const_nhds (x := (1 / (2 * R) : ℝ))).mul
    ((hsin_div.comp hθ).mul (tendsto_ccRatio_zero.comp hθ))
  rw [show (1 / (2 * R)) * (1 * 8) = 4 / R by field_simp [hR.ne']; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c _
  simp only [Function.comp_apply, ccBallCurv_def, show 2 * (c * R / 2) = c * R by ring]
  field_simp [hR.ne']

/-- Near the vertical poles (`c → (2π / R)⁻`), the CC-sphere curvature diverges to `-∞`,
showing that Carnot--Carathéodory balls are not horizontally mean convex. -/
theorem tendsto_ccBallCurv_two_pi_div {R : ℝ} (hR : 0 < R) :
    Tendsto (ccBallCurv R) (𝓝[<] (2 * π / R)) atBot := by
  have hθ : Tendsto (fun c : ℝ ↦ c * R / 2) (𝓝[<] (2 * π / R)) (𝓝[<] π) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun c : ℝ ↦ c * R / 2) := by fun_prop
      have h := (hc.continuousAt (x := 2 * π / R)).tendsto
      rw [div_mul_cancel₀ _ hR.ne', mul_div_cancel_left₀ _ two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with c (hc : c < 2 * π / R)
      have hlt : c * R < 2 * π := by
        have := mul_lt_mul_of_pos_right hc hR; rwa [div_mul_cancel₀ _ hR.ne'] at this
      change c * R / 2 < π; linarith⟩
  have hsin_gt0 : Tendsto Real.sin (𝓝[<] π) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [Real.sin_pi] using (Real.continuous_sin.continuousAt (x := π)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio π)), by
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2⟩
  have hcoeff : Tendsto (fun θ : ℝ ↦
      (1 / (2 * R)) * θ * ((Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) /
        (Real.sin θ - θ * Real.cos θ))) (𝓝[<] π) (𝓝 (-π / R)) := by
    have hc1 : Continuous (fun θ : ℝ ↦ Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) := by fun_prop
    have hc2 : Continuous (fun θ : ℝ ↦ Real.sin θ - θ * Real.cos θ) := by fun_prop
    have hden_ne : Real.sin π - π * Real.cos π ≠ 0 := by
      rw [Real.sin_pi, Real.cos_pi]; nlinarith [Real.pi_pos]
    have h1 := ((tendsto_const_nhds (x := (1 / (2 * R) : ℝ))).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds)).mul
      ((hc1.continuousAt (x := π) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio π))).div
        (hc2.continuousAt (x := π) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio π))) hden_ne)
    have hval : (1 / (2 * R)) * π * ((Real.sin (2 * π) - 2 * π * Real.cos (2 * π)) /
        (Real.sin π - π * Real.cos π)) = -π / R := by
      rw [Real.sin_two_pi, Real.cos_two_pi, Real.sin_pi, Real.cos_pi]
      field_simp [hR.ne', Real.pi_ne_zero]; ring
    rwa [hval] at h1
  have hbot : Tendsto (fun θ : ℝ ↦
      ((1 / (2 * R)) * θ * ((Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) /
        (Real.sin θ - θ * Real.cos θ))) * (Real.sin θ)⁻¹) (𝓝[<] π) atBot :=
    (Filter.Tendsto.atTop_mul_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hR)
      (Filter.Tendsto.inv_tendsto_nhdsGT_zero hsin_gt0) hcoeff).congr fun θ ↦ mul_comm _ _
  refine (hbot.comp hθ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c _
  simp only [Function.comp_apply, ccBallCurv_def, show 2 * (c * R / 2) = c * R by ring]
  field_simp [hR.ne']

end ComparisonBalls

end Heisenberg
