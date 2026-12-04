module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Kelvin Transform and Conformal Intertwining of the Fractional Laplacian

On a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
order `s : ℝ`, inversion in the unit sphere `ι(x) = EuclideanGeometry.inversion (0 : E) 1 x`
(`ι(x) = ‖x‖⁻² • x` for `x ≠ 0`) stretches chordal distances conformally by `(‖x‖ ‖y‖)⁻¹` and
scales Lebesgue measure by `‖x‖^{-2n}`. Weighting precomposition with `ι` by `‖x‖^{2s - n}`
produces the **fractional Kelvin transform**
`K_s u(x) = ‖x‖^{2s - n} u(ι(x))` (`x ≠ 0`), `K_s u(0) = 0`.

This module develops:
1. **Definition and algebraic / regularity API**: `fracKelvinTransform` on Mathlib's canonical
   `EuclideanGeometry.inversion 0 1`, linearity, fixed unit-sphere values, involutivity on
   `E \ {0}`, `C^k` preservation, and a.e. strong measurability preservation.
2. **Exact `L_s(E)` norm isometry**: for `[Nontrivial E]` and `s : ℝ`,
   `weightedLsNorm s (fracKelvinTransform s u) = weightedLsNorm s u` and
   `MemWeightedLs s (fracKelvinTransform s u) ↔ MemWeightedLs s u`.
3. **Pointwise conformal intertwining of `fracLaplacianPointwise`**: for `[Nontrivial E]` and
   `0 < s < 1`, absolute integrability and principal-value convergence of the second-difference
   integral on `L_s(E) ∩ C^2`, Möbius ball inversion (`image_inversion_ball_eq_ball`), punctured
   `s`-harmonicity of `K_s 1`, and
   `(-Δ)^s (K_s u)(x) = ‖x‖^{-(n + 2s)} (-Δ)^s u(inversion 0 1 x)` without Fourier transforms.
4. **One-dimensional fractional Kelvin power profile**: on `ℝ`, for `0 < s < 1` and `-1 < α < 2s`,
   `u_α(y) = y_+^α` and `v_α = K_s u_α` belong to `L_s(ℝ)` and satisfy conformal intertwining.
5. **Non-vacuity witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.ConicalNonlocal.fracKelvinTransform`: the fractional Kelvin transform `K_s u` on a
  real inner product space `E`, defined via `EuclideanGeometry.inversion 0 1`.

## Main results

* `PaperLib.ConicalNonlocal.fracKelvinTransform_of_ne_zero`,
  `PaperLib.ConicalNonlocal.fracKelvinTransform_eq_mul_inv_norm_sq`,
  `PaperLib.ConicalNonlocal.fracKelvinTransform_of_norm_eq_one`,
  `PaperLib.ConicalNonlocal.fracKelvinTransform_fracKelvinTransform_of_ne_zero`,
  `PaperLib.ConicalNonlocal.ContDiffAt.fracKelvinTransform`,
  `PaperLib.ConicalNonlocal.ContDiffOn.fracKelvinTransform`,
  `PaperLib.ConicalNonlocal.AEStronglyMeasurable.fracKelvinTransform`:
  algebraic, involutive, smoothness, and measurability API for `fracKelvinTransform`.
* `PaperLib.ConicalNonlocal.weightedLsNorm_fracKelvinTransform`,
  `PaperLib.ConicalNonlocal.memWeightedLs_fracKelvinTransform_iff`,
  `PaperLib.ConicalNonlocal.memWeightedLs_fracKelvinTransform_const`:
  exact `L_s(E)` norm isometry and membership equivalence.
* `PaperLib.ConicalNonlocal.integrable_second_diff_div_norm_rpow_of_contDiffAt`,
  `PaperLib.ConicalNonlocal.tendsto_setIntegral_compl_ball_eq_second_diff`,
  `PaperLib.ConicalNonlocal.image_inversion_ball_eq_ball`,
  `PaperLib.ConicalNonlocal.integral_second_diff_div_norm_rpow_fracKelvinTransform_const`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_fracKelvinTransform_const`,
  `PaperLib.ConicalNonlocal.integral_second_diff_div_norm_rpow_fracKelvinTransform`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_fracKelvinTransform`:
  principal-value representation, Möbius ball inversion, punctured `s`-harmonicity of the
  Riesz--Kelvin weight, and conformal intertwining of `fracLaplacianPointwise`.
* `PaperLib.ConicalNonlocal.memWeightedLs_posHalfLine_rpow`,
  `PaperLib.ConicalNonlocal.fracKelvinTransform_posHalfLine_rpow_eq`,
  `PaperLib.ConicalNonlocal.memWeightedLs_fracKelvinTransform_posHalfLine_rpow`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_fracKelvinTransform_posHalfLine_rpow`:
  one-dimensional positive-half-line power profile under `fracKelvinTransform`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer-Verlag, Berlin, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*,
  Princeton University Press, 1971 (DOI: `10.1515/9781400883882`).
* K. Bogdan and T. Żak, *On Kelvin Transformation*, Journal of Theoretical Probability 19 (2006),
  89–120 (DOI: `10.1007/s10959-006-0003-8`).
* L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), 1245–1260 (DOI: `10.1080/03605300600987306`).
* M. M. Fall and T. Weth, *Nonexistence results for a class of fractional elliptic boundary value
  problems*, J. Funct. Anal. 263 (2012), 2205–2227 (DOI: `10.1016/j.jfa.2012.06.018`).
* X. Ros-Oton and J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up to
  the boundary*, J. Math. Pures Appl. 101 (2014), 275–302 (DOI: `10.1016/j.matpur.2013.06.003`).
* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer, Cham, 2016
  (DOI: `10.1007/978-3-319-28739-3`).
-/

public section

noncomputable section

namespace PaperLib.ConicalNonlocal

open EuclideanGeometry Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Definition, Algebraic API, and Smoothness of the Fractional Kelvin Transform -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **fractional Kelvin transform** of order `s` on a real inner product space `E`:
`K_s u(x) = ‖x‖ ^ (2 * s - finrank ℝ E) * u (EuclideanGeometry.inversion 0 1 x)` for `x ≠ 0`,
and `K_s u(0) = 0`. -/
def fracKelvinTransform (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0
  else ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u (inversion (0 : E) 1 x)

/-- Definitional formula for `fracKelvinTransform`. -/
theorem fracKelvinTransform_def (s : ℝ) (u : E → ℝ) (x : E) :
    fracKelvinTransform s u x =
      if ‖x‖ = 0 then 0
      else ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u (inversion (0 : E) 1 x) := by
  rw [fracKelvinTransform]

/-- By convention, `fracKelvinTransform` vanishes at the origin. -/
@[simp, grind =]
theorem fracKelvinTransform_zero (s : ℝ) (u : E → ℝ) :
    fracKelvinTransform s u (0 : E) = 0 := by
  simp [fracKelvinTransform_def]

/-- Evaluation of `fracKelvinTransform` away from the origin. -/
theorem fracKelvinTransform_of_ne_zero (s : ℝ) (u : E → ℝ) {x : E} (hx : x ≠ 0) :
    fracKelvinTransform s u x =
      ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u (inversion (0 : E) 1 x) := by
  simp [fracKelvinTransform_def, hx]

/-- Explicit radial coordinate-free formula for `fracKelvinTransform` away from the origin. -/
theorem fracKelvinTransform_eq_mul_inv_norm_sq (s : ℝ) (u : E → ℝ) {x : E} (hx : x ≠ 0) :
    fracKelvinTransform s u x =
      ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [fracKelvinTransform_of_ne_zero s u hx]; congr 2; simp [inversion, dist_zero_right, inv_pow]

@[simp, grind =]
theorem fracKelvinTransform_add (s : ℝ) (u v : E → ℝ) :
    fracKelvinTransform s (u + v) = fracKelvinTransform s u + fracKelvinTransform s v := by
  ext x; by_cases hx : x = 0 <;> simp [hx, fracKelvinTransform_of_ne_zero, mul_add]

@[simp, grind =]
theorem fracKelvinTransform_neg (s : ℝ) (u : E → ℝ) :
    fracKelvinTransform s (-u) = -fracKelvinTransform s u := by
  ext x; by_cases hx : x = 0 <;> simp [hx, fracKelvinTransform_of_ne_zero]

@[simp, grind =]
theorem fracKelvinTransform_sub (s : ℝ) (u v : E → ℝ) :
    fracKelvinTransform s (u - v) = fracKelvinTransform s u - fracKelvinTransform s v := by
  rw [sub_eq_add_neg, fracKelvinTransform_add, fracKelvinTransform_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem fracKelvinTransform_smul (s c : ℝ) (u : E → ℝ) :
    fracKelvinTransform s (c • u) = c • fracKelvinTransform s u := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · simp only [Pi.smul_apply, smul_eq_mul, fracKelvinTransform_of_ne_zero _ _ hx]; ring

theorem fracKelvinTransform_const_mul (s c : ℝ) (u : E → ℝ) (x : E) :
    fracKelvinTransform s (fun y ↦ c * u y) x = c * fracKelvinTransform s u x :=
  congrFun (fracKelvinTransform_smul s c u) x

@[simp, grind =]
theorem fracKelvinTransform_zero_fun (s : ℝ) :
    fracKelvinTransform s (0 : E → ℝ) = 0 := by
  ext x; by_cases hx : x = 0 <;> simp [hx, fracKelvinTransform_of_ne_zero]

/-- Every point on the unit sphere `‖x‖ = 1` is fixed in value by `fracKelvinTransform`. -/
theorem fracKelvinTransform_of_norm_eq_one (s : ℝ) (u : E → ℝ) {x : E} (hx : ‖x‖ = 1) :
    fracKelvinTransform s u x = u x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [fracKelvinTransform_of_ne_zero s u hx0, hx, Real.one_rpow, one_mul,
    inversion_of_mem_sphere (by simp [hx])]

/-- **Exact involutivity away from the origin**: `K_s (K_s u) x = u x` for every `x ≠ 0`. -/
theorem fracKelvinTransform_fracKelvinTransform_of_ne_zero (s : ℝ) (u : E → ℝ) {x : E}
    (hx : x ≠ 0) :
    fracKelvinTransform s (fracKelvinTransform s u) x = u x := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [fracKelvinTransform_of_ne_zero s _ hx, fracKelvinTransform_of_ne_zero s u (by simp [hx]),
    norm_inversion_zero_one, inversion_inversion (0 : E) one_ne_zero x, ← mul_assoc,
    Real.inv_rpow hxpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos (2 * s - n)).ne', one_mul]

/-- Evaluation of `fracKelvinTransform` on a constant function away from the origin. -/
theorem fracKelvinTransform_const_of_ne_zero (s c : ℝ) {x : E} (hx : x ≠ 0) :
    fracKelvinTransform s (fun _ : E ↦ c) x =
      ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * c :=
  fracKelvinTransform_of_ne_zero s (fun _ ↦ c) hx

/-- **Local smoothness preservation**: if `u` is `C^k` at `inversion 0 1 x` (`x ≠ 0`), then
`fracKelvinTransform s u` is `C^k` at `x`. -/
theorem ContDiffAt.fracKelvinTransform {k : ℕ∞ω} {s : ℝ} {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ k u (inversion (0 : E) 1 x)) :
    ContDiffAt ℝ k (PaperLib.ConicalNonlocal.fracKelvinTransform s u) x := by
  have hw : ContDiffAt ℝ k (fun y : E ↦ ‖y‖ ^ (2 * s - (Module.finrank ℝ E : ℝ))) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  refine (hw.mul (hu.comp x (contDiffAt_inversion hx))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact fracKelvinTransform_of_ne_zero s u hy

/-- **Set-level smoothness preservation**: if `u` is `C^k` on `Ω ⊆ {0}ᶜ`, then
`fracKelvinTransform s u` is `C^k` on `inversion 0 1 '' Ω`. -/
theorem ContDiffOn.fracKelvinTransform {k : ℕ∞ω} {s : ℝ} {u : E → ℝ} {Ω : Set E}
    (hΩ : Ω ⊆ ({0}ᶜ : Set E)) (hu : ContDiffOn ℝ k u Ω) :
    ContDiffOn ℝ k (PaperLib.ConicalNonlocal.fracKelvinTransform s u)
      (inversion (0 : E) 1 '' Ω) := by
  rintro x ⟨y, hyΩ, rfl⟩
  have hx0 : inversion (0 : E) 1 y ≠ 0 := by simp [show y ≠ 0 from hΩ hyΩ]
  have hw : ContDiffWithinAt ℝ k (fun z : E ↦ ‖z‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)))
      (inversion (0 : E) 1 '' Ω) (inversion (0 : E) 1 y) :=
    ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)).contDiffWithinAt
  have hmaps : MapsTo (inversion (0 : E) 1) (inversion (0 : E) 1 '' Ω) Ω := by
    rintro _ ⟨z, hz, rfl⟩; rwa [inversion_inversion (0 : E) one_ne_zero z]
  have huy : ContDiffWithinAt ℝ k u Ω (inversion (0 : E) 1 (inversion (0 : E) 1 y)) := by
    rw [inversion_inversion (0 : E) one_ne_zero y]; exact hu y hyΩ
  have hcomp := huy.comp (inversion (0 : E) 1 y) (contDiffAt_inversion hx0).contDiffWithinAt hmaps
  refine (hw.mul hcomp).congr (fun z hz ↦ ?_) (fracKelvinTransform_of_ne_zero s u hx0)
  rcases hz with ⟨w, hwΩ, rfl⟩
  exact fracKelvinTransform_of_ne_zero s u (by simp [show w ≠ 0 from hΩ hwΩ])

/-- **Möbius ball inversion formula**: for `x ≠ 0` and `0 < ε < ‖x‖`, unit-sphere inversion maps
`ball x ε` onto `ball ((‖x‖ ^ 2 - ε ^ 2)⁻¹ • x) (ε / (‖x‖ ^ 2 - ε ^ 2))`. -/
theorem image_inversion_ball_eq_ball {x : E} (hx : x ≠ 0) {ε : ℝ} (hε₀ : 0 < ε)
    (hεx : ε < ‖x‖) :
    inversion (0 : E) 1 '' ball x ε =
      ball ((‖x‖ ^ 2 - ε ^ 2)⁻¹ • x) (ε / (‖x‖ ^ 2 - ε ^ 2)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set D : ℝ := ‖x‖ ^ 2 - ε ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith [hxpos]
  set c : E := D⁻¹ • x; set r : ℝ := ε / D
  have hr : 0 < r := div_pos hε₀ hD
  ext z
  rw [image_eq_preimage_of_inverse (inversion_involutive (0 : E) one_ne_zero)
    (inversion_involutive (0 : E) one_ne_zero), mem_preimage, mem_ball, mem_ball,
    dist_eq_norm, dist_eq_norm]
  by_cases hz : z = 0
  · subst hz; rw [inversion_self, zero_sub, zero_sub, norm_neg, norm_neg]
    have hc : ‖c‖ = ‖x‖ / D := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), inv_mul_eq_div]
    exact iff_of_false (not_lt.mpr hεx.le)
      (by rw [hc]; exact not_lt.mpr (div_le_div_of_nonneg_right hεx.le hD.le))
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hιz : inversion (0 : E) 1 z = (‖z‖ ^ 2)⁻¹ • z := by
      simp [inversion, dist_zero_right, inv_pow]
    have hpoly : ‖z‖ ^ 2 * (‖inversion (0 : E) 1 z - x‖ ^ 2 - ε ^ 2) =
        D * (‖z - c‖ ^ 2 - r ^ 2) := by
      rw [hιz, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖)),
        Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
      have hL : ‖z‖ ^ 2 * (((‖z‖ ^ 2)⁻¹ * ‖z‖) ^ 2 - 2 * ((‖z‖ ^ 2)⁻¹ * ⟪z, x⟫_ℝ) +
          ‖x‖ ^ 2 - ε ^ 2) = 1 - 2 * ⟪z, x⟫_ℝ + D * ‖z‖ ^ 2 := by
        dsimp only [D]; field_simp [pow_ne_zero 2 hzpos.ne']; ring
      have hR : D * (‖z‖ ^ 2 - 2 * (D⁻¹ * ⟪z, x⟫_ℝ) + (D⁻¹ * ‖x‖) ^ 2 - (ε / D) ^ 2) =
          1 - 2 * ⟪z, x⟫_ℝ + D * ‖z‖ ^ 2 := by
        field_simp [hD.ne']; dsimp only [D]; ring
      dsimp only [r]; rw [hL, hR]
    have h1 : ‖inversion (0 : E) 1 z - x‖ < ε ↔
        ‖z‖ ^ 2 * (‖inversion (0 : E) 1 z - x‖ ^ 2 - ε ^ 2) < 0 := by
      rw [mul_neg_iff]
      have hz2pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzpos
      simp only [hz2pos, true_and, not_lt.mpr hz2pos.le, false_and, or_false, sub_neg]
      exact ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (inversion (0 : E) 1 z - x)]) h,
        fun h ↦ by nlinarith [norm_nonneg (inversion (0 : E) 1 z - x)]⟩
    have h2 : ‖z - c‖ < r ↔ D * (‖z - c‖ ^ 2 - r ^ 2) < 0 := by
      rw [mul_neg_iff]
      simp only [hD, true_and, not_lt.mpr hD.le, false_and, or_false, sub_neg]
      exact ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (z - c)]) h,
        fun h ↦ by nlinarith [norm_nonneg (z - c)]⟩
    rw [h1, hpoly, ← h2]

private lemma image_inversion_compl_zero :
    inversion (0 : E) 1 '' ({0}ᶜ : Set E) = ({0}ᶜ : Set E) := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨inversion (0 : E) 1 x, by simpa using hx, inversion_inversion _ one_ne_zero x⟩

private lemma hasFDerivWithinAt_inversion_zero_one {t : Set E} (ht₀ : (0 : E) ∉ t) :
    ∀ y ∈ t, HasFDerivWithinAt (inversion (0 : E) 1)
      (fderiv ℝ (inversion (0 : E) 1) y) t y := fun y hy ↦ by
  have hy0 : y ≠ 0 := fun h ↦ ht₀ (h ▸ hy)
  exact ((hasFDerivAt_inversion (c := (0 : E)) (R := 1) hy0).fderiv ▸
    hasFDerivAt_inversion (c := (0 : E)) (R := 1) hy0).hasFDerivWithinAt

private lemma image_inversion_compl_ball_sdiff_zero {x : E} (hx : x ≠ 0) {ε : ℝ}
    (hε₀ : 0 < ε) (hεx : ε < ‖x‖) :
    inversion (0 : E) 1 '' ((ball ((‖x‖ ^ 2 - ε ^ 2)⁻¹ • x) (ε / (‖x‖ ^ 2 - ε ^ 2)))ᶜ \ {0}) =
      (ball x ε)ᶜ \ {0} := by
  have himg := image_inversion_ball_eq_ball hx hε₀ hεx
  have hinv := inversion_involutive (0 : E) one_ne_zero
  ext y
  rw [image_eq_preimage_of_inverse hinv hinv, mem_preimage, Set.mem_sdiff, Set.mem_sdiff,
    mem_compl_iff, mem_compl_iff, mem_singleton_iff, mem_singleton_iff]
  have hmem_iff : inversion (0 : E) 1 y ∈
      ball ((‖x‖ ^ 2 - ε ^ 2)⁻¹ • x) (ε / (‖x‖ ^ 2 - ε ^ 2)) ↔ y ∈ ball x ε := by
    rw [← himg, image_eq_preimage_of_inverse hinv hinv, mem_preimage, hinv y]
  rw [hmem_iff, inversion_eq_center one_ne_zero]

private lemma fracKelvinTransform_const_inversion {s : ℝ} {z : E} (hz : z ≠ 0) :
    fracKelvinTransform s (fun _ : E ↦ 1) (inversion (0 : E) 1 z) =
      ‖z‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [fracKelvinTransform_const_of_ne_zero s 1 (by simp [hz]), mul_one, norm_inversion_zero_one,
    Real.inv_rpow hzpos.le, ← Real.rpow_neg hzpos.le]
  congr 1; ring

private lemma norm_sub_inversion_eq {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) :
    ‖x - inversion (0 : E) 1 z‖ = ‖x‖ * ‖inversion (0 : E) 1 x - z‖ / ‖z‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc ‖x - inversion (0 : E) 1 z‖
      = dist (inversion (0 : E) 1 (inversion (0 : E) 1 x)) (inversion (0 : E) 1 z) := by
          rw [inversion_inversion _ one_ne_zero x, dist_eq_norm]
    _ = 1 ^ 2 / (dist (inversion (0 : E) 1 x) 0 * dist z 0) * dist (inversion (0 : E) 1 x) z :=
          dist_inversion_inversion (by simp [hx]) hz 1
    _ = ‖x‖ * ‖inversion (0 : E) 1 x - z‖ / ‖z‖ := by
          rw [dist_zero_right, dist_zero_right, dist_eq_norm, norm_inversion_zero_one]
          field_simp [hxpos.ne', hzpos.ne']

/-- Local second-difference bound from `ContDiffAt ℝ 2 u x`. -/
private lemma exists_ball_second_diff_le_of_contDiffAt {u : E → ℝ} {x : E}
    (hC2 : ContDiffAt ℝ 2 u x) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ h ∈ ball (0 : E) ρ,
      |u (x + h) + u (x - h) - 2 * u x| ≤ 2 * M * ‖h‖ ^ 2 := by
  set M : ℝ := ‖iteratedFDeriv ℝ 2 u x‖ + 1
  have hev_bd : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M :=
    ((hC2.continuousAt_iteratedFDeriv (by norm_num)).norm.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ hy ↦ hy.le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hC2.eventually (by simp)).and hev_bd)
  refine ⟨r / 2, half_pos hr, M, by dsimp only [M]; positivity, fun h hh ↦ ?_⟩
  have hh_lt : ‖h‖ < r / 2 := by simpa [mem_ball, dist_zero_right] using hh
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • h ∈ ball x r ∧ x - t • h ∈ ball x r := fun t ht ↦ by
    have hth : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith,
      by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith⟩
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun τ : ℝ ↦ x - τ • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hf1 : HasDerivAt (fun τ : ℝ ↦ u (x + τ • h)) (fderiv ℝ u (x + t • h) h) t :=
      ((hball (hmem_t t ht).1).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
    have hf2 : HasDerivAt (fun τ : ℝ ↦ u (x - τ • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using
        ((hball (hmem_t t ht).2).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h2
    convert (hf1.add hf2).sub_const (2 * u x) using 1
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hseg : ∀ y ∈ ball x r, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := fun y hy ↦ by
      have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ u) y‖ = ‖iteratedFDeriv ℝ 2 u y‖ :=
        norm_iteratedFDeriv_fderiv
      rw [norm_iteratedFDeriv_one] at hn; exact hn ▸ (hball hy).2
    have hfd_diff : ∀ y ∈ ball x r, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
      ((hball hy).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hmv := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hfd_diff hseg
      (hmem_t t ht).2 (hmem_t t ht).1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = u (x + h) + u (x - h) - 2 * u x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

end Basic

/-! ### 2. Inversion Change-of-Variables Helpers and Exact `L_s(E)` Isometry -/

section WeightedLsIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma abs_det_fderiv_inversion_zero_one [Nontrivial E] {y : E} (hy : y ≠ 0) :
    |(fderiv ℝ (inversion (0 : E) 1) y).det| = ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  change |LinearMap.det (fderiv ℝ (inversion (0 : E) 1) y : E →ₗ[ℝ] E)| = _
  rw [det_fderiv_inversion, abs_neg, dist_zero_right, one_div, inv_pow,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hypos.le _)), Real.rpow_neg hypos.le,
    ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

variable [MeasurableSpace E] [BorelSpace E]

private lemma restrict_compl_zero [Nontrivial E] :
    (volume : Measure E).restrict ({0}ᶜ : Set E) = volume :=
  Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))

private lemma setIntegral_image_inversion [Nontrivial E] {t : Set E}
    (ht : MeasurableSet t) (ht₀ : (0 : E) ∉ t) (g : E → ℝ) :
    ∫ x in inversion (0 : E) 1 '' t, g x =
      ∫ y in t, ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) * g (inversion (0 : E) 1 y) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ht
    (hasFDerivWithinAt_inversion_zero_one ht₀) (inversion_injective (0 : E) one_ne_zero).injOn]
  refine setIntegral_congr_fun ht fun y hy ↦ ?_
  rw [smul_eq_mul, abs_det_fderiv_inversion_zero_one (fun h ↦ ht₀ (h ▸ hy))]

private lemma integrableOn_image_inversion_iff [Nontrivial E] {t : Set E}
    (ht : MeasurableSet t) (ht₀ : (0 : E) ∉ t) (g : E → ℝ) :
    IntegrableOn g (inversion (0 : E) 1 '' t) volume ↔
      IntegrableOn (fun y : E ↦
        ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) * g (inversion (0 : E) 1 y)) t volume := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ht
    (hasFDerivWithinAt_inversion_zero_one ht₀) (inversion_injective (0 : E) one_ne_zero).injOn]
  refine integrableOn_congr_fun (fun y hy ↦ ?_) ht
  rw [smul_eq_mul, abs_det_fderiv_inversion_zero_one (fun h ↦ ht₀ (h ▸ hy))]

private lemma measurable_inversion_zero_one : Measurable (inversion (0 : E) 1) := by
  have heq : inversion (0 : E) 1 = fun x : E ↦ (1 / dist x 0) ^ 2 • (x - 0) + 0 := by
    ext x; simp [inversion]
  rw [heq]
  exact (((measurable_const.div (measurable_id.dist measurable_const)).pow_const 2).smul
    (measurable_id.sub measurable_const)).add measurable_const

private lemma quasiMeasurePreserving_inversion_zero_one [Nontrivial E] :
    QuasiMeasurePreserving (inversion (0 : E) 1) (volume : Measure E) volume := by
  refine ⟨measurable_inversion_zero_one.aemeasurable, .mk fun A hA hA0 ↦ ?_⟩
  rw [Measure.map_apply measurable_inversion_zero_one hA]
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure E))
    (s := ({0}ᶜ : Set E)) (isClosed_singleton.isOpen_compl.measurableSet.nullMeasurableSet)
    (hasFDerivWithinAt_inversion_zero_one (by simp))
    (inversion_injective (0 : E) one_ne_zero).injOn
  rw [image_inversion_compl_zero, restrict_compl_zero] at hmap
  have hmeas_w : Measurable
      (fun x : E ↦ ENNReal.ofReal |(fderiv ℝ (inversion (0 : E) 1) x).det|) := by
    have heq : (fun x : E ↦ ENNReal.ofReal |(fderiv ℝ (inversion (0 : E) 1) x).det|) =
        fun x : E ↦ ENNReal.ofReal ((1 / dist x 0) ^ (2 * Module.finrank ℝ E)) := by
      ext x; congr 1
      change |LinearMap.det (fderiv ℝ (inversion (0 : E) 1) x : E →ₗ[ℝ] E)| = _
      rw [det_fderiv_inversion, abs_neg, abs_of_nonneg (by positivity)]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.div (measurable_id.dist measurable_const)).pow_const _)
  have hlint : ∫⁻ x in inversion (0 : E) 1 ⁻¹' A,
      ENNReal.ofReal |(fderiv ℝ (inversion (0 : E) 1) x).det| = 0 := by
    have h1 := congrArg (fun μ : Measure E ↦ μ A) hmap
    rw [hA0, Measure.map_apply measurable_inversion_zero_one hA,
      withDensity_apply _ (measurable_inversion_zero_one hA)] at h1
    exact h1
  have hae : ∀ᵐ x ∂(volume.restrict (inversion (0 : E) 1 ⁻¹' A)),
      ENNReal.ofReal |(fderiv ℝ (inversion (0 : E) 1) x).det| = 0 :=
    (lintegral_eq_zero_iff hmeas_w).mp hlint
  rw [ae_restrict_iff' (measurable_inversion_zero_one hA)] at hae
  have hae_zero : ∀ᵐ x ∂volume, x ∉ inversion (0 : E) 1 ⁻¹' A := by
    filter_upwards [hae, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx hx0 hxA
    have hdet_pos : 0 < |(fderiv ℝ (inversion (0 : E) 1) x).det| := by
      rw [abs_det_fderiv_inversion_zero_one hx0]
      exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _
    exact (ENNReal.ofReal_pos.mpr hdet_pos).ne' (hx hxA)
  exact measure_mono_null (fun _ hx ↦ hx) (compl_mem_ae_iff.mp hae_zero)

/-- **Measurability preservation**: `fracKelvinTransform s` preserves `AEStronglyMeasurable`. -/
theorem AEStronglyMeasurable.fracKelvinTransform {s : ℝ} {u : E → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (PaperLib.ConicalNonlocal.fracKelvinTransform s u) volume := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : PaperLib.ConicalNonlocal.fracKelvinTransform s u = 0 := by
      ext x; rw [Subsingleton.elim x 0, fracKelvinTransform_zero, Pi.zero_apply]
    rw [hzero]; exact aestronglyMeasurable_zero
  · have hcomp : AEStronglyMeasurable (u ∘ inversion (0 : E) 1) volume :=
      hu.comp_quasiMeasurePreserving quasiMeasurePreserving_inversion_zero_one
    have hw : AEStronglyMeasurable
        (fun x : E ↦ ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ))) volume :=
      (measurable_norm.pow_const _).aestronglyMeasurable
    refine (hw.mul hcomp).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
    exact (fracKelvinTransform_of_ne_zero s u hx).symm

private lemma kelvin_weight_cancel {r n s : ℝ} (hr : 0 < r) :
    r ^ (-(2 * n)) * (r⁻¹ ^ (2 * s - n) / (1 + (r⁻¹) ^ (n + 2 * s))) =
      1 / (1 + r ^ (n + 2 * s)) := by
  have h1 : r⁻¹ ^ (2 * s - n) = r ^ (n - 2 * s) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]; congr 1; ring
  have h2 : r⁻¹ ^ (n + 2 * s) = r ^ (-(n + 2 * s)) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  have h3 : r ^ (-(2 * n)) * r ^ (n - 2 * s) = r ^ (-(n + 2 * s)) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h4 : r ^ (n + 2 * s) * r ^ (-(n + 2 * s)) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hden1 : 0 < 1 + r ^ (-(n + 2 * s)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hr.le _)
  have hden2 : 0 < 1 + r ^ (n + 2 * s) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hr.le _)
  rw [h1, h2, mul_div_assoc', h3, div_eq_div_iff hden1.ne' hden2.ne']
  calc r ^ (-(n + 2 * s)) * (1 + r ^ (n + 2 * s))
      = r ^ (-(n + 2 * s)) + r ^ (n + 2 * s) * r ^ (-(n + 2 * s)) := by ring
    _ = 1 * (1 + r ^ (-(n + 2 * s))) := by rw [h4]; ring

/-- **Exact `L_s(E)` norm isometry**: on any nontrivial finite-dimensional real inner product
space `E` and for every `s : ℝ`,
`weightedLsNorm s (fracKelvinTransform s u) = weightedLsNorm s u`. -/
theorem weightedLsNorm_fracKelvinTransform [Nontrivial E] (s : ℝ) (u : E → ℝ) :
    weightedLsNorm s (fracKelvinTransform s u) = weightedLsNorm s u := by
  have hmeas0 : MeasurableSet ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl.measurableSet
  rw [weightedLsNorm_def, weightedLsNorm_def]
  have hL : (∫ x : E, |fracKelvinTransform s u x| /
        (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) =
      ∫ x in ({0}ᶜ : Set E), |fracKelvinTransform s u x| /
        (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by rw [restrict_compl_zero]
  have hR : (∫ y : E, |u y| / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) =
      ∫ y in ({0}ᶜ : Set E), |u y| / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    rw [restrict_compl_zero]
  rw [hL, hR]
  have himg := setIntegral_image_inversion (E := E) hmeas0 (by simp)
    (fun x : E ↦ |fracKelvinTransform s u x| / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
  rw [image_inversion_compl_zero] at himg
  rw [himg]
  refine setIntegral_congr_fun hmeas0 fun y hy ↦ ?_
  have hy0 : y ≠ 0 := hy; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  rw [fracKelvinTransform_of_ne_zero s u (by simp [hy0]),
    inversion_inversion (0 : E) one_ne_zero y, norm_inversion_zero_one, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hypos.le) _)]
  have hc := kelvin_weight_cancel (n := (Module.finrank ℝ E : ℝ)) (s := s) hypos
  calc ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
        (‖y‖⁻¹ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * |u y| /
          (1 + ‖y‖⁻¹ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
      = (‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
          (‖y‖⁻¹ ^ (2 * s - (Module.finrank ℝ E : ℝ)) /
            (1 + ‖y‖⁻¹ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))) * |u y| := by ring
    _ = |u y| / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by rw [hc]; ring

/-- **Exact `L_s(E)` membership invariance**: on any nontrivial finite-dimensional real inner
product space `E` and for every `s : ℝ`, `K_s u ∈ L_s(E) ↔ u ∈ L_s(E)`. -/
theorem memWeightedLs_fracKelvinTransform_iff [Nontrivial E] (s : ℝ) (u : E → ℝ) :
    MemWeightedLs s (fracKelvinTransform s u) ↔ MemWeightedLs s u := by
  have hmeas0 : MeasurableSet ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl.measurableSet
  have hmeas_iff : AEStronglyMeasurable (fracKelvinTransform s u) volume ↔
      AEStronglyMeasurable u volume := by
    refine ⟨fun hK ↦ (AEStronglyMeasurable.fracKelvinTransform (s := s) hK).congr ?_,
      AEStronglyMeasurable.fracKelvinTransform⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
    exact fracKelvinTransform_fracKelvinTransform_of_ne_zero s u hx
  have hint_iff :
      Integrable (fun x : E ↦ fracKelvinTransform s u x /
        (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume ↔
      Integrable (fun y : E ↦ u y /
        (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume := by
    have hL : Integrable (fun x : E ↦ fracKelvinTransform s u x /
          (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume ↔
        IntegrableOn (fun x : E ↦ fracKelvinTransform s u x /
          (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) ({0}ᶜ : Set E) volume := by
      rw [IntegrableOn, restrict_compl_zero]
    have hR : Integrable (fun y : E ↦ u y /
          (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume ↔
        IntegrableOn (fun y : E ↦ u y /
          (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) ({0}ᶜ : Set E) volume := by
      rw [IntegrableOn, restrict_compl_zero]
    rw [hL, hR]
    have himg := integrableOn_image_inversion_iff (E := E) hmeas0 (by simp)
      (fun x : E ↦ fracKelvinTransform s u x / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
    rw [image_inversion_compl_zero] at himg
    rw [himg]
    refine integrableOn_congr_fun (fun y hy ↦ ?_) hmeas0
    have hy0 : y ≠ 0 := hy; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [fracKelvinTransform_of_ne_zero s u (by simp [hy0]),
      inversion_inversion (0 : E) one_ne_zero y, norm_inversion_zero_one]
    have hc := kelvin_weight_cancel (n := (Module.finrank ℝ E : ℝ)) (s := s) hypos
    calc ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
          (‖y‖⁻¹ ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u y /
            (1 + ‖y‖⁻¹ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
        = (‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
            (‖y‖⁻¹ ^ (2 * s - (Module.finrank ℝ E : ℝ)) /
              (1 + ‖y‖⁻¹ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))) * u y := by ring
      _ = u y / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by rw [hc]; ring
  rw [memWeightedLs_iff, memWeightedLs_iff, hmeas_iff, hint_iff]

/-- For every `0 < s`, the Riesz--Kelvin weight `fracKelvinTransform s (fun _ ↦ 1)` belongs to
`L_s(E)`. -/
theorem memWeightedLs_fracKelvinTransform_const {s : ℝ} (hs : 0 < s) :
    MemWeightedLs (E := E) s (fracKelvinTransform s (fun _ : E ↦ 1)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : fracKelvinTransform s (fun _ : E ↦ (1 : ℝ)) = 0 := by
      ext x; rw [Subsingleton.elim x 0, fracKelvinTransform_zero, Pi.zero_apply]
    rw [hzero]; exact MemWeightedLs.zero s
  · exact (memWeightedLs_fracKelvinTransform_iff s (fun _ ↦ 1)).mpr (memWeightedLs_const hs 1)

end WeightedLsIsometry

/-! ### 3. Pointwise Principal Value and Conformal Intertwining of `fracLaplacianPointwise` -/

section ConformalIntertwining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exterior integrability of `y ↦ (u x - u y) / ‖x - y‖^{n + 2s}` on `(ball x ρ)ᶜ`. -/
private lemma integrableOn_sub_div_norm_rpow_compl_ball [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) {u : E → ℝ} (hu : MemWeightedLs s u) (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun y : E ↦ (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (ball x ρ)ᶜ volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hker0 : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) ρ)ᶜ volume :=
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
      (half_pos hρ)).mpr (by dsimp only [α]; linarith)).mono_set
      (compl_subset_compl.mpr (closedBall_subset_ball (half_lt_self hρ)))
  have hker : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-α)) (ball x ρ)ᶜ volume := by
    have hpre : (fun h : E ↦ x - h) ⁻¹' (ball x ρ)ᶜ = (ball (0 : E) ρ)ᶜ := by
      ext h; simp [mem_ball, dist_eq_norm]
    rw [← ((volume : Measure E).measurePreserving_sub_left x).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft x : E ≃ᵐ E).measurableEmbedding, hpre]
    exact hker0.congr (ae_of_all _ fun h ↦ by simp)
  have hu_ext : IntegrableOn (fun y : E ↦ u y / ‖x - y‖ ^ α) (ball x ρ)ᶜ volume := by
    set C : ℝ := ρ ^ (-α) + (‖x‖ / ρ + 1) ^ α
    have hmeas : AEStronglyMeasurable (fun y : E ↦ u y / ‖x - y‖ ^ α)
        (volume.restrict (ball x ρ)ᶜ) :=
      (hu.aestronglyMeasurable.restrict.mul
        ((measurable_const.sub measurable_id).norm.pow_const α).inv.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine (hu.integrable_weighted.norm.const_mul C).integrableOn.mono' hmeas
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun y hy ↦ ?_))
    have hge : ρ ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hρ hge
    have hy_le : ‖y‖ ≤ (‖x‖ / ρ + 1) * ‖x - y‖ := by
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      have hx_le : ‖x‖ ≤ (‖x‖ / ρ) * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; exact mul_le_mul_of_nonneg_left hge (norm_nonneg x)
      linarith
    have h1_le : 1 + ‖y‖ ^ α ≤ C * ‖x - y‖ ^ α := by
      have h1 : (1 : ℝ) ≤ ρ ^ (-α) * ‖x - y‖ ^ α := by
        calc (1 : ℝ) = ρ ^ (-α) * ρ ^ α := by
              rw [Real.rpow_neg hρ.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ α).ne']
          _ ≤ ρ ^ (-α) * ‖x - y‖ ^ α := by gcongr
      have h2 : ‖y‖ ^ α ≤ (‖x‖ / ρ + 1) ^ α * ‖x - y‖ ^ α := by
        calc ‖y‖ ^ α ≤ ((‖x‖ / ρ + 1) * ‖x - y‖) ^ α :=
              Real.rpow_le_rpow (norm_nonneg y) hy_le hα0.le
          _ = (‖x‖ / ρ + 1) ^ α * ‖x - y‖ ^ α := Real.mul_rpow (by positivity) hxy_pos.le
      dsimp only [C]; linarith
    have hden_pos : 0 < 1 + ‖y‖ ^ α :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg y) α)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hxy_pos α), abs_of_pos hden_pos,
      ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos α) hden_pos]
    calc |u y| * (1 + ‖y‖ ^ α) ≤ |u y| * (C * ‖x - y‖ ^ α) :=
          mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
      _ = C * |u y| * ‖x - y‖ ^ α := by ring
  refine ((hker.const_mul (u x)).sub hu_ext).congr (.of_forall fun y ↦ ?_)
  change u x * ‖x - y‖ ^ (-α) - u y / ‖x - y‖ ^ α = (u x - u y) / ‖x - y‖ ^ α
  rw [Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv, sub_div]

/-- Shifted exterior integrability helpers for `h ↦ (u x - u (x ± h)) / ‖h‖^{n + 2s}`. -/
private lemma integrableOn_sub_shift_compl_ball [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) {u : E → ℝ} (hu : MemWeightedLs s u) (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun h : E ↦ (u x - u (x + h)) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (ball (0 : E) ρ)ᶜ volume ∧
    IntegrableOn (fun h : E ↦ (u x - u (x - h)) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (ball (0 : E) ρ)ᶜ volume := by
  have hext := integrableOn_sub_div_norm_rpow_compl_ball hs₀ hu x hρ
  have hpre1 : (fun h : E ↦ x + h) ⁻¹' (ball x ρ)ᶜ = (ball (0 : E) ρ)ᶜ := by
    ext h; simp [mem_ball, dist_eq_norm]
  have hpre2 : (fun h : E ↦ x - h) ⁻¹' (ball x ρ)ᶜ = (ball (0 : E) ρ)ᶜ := by
    ext h; simp [mem_ball, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · have h1 := ((measurePreserving_add_left (volume : Measure E) x).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding).mpr hext
    rw [hpre1] at h1
    exact h1.congr (.of_forall fun h ↦ by simp [sub_add_cancel_left, norm_neg])
  · have h2 := (((volume : Measure E).measurePreserving_sub_left x).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft x : E ≃ᵐ E).measurableEmbedding).mpr hext
    rw [hpre2] at h2
    exact h2.congr (.of_forall fun h ↦ by simp)

/-- **Absolute integrability of the symmetric second-difference integrand**: for `[Nontrivial E]`,
`0 < s < 1`, `u ∈ L_s(E)`, and `ContDiffAt ℝ 2 u x`, the integrand defining
`fracLaplacianPointwise s u x` is Lebesgue integrable on `E`. -/
theorem integrable_second_diff_div_norm_rpow_of_contDiffAt [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} {x : E}
    (hu : MemWeightedLs s u) (hC2 : ContDiffAt ℝ 2 u x) :
    Integrable (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα0 : 0 < α := by dsimp only [α]; positivity
  obtain ⟨ρ, hρ, M, _, hsec⟩ := exists_ball_second_diff_le_of_contDiffAt hC2
  have hmeas : AEStronglyMeasurable
      (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) volume := by
    have hm1 := hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume x).quasiMeasurePreserving
    have hm2 := hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((volume : Measure E).measurePreserving_sub_left x).quasiMeasurePreserving
    exact (((hm1.add hm2).sub aestronglyMeasurable_const).mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hball : IntegrableOn (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α)
      (ball (0 : E) ρ) volume := by
    have hdom : IntegrableOn (fun h : E ↦ (2 * M) * ‖h‖ ^ (2 - α)) (ball (0 : E) ρ) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := ρ)
        (by dsimp only [α]; linarith)).const_mul (2 * M)
    refine hdom.mono' hmeas.restrict
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) α)]
    by_cases h0 : h = 0
    · subst h0; simp only [norm_zero, Real.zero_rpow hα0.ne', div_zero]; positivity
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      calc |u (x + h) + u (x - h) - 2 * u x| / ‖h‖ ^ α
          ≤ (2 * M * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr; exact hsec h hh
        _ = (2 * M) * (‖h‖ ^ (2 : ℝ) / ‖h‖ ^ α) := by rw [Real.rpow_two]; ring
        _ = (2 * M) * ‖h‖ ^ (2 - α) := by rw [← Real.rpow_sub hnp]
  have hcompl : IntegrableOn (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α)
      (ball (0 : E) ρ)ᶜ volume := by
    obtain ⟨hint1, hint2⟩ := integrableOn_sub_shift_compl_ball hs₀ hu x hρ
    refine (hint1.neg.sub hint2).congr (.of_forall fun h ↦ ?_)
    change -((u x - u (x + h)) / ‖h‖ ^ α) - (u x - u (x - h)) / ‖h‖ ^ α = _
    ring
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) ρ)]
  exact hball.union hcompl

/-- **Principal-value equivalence**: for `[Nontrivial E]`, `0 < s < 1`, `u ∈ L_s(E)`, and
`ContDiffAt ℝ 2 u x`, the exterior integrals `∫_{E \ B_ε(x)} (u x - u y) / ‖x - y‖^{n + 2s} dy`
converge as `ε → 0⁺` to `-(1 / 2)` times the symmetric second-difference integral. -/
theorem tendsto_setIntegral_compl_ball_eq_second_diff [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} {x : E}
    (hu : MemWeightedLs s u) (hC2 : ContDiffAt ℝ 2 u x) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y in (ball x ε)ᶜ,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0)
      (𝓝 (-(1 / 2) * ∫ h : E, (u (x + h) + u (x - h) - 2 * u x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set F : E → ℝ := fun h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α
  have hF_int : Integrable F volume :=
    integrable_second_diff_div_norm_rpow_of_contDiffAt hs₀ hs₁ hu hC2
  have heq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ y in (ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α) =
        -(1 / 2) * ∫ h in (ball (0 : E) ε)ᶜ, F h := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hint1, hint2⟩ := integrableOn_sub_shift_compl_ball hs₀ hu x hε
    have hpre1 : (fun h : E ↦ x + h) ⁻¹' (ball x ε)ᶜ = (ball (0 : E) ε)ᶜ := by
      ext h; simp [mem_ball, dist_eq_norm]
    have hpre2 : (fun h : E ↦ x - h) ⁻¹' (ball x ε)ᶜ = (ball (0 : E) ε)ᶜ := by
      ext h; simp [mem_ball, dist_eq_norm]
    have hI1 : ∫ y in (ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α =
        ∫ h in (ball (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α := by
      rw [← (measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding, hpre1]
      exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ by
        simp [sub_add_cancel_left, norm_neg]
    have hI2 : ∫ y in (ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α =
        ∫ h in (ball (0 : E) ε)ᶜ, (u x - u (x - h)) / ‖h‖ ^ α := by
      rw [← ((volume : Measure E).measurePreserving_sub_left x).setIntegral_preimage_emb
        (MeasurableEquiv.subLeft x : E ≃ᵐ E).measurableEmbedding, hpre2]
      exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ by simp
    have hsum : (∫ h in (ball (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α) +
        (∫ h in (ball (0 : E) ε)ᶜ, (u x - u (x - h)) / ‖h‖ ^ α) =
        -(∫ h in (ball (0 : E) ε)ᶜ, F h) := by
      rw [← integral_add hint1 hint2, ← integral_neg]
      exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by
        dsimp only [F]; ring
    linarith
  have htend_F : Tendsto (fun ε : ℝ ↦ ∫ h in (ball (0 : E) ε)ᶜ, F h) (𝓝[>] 0)
      (𝓝 (∫ h : E, F h)) := by
    have hrew : (fun ε : ℝ ↦ ∫ h in (ball (0 : E) ε)ᶜ, F h) =
        fun ε : ℝ ↦ ∫ h : E, (ball (0 : E) ε)ᶜ.indicator F h := by
      ext ε; rw [integral_indicator isOpen_ball.isClosed_compl.measurableSet]
    rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖F h‖)
      (.of_forall fun ε ↦ hF_int.aestronglyMeasurable.indicator
        isOpen_ball.isClosed_compl.measurableSet)
      (.of_forall fun ε ↦ .of_forall fun h ↦ by
        by_cases hh : h ∈ (ball (0 : E) ε)ᶜ
        · rw [indicator_of_mem hh]
        · rw [indicator_of_notMem hh, norm_zero]; exact norm_nonneg _)
      hF_int.norm ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with h hh
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hh)] with ε hε
    exact (indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hε.2.le) F).symm
  exact (htend_F.const_mul (-(1 / 2))).congr' (heq_ev.mono fun _ h ↦ h.symm)

/-- Symmetric-difference bound for complementary set integrals against a covering shell `S`. -/
private lemma abs_setIntegral_compl_sub_compl_le {B₁ B₂ S : Set E} {f : E → ℝ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hsub₁ : B₁ \ B₂ ⊆ S) (hsub₂ : B₂ \ B₁ ⊆ S)
    (hf₁ : IntegrableOn f B₁ᶜ volume) (hf₂ : IntegrableOn f B₂ᶜ volume)
    (hfS : IntegrableOn (fun y ↦ |f y|) S volume) :
    |(∫ y in B₁ᶜ, f y) - (∫ y in B₂ᶜ, f y)| ≤ 2 * ∫ y in S, |f y| := by
  have hun₁ : B₁ᶜ = (B₁ ∪ B₂)ᶜ ∪ (B₂ \ B₁) := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]; tauto
  have hun₂ : B₂ᶜ = (B₁ ∪ B₂)ᶜ ∪ (B₁ \ B₂) := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]; tauto
  have hI₁ : ∫ y in B₁ᶜ, f y = (∫ y in (B₁ ∪ B₂)ᶜ, f y) + ∫ y in B₂ \ B₁, f y := by
    conv_lhs => rw [hun₁]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ h1 (Or.inr h2.1))
      (hB₂.diff hB₁) (hf₁.mono_set (compl_subset_compl.mpr subset_union_left))
      (hf₁.mono_set fun _ hy ↦ hy.2)
  have hI₂ : ∫ y in B₂ᶜ, f y = (∫ y in (B₁ ∪ B₂)ᶜ, f y) + ∫ y in B₁ \ B₂, f y := by
    conv_lhs => rw [hun₂]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ h1 (Or.inl h2.1))
      (hB₁.diff hB₂) (hf₂.mono_set (compl_subset_compl.mpr subset_union_right))
      (hf₂.mono_set fun _ hy ↦ hy.2)
  rw [hI₁, hI₂, add_sub_add_left_eq_sub]
  have hb₁ : |∫ y in B₂ \ B₁, f y| ≤ ∫ y in S, |f y| :=
    abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hfS (.of_forall fun _ ↦ abs_nonneg _) hsub₂.eventuallySubset)
  have hb₂ : |∫ y in B₁ \ B₂, f y| ≤ ∫ y in S, |f y| :=
    abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hfS (.of_forall fun _ ↦ abs_nonneg _) hsub₁.eventuallySubset)
  linarith [abs_sub (∫ y in B₂ \ B₁, f y) (∫ y in B₁ \ B₂, f y)]

/-- Shared Möbius-crescent discrepancy vanishing lemma: for two families of balls `B(c₁ ε, r₁ ε)`
and `B(c₂ ε, r₂ ε)` around `x₀` whose radii are `Θ(ε)` and whose shell width is `O(ε²)`, the
difference of complementary singular integrals vanishes as `ε → 0⁺` for `0 < s < 1`. -/
private lemma tendsto_setIntegral_compl_ball_sub_compl_ball_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {v : E → ℝ} {x₀ : E}
    (hv : MemWeightedLs s v) (hC2 : ContDiffAt ℝ 2 v x₀)
    {c₁ c₂ : ℝ → E} {r₁ r₂ : ℝ → ℝ} {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlow₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε ≤ r₁ ε - ‖c₁ ε - x₀‖)
    (hlow₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε ≤ r₂ ε - ‖c₂ ε - x₀‖)
    (hhigh₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r₁ ε + ‖c₁ ε - x₀‖ ≤ b * ε)
    (hhigh₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r₂ ε + ‖c₂ ε - x₀‖ ≤ b * ε)
    (hwidth : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      max (r₁ ε + ‖c₁ ε - x₀‖) (r₂ ε + ‖c₂ ε - x₀‖) -
        min (r₁ ε - ‖c₁ ε - x₀‖) (r₂ ε - ‖c₂ ε - x₀‖) ≤ d * ε ^ 2) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ y in (ball (c₁ ε) (r₁ ε))ᶜ,
          (v x₀ - v y) / ‖x₀ - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) -
        (∫ y in (ball (c₂ ε) (r₂ ε))ᶜ,
          (v x₀ - v y) / ‖x₀ - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
  set n : ℕ := Module.finrank ℝ E; set α : ℝ := (n : ℝ) + 2 * s
  have hn1 : 1 ≤ n := Module.finrank_pos
  have h1α : 1 - α ≤ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    dsimp only [α]; linarith
  have hdiff := (hC2.differentiableAt (by norm_num)).hasFDerivAt
  set L : ℝ := 1 + ‖fderiv ℝ v x₀‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hlip_ev : ∀ᶠ y in 𝓝 x₀, |v x₀ - v y| ≤ L * ‖x₀ - y‖ := by
    filter_upwards [hdiff.isLittleO.bound zero_lt_one] with y hy
    rw [one_mul] at hy
    have htri : ‖v y - v x₀‖ ≤ L * ‖y - x₀‖ := by
      calc ‖v y - v x₀‖
          = ‖(v y - v x₀ - fderiv ℝ v x₀ (y - x₀)) + fderiv ℝ v x₀ (y - x₀)‖ := by abel_nf
        _ ≤ ‖v y - v x₀ - fderiv ℝ v x₀ (y - x₀)‖ + ‖fderiv ℝ v x₀ (y - x₀)‖ := norm_add_le _ _
        _ ≤ ‖y - x₀‖ + ‖fderiv ℝ v x₀‖ * ‖y - x₀‖ :=
            add_le_add hy (ContinuousLinearMap.le_opNorm _ _)
        _ = L * ‖y - x₀‖ := by dsimp only [L]; ring
    rwa [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at htri
  obtain ⟨ρ₀, hρ₀, hlip⟩ := Metric.eventually_nhds_iff.mp hlip_ev
  set ω₁ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  set C : ℝ := 2 * L * a ^ (1 - α) * ((n : ℝ) * b ^ (n - 1) * d * ω₁)
  set f : E → ℝ := fun y ↦ (v x₀ - v y) / ‖x₀ - y‖ ^ α
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫ y in (ball (c₁ ε) (r₁ ε))ᶜ, f y) - (∫ y in (ball (c₂ ε) (r₂ ε))ᶜ, f y)| ≤
        C * ε ^ (2 - 2 * s) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hρ₀ hb),
      hlow₁, hlow₂, hhigh₁, hhigh₂, hwidth] with ε (hε : 0 < ε) hε_small hl1 hl2 hh1 hh2 hw
    set rmin : ℝ := min (r₁ ε - ‖c₁ ε - x₀‖) (r₂ ε - ‖c₂ ε - x₀‖)
    set rmax : ℝ := max (r₁ ε + ‖c₁ ε - x₀‖) (r₂ ε + ‖c₂ ε - x₀‖)
    have hrmin_ge : a * ε ≤ rmin := le_min hl1 hl2
    have hrmin_pos : 0 < rmin := lt_of_lt_of_le (mul_pos ha hε) hrmin_ge
    have hrmax_le : rmax ≤ b * ε := max_le hh1 hh2
    have hrmax_lt : rmax < ρ₀ := lt_of_le_of_lt hrmax_le ((lt_div_iff₀' hb).mp hε_small.2)
    have hrmin_le_rmax : rmin ≤ rmax :=
      (min_le_left _ _).trans
        ((by linarith [norm_nonneg (c₁ ε - x₀)] : r₁ ε - ‖c₁ ε - x₀‖ ≤ r₁ ε + ‖c₁ ε - x₀‖).trans
          (le_max_left _ _))
    have hrmax_pos : 0 < rmax := lt_of_lt_of_le hrmin_pos hrmin_le_rmax
    set S : Set E := closedBall x₀ rmax \ ball x₀ rmin
    have hS_meas : MeasurableSet S :=
      isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
    have hball_sub : ∀ (c : E) (r : ℝ), rmin ≤ r - ‖c - x₀‖ → ball x₀ rmin ⊆ ball c r :=
      fun c r hcr y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        have : ‖y - c‖ ≤ ‖y - x₀‖ + ‖c - x₀‖ := by
          calc ‖y - c‖ = ‖(y - x₀) - (c - x₀)‖ := by abel_nf
            _ ≤ ‖y - x₀‖ + ‖c - x₀‖ := norm_sub_le _ _
        linarith
    have hball_sub₁ := hball_sub (c₁ ε) (r₁ ε) (min_le_left _ _)
    have hball_sub₂ := hball_sub (c₂ ε) (r₂ ε) (min_le_right _ _)
    have hsub_in : ∀ (c : E) (r : ℝ), r + ‖c - x₀‖ ≤ rmax → ball c r ⊆ closedBall x₀ rmax :=
      fun c r hcr y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy; rw [mem_closedBall, dist_eq_norm]
        have : ‖y - x₀‖ ≤ ‖y - c‖ + ‖c - x₀‖ := by
          calc ‖y - x₀‖ = ‖(y - c) + (c - x₀)‖ := by abel_nf
            _ ≤ ‖y - c‖ + ‖c - x₀‖ := norm_add_le _ _
        linarith
    have hsub₁ : ball (c₁ ε) (r₁ ε) \ ball (c₂ ε) (r₂ ε) ⊆ S := fun y ⟨hy1, hy2⟩ ↦
      ⟨hsub_in (c₁ ε) (r₁ ε) (le_max_left _ _) hy1, fun hy0 ↦ hy2 (hball_sub₂ hy0)⟩
    have hsub₂ : ball (c₂ ε) (r₂ ε) \ ball (c₁ ε) (r₁ ε) ⊆ S := fun y ⟨hy2, hy1⟩ ↦
      ⟨hsub_in (c₂ ε) (r₂ ε) (le_max_right _ _) hy2, fun hy0 ↦ hy1 (hball_sub₁ hy0)⟩
    have hf_ext := integrableOn_sub_div_norm_rpow_compl_ball hs₀ hv x₀ hrmin_pos
    have hS_sub : S ⊆ (ball x₀ rmin)ᶜ := fun _ hy ↦ hy.2
    have hfS : IntegrableOn (fun y ↦ |f y|) S volume :=
      ((hf_ext.mono_set hS_sub).norm).congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hstep1 := abs_setIntegral_compl_sub_compl_le isOpen_ball.measurableSet
      isOpen_ball.measurableSet hsub₁ hsub₂
      (hf_ext.mono_set (compl_subset_compl.mpr hball_sub₁))
      (hf_ext.mono_set (compl_subset_compl.mpr hball_sub₂)) hfS
    have hS_fin : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top
    have hS_int : ∫ y in S, |f y| ≤ (L * rmin ^ (1 - α)) * (volume : Measure E).real S := by
      calc ∫ y in S, |f y|
          ≤ ∫ _ in S, (L * rmin ^ (1 - α)) := by
            refine setIntegral_mono_on hfS (integrableOn_const hS_fin.ne) hS_meas fun y hy ↦ ?_
            have hy_le : ‖y - x₀‖ ≤ rmax := by simpa [mem_closedBall, dist_eq_norm] using hy.1
            have hy_ge : rmin ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy.2
            have hy_pos : 0 < ‖x₀ - y‖ := by
              rw [norm_sub_rev]; exact lt_of_lt_of_le hrmin_pos hy_ge
            have hlip_y : |v x₀ - v y| ≤ L * ‖x₀ - y‖ :=
              hlip (by rw [dist_eq_norm]; exact lt_of_le_of_lt hy_le hrmax_lt)
            dsimp only [f]
            rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hy_pos α)]
            calc |v x₀ - v y| / ‖x₀ - y‖ ^ α
                ≤ (L * ‖x₀ - y‖) / ‖x₀ - y‖ ^ α := by gcongr
              _ = L * (‖x₀ - y‖ ^ (1 : ℝ) / ‖x₀ - y‖ ^ α) := by rw [Real.rpow_one]; ring
              _ = L * ‖x₀ - y‖ ^ (1 - α) := by rw [← Real.rpow_sub hy_pos]
              _ ≤ L * rmin ^ (1 - α) := by
                  refine mul_le_mul_of_nonneg_left ?_ hL
                  rw [norm_sub_rev]; exact Real.rpow_le_rpow_of_nonpos hrmin_pos hy_ge h1α
        _ = (L * rmin ^ (1 - α)) * (volume : Measure E).real S := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hvolS : (volume : Measure E).real S = (rmax ^ n - rmin ^ n) * ω₁ := by
      dsimp only [S]
      rw [measureReal_sdiff ((ball_subset_ball hrmin_le_rmax).trans ball_subset_closedBall)
        isOpen_ball.measurableSet measure_closedBall_lt_top.ne]
      have hcb : (volume : Measure E).real (closedBall x₀ rmax) =
          (volume : Measure E).real (ball x₀ rmax) := by
        rw [measureReal_def, measureReal_def,
          measure_congr ((volume : Measure E).addHaar_closedBall_ae_eq_ball x₀ rmax)]
      rw [hcb, Measure.addHaar_real_ball_of_pos volume x₀ hrmax_pos,
        Measure.addHaar_real_ball_of_pos volume x₀ hrmin_pos]
      dsimp only [n, ω₁]; ring
    have hpow_diff : rmax ^ n - rmin ^ n ≤ (n : ℝ) * rmax ^ (n - 1) * (rmax - rmin) := by
      rw [← geom_sum₂_mul rmax rmin n]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hrmin_le_rmax)
      calc ∑ i ∈ Finset.range n, rmax ^ i * rmin ^ (n - 1 - i)
          ≤ ∑ _ ∈ Finset.range n, rmax ^ (n - 1) := Finset.sum_le_sum fun i hi ↦ by
            have hi_lt : i < n := Finset.mem_range.mp hi
            have hexp : i + (n - 1 - i) = n - 1 := by omega
            calc rmax ^ i * rmin ^ (n - 1 - i)
                ≤ rmax ^ i * rmax ^ (n - 1 - i) := by gcongr
              _ = rmax ^ (n - 1) := by rw [← pow_add, hexp]
        _ = (n : ℝ) * rmax ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow_nn : 0 ≤ rmax ^ n - rmin ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ hrmin_pos.le hrmin_le_rmax n)
    have hrmin_pow : rmin ^ (1 - α) ≤ a ^ (1 - α) * ε ^ (1 - α) :=
      (Real.rpow_le_rpow_of_nonpos (mul_pos ha hε) hrmin_ge h1α).trans_eq
        (Real.mul_rpow ha.le hε.le)
    have hrmax_pow : rmax ^ (n - 1) ≤ b ^ (n - 1) * ε ^ (n - 1) :=
      (pow_le_pow_left₀ hrmax_pos.le hrmax_le _).trans_eq (mul_pow b ε (n - 1))
    have hexp_ε : ε ^ (1 - α) * ε ^ (n - 1) * ε ^ 2 = ε ^ (2 - 2 * s) := by
      rw [← Real.rpow_natCast ε (n - 1), ← Real.rpow_two ε, ← Real.rpow_add hε,
        ← Real.rpow_add hε, Nat.cast_sub hn1, Nat.cast_one]
      congr 1; dsimp only [α]; ring
    calc |(∫ y in (ball (c₁ ε) (r₁ ε))ᶜ, f y) - (∫ y in (ball (c₂ ε) (r₂ ε))ᶜ, f y)|
        ≤ 2 * ((L * rmin ^ (1 - α)) * ((rmax ^ n - rmin ^ n) * ω₁)) := by
          rw [← hvolS]; linarith [hstep1, hS_int]
      _ ≤ 2 * ((L * (a ^ (1 - α) * ε ^ (1 - α))) *
            (((n : ℝ) * (b ^ (n - 1) * ε ^ (n - 1)) * (d * ε ^ 2)) * ω₁)) := by
          gcongr; exact hpow_diff.trans (by gcongr)
      _ = C * (ε ^ (1 - α) * ε ^ (n - 1) * ε ^ 2) := by dsimp only [C]; ring
      _ = C * ε ^ (2 - 2 * s) := by rw [hexp_ε]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ C * ε ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (2 - 2 * s)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ 2 - 2 * s))
    have h0 : (0 : ℝ) ^ (2 - 2 * s) = 0 := Real.zero_rpow (by linarith)
    simpa [h0] using (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (hbound.mono fun _ h ↦ by rwa [Real.norm_eq_abs]) hlim_rhs)

private lemma restrict_sdiff_zero [Nontrivial E] (A : Set E) :
    (volume : Measure E).restrict (A \ {0}) = (volume : Measure E).restrict A :=
  Measure.restrict_congr_set
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton (0 : E))))

/-- Unit-sphere case of punctured `s`-harmonicity of `fracKelvinTransform s (fun _ ↦ 1)`. -/
private lemma integral_second_diff_div_norm_rpow_fracKelvinTransform_const_of_norm_eq_one
    [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {x : E} (hx1 : ‖x‖ = 1) :
    ∫ h : E,
      (fracKelvinTransform s (fun _ : E ↦ 1) (x + h) +
        fracKelvinTransform s (fun _ : E ↦ 1) (x - h) -
        2 * fracKelvinTransform s (fun _ : E ↦ 1) x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero)
  set n : ℝ := (Module.finrank ℝ E : ℝ); set α : ℝ := n + 2 * s
  set w : E → ℝ := fracKelvinTransform s (fun _ : E ↦ 1)
  have hw_ls : MemWeightedLs s w := memWeightedLs_fracKelvinTransform_const hs₀
  have hw_C2 : ContDiffAt ℝ 2 w x := ContDiffAt.fracKelvinTransform hx contDiffAt_const
  have hlim1 := tendsto_setIntegral_compl_ball_eq_second_diff hs₀ hs₁ hw_ls hw_C2
  set c : ℝ → E := fun ε ↦ (1 - ε ^ 2)⁻¹ • x; set r : ℝ → ℝ := fun ε ↦ ε / (1 - ε ^ 2)
  have hflip : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α) =
        -(∫ z in (ball (c ε) (r ε))ᶜ, (w x - w z) / ‖x - z‖ ^ α) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have himg := image_inversion_compl_ball_sdiff_zero hx hε.1 (by rw [hx1]; linarith [hε.2])
    rw [hx1, one_pow] at himg
    have ht_meas : MeasurableSet ((ball (c ε) (r ε))ᶜ \ {0}) :=
      isOpen_ball.isClosed_compl.measurableSet.diff (measurableSet_singleton (0 : E))
    rw [← restrict_sdiff_zero (ball x ε)ᶜ, ← himg, setIntegral_image_inversion ht_meas (by simp),
      ← integral_neg, ← restrict_sdiff_zero (ball (c ε) (r ε))ᶜ]
    refine setIntegral_congr_fun ht_meas fun z hz ↦ ?_
    have hz0 : z ≠ 0 := hz.2; have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hwx : w x = 1 := fracKelvinTransform_of_norm_eq_one s (fun _ ↦ 1) hx1
    have hwz : w z = ‖z‖ ^ (2 * s - n) := by
      simpa [w, mul_one] using fracKelvinTransform_const_of_ne_zero s 1 hz0
    have hwιz : w (inversion (0 : E) 1 z) = ‖z‖ ^ (n - 2 * s) :=
      fracKelvinTransform_const_inversion hz0
    have hdist : ‖x - inversion (0 : E) 1 z‖ = ‖x - z‖ / ‖z‖ := by
      rw [norm_sub_inversion_eq hx hz0, hx1, one_mul, inversion_of_mem_sphere (by simp [hx1])]
    rw [hwx, hwz, hwιz, hdist, Real.div_rpow (norm_nonneg _) hzpos.le]
    have hpow1 : ‖z‖ ^ (-(2 * n)) * ‖z‖ ^ α = ‖z‖ ^ (2 * s - n) := by
      rw [← Real.rpow_add hzpos]; congr 1; dsimp only [α]; ring
    have hpow2 : ‖z‖ ^ (2 * s - n) * ‖z‖ ^ (n - 2 * s) = 1 := by
      rw [← Real.rpow_add hzpos, show 2 * s - n + (n - 2 * s) = 0 by ring, Real.rpow_zero]
    calc ‖z‖ ^ (-(2 * n)) * ((1 - ‖z‖ ^ (n - 2 * s)) / (‖x - z‖ ^ α / ‖z‖ ^ α))
        = (‖z‖ ^ (-(2 * n)) * ‖z‖ ^ α) * (1 - ‖z‖ ^ (n - 2 * s)) / ‖x - z‖ ^ α := by
            rw [div_div_eq_mul_div]; ring
      _ = (‖z‖ ^ (2 * s - n) - ‖z‖ ^ (2 * s - n) * ‖z‖ ^ (n - 2 * s)) / ‖x - z‖ ^ α := by
            rw [hpow1]; ring
      _ = -((1 - ‖z‖ ^ (2 * s - n)) / ‖x - z‖ ^ α) := by rw [hpow2]; ring
  have hcx : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ‖c ε - x‖ = ε ^ 2 / (1 - ε ^ 2) := fun ε hε ↦ by
    have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
    have hsub : c ε - x = (ε ^ 2 / (1 - ε ^ 2)) • x := by
      dsimp only [c]; rw [sub_eq_add_neg, ← neg_one_smul ℝ x, ← add_smul]
      congr 1; field_simp [h1.ne']; ring
    rw [hsub, norm_smul, hx1, mul_one, Real.norm_of_nonneg (by positivity)]
  have hdiff_zero : Tendsto
      (fun ε : ℝ ↦
        (∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α) -
        (∫ y in (ball (c ε) (r ε))ᶜ, (w x - w y) / ‖x - y‖ ^ α))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_setIntegral_compl_ball_sub_compl_ball_zero hs₀ hs₁ hw_ls hw_C2
      (a := 1 / 2) (b := 2) (d := 4) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [sub_self, norm_zero, sub_zero]; linarith
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
      have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
      rw [hcx ε hε]; dsimp only [r]; rw [← sub_div, le_div_iff₀ h1]; nlinarith [hε.1, hε.2]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [sub_self, norm_zero, add_zero]; linarith
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
      have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
      rw [hcx ε hε]; dsimp only [r]; rw [← add_div, div_le_iff₀ h1]; nlinarith [hε.1, hε.2]
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
      have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
      have h34 : (3 : ℝ) / 4 ≤ 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
      rw [sub_self, norm_zero, add_zero, sub_zero, hcx ε hε]; dsimp only [r]
      have hge : ε ≤ ε / (1 - ε ^ 2) + ε ^ 2 / (1 - ε ^ 2) := by
        rw [← add_div, le_div_iff₀ h1]; nlinarith [hε.1, hε.2]
      have hle : ε / (1 - ε ^ 2) - ε ^ 2 / (1 - ε ^ 2) ≤ ε := by
        rw [← sub_div, div_le_iff₀ h1]; nlinarith [hε.1, hε.2]
      rw [max_eq_right hge, min_eq_right hle, ← add_div, ← sub_div, ← sub_div, div_le_iff₀ h1]
      nlinarith [sq_nonneg ε]
  have hlim0 : Tendsto (fun ε : ℝ ↦ ∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α)
      (𝓝[>] 0) (𝓝 0) := by
    have h2 := hdiff_zero.const_mul (1 / 2 : ℝ); rw [mul_zero] at h2
    exact h2.congr' (hflip.mono fun _ hε ↦ by linarith)
  have heq := tendsto_nhds_unique hlim1 hlim0
  linarith

/-- **Punctured `s`-harmonicity of the Riesz--Kelvin weight (second-difference integral form)**:
for `[Nontrivial E]`, `0 < s < 1`, and `x ≠ 0`, the symmetric second-difference integral of
`fracKelvinTransform s (fun _ ↦ 1)` vanishes at `x`. -/
theorem integral_second_diff_div_norm_rpow_fracKelvinTransform_const [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {x : E} (hx : x ≠ 0) :
    ∫ h : E,
      (fracKelvinTransform s (fun _ : E ↦ 1) (x + h) +
        fracKelvinTransform s (fun _ : E ↦ 1) (x - h) -
        2 * fracKelvinTransform s (fun _ : E ↦ 1) x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set α : ℝ := n + 2 * s
  set w : E → ℝ := fracKelvinTransform s (fun _ : E ↦ 1); set ρ : ℝ := ‖x‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hx
  set e : E := ρ⁻¹ • x
  have he1 : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne']
  have hx_eq : x = ρ • e := by dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hw_hom : ∀ z : E, w (ρ • z) = ρ ^ (2 * s - n) * w z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [w]
    · rw [show w (ρ • z) = ‖ρ • z‖ ^ (2 * s - n) * 1 from
          fracKelvinTransform_const_of_ne_zero s 1 (smul_ne_zero hρ.ne' hz),
        show w z = ‖z‖ ^ (2 * s - n) * 1 from fracKelvinTransform_const_of_ne_zero s 1 hz,
        mul_one, mul_one, norm_smul, Real.norm_of_nonneg hρ.le,
        Real.mul_rpow hρ.le (norm_nonneg z)]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun h : E ↦ (w (x + h) + w (x - h) - 2 * w x) / ‖h‖ ^ α) ρ (hR := hρ.le)
  have hrew : (fun k : E ↦ (w (x + ρ • k) + w (x - ρ • k) - 2 * w x) / ‖ρ • k‖ ^ α) =
      fun k : E ↦ ρ ^ (-(2 * n)) * ((w (e + k) + w (e - k) - 2 * w e) / ‖k‖ ^ α) := by
    ext k
    rw [hx_eq, ← smul_add, ← smul_sub, hw_hom, hw_hom, hw_hom, norm_smul,
      Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg k)]
    have hpow : ρ ^ (2 * s - n) / ρ ^ α = ρ ^ (-(2 * n)) := by
      rw [← Real.rpow_sub hρ]; congr 1; dsimp only [α]; ring
    rw [← hpow]; field_simp [(Real.rpow_pos_of_pos hρ α).ne']
  rw [hrew, integral_const_mul,
    integral_second_diff_div_norm_rpow_fracKelvinTransform_const_of_norm_eq_one hs₀ hs₁ he1,
    mul_zero, smul_eq_mul] at hscale
  exact (mul_eq_zero.mp hscale.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hρ.ne'))

/-- **Punctured `s`-harmonicity of the Riesz--Kelvin weight**: for `[Nontrivial E]`, `0 < s < 1`,
and `x ≠ 0`, `fracLaplacianPointwise s (fracKelvinTransform s (fun _ ↦ 1)) x = 0`. -/
theorem fracLaplacianPointwise_fracKelvinTransform_const [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {x : E} (hx : x ≠ 0) :
    fracLaplacianPointwise s (fracKelvinTransform s (fun _ : E ↦ 1)) x = 0 := by
  rw [fracLaplacianPointwise_def,
    integral_second_diff_div_norm_rpow_fracKelvinTransform_const hs₀ hs₁ hx, mul_zero]

/-- **Conformal intertwining of the symmetric second-difference integral**: for `[Nontrivial E]`,
`0 < s < 1`, `x ≠ 0`, `u ∈ L_s(E)`, and `ContDiffAt ℝ 2 u (inversion 0 1 x)`,
the second-difference integral of `fracKelvinTransform s u` at `x` equals `‖x‖^{-(n + 2s)}` times
that of `u` at `inversion 0 1 x`. -/
theorem integral_second_diff_div_norm_rpow_fracKelvinTransform [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : MemWeightedLs s u) (hC2 : ContDiffAt ℝ 2 u (inversion (0 : E) 1 x)) :
    (∫ h : E,
      (fracKelvinTransform s u (x + h) + fracKelvinTransform s u (x - h) -
        2 * fracKelvinTransform s u x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ h : E, (u (inversion (0 : E) 1 x + h) + u (inversion (0 : E) 1 x - h) -
          2 * u (inversion (0 : E) 1 x)) /
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set α : ℝ := n + 2 * s
  set x' : E := inversion (0 : E) 1 x; set v : E → ℝ := fracKelvinTransform s u
  set w : E → ℝ := fracKelvinTransform s (fun _ : E ↦ 1)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv_ls : MemWeightedLs s v := (memWeightedLs_fracKelvinTransform_iff s u).mpr hu
  have hw_ls : MemWeightedLs s w := memWeightedLs_fracKelvinTransform_const hs₀
  have hlim_v := tendsto_setIntegral_compl_ball_eq_second_diff hs₀ hs₁ hv_ls
    (ContDiffAt.fracKelvinTransform hx hC2)
  have hlim_w : Tendsto (fun ε : ℝ ↦ ∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_setIntegral_compl_ball_eq_second_diff hs₀ hs₁ hw_ls
      (ContDiffAt.fracKelvinTransform hx contDiffAt_const)
    rwa [integral_second_diff_div_norm_rpow_fracKelvinTransform_const hs₀ hs₁ hx, mul_zero] at h
  have hlim_u := tendsto_setIntegral_compl_ball_eq_second_diff hs₀ hs₁ hu hC2
  set c : ℝ → E := fun ε ↦ (‖x‖ ^ 2 - ε ^ 2)⁻¹ • x; set r : ℝ → ℝ := fun ε ↦ ε / (‖x‖ ^ 2 - ε ^ 2)
  have hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ y in (ball x ε)ᶜ, (v x - v y) / ‖x - y‖ ^ α) =
        u x' * (∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α) +
        ‖x‖ ^ (-α) * (∫ z in (ball (c ε) (r ε))ᶜ, (u x' - u z) / ‖x' - z‖ ^ α) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
    have hint_v := integrableOn_sub_div_norm_rpow_compl_ball hs₀ hv_ls x hε.1
    have hint_w := integrableOn_sub_div_norm_rpow_compl_ball hs₀ hw_ls x hε.1
    have hv_eq : ∀ y : E, y ≠ 0 → v y = w y * u (inversion (0 : E) 1 y) := fun y hy ↦ by
      dsimp only [v, w]
      rw [fracKelvinTransform_of_ne_zero s u hy, fracKelvinTransform_const_of_ne_zero s 1 hy,
        mul_one]
    have hint_rem : IntegrableOn (fun y : E ↦
        w y * (u x' - u (inversion (0 : E) 1 y)) / ‖x - y‖ ^ α) (ball x ε)ᶜ volume := by
      refine (hint_v.sub (hint_w.const_mul (u x'))).congr ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))]
        with y hy
      change (v x - v y) / ‖x - y‖ ^ α - u x' * ((w x - w y) / ‖x - y‖ ^ α) = _
      rw [hv_eq x hx, hv_eq y hy]; ring
    have hsplit : (∫ y in (ball x ε)ᶜ, (v x - v y) / ‖x - y‖ ^ α) =
        u x' * (∫ y in (ball x ε)ᶜ, (w x - w y) / ‖x - y‖ ^ α) +
        (∫ y in (ball x ε)ᶜ, w y * (u x' - u (inversion (0 : E) 1 y)) / ‖x - y‖ ^ α) := by
      rw [← integral_const_mul, ← integral_add (hint_w.const_mul (u x')) hint_rem]
      refine setIntegral_congr_ae isOpen_ball.isClosed_compl.measurableSet ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy _
      rw [hv_eq x hx, hv_eq y hy]; ring
    rw [hsplit]; congr 1
    have himg := image_inversion_compl_ball_sdiff_zero hx hε.1 (lt_trans hε.2 (half_lt_self hxpos))
    have ht_meas : MeasurableSet ((ball (c ε) (r ε))ᶜ \ {0}) :=
      isOpen_ball.isClosed_compl.measurableSet.diff (measurableSet_singleton (0 : E))
    rw [← restrict_sdiff_zero (ball x ε)ᶜ, ← himg, setIntegral_image_inversion ht_meas (by simp),
      ← restrict_sdiff_zero (ball (c ε) (r ε))ᶜ, ← integral_const_mul]
    refine setIntegral_congr_fun ht_meas fun z hz ↦ ?_
    have hz0 : z ≠ 0 := hz.2; have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hwιz : w (inversion (0 : E) 1 z) = ‖z‖ ^ (n - 2 * s) :=
      fracKelvinTransform_const_inversion hz0
    rw [inversion_inversion (0 : E) one_ne_zero z, hwιz, norm_sub_inversion_eq hx hz0,
      Real.div_rpow (mul_nonneg hxpos.le (norm_nonneg _)) hzpos.le,
      Real.mul_rpow hxpos.le (norm_nonneg _), Real.rpow_neg hxpos.le]
    have hz_cancel : ‖z‖ ^ (-(2 * n)) * ‖z‖ ^ (n - 2 * s) * ‖z‖ ^ α = 1 := by
      rw [← Real.rpow_add hzpos, ← Real.rpow_add hzpos,
        show -(2 * n) + (n - 2 * s) + α = 0 by dsimp only [α]; ring, Real.rpow_zero]
    calc ‖z‖ ^ (-(2 * n)) *
          (‖z‖ ^ (n - 2 * s) * (u x' - u z) / (‖x‖ ^ α * ‖x' - z‖ ^ α / ‖z‖ ^ α))
        = (‖z‖ ^ (-(2 * n)) * ‖z‖ ^ (n - 2 * s) * ‖z‖ ^ α) *
            ((‖x‖ ^ α)⁻¹ * ((u x' - u z) / ‖x' - z‖ ^ α)) := by
            rw [div_div_eq_mul_div, div_mul_eq_div_div]; ring
      _ = (‖x‖ ^ α)⁻¹ * ((u x' - u z) / ‖x' - z‖ ^ α) := by rw [hz_cancel, one_mul]
  have hcx' : ∀ ε ∈ Ioo (0 : ℝ) (‖x‖ / 2),
      ‖c ε - x'‖ = ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) := fun ε hε ↦ by
    have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
    have hx'rad : x' = (‖x‖ ^ 2)⁻¹ • x := by simp [x', inversion, dist_zero_right, inv_pow]
    have hsub : c ε - x' = (ε ^ 2 / (‖x‖ ^ 2 * (‖x‖ ^ 2 - ε ^ 2))) • x := by
      rw [hx'rad]; dsimp only [c]; rw [← sub_smul]; congr 1
      field_simp [hD.ne', hxpos.ne']; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hD.ne', hxpos.ne']
  have hdisc_zero : Tendsto
      (fun ε : ℝ ↦
        (∫ z in (ball (c ε) (r ε))ᶜ, (u x' - u z) / ‖x' - z‖ ^ α) -
        (∫ z in (ball x' (r ε))ᶜ, (u x' - u z) / ‖x' - z‖ ^ α))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_setIntegral_compl_ball_sub_compl_ball_zero hs₀ hs₁ hu hC2
      (a := 2 / (3 * ‖x‖ ^ 2)) (b := 2 / ‖x‖ ^ 2) (d := 8 / (3 * ‖x‖ ^ 3))
      (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
      have h1 : 0 < ‖x‖ + ε := by linarith [hε.1, hxpos]
      rw [hcx' ε hε]; dsimp only [r]
      have hrew : ε / (‖x‖ ^ 2 - ε ^ 2) - ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) =
          ε / (‖x‖ * (‖x‖ + ε)) := by field_simp [hD.ne', hxpos.ne', h1.ne']; ring
      rw [hrew, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (mul_pos hxpos h1)]
      nlinarith [hε.1, show 2 * (‖x‖ * (‖x‖ + ε)) ≤ 3 * ‖x‖ ^ 2 by nlinarith [hε.2, hxpos]]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
      simp only [sub_self, norm_zero, sub_zero]; dsimp only [r]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD]
      nlinarith [hε.1, show 2 * (‖x‖ ^ 2 - ε ^ 2) ≤ 3 * ‖x‖ ^ 2 by nlinarith [hε.1, hε.2, hxpos]]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
      have h1 : 0 < ‖x‖ - ε := by linarith [hε.2]
      rw [hcx' ε hε]; dsimp only [r]
      have hrew : ε / (‖x‖ ^ 2 - ε ^ 2) + ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) =
          ε / (‖x‖ * (‖x‖ - ε)) := by field_simp [hD.ne', hxpos.ne', h1.ne']; ring
      rw [hrew, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hxpos h1) (by positivity)]
      nlinarith [hε.1, show ‖x‖ ^ 2 ≤ 2 * (‖x‖ * (‖x‖ - ε)) by nlinarith [hε.2, hxpos]]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
      simp only [sub_self, norm_zero, add_zero]; dsimp only [r]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hD (by positivity)]
      nlinarith [hε.1, show ‖x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - ε ^ 2) by nlinarith [hε.1, hε.2, hxpos]]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      have hD : 0 < ‖x‖ ^ 2 - ε ^ 2 := by nlinarith [hε.1, hε.2, hxpos]
      rw [sub_self, norm_zero, add_zero, sub_zero, hcx' ε hε]
      have hδ : 0 ≤ ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) := by positivity
      rw [max_eq_left (by linarith : r ε ≤ r ε + ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2))),
        min_eq_left (by linarith : r ε - ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) ≤ r ε)]
      have hsub : r ε + ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) -
          (r ε - ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2))) = 2 * ε ^ 2 / (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) := by
        ring
      have hmul : 2 * (3 * ‖x‖ ^ 3) ≤ 8 * (‖x‖ * (‖x‖ ^ 2 - ε ^ 2)) := by
        nlinarith [hxpos, show 3 * ‖x‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 - ε ^ 2) by nlinarith [hε.1, hε.2, hxpos]]
      rw [hsub, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ε]
  have hr_tend : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt r 0 :=
        continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2))
          (by simpa using pow_ne_zero 2 hxpos.ne')
      simpa [r] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hxpos)] with ε hε
      exact div_pos hε.1 (by nlinarith [hε.1, hε.2, hxpos])
  have hlim_c : Tendsto
      (fun ε : ℝ ↦ ∫ z in (ball (c ε) (r ε))ᶜ, (u x' - u z) / ‖x' - z‖ ^ α)
      (𝓝[>] 0) (𝓝 (-(1 / 2) * ∫ h : E, (u (x' + h) + u (x' - h) - 2 * u x') / ‖h‖ ^ α)) := by
    have hsum := (hlim_u.comp hr_tend).add hdisc_zero; rw [add_zero] at hsum
    exact hsum.congr fun _ ↦ by dsimp only [Function.comp_def]; ring
  have hlim_v2 : Tendsto (fun ε : ℝ ↦ ∫ y in (ball x ε)ᶜ, (v x - v y) / ‖x - y‖ ^ α) (𝓝[>] 0)
      (𝓝 (‖x‖ ^ (-α) * (-(1 / 2) *
        ∫ h : E, (u (x' + h) + u (x' - h) - 2 * u x') / ‖h‖ ^ α))) := by
    have hcomb := (hlim_w.const_mul (u x')).add (hlim_c.const_mul (‖x‖ ^ (-α)))
    rw [mul_zero, zero_add] at hcomb
    exact hcomb.congr' (hdecomp.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique hlim_v hlim_v2
  linarith

/-- **Pointwise conformal intertwining of `fracLaplacianPointwise`**: for `[Nontrivial E]`,
`0 < s < 1`, `x ≠ 0`, `u ∈ L_s(E)`, and `ContDiffAt ℝ 2 u (inversion 0 1 x)`,
`(-Δ)^s (K_s u)(x) = ‖x‖^{-(n + 2s)} * ((-Δ)^s u)(inversion 0 1 x)`. -/
theorem fracLaplacianPointwise_fracKelvinTransform [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : MemWeightedLs s u) (hC2 : ContDiffAt ℝ 2 u (inversion (0 : E) 1 x)) :
    fracLaplacianPointwise s (fracKelvinTransform s u) x =
      ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        fracLaplacianPointwise s u (inversion (0 : E) 1 x) := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def,
    integral_second_diff_div_norm_rpow_fracKelvinTransform hs₀ hs₁ hx hu hC2]
  ring

end ConformalIntertwining

/-! ### 4. One-Dimensional Fractional Kelvin Power Profile -/

section OneDimPower

/-- On `ℝ`, unit-sphere inversion sends `x ≠ 0` to `x⁻¹`. -/
private lemma inversion_real_zero_one {x : ℝ} (hx : x ≠ 0) :
    inversion (0 : ℝ) 1 x = x⁻¹ := by
  simp only [inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
    Real.norm_eq_abs, one_div, inv_pow, smul_eq_mul, sq_abs]
  field_simp [hx]

/-- **One-dimensional `L_s(ℝ)` membership of the positive-half-line power profile**: for
`-1 < α < 2s`, the function `y ↦ if 0 < y then y ^ α else 0` belongs to `L_s(ℝ)`. -/
theorem memWeightedLs_posHalfLine_rpow {s α : ℝ} (hα₀ : -1 < α) (hα₁ : α < 2 * s) :
    MemWeightedLs (E := ℝ) s (fun y : ℝ ↦ if 0 < y then y ^ α else 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ if 0 < y then y ^ α else 0) :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const α) measurable_const
  rw [memWeightedLs_iff]; refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  set F : ℝ → ℝ := fun y ↦
    (if 0 < y then y ^ α else 0) / (1 + ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s))
  have hF_meas : AEStronglyMeasurable F volume :=
    (hmeas.div (measurable_const.add (measurable_norm.pow_const _))).aestronglyMeasurable
  have hIic : IntegrableOn F (Iic 0) volume :=
    integrableOn_zero.congr_fun
      (fun y hy ↦ by simp [F, not_lt.mpr (mem_Iic.mp hy)]) measurableSet_Iic
  have hIoo : IntegrableOn F (Ioo 0 1) volume := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα₀).mono'
      hF_meas.restrict ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun y hy ↦ ?_))
    have hy0 : 0 < y := hy.1
    have hden : 1 ≤ 1 + ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) _)
    dsimp only [F]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hy0.le α) (by linarith))]
    exact div_le_self (Real.rpow_nonneg hy0.le α) hden
  have hIoi : IntegrableOn F (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_iff (s := α - (1 + 2 * s)) zero_lt_one).mpr
      (by linarith)).mono' hF_meas.restrict
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ ?_))
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hden_pos : 0 < 1 + ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg y) _)
    dsimp only [F]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hy0.le α) hden_pos.le),
      hfin, Real.norm_of_nonneg hy0.le]
    calc y ^ α / (1 + y ^ (1 + 2 * s)) ≤ y ^ α / y ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le α)
            (Real.rpow_pos_of_pos hy0 _) (by linarith)
      _ = y ^ (α - (1 + 2 * s)) := (Real.rpow_sub hy0 _ _).symm
  have h1 : IntegrableOn F ({1} : Set ℝ) volume := integrableOn_singleton (hx := by simp)
  have huniv : (univ : Set ℝ) = (Iic 0 ∪ Ioo 0 1) ∪ ({1} ∪ Ioi 1) := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_singleton_iff, mem_Ioi, true_iff]
    rcases le_or_gt y 0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy y 1 with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  rw [← integrableOn_univ, huniv]; exact (hIic.union hIoo).union (h1.union hIoi)

/-- **Explicit one-dimensional Kelvin power profile**: for every `s, α, x : ℝ`,
`fracKelvinTransform s (fun y : ℝ ↦ if 0 < y then y ^ α else 0) x =
if 0 < x then x ^ (2 * s - 1 - α) else 0`. -/
theorem fracKelvinTransform_posHalfLine_rpow_eq (s α x : ℝ) :
    fracKelvinTransform s (fun y : ℝ ↦ if 0 < y then y ^ α else 0) x =
      if 0 < x then x ^ (2 * s - 1 - α) else 0 := by
  by_cases hx : 0 < x
  · rw [fracKelvinTransform_of_ne_zero s _ hx.ne', inversion_real_zero_one hx.ne',
      ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (inv_pos.mpr hx)).elim),
      Module.finrank_self, Nat.cast_one, Real.norm_of_nonneg hx.le,
      Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← sub_eq_add_neg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
    rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hxneg
    · exact fracKelvinTransform_zero s _
    · rw [fracKelvinTransform_of_ne_zero s _ hxneg.ne, inversion_real_zero_one hxneg.ne,
        ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (inv_neg''.mpr hxneg).le h).elim), mul_zero]

/-- **One-dimensional `L_s(ℝ)` membership of the Kelvin-transformed power profile**: for
`-1 < α < 2s`, `fracKelvinTransform s (fun y : ℝ ↦ if 0 < y then y ^ α else 0) ∈ L_s(ℝ)`. -/
theorem memWeightedLs_fracKelvinTransform_posHalfLine_rpow {s α : ℝ}
    (hα₀ : -1 < α) (hα₁ : α < 2 * s) :
    MemWeightedLs (E := ℝ) s
      (fracKelvinTransform s (fun y : ℝ ↦ if 0 < y then y ^ α else 0)) :=
  (memWeightedLs_fracKelvinTransform_iff s _).mpr (memWeightedLs_posHalfLine_rpow hα₀ hα₁)

/-- **One-dimensional fractional Kelvin power profile intertwining**: for `0 < s < 1`,
`-1 < α < 2s`, and `x ≠ 0`,
`(-Δ)^s (K_s u_α)(x) = |x|^{-(1 + 2s)} * (-Δ)^s u_α(x⁻¹)`. -/
theorem fracLaplacianPointwise_fracKelvinTransform_posHalfLine_rpow {s α x : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : -1 < α) (hα₁ : α < 2 * s) (hx : x ≠ 0) :
    fracLaplacianPointwise s
        (fracKelvinTransform s (fun y : ℝ ↦ if 0 < y then y ^ α else 0)) x =
      |x| ^ (-(1 + 2 * s)) *
        fracLaplacianPointwise s (fun y : ℝ ↦ if 0 < y then y ^ α else 0) x⁻¹ := by
  have hu_ls := memWeightedLs_posHalfLine_rpow (s := s) hα₀ hα₁
  have hinv := inversion_real_zero_one hx
  have hC2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ if 0 < y then y ^ α else 0)
      (inversion (0 : ℝ) 1 x) := by
    rw [hinv]
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (inv_neg''.mpr hxneg)] with y (hy : y < 0)
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.le h).elim
    · have hgt : 0 < x⁻¹ := inv_pos.mpr hxpos
      refine (contDiffAt_id.rpow_const_of_ne (p := α) hgt.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y (hy : 0 < y)
      exact ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  simpa [hinv, Module.finrank_self, Real.norm_eq_abs] using
    fracLaplacianPointwise_fracKelvinTransform hs₀ hs₁ hx hu_ls hC2

end OneDimPower

/-! ### 5. Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Positive non-vacuity witness on `ℝ²`**: for `0 < s < 1`, the constant function `1` belongs
to `L_s(ℝ²)`, its fractional Kelvin transform belongs to `L_s(ℝ²)`, is nonconstant away from the
origin, and satisfies `(-Δ)^s (K_s 1)(x) = 0` at every `x ≠ 0`. -/
theorem exists_memWeightedLs_fracLaplacianPointwise_fracKelvinTransform_eq_zero {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemWeightedLs s u ∧ MemWeightedLs s (fracKelvinTransform s u) ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2),
        x ≠ 0 ∧ y ≠ 0 ∧ fracKelvinTransform s u x ≠ fracKelvinTransform s u y) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        fracLaplacianPointwise s (fracKelvinTransform s u) x = 0 := by
  have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have he2 : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    simp [PiLp.norm_single]
  have hne1 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [he1]; norm_num)
  have hne2 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [he2]; norm_num)
  refine ⟨fun _ ↦ 1, memWeightedLs_const hs₀ 1, memWeightedLs_fracKelvinTransform_const hs₀,
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 2, hne1, hne2, ?_⟩,
    fun x hx ↦ fracLaplacianPointwise_fracKelvinTransform_const hs₀ hs₁ hx⟩
  rw [fracKelvinTransform_of_norm_eq_one s _ he1, fracKelvinTransform_const_of_ne_zero s 1 hne2,
    he2, finrank_euclideanSpace_fin, Nat.cast_ofNat, mul_one]
  have hlt : (2 : ℝ) ^ (2 * s - 2) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  rw [Real.rpow_zero] at hlt; exact hlt.ne'

/-- **Nontriviality witness on `ℝ²`**: for every `0 < s`, the indicator of the open unit ball
belongs to `L_s(ℝ²)`, has the same `weightedLsNorm` as its fractional Kelvin transform, and
differs from its fractional Kelvin transform at a nonzero point. -/
theorem exists_memWeightedLs_fracKelvinTransform_ne {s : ℝ} (hs₀ : 0 < s) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemWeightedLs s u ∧ weightedLsNorm s (fracKelvinTransform s u) = weightedLsNorm s u ∧
      ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧ fracKelvinTransform s u x ≠ u x := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ 1)
  have he2 : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    simp [PiLp.norm_single]
  have hne2 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [he2]; norm_num)
  refine ⟨u, (memWeightedLs_const hs₀ 1).indicator isOpen_ball.measurableSet,
    weightedLsNorm_fracKelvinTransform s u, EuclideanSpace.single 0 2, hne2, ?_⟩
  have hnotmem : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∉
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [mem_ball, dist_zero_right, he2]
  have hmem : inversion (0 : EuclideanSpace ℝ (Fin 2)) 1
      (EuclideanSpace.single 0 (2 : ℝ)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball, dist_zero_right, norm_inversion_zero_one, he2]; norm_num
  rw [fracKelvinTransform_of_ne_zero s u hne2, he2]
  dsimp only [u]
  rw [indicator_of_mem hmem, indicator_of_notMem hnotmem, mul_one]
  exact (Real.rpow_pos_of_pos two_pos _).ne'

end Witnesses

end PaperLib.ConicalNonlocal
