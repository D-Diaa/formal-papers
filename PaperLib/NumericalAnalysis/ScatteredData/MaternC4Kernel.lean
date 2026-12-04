module

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matérn-$C^4$ Kernel: Subordination, Strict Positive Definiteness, and Regularity

Fourth-moment Cauchy--Schlömilch subordination, unconditional strict positive definiteness, global
$C^4$ regularity, and sharp non-$C^5$ witnesses for the Matérn-$C^4$ ($\nu = 5/2$) radial kernel
$$K_{C^4, c}(x, z) = \left(1 + c \|x - z\| + \frac{c^2 \|x - z\|^2}{3}\right)
  \exp(-c \|x - z\|)$$
on arbitrary real inner-product spaces.

## Main declarations

* `MeasureTheory.integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq`,
  `MeasureTheory.maternC4_scale_mixture_eq_integral`: fourth-moment Cauchy--Schlömilch integral and
  Gaussian scale-mixture representation of the Matérn-$C^4$ profile.
* `RadialBasis.maternC4Profile`, `RadialBasis.maternC4Kernel`,
  `RadialBasis.maternC4Kernel_symm`, `RadialBasis.maternC4Kernel_self`,
  `RadialBasis.continuous_maternC4Kernel`, `RadialBasis.maternC4Kernel_linearIsometry`: basic
  radial profile and seminormed kernel API.
* `RadialBasis.isStrictlyPosDefKernel_maternC4Kernel`,
  `RadialBasis.posSemidef_maternC4Kernel`, `RadialBasis.contDiff_maternC4Kernel`: unconditional
  strict positive definiteness ($c > 0$), positive semidefiniteness ($c \ge 0$), and global $C^4$
  regularity on arbitrary real inner-product spaces.
* `RadialBasis.not_contDiff_five_maternC4Kernel_diag`,
  `RadialBasis.not_contDiff_five_maternC4Kernel`,
  `RadialBasis.not_posSemidef_maternC4Kernel_of_neg`,
  `RadialBasis.not_isStrictlyPosDefKernel_maternC4Kernel_zero`: sharpness witnesses for $C^4$
  regularity and parameter sign conditions.
-/

public section

open MeasureTheory Set Filter Function ContinuousLinearMap InnerProductSpace Matrix
open scoped InnerProductSpace Topology ContDiff Matrix

/-! ### 1. Matérn-$C^4$ Half-Line Subordination Integral -/

namespace MeasureTheory

private lemma mul_exp_neg_le_one {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma integrableOn_sq_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hhalf := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ))).mpr (by norm_num)
  refine (hhalf.const_mul 2).mono' (((continuous_pow 2).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t ^ 2 * Real.exp (-t ^ 2)
      = 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 2 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr; exact mul_exp_neg_le_one
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

private lemma pow_four_mul_exp_neg_sq_le (t : ℝ) :
    t ^ 4 * Real.exp (-t ^ 2) ≤ 16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have hexp : Real.exp (-t ^ 2) =
      Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 : (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) ≤ 1 := mul_exp_neg_le_one
  have h0 : 0 ≤ (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) := by positivity
  calc t ^ 4 * Real.exp (-t ^ 2)
      = 16 * ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) *
          ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 16 * 1 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr
    _ = 16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

private lemma integrableOn_pow_four_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hhalf := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ))).mpr (by norm_num)
  refine (hhalf.const_mul 16).mono'
    (((continuous_pow 4).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt ht) 4) (Real.exp_pos _).le)]
  exact pow_four_mul_exp_neg_sq_le t

/-- **Fourth-moment Cauchy--Schlömilch integral identity**: for every $a \ge 0$,
$\int_0^\infty t^4 e^{-t^2 - a^2 / t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{8} (3 + 6a + 4a^2)
e^{-2a}$. -/
theorem integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      (Real.sqrt Real.pi / 8) * (3 + 6 * a + 4 * a ^ 2) * Real.exp (-2 * a) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 - a ^ 2 / t ^ 2)
  have hE_le : ∀ t : ℝ, E t ≤ Real.exp (-t ^ 2) := fun t ↦
    Real.exp_le_exp.mpr (by linarith [show 0 ≤ a ^ 2 / t ^ 2 by positivity])
  have hE_le_one : ∀ t : ℝ, E t ≤ 1 := fun t ↦
    (hE_le t).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hE_contOn : ContinuousOn E (Ioi 0) := fun t ht ↦
    (Real.continuous_exp.continuousAt.comp (((continuousAt_id.pow 2).neg).sub
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ne_of_gt ht))))).continuousWithinAt
  have hgauss1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos
  have hE_int : IntegrableOn E (Ioi 0) :=
    hgauss1.mono' (hE_contOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hE_le t)
  have hsq_int : IntegrableOn (fun t : ℝ ↦ t ^ 2 * E t) (Ioi 0) :=
    integrableOn_sq_mul_exp_neg_sq.mono'
      (((continuousOn_pow 2).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (sq_nonneg t))
  have hpow4_int : IntegrableOn (fun t : ℝ ↦ t ^ 4 * E t) (Ioi 0) :=
    integrableOn_pow_four_mul_exp_neg_sq.mono'
      (((continuousOn_pow 4).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (by positivity))
  let h : ℝ → ℝ := fun t ↦ -(t ^ 3) * E t
  let h' : ℝ → ℝ := fun t ↦ (2 * t ^ 4 - 3 * t ^ 2 - 2 * a ^ 2) * E t
  have hh_zero : ContinuousWithinAt h (Ici 0) 0 := by
    rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ 3) ?_
      (by simpa using (((continuous_pow 3 (M := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg ht 3),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (pow_nonneg ht 3) (hE_le_one t)
  have hh_top : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 16 / t) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (pow_pos ht 3),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    calc t ^ 3 * E t ≤ t ^ 3 * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left (hE_le t) (pow_nonneg ht.le 3)
      _ = (t ^ 4 * Real.exp (-t ^ 2)) / t := by field_simp [ht.ne']
      _ ≤ (16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) / t :=
          div_le_div_of_nonneg_right (pow_four_mul_exp_neg_sq_le t) ht.le
      _ ≤ (16 * 1) / t := by gcongr
      _ = 16 / t := by ring
  have hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t :=
      (hasDerivAt_pow 3 t).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - a ^ 2 / s ^ 2) (-2 * t + 2 * a ^ 2 / t ^ 3) t :=
      (hpow2.fun_neg.fun_sub ((hasDerivAt_const t (a ^ 2)).div hpow2
        (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hexp : HasDerivAt E ((-2 * t + 2 * a ^ 2 / t ^ 3) * E t) t := by
      simpa only [E, mul_comm] using harg.exp
    exact (hpow3.fun_neg.fun_mul hexp).congr_deriv
      (by dsimp only [h']; field_simp [ht0]; ring)
  have h12_int : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ 4 * E t) - 3 * (t ^ 2 * E t)) (Ioi 0) :=
    (hpow4_int.const_mul 2).sub (hsq_int.const_mul 3)
  have h3_int : IntegrableOn (fun t : ℝ ↦ (2 * a ^ 2) * E t) (Ioi 0) :=
    hE_int.const_mul (2 * a ^ 2)
  have hh'_eq : h' = fun t ↦ (2 * (t ^ 4 * E t) - 3 * (t ^ 2 * E t)) - (2 * a ^ 2) * E t := by
    ext t; simp only [h']; ring
  have hftc : ∫ t in Ioi (0 : ℝ), h' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hh_zero hh_deriv (hh'_eq ▸ h12_int.sub h3_int) hh_top]
    simp [h]
  have hlin : ∫ t in Ioi (0 : ℝ), h' t = 2 * (∫ t in Ioi (0 : ℝ), t ^ 4 * E t) -
      3 * (∫ t in Ioi (0 : ℝ), t ^ 2 * E t) - (2 * a ^ 2) * (∫ t in Ioi (0 : ℝ), E t) := by
    rw [hh'_eq, integral_sub h12_int h3_int,
      integral_sub (hpow4_int.const_mul 2) (hsq_int.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hlin, integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq ha,
    integral_Ioi_exp_neg_sq_sub_div_sq ha] at hftc
  change ∫ t in Ioi (0 : ℝ), t ^ 4 * E t = _
  linarith

/-- **Matérn-$C^4$ Gaussian scale-mixture representation** for $c \ge 0$ and $r \ge 0$. -/
theorem maternC4_scale_mixture_eq_integral {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (1 + c * r + c ^ 2 * r ^ 2 / 3) * Real.exp (-(c * r)) =
      (8 / (3 * Real.sqrt Real.pi)) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ 4 * Real.exp (-t ^ 2) * Real.exp (-(c ^ 2 / (4 * t ^ 2) * r ^ 2)) := by
  have heq : (fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2) * Real.exp (-(c ^ 2 / (4 * t ^ 2) * r ^ 2))) =
      fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2 - (c * r / 2) ^ 2 / t ^ 2) := by
    ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq (by positivity : 0 ≤ c * r / 2),
    show 3 + 6 * (c * r / 2) + 4 * (c * r / 2) ^ 2 = 3 * (1 + c * r + c ^ 2 * r ^ 2 / 3) by ring,
    show -2 * (c * r / 2) = -(c * r) by ring]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end MeasureTheory

/-! ### 2. Matérn-$C^4$ Profile, Kernel, Strict Positivity, and Global $C^4$ Regularity -/

namespace RadialBasis

private lemma hasDerivAt_exp_const_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (a * y)) (a * Real.exp (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp

private lemma hasDerivAt_affine_mul_exp (a b k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (a + b * y) * Real.exp (k * y))
      ((b + k * (a + b * x)) * Real.exp (k * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a + b * y) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  exact (h1.mul (hasDerivAt_exp_const_mul k x)).congr_deriv (by ring)

private lemma hasDerivAt_quad_mul_exp (p0 p1 p2 k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (p0 + p1 * y + p2 * y ^ 2) * Real.exp (k * y))
      ((p1 + k * p0 + (2 * p2 + k * p1) * x + k * p2 * x ^ 2) * Real.exp (k * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ p0 + p1 * y + p2 * y ^ 2) (p1 + 2 * p2 * x) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ p0 + p1 * y) p1 x := by
      simpa using ((hasDerivAt_id x).const_mul p1).const_add p0
    have hb : HasDerivAt (fun y : ℝ ↦ p2 * y ^ 2) (2 * p2 * x) x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_pow 2 x).const_mul p2).congr_deriv (by ring)
    exact ha.add hb
  exact (h1.mul (hasDerivAt_exp_const_mul k x)).congr_deriv (by ring)

/-- The Matérn-$C^4$ (Matérn-$5/2$) radial profile
$\phi_{C^4, c}(r) = (1 + c r + c^2 r^2 / 3) e^{-c r}$. -/
noncomputable def maternC4Profile (c r : ℝ) : ℝ :=
  (1 + c * r + c ^ 2 * r ^ 2 / 3) * Real.exp (-(c * r))

theorem maternC4Profile_def (c r : ℝ) :
    maternC4Profile c r = (1 + c * r + c ^ 2 * r ^ 2 / 3) * Real.exp (-(c * r)) := by rfl

@[simp, grind =] theorem maternC4Profile_zero_right (c : ℝ) : maternC4Profile c 0 = 1 := by
  simp [maternC4Profile]

@[simp, grind =] theorem maternC4Profile_zero_left (r : ℝ) : maternC4Profile 0 r = 1 := by
  simp [maternC4Profile]

/-- Continuity of `maternC4Profile c` on $\mathbb{R}$. -/
theorem continuous_maternC4Profile (c : ℝ) : Continuous (maternC4Profile c) := by
  rw [show maternC4Profile c = fun r ↦ (1 + c * r + c ^ 2 * r ^ 2 / 3) * Real.exp (-(c * r)) by
    rfl]
  fun_prop

section SeminormedKernels
variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Matérn-$C^4$ radial kernel
$K_{C^4, c}(x, z) = (1 + c \|x - z\| + c^2 \|x - z\|^2 / 3) \exp(-c \|x - z\|)$. -/
noncomputable def maternC4Kernel (c : ℝ) (x z : E) : ℝ := maternC4Profile c ‖x - z‖

theorem maternC4Kernel_def (c : ℝ) (x z : E) :
    maternC4Kernel c x z = maternC4Profile c ‖x - z‖ := by rfl

/-- Symmetry of `maternC4Kernel`. -/
theorem maternC4Kernel_symm (c : ℝ) (x z : E) : maternC4Kernel c x z = maternC4Kernel c z x := by
  rw [maternC4Kernel_def, maternC4Kernel_def, norm_sub_rev]

@[simp, grind =] theorem maternC4Kernel_self (c : ℝ) (x : E) : maternC4Kernel c x x = 1 := by
  simp [maternC4Kernel_def]

/-- Joint continuity of `maternC4Kernel c` on $E \times E$. -/
theorem continuous_maternC4Kernel (c : ℝ) :
    Continuous (fun p : E × E ↦ maternC4Kernel c p.1 p.2) :=
  (continuous_maternC4Profile c).comp (continuous_fst.sub continuous_snd).norm

end SeminormedKernels

/-- Linear-isometry invariance of `maternC4Kernel`. -/
theorem maternC4Kernel_linearIsometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗᵢ[ℝ] F) (c : ℝ) (x z : E) :
    maternC4Kernel c (L x) (L z) = maternC4Kernel c x z := by
  rw [maternC4Kernel_def, maternC4Kernel_def, ← L.map_sub, L.norm_map]

section InnerProductMatern
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma isStrictlyPosDefKernel_of_scaleMixture {K : V → V → ℝ}
    (hsymm : ∀ x z, K x z = K z x) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ioi 0)) (hφ_int : IntegrableOn φ (Ioi 0))
    (hφ_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < φ t)
    (hrep : ∀ x z : V, K x z =
      α * ∫ t in Ioi (0 : ℝ), φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) x z) :
    Matrix.IsStrictlyPosDefKernel K := by
  rw [Matrix.isStrictlyPosDefKernel_iff]; refine ⟨hsymm, fun N x hx w hw ↦ ?_⟩
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    w j * w k * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_cont : ContinuousOn
        (fun t : ℝ ↦ gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) (Ioi 0) := fun t ht ↦ by
      rw [show (fun s : ℝ ↦ gaussianKernel (c ^ 2 / (4 * s ^ 2)) (x j) (x k)) =
        fun s : ℝ ↦ Real.exp (-(c ^ 2 / (4 * s ^ 2)) * ‖x j - x k‖ ^ 2) by
        ext s; rw [gaussianKernel_def]]
      exact (Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero four_ne_zero (pow_ne_zero 2 (ne_of_gt ht)))).neg).mul
          continuousAt_const)).continuousWithinAt
    refine (hφ_int.const_mul |w j * w k|).mono'
      ((continuousOn_const.mul (hφ_cont.mul hgk_cont)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hφt : 0 ≤ φ t := (hφ_pos t ht).le
    have hgk_le : gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) ≤ 1 := by
      rw [gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr
        (by linarith [show 0 ≤ (c ^ 2 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2 by positivity])
    have hgk_nn : 0 ≤ gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) := by
      rw [gaussianKernel_def]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, show |g j k t| =
        |w j * w k| * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) by
      simp only [g, abs_mul, abs_of_nonneg hφt, abs_of_nonneg hgk_nn]]
    calc |w j * w k| * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k))
        ≤ |w j * w k| * (φ t * 1) := by gcongr
      _ = |w j * w k| * φ t := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, w j * w k * K (x j) (x k)) = α * ∫ t in Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, w j * w k * K (x j) (x k)
        = ∑ j, ∑ k, α * ∫ t in Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrep (x j) (x k), show g j k = fun t ↦ (w j * w k) *
              (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) from rfl,
              integral_const_mul]; ring
      _ = α * ∑ j, ∑ k, ∫ t in Ioi (0 : ℝ), g j k t := by simp_rw [← Finset.mul_sum]
      _ = α * ∑ j, ∫ t in Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = α * ∫ t in Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]; refine mul_pos hα ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (isStrictlyPosDefKernel_gaussianKernel (V := V) (t := c ^ 2 / (4 * t ^ 2))
        (by positivity))).2 N x hx w hw
    rw [show F t = φ t * ∑ j, ∑ k, w j * w k * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (hφ_pos t ht) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- **Strict positive definiteness of `maternC4Kernel`** for $c > 0$. -/
theorem isStrictlyPosDefKernel_maternC4Kernel {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDefKernel (maternC4Kernel c (E := V)) := by
  refine isStrictlyPosDefKernel_of_scaleMixture (maternC4Kernel_symm c)
    (α := 8 / (3 * Real.sqrt Real.pi)) (c := c) (φ := fun t ↦ t ^ 4 * Real.exp (-t ^ 2))
    (by positivity) hc (by fun_prop) MeasureTheory.integrableOn_pow_four_mul_exp_neg_sq
    (fun t (ht : 0 < t) ↦ mul_pos (pow_pos ht 4) (Real.exp_pos _)) fun x z ↦ ?_
  rw [maternC4Kernel_def, maternC4Profile_def,
    MeasureTheory.maternC4_scale_mixture_eq_integral hc.le (norm_nonneg (x - z))]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [gaussianKernel_def, neg_mul])

/-- **Positive semidefiniteness of `maternC4Kernel c`** for $c \ge 0$. -/
theorem posSemidef_maternC4Kernel {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (maternC4Kernel c (E := V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [show maternC4Kernel 0 (E := V) = maternC0Kernel 0 (E := V) by
      ext x z; simp [maternC4Kernel_def, maternC0Kernel_def]]
    exact posSemidef_maternC0Kernel le_rfl
  · exact (isStrictlyPosDefKernel_maternC4Kernel hc_pos).posSemidef

private lemma hasFDerivAt_norm_of_ne_zero {w : V} (hw : w ≠ 0) :
    HasFDerivAt (fun v : V ↦ ‖v‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  change HasFDerivAt (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) _ w at hsqrt
  rw [show (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) = fun v : V ↦ ‖v‖ by
    ext v; exact Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext u; simp only [smul_apply, two_smul, add_apply, smul_eq_mul]; field_simp [hnorm]; ring

private lemma norm_smulRight_le_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] ℝ) (B : F) : ‖A.smulRight B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |A u| * ‖B‖ ≤ (‖A‖ * ‖u‖) * ‖B‖ := by gcongr; exact A.le_opNorm u
    _ = ‖A‖ * ‖B‖ * ‖u‖ := by ring

private lemma hasFDerivAt_maternC2_radial (c : ℝ) (w : V) :
    HasFDerivAt (fun v : V ↦ maternC2Profile c ‖v‖)
      (-(c ^ 2 * Real.exp (-(c * ‖w‖))) • innerSL ℝ w) w := by
  have hψ_all : ∀ r : ℝ, HasDerivAt (maternC2Profile c)
      (-c ^ 2 * r * Real.exp (-(c * r))) r := fun r ↦ by
    have hd := hasDerivAt_affine_mul_exp 1 c (-c) r
    rw [show (fun y : ℝ ↦ (1 + c * y) * Real.exp (-c * y)) = maternC2Profile c by
      ext y; rw [maternC2Profile_def, neg_mul]] at hd
    exact hd.congr_deriv (by rw [show -c * r = -(c * r) by ring]; ring)
  by_cases hw : w = 0
  · subst hw; simp only [norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hψ0 : HasDerivAt (maternC2Profile c) 0 0 := (hψ_all 0).congr_deriv (by ring)
    have ho := hψ0.hasFDerivAt.isLittleO.comp_tendsto (continuous_norm.tendsto' (0 : V) 0 norm_zero)
    simpa using (ho.congr' (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ by simp) :
        (fun h : V ↦ maternC2Profile c ‖h‖ - 1) =o[𝓝 0] (fun h : V ↦ ‖h‖)).of_norm_right
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ((hψ_all ‖w‖).comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
    ext u; simp only [smul_apply, smul_eq_mul]; field_simp [hnorm]

private lemma hasFDerivAt_maternC4_radial (c : ℝ) (w : V) :
    HasFDerivAt (fun v : V ↦ maternC4Profile c ‖v‖)
      ((-c ^ 2 / 3) • (maternC2Profile c ‖w‖ • innerSL ℝ w)) w := by
  have hψ_all : ∀ r : ℝ, HasDerivAt (maternC4Profile c)
      ((-c ^ 2 / 3 * maternC2Profile c r) * r) r := fun r ↦ by
    have hd := hasDerivAt_quad_mul_exp 1 c (c ^ 2 / 3) (-c) r
    rw [show (fun y : ℝ ↦ (1 + c * y + c ^ 2 / 3 * y ^ 2) * Real.exp (-c * y)) =
        maternC4Profile c by
      ext y; rw [maternC4Profile_def, neg_mul]; ring_nf] at hd
    exact hd.congr_deriv (by rw [maternC2Profile_def, show -c * r = -(c * r) by ring]; ring)
  by_cases hw : w = 0
  · subst hw; simp only [norm_zero, maternC2Profile_zero_right, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hψ0 : HasDerivAt (maternC4Profile c) 0 0 := (hψ_all 0).congr_deriv (by ring)
    have ho := hψ0.hasFDerivAt.isLittleO.comp_tendsto (continuous_norm.tendsto' (0 : V) 0 norm_zero)
    simpa using (ho.congr' (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ by simp) :
        (fun h : V ↦ maternC4Profile c ‖h‖ - 1) =o[𝓝 0] (fun h : V ↦ ‖h‖)).of_norm_right
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ((hψ_all ‖w‖).comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
    ext u; simp only [smul_apply, smul_eq_mul]; field_simp [hnorm]

private lemma contDiff_one_exp_mul_innerSL (c : ℝ) :
    ContDiff ℝ 1 (fun w : V ↦ Real.exp (-(c * ‖w‖)) • innerSL ℝ w) := by
  let L₀ : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)
  let H : V → (V →L[ℝ] ℝ) := fun w ↦ Real.exp (-(c * ‖w‖)) • L₀ w
  let DH : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦
    Real.exp (-(c * ‖w‖)) • L₀ - ((c * Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • L₀ w).smulRight (L₀ w)
  have hH_deriv : ∀ w : V, HasFDerivAt H (DH w) w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; rw [show DH 0 = L₀ by simp [DH, L₀], hasFDerivAt_iff_isLittleO_nhds_zero,
        Asymptotics.isLittleO_iff]; intro ε hε
      have hcont : Continuous (fun v : V ↦ Real.exp (-(c * ‖v‖)) - 1) := by fun_prop
      have htend : Tendsto (fun v : V ↦ Real.exp (-(c * ‖v‖)) - 1) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with h hh
      simp only [H, zero_add, norm_zero, mul_zero, neg_zero, Real.exp_zero, map_zero, smul_zero,
        sub_zero]
      rw [show Real.exp (-(c * ‖h‖)) • L₀ h - L₀ h = (Real.exp (-(c * ‖h‖)) - 1) • L₀ h by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.dist_eq] using hh.le) (innerSL_apply_norm ℝ h).le
        (norm_nonneg _) hε.le
    · have h1d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c * r)))
          (-c * Real.exp (-(c * ‖w‖))) ‖w‖ := by
        simpa [neg_mul] using hasDerivAt_exp_const_mul (-c) ‖w‖
      have hexp : HasFDerivAt (fun v : V ↦ Real.exp (-(c * ‖v‖)))
          (-(c * Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • L₀ w) w := by
        refine (h1d.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
        ext u; simp only [L₀, smul_apply, smul_eq_mul]; ring
      refine (hexp.smul (L₀.hasFDerivAt (x := w))).congr_fderiv ?_
      ext u v; simp only [DH, sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul]; ring
  have hDH_cont : Continuous DH := by
    let T : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun v ↦
      ((c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • L₀ v).smulRight (L₀ v)
    refine ((by fun_prop : Continuous fun v : V ↦ Real.exp (-(c * ‖v‖))).smul
      continuous_const).sub (continuous_iff_continuousAt.mpr fun w ↦ ?_)
    change ContinuousAt T w; by_cases hw : w = 0
    · subst hw; rw [ContinuousAt, show T 0 = 0 by simp [T]]
      refine squeeze_zero_norm (a := fun v : V ↦ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖) (fun v ↦ ?_) ?_
      · calc ‖T v‖ ≤ ‖(c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • L₀ v‖ * ‖L₀ v‖ :=
              norm_smulRight_le_mul _ _
          _ = |c| * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹ * ‖v‖ * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
                show ‖L₀ v‖ = ‖v‖ from innerSL_apply_norm ℝ v, mul_assoc]
          _ ≤ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖ := by by_cases hv : ‖v‖ = 0 <;> simp [hv, mul_assoc]
      · have hc0 : Continuous (fun v : V ↦ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖) := by fun_prop
        simpa using hc0.tendsto 0
    · have hscalar : ContinuousAt (fun v : V ↦ c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) w :=
        ((by fun_prop : Continuous fun v : V ↦ c * Real.exp (-(c * ‖v‖))).continuousAt).mul
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw))
      exact (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)).isBoundedBilinearMap
        |>.continuous.continuousAt.comp
          ((hscalar.smul L₀.continuous.continuousAt).prodMk L₀.continuous.continuousAt)
  exact contDiff_one_iff_fderiv.mpr
    ⟨fun w ↦ (hH_deriv w).differentiableAt, (funext fun w ↦ (hH_deriv w).fderiv) ▸ hDH_cont⟩

/-- Local normed additive commutative group instance for 3-linear maps in Matérn-$5/2$
smoothness proofs. -/
noncomputable local instance instNormedAddCommGroupMaternM3 :
    NormedAddCommGroup (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) := inferInstance

/-- Local normed space instance for 3-linear maps in Matérn-$5/2$ smoothness proofs. -/
noncomputable local instance instNormedSpaceMaternM3 :
    NormedSpace ℝ (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) := inferInstance

/-- Local normed additive commutative group instance for 4-linear maps in Matérn-$5/2$
smoothness proofs. -/
noncomputable local instance instNormedAddCommGroupMaternM4 :
    NormedAddCommGroup (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)))) := inferInstance

/-- Local normed space instance for 4-linear maps in Matérn-$5/2$ smoothness proofs. -/
noncomputable local instance instNormedSpaceMaternM4 :
    NormedSpace ℝ (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)))) := inferInstance

private noncomputable def rieszMap : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)

private noncomputable def maternInnerQuad (w : V) : V →L[ℝ] (V →L[ℝ] ℝ) :=
  (rieszMap w).smulRight (rieszMap w)

private noncomputable def maternInnerQuadDeriv :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) :=
  ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) (V →L[ℝ] (V →L[ℝ] ℝ))).flip rieszMap).comp
      (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)).flip +
    ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) (V →L[ℝ] (V →L[ℝ] ℝ))).flip rieszMap).comp
      (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ))

private noncomputable def maternInnerCubic (w : V) : V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)) :=
  (rieszMap w).smulRight (maternInnerQuad w)

private noncomputable def maternInnerCubicDeriv (w : V) :
    V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) :=
  ((ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))).comp rieszMap).flip
      (maternInnerQuad w) +
    ((ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))) (rieszMap w)).comp
      (maternInnerQuadDeriv (rieszMap w))

private noncomputable def maternInnerCubicReg (c : ℝ) (w : V) :
    V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)) :=
  (Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • maternInnerCubic w

private noncomputable def maternInnerCubicRegDeriv (c : ℝ) (w : V) :
    V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) :=
  (Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • maternInnerCubicDeriv w -
    ((Real.exp (-(c * ‖w‖)) * (c * ‖w‖ + 1) * (‖w‖ ^ 3)⁻¹) • rieszMap w).smulRight
      (maternInnerCubic w)

private lemma maternInnerQuad_zero : maternInnerQuad (0 : V) = 0 := by
  ext u v; simp [maternInnerQuad]

private lemma maternInnerCubic_zero : maternInnerCubic (0 : V) = 0 := by
  ext h u v; simp [maternInnerCubic]

private lemma maternInnerCubicDeriv_zero : maternInnerCubicDeriv (0 : V) = 0 := by
  ext k h u v; simp [maternInnerCubicDeriv, maternInnerQuad_zero]

private lemma maternInnerCubicReg_zero (c : ℝ) : maternInnerCubicReg c (0 : V) = 0 := by
  ext h u v; simp [maternInnerCubicReg]

private lemma maternInnerCubicRegDeriv_zero (c : ℝ) : maternInnerCubicRegDeriv c (0 : V) = 0 := by
  ext k h u v; simp [maternInnerCubicRegDeriv]

private lemma norm_maternInnerQuad_le (v : V) : ‖maternInnerQuad v‖ ≤ ‖v‖ ^ 2 := by
  calc ‖maternInnerQuad v‖ ≤ ‖rieszMap v‖ * ‖rieszMap v‖ := norm_smulRight_le_mul _ _
    _ = ‖v‖ ^ 2 := by rw [show ‖rieszMap v‖ = ‖v‖ from innerSL_apply_norm ℝ v]; ring

private lemma norm_maternInnerCubic_le (v : V) : ‖maternInnerCubic v‖ ≤ ‖v‖ ^ 3 := by
  calc ‖maternInnerCubic v‖ ≤ ‖rieszMap v‖ * ‖maternInnerQuad v‖ := norm_smulRight_le_mul _ _
    _ ≤ ‖v‖ * ‖v‖ ^ 2 := by
        rw [show ‖rieszMap v‖ = ‖v‖ from innerSL_apply_norm ℝ v]
        gcongr; exact norm_maternInnerQuad_le v
    _ = ‖v‖ ^ 3 := by ring

private lemma norm_maternInnerCubicDeriv_le (v : V) :
    ‖maternInnerCubicDeriv v‖ ≤ (1 + ‖(maternInnerQuadDeriv (V := V))‖) * ‖v‖ ^ 2 := by
  let F_lin := maternInnerQuadDeriv (V := V)
  let S₂ := ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  have h1 : ‖((S₂.comp rieszMap).flip (maternInnerQuad v)) k‖ ≤ ‖v‖ ^ 2 * ‖k‖ := by
    change ‖(rieszMap k).smulRight (maternInnerQuad v)‖ ≤ ‖v‖ ^ 2 * ‖k‖
    calc ‖(rieszMap k).smulRight (maternInnerQuad v)‖ ≤ ‖rieszMap k‖ * ‖maternInnerQuad v‖ :=
          norm_smulRight_le_mul _ _
      _ ≤ ‖k‖ * ‖v‖ ^ 2 := by
          rw [show ‖rieszMap k‖ = ‖k‖ from innerSL_apply_norm ℝ k]
          gcongr; exact norm_maternInnerQuad_le v
      _ = ‖v‖ ^ 2 * ‖k‖ := by ring
  have h2 : ‖((S₂ (rieszMap v)).comp (F_lin (rieszMap v))) k‖ ≤ ‖F_lin‖ * ‖v‖ ^ 2 * ‖k‖ := by
    change ‖(rieszMap v).smulRight (F_lin (rieszMap v) k)‖ ≤ ‖F_lin‖ * ‖v‖ ^ 2 * ‖k‖
    calc ‖(rieszMap v).smulRight (F_lin (rieszMap v) k)‖ ≤ ‖rieszMap v‖ * ‖F_lin (rieszMap v) k‖ :=
          norm_smulRight_le_mul _ _
      _ ≤ ‖v‖ * (‖F_lin (rieszMap v)‖ * ‖k‖) := by
          rw [show ‖rieszMap v‖ = ‖v‖ from innerSL_apply_norm ℝ v]
          gcongr; exact (F_lin (rieszMap v)).le_opNorm k
      _ ≤ ‖v‖ * ((‖F_lin‖ * ‖rieszMap v‖) * ‖k‖) := by
          gcongr; exact F_lin.le_opNorm (rieszMap v)
      _ = ‖F_lin‖ * ‖v‖ ^ 2 * ‖k‖ := by
          rw [show ‖rieszMap v‖ = ‖v‖ from innerSL_apply_norm ℝ v]; ring
  calc ‖maternInnerCubicDeriv v k‖
      ≤ ‖((S₂.comp rieszMap).flip (maternInnerQuad v)) k‖ +
          ‖((S₂ (rieszMap v)).comp (F_lin (rieszMap v))) k‖ := by
        dsimp only [maternInnerCubicDeriv]; exact norm_add_le _ _
    _ ≤ ‖v‖ ^ 2 * ‖k‖ + ‖F_lin‖ * ‖v‖ ^ 2 * ‖k‖ := add_le_add h1 h2
    _ = (1 + ‖F_lin‖) * ‖v‖ ^ 2 * ‖k‖ := by ring

private lemma opNorm_smul_cubicDeriv_le (a : ℝ)
    (T : V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)))) :
    ‖a • T‖ ≤ |a| * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  rw [smul_apply, norm_smul, Real.norm_eq_abs]
  calc |a| * ‖T k‖ ≤ |a| * (‖T‖ * ‖k‖) := by gcongr; exact T.le_opNorm k
    _ = |a| * ‖T‖ * ‖k‖ := by ring

private lemma norm_maternInnerCubicRegDeriv_le (c : ℝ) (v : V) :
    ‖maternInnerCubicRegDeriv c v‖ ≤
      ((1 + ‖(maternInnerQuadDeriv (V := V))‖) + |c * ‖v‖ + 1|) *
        Real.exp (-(c * ‖v‖)) * ‖v‖ := by
  let F_lin := maternInnerQuadDeriv (V := V)
  have hb1 : ‖(Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • maternInnerCubicDeriv v‖ ≤
      (1 + ‖F_lin‖) * Real.exp (-(c * ‖v‖)) * ‖v‖ := by
    calc ‖(Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • maternInnerCubicDeriv v‖
        ≤ |Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹| * ‖maternInnerCubicDeriv v‖ :=
          opNorm_smul_cubicDeriv_le _ _
      _ ≤ (Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) * ((1 + ‖F_lin‖) * ‖v‖ ^ 2) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
          gcongr; exact norm_maternInnerCubicDeriv_le v
      _ ≤ (1 + ‖F_lin‖) * Real.exp (-(c * ‖v‖)) * ‖v‖ := by
          by_cases hv : ‖v‖ = 0
          · simp [hv]
          · exact le_of_eq (by field_simp [hv])
  have hb2 : ‖((Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) •
      rieszMap v).smulRight (maternInnerCubic v)‖ ≤
      |c * ‖v‖ + 1| * Real.exp (-(c * ‖v‖)) * ‖v‖ := by
    calc ‖((Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v).smulRight
          (maternInnerCubic v)‖
        ≤ ‖(Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v‖ *
            ‖maternInnerCubic v‖ :=
          norm_smulRight_le_mul _ _
      _ ≤ (Real.exp (-(c * ‖v‖)) * |c * ‖v‖ + 1| * (‖v‖ ^ 3)⁻¹ * ‖v‖) * ‖v‖ ^ 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg v) 3)),
            show ‖rieszMap v‖ = ‖v‖ from innerSL_apply_norm ℝ v, mul_assoc, ← mul_assoc]
          have hnn : 0 ≤ Real.exp (-(c * ‖v‖)) * |c * ‖v‖ + 1| * (‖v‖ ^ 3)⁻¹ * ‖v‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
              (inv_nonneg.mpr (pow_nonneg (norm_nonneg v) 3))) (norm_nonneg v)
          exact mul_le_mul_of_nonneg_left (norm_maternInnerCubic_le v) hnn
      _ ≤ |c * ‖v‖ + 1| * Real.exp (-(c * ‖v‖)) * ‖v‖ := by
          by_cases hv : ‖v‖ = 0
          · simp [hv]
          · exact le_of_eq (by field_simp [hv])
  calc ‖maternInnerCubicRegDeriv c v‖
      = ‖(Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • maternInnerCubicDeriv v -
          ((Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v).smulRight
            (maternInnerCubic v)‖ := rfl
    _ ≤ ‖(Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • maternInnerCubicDeriv v‖ +
          ‖((Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v).smulRight
            (maternInnerCubic v)‖ := norm_sub_le _ _
    _ ≤ (1 + ‖F_lin‖) * Real.exp (-(c * ‖v‖)) * ‖v‖ +
          |c * ‖v‖ + 1| * Real.exp (-(c * ‖v‖)) * ‖v‖ := add_le_add hb1 hb2
    _ = ((1 + ‖F_lin‖) + |c * ‖v‖ + 1|) * Real.exp (-(c * ‖v‖)) * ‖v‖ := by ring

private lemma hasFDerivAt_maternInnerQuad (w : V) :
    HasFDerivAt (maternInnerQuad (V := V)) (maternInnerQuadDeriv (rieszMap w)) w := by
  let S₁ := ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)
  have hd := ((S₁.comp rieszMap).hasFDerivAt (x := w)).clm_apply (rieszMap.hasFDerivAt (x := w))
  refine hd.congr_fderiv ?_
  ext h u v
  dsimp only [S₁]
  simp only [maternInnerQuadDeriv, add_apply, ContinuousLinearMap.comp_apply, flip_apply,
    compL_apply, smulRightL_apply_apply]
  ring

private lemma hasFDerivAt_maternInnerCubic (w : V) :
    HasFDerivAt (maternInnerCubic (V := V)) (maternInnerCubicDeriv w) w := by
  let S₂ := ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))
  have hd := ((S₂.comp rieszMap).hasFDerivAt (x := w)).clm_apply (hasFDerivAt_maternInnerQuad w)
  refine hd.congr_fderiv ?_
  ext k h u v
  dsimp only [S₂]
  simp only [maternInnerCubicDeriv, add_apply, ContinuousLinearMap.comp_apply, flip_apply]
  ring

private lemma hasFDerivAt_maternInnerCubicReg (c : ℝ) (w : V) :
    HasFDerivAt (maternInnerCubicReg c) (maternInnerCubicRegDeriv c w) w := by
  by_cases hw : w = 0
  · subst hw
    rw [maternInnerCubicRegDeriv_zero, hasFDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : Continuous (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖) := by fun_prop
    have htend : Tendsto (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with h hh
    rw [zero_add, maternInnerCubicReg_zero, sub_zero, zero_apply, sub_zero]
    simp only [maternInnerCubicReg, maternInnerCubic, maternInnerQuad, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
    calc Real.exp (-(c * ‖h‖)) * ‖h‖⁻¹ *
            ‖(rieszMap h).smulRight ((rieszMap h).smulRight (rieszMap h))‖
        ≤ Real.exp (-(c * ‖h‖)) * ‖h‖⁻¹ * ‖h‖ ^ 3 := by
          gcongr; exact norm_maternInnerCubic_le h
      _ ≤ Real.exp (-(c * ‖h‖)) * ‖h‖ ^ 2 := by
          by_cases hh0 : ‖h‖ = 0
          · simp [hh0]
          · exact le_of_eq (by field_simp [hh0])
      _ = (Real.exp (-(c * ‖h‖)) * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := by gcongr; simpa [Real.dist_eq] using hh.le
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have h1d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c * r)) * r⁻¹)
        (-(Real.exp (-(c * ‖w‖)) * (c * ‖w‖ + 1) * (‖w‖ ^ 2)⁻¹)) ‖w‖ := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c * r)))
          (-c * Real.exp (-(c * ‖w‖))) ‖w‖ := by
        simpa [neg_mul] using hasDerivAt_exp_const_mul (-c) ‖w‖
      have hd2 := hasDerivAt_inv hnorm
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hnorm]; ring
    have hφ₁ : HasFDerivAt (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹)
        (-(Real.exp (-(c * ‖w‖)) * (c * ‖w‖ + 1) * (‖w‖ ^ 3)⁻¹) • rieszMap w) w := by
      refine (h1d.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
      ext u; simp only [rieszMap, smul_apply, smul_eq_mul]; field_simp [hnorm]
    refine (hφ₁.smul (hasFDerivAt_maternInnerCubic w)).congr_fderiv ?_
    ext k h u v
    simp only [maternInnerCubicRegDeriv, sub_apply, add_apply, neg_apply, smulRight_apply,
      smul_apply, smul_eq_mul, neg_smul]
    ring

private lemma continuous_maternInnerQuad : Continuous (maternInnerQuad (V := V)) :=
  (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
    (rieszMap.continuous.prodMk rieszMap.continuous)

private lemma continuous_maternInnerCubic : Continuous (maternInnerCubic (V := V)) :=
  (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))).isBoundedBilinearMap.continuous.comp
    (rieszMap.continuous.prodMk continuous_maternInnerQuad)

private lemma continuous_maternInnerCubicDeriv : Continuous (maternInnerCubicDeriv (V := V)) := by
  let S₂ := ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))
  have h1 : Continuous fun w : V ↦ (S₂.comp rieszMap).flip (maternInnerQuad w) :=
    ((S₂.comp rieszMap).flip.continuous).comp continuous_maternInnerQuad
  have h2 : Continuous fun w : V ↦ (S₂ (rieszMap w)).comp (maternInnerQuadDeriv (rieszMap w)) :=
    (ContinuousLinearMap.compL ℝ V (V →L[ℝ] (V →L[ℝ] ℝ))
      (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)))).isBoundedBilinearMap.continuous.comp
      ((S₂.continuous.comp rieszMap.continuous).prodMk
        ((maternInnerQuadDeriv (V := V)).continuous.comp rieszMap.continuous))
  exact h1.add h2

private lemma continuousAt_sub_clm4
    {f g : V → (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))))} {w : V}
    (hf : ContinuousAt f w) (hg : ContinuousAt g w) :
    ContinuousAt (fun v ↦ f v - g v) w := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with v h1 h2
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖(f v - g v) - (f w - g w)‖
      = ‖(f v - f w) - (g v - g w)‖ := by congr 1; abel
    _ ≤ ‖f v - f w‖ + ‖g v - g w‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma continuousAt_smulRight_clm3
    (a : V → (V →L[ℝ] ℝ)) (b : V → (V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)))) {w : V}
    (ha : ContinuousAt a w) (hb : ContinuousAt b w) :
    ContinuousAt (fun v ↦ (a v).smulRight (b v)) w := by
  rw [ContinuousAt, Metric.tendsto_nhds] at ha hb ⊢
  intro ε hε
  have hB : 0 < ‖b w‖ + 1 := by positivity
  have hA : 0 < ‖a w‖ + 1 := by positivity
  filter_upwards [hb 1 zero_lt_one, ha ((ε / 2) / (‖b w‖ + 1)) (div_pos (half_pos hε) hB),
    hb ((ε / 2) / (‖a w‖ + 1)) (div_pos (half_pos hε) hA)] with v hb1 haε hbε
  rw [dist_eq_norm] at hb1 haε hbε ⊢
  have hbv : ‖b v‖ ≤ ‖b w‖ + 1 := by
    calc ‖b v‖ = ‖(b v - b w) + b w‖ := by rw [sub_add_cancel]
      _ ≤ ‖b v - b w‖ + ‖b w‖ := norm_add_le _ _
      _ ≤ 1 + ‖b w‖ := by linarith
      _ = ‖b w‖ + 1 := add_comm _ _
  have hsplit : (a v).smulRight (b v) - (a w).smulRight (b w) =
      (a v - a w).smulRight (b v) + (a w).smulRight (b v - b w) := by
    ext h u z; simp [smulRight_apply]; ring
  have h1 : ‖a v - a w‖ * ‖b v‖ < ε / 2 := by
    calc ‖a v - a w‖ * ‖b v‖
        ≤ ‖a v - a w‖ * (‖b w‖ + 1) := mul_le_mul_of_nonneg_left hbv (norm_nonneg _)
      _ < ((ε / 2) / (‖b w‖ + 1)) * (‖b w‖ + 1) := mul_lt_mul_of_pos_right haε hB
      _ = ε / 2 := div_mul_cancel₀ _ hB.ne'
  have h2 : ‖a w‖ * ‖b v - b w‖ < ε / 2 := by
    calc ‖a w‖ * ‖b v - b w‖
        ≤ (‖a w‖ + 1) * ‖b v - b w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖a w‖ + 1) * ((ε / 2) / (‖a w‖ + 1)) := mul_lt_mul_of_pos_left hbε hA
      _ = ε / 2 := mul_div_cancel₀ _ hA.ne'
  calc ‖(a v).smulRight (b v) - (a w).smulRight (b w)‖
      = ‖(a v - a w).smulRight (b v) + (a w).smulRight (b v - b w)‖ := by rw [hsplit]
    _ ≤ ‖(a v - a w).smulRight (b v)‖ + ‖(a w).smulRight (b v - b w)‖ := norm_add_le _ _
    _ ≤ ‖a v - a w‖ * ‖b v‖ + ‖a w‖ * ‖b v - b w‖ :=
        add_le_add (norm_smulRight_le_mul _ _) (norm_smulRight_le_mul _ _)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma continuous_maternInnerCubicRegDeriv (c : ℝ) :
    Continuous (maternInnerCubicRegDeriv c (V := V)) := by
  rw [continuous_iff_continuousAt]; intro w; by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, maternInnerCubicRegDeriv_zero]
    have hcb : Continuous fun v : V ↦
        ((1 + ‖(maternInnerQuadDeriv (V := V))‖) + |c * ‖v‖ + 1|) *
          Real.exp (-(c * ‖v‖)) * ‖v‖ := by fun_prop
    exact squeeze_zero_norm (f := maternInnerCubicRegDeriv c)
      (norm_maternInnerCubicRegDeriv_le c) (by simpa using hcb.tendsto 0)
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hs1 : ContinuousAt (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) w :=
      ((by fun_prop : Continuous fun v : V ↦ Real.exp (-(c * ‖v‖))).continuousAt).mul
        (continuous_norm.continuousAt.inv₀ hnorm)
    have hs2 : ContinuousAt
        (fun v : V ↦ Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) w :=
      ((by fun_prop : Continuous fun v : V ↦
        Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1)).continuousAt).mul
        (((continuous_norm.pow 3).continuousAt).inv₀ (pow_ne_zero 3 hnorm))
    have hs2' : ContinuousAt (fun v : V ↦
        (Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v) w :=
      hs2.smul rieszMap.continuous.continuousAt
    have ht1 : ContinuousAt (fun v : V ↦
        (Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • maternInnerCubicDeriv v) w :=
      hs1.smul continuous_maternInnerCubicDeriv.continuousAt
    have ht2 : ContinuousAt (fun v : V ↦
        ((Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v).smulRight
          (maternInnerCubic v)) w :=
      continuousAt_smulRight_clm3
        (fun v : V ↦ (Real.exp (-(c * ‖v‖)) * (c * ‖v‖ + 1) * (‖v‖ ^ 3)⁻¹) • rieszMap v)
        (maternInnerCubic (V := V)) hs2' (continuous_maternInnerCubic.continuousAt (x := w))
    exact continuousAt_sub_clm4 ht1 ht2

private lemma contDiff_one_maternInnerCubicReg (c : ℝ) :
    ContDiff ℝ 1 (maternInnerCubicReg c (V := V)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ (hasFDerivAt_maternInnerCubicReg c w).differentiableAt, ?_⟩
  rw [show fderiv ℝ (maternInnerCubicReg c (V := V)) = maternInnerCubicRegDeriv c from
    funext fun w ↦ (hasFDerivAt_maternInnerCubicReg c w).fderiv]
  exact continuous_maternInnerCubicRegDeriv c

private lemma contDiff_two_exp_mul_smulRight_innerSL (c : ℝ) :
    ContDiff ℝ 2 (fun w : V ↦
      Real.exp (-(c * ‖w‖)) • (innerSL ℝ w).smulRight (innerSL ℝ w)) := by
  let K : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦ Real.exp (-(c * ‖w‖)) • maternInnerQuad w
  have hK_deriv : ∀ w : V,
      HasFDerivAt K (maternInnerQuadDeriv (Real.exp (-(c * ‖w‖)) • rieszMap w) -
        c • maternInnerCubicReg c w) w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw
      have h0 : maternInnerQuadDeriv (Real.exp (-(c * ‖(0 : V)‖)) • rieszMap (0 : V)) -
          c • maternInnerCubicReg c (0 : V) = 0 := by
        ext h u v
        simp only [maternInnerQuadDeriv, maternInnerCubicReg, maternInnerCubic_zero, sub_apply,
          add_apply, ContinuousLinearMap.comp_apply, flip_apply, compL_apply,
          smulRightL_apply_apply, smulRight_apply, smul_apply, map_zero, zero_apply,
          smul_eq_mul, mul_zero, zero_mul, add_zero, sub_zero]
      rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
      have hcont : Continuous (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖) := by fun_prop
      have htend : Tendsto (fun v : V ↦ Real.exp (-(c * ‖v‖)) * ‖v‖) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with h hh
      dsimp only [K]
      rw [zero_add, maternInnerQuad_zero, smul_zero, sub_zero, zero_apply, sub_zero]
      simp only [maternInnerQuad, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(c * ‖h‖)) * ‖(rieszMap h).smulRight (rieszMap h)‖
          ≤ Real.exp (-(c * ‖h‖)) * ‖h‖ ^ 2 := by gcongr; exact norm_maternInnerQuad_le h
        _ = (Real.exp (-(c * ‖h‖)) * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := by gcongr; simpa [Real.dist_eq] using hh.le
    · have h1d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c * r)))
          (-c * Real.exp (-(c * ‖w‖))) ‖w‖ := by
        simpa [neg_mul] using hasDerivAt_exp_const_mul (-c) ‖w‖
      have hexp : HasFDerivAt (fun v : V ↦ Real.exp (-(c * ‖v‖)))
          (-(c * Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • rieszMap w) w := by
        refine (h1d.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
        ext u; simp only [rieszMap, smul_apply, smul_eq_mul]; ring
      refine (hexp.smul (hasFDerivAt_maternInnerQuad w)).congr_fderiv ?_
      ext h u v
      simp only [maternInnerCubicReg, maternInnerCubic, maternInnerQuadDeriv, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, flip_apply, compL_apply, smulRightL_apply_apply,
        smulRight_apply, smul_apply, smul_eq_mul, map_smul]
      ring
  have hfderivK_cd : ContDiff ℝ 1 (fderiv ℝ K) := by
    rw [show fderiv ℝ K = fun w ↦
        maternInnerQuadDeriv (Real.exp (-(c * ‖w‖)) • rieszMap w) - c • maternInnerCubicReg c w from
      funext fun w ↦ (hK_deriv w).fderiv]
    exact ((maternInnerQuadDeriv (V := V)).contDiff.comp
      (contDiff_one_exp_mul_innerSL (V := V) c)).sub
      ((contDiff_one_maternInnerCubicReg (V := V) c).const_smul c)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨fun w ↦ (hK_deriv w).differentiableAt, by simp, hfderivK_cd⟩

/-- **Global $C^4$ regularity of the Matérn-$C^4$ kernel** on any real inner-product space $V$. -/
theorem contDiff_maternC4Kernel (c : ℝ) :
    ContDiff ℝ 4 (fun p : V × V ↦ maternC4Kernel c p.1 p.2) := by
  let L₀ : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)
  let G : V → ℝ := fun w ↦ maternC4Profile c ‖w‖
  let H₁ : V → (V →L[ℝ] ℝ) := fun w ↦ maternC2Profile c ‖w‖ • L₀ w
  let K : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦
    Real.exp (-(c * ‖w‖)) • (L₀ w).smulRight (L₀ w)
  have hH₁_deriv : ∀ w : V, HasFDerivAt H₁ (maternC2Profile c ‖w‖ • L₀ - c ^ 2 • K w) w :=
      fun w ↦ by
    refine ((hasFDerivAt_maternC2_radial c w).smul (L₀.hasFDerivAt (x := w))).congr_fderiv ?_
    ext u v
    simp only [K, sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul]
    ring
  have hf2_cd : ContDiff ℝ 2 (fun w : V ↦ maternC2Profile c ‖w‖) := by
    have h := (contDiff_maternC2Kernel (V := V) c).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : V))))
    simpa only [Function.comp_def, id_eq, maternC2Kernel_def, sub_zero] using h
  have hfderivH₁_cd : ContDiff ℝ 2 (fderiv ℝ H₁) := by
    rw [show fderiv ℝ H₁ = fun w ↦ maternC2Profile c ‖w‖ • L₀ - c ^ 2 • K w from
      funext fun w ↦ (hH₁_deriv w).fderiv]
    exact (hf2_cd.smul contDiff_const).sub
      ((contDiff_two_exp_mul_smulRight_innerSL (V := V) c).const_smul (c ^ 2))
  have hH₁_cd : ContDiff ℝ 3 H₁ := by
    rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨fun w ↦ (hH₁_deriv w).differentiableAt, by simp, hfderivH₁_cd⟩
  have hG_cd : ContDiff ℝ 4 G := by
    rw [show (4 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hasFDerivAt_maternC4_radial c w).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ G = (-c ^ 2 / 3 : ℝ) • H₁ by
      ext w u; rw [(hasFDerivAt_maternC4_radial c w).fderiv]; rfl]
    exact hH₁_cd.const_smul (-c ^ 2 / 3)
  exact hG_cd.comp (contDiff_fst.sub contDiff_snd)

end InnerProductMatern

section SharpnessWitnesses

private lemma eqOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ U) :
    EqOn (deriv f₁) (deriv f₂) U :=
  fun _ hx ↦ Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

private lemma deriv_five_maternC4Branch (a : ℝ) :
    deriv^[5] (fun x : ℝ ↦ (1 + a * x + a ^ 2 / 3 * x ^ 2) * Real.exp (-a * x)) =
      fun x ↦ (-8 / 3 * a ^ 5 + 7 / 3 * a ^ 6 * x - 1 / 3 * a ^ 7 * x ^ 2) * Real.exp (-a * x) := by
  have step : ∀ (p0 p1 p2 : ℝ),
      deriv (fun x : ℝ ↦ (p0 + p1 * x + p2 * x ^ 2) * Real.exp (-a * x)) =
        fun x ↦ ((p1 + (-a) * p0) + (2 * p2 + (-a) * p1) * x + ((-a) * p2) * x ^ 2) *
          Real.exp (-a * x) := fun p0 p1 p2 ↦ funext fun x ↦
    ((hasDerivAt_quad_mul_exp p0 p1 p2 (-a) x).congr_deriv (by ring)).deriv
  change deriv (deriv (deriv (deriv (deriv _)))) = _
  rw [step 1 a (a ^ 2 / 3)]
  rw [show (a + -a * 1) = 0 by ring, show (2 * (a ^ 2 / 3) + -a * a) = -a ^ 2 / 3 by ring,
    show (-a * (a ^ 2 / 3)) = -a ^ 3 / 3 by ring, step 0 (-a ^ 2 / 3) (-a ^ 3 / 3)]
  rw [show (-a ^ 2 / 3 + -a * 0) = -a ^ 2 / 3 by ring,
    show (2 * (-a ^ 3 / 3) + -a * (-a ^ 2 / 3)) = -a ^ 3 / 3 by ring,
    show (-a * (-a ^ 3 / 3)) = a ^ 4 / 3 by ring, step (-a ^ 2 / 3) (-a ^ 3 / 3) (a ^ 4 / 3)]
  rw [show (-a ^ 3 / 3 + -a * (-a ^ 2 / 3)) = 0 by ring,
    show (2 * (a ^ 4 / 3) + -a * (-a ^ 3 / 3)) = a ^ 4 by ring,
    show (-a * (a ^ 4 / 3)) = -a ^ 5 / 3 by ring, step 0 (a ^ 4) (-a ^ 5 / 3)]
  rw [show (a ^ 4 + -a * 0) = a ^ 4 by ring,
    show (2 * (-a ^ 5 / 3) + -a * a ^ 4) = -5 / 3 * a ^ 5 by ring,
    show (-a * (-a ^ 5 / 3)) = a ^ 6 / 3 by ring, step (a ^ 4) (-5 / 3 * a ^ 5) (a ^ 6 / 3)]
  ext x; ring

/-- **Sharpness of $C^4$ regularity for `maternC4Kernel` on $\mathbb{R}$**: for every $c \ne 0$,
`x ↦ maternC4Kernel c x 0` does not belong to $C^5(\mathbb{R}, \mathbb{R})$. -/
theorem not_contDiff_five_maternC4Kernel_diag {c : ℝ} (hc : c ≠ 0) :
    ¬ ContDiff ℝ 5 (fun x : ℝ ↦ maternC4Kernel c x 0) := by
  let g : ℝ → ℝ := fun x ↦ maternC4Kernel c x 0; intro hg
  have hcont5 : Continuous (deriv^[5] g) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, Function.iterate_succ, Function.comp_apply] using
      hg.continuous_iteratedDeriv 5 le_rfl
  let b : ℝ → ℝ → ℝ := fun a x ↦ (1 + a * x + a ^ 2 / 3 * x ^ 2) * Real.exp (-a * x)
  have heq_pos : EqOn g (b c) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    simp only [g, b, maternC4Kernel_def, maternC4Profile_def, sub_zero, Real.norm_eq_abs,
      abs_of_pos hx, neg_mul]
    ring_nf
  have heq_neg : EqOn g (b (-c)) (Iio 0) := fun x (hx : x < 0) ↦ by
    simp only [g, b, maternC4Kernel_def, maternC4Profile_def, sub_zero, Real.norm_eq_abs,
      abs_of_neg hx]
    ring_nf
  have hd5_pos_eq : EqOn (deriv^[5] g) (deriv^[5] (b c)) (Ioi 0) :=
    eqOn_deriv_of_isOpen isOpen_Ioi (eqOn_deriv_of_isOpen isOpen_Ioi
      (eqOn_deriv_of_isOpen isOpen_Ioi (eqOn_deriv_of_isOpen isOpen_Ioi
        (eqOn_deriv_of_isOpen isOpen_Ioi heq_pos))))
  have hd5_neg_eq : EqOn (deriv^[5] g) (deriv^[5] (b (-c))) (Iio 0) :=
    eqOn_deriv_of_isOpen isOpen_Iio (eqOn_deriv_of_isOpen isOpen_Iio
      (eqOn_deriv_of_isOpen isOpen_Iio (eqOn_deriv_of_isOpen isOpen_Iio
        (eqOn_deriv_of_isOpen isOpen_Iio heq_neg))))
  have htend_R : Tendsto (deriv^[5] g) (𝓝[>] 0) (𝓝 (-8 / 3 * c ^ 5)) := by
    have hcR : Continuous (fun x : ℝ ↦
        (-8 / 3 * c ^ 5 + 7 / 3 * c ^ 6 * x - 1 / 3 * c ^ 7 * x ^ 2) * Real.exp (-c * x)) := by
      fun_prop
    have hw := hcR.continuousWithinAt (s := Ioi 0) (x := 0); rw [ContinuousWithinAt] at hw
    exact (deriv_five_maternC4Branch c ▸ by simpa using hw :
      Tendsto (deriv^[5] (b c)) _ _).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (hd5_pos_eq hx).symm)
  have htend_L : Tendsto (deriv^[5] g) (𝓝[<] 0) (𝓝 (8 / 3 * c ^ 5)) := by
    have hcL : Continuous (fun x : ℝ ↦
        (-8 / 3 * (-c) ^ 5 + 7 / 3 * (-c) ^ 6 * x - 1 / 3 * (-c) ^ 7 * x ^ 2) *
          Real.exp (-(-c) * x)) := by fun_prop
    have hw := hcL.continuousWithinAt (s := Iio 0) (x := 0); rw [ContinuousWithinAt] at hw
    have hw' : Tendsto (deriv^[5] (b (-c))) (𝓝[<] 0) (𝓝 (8 / 3 * c ^ 5)) := by
      rw [deriv_five_maternC4Branch (-c)]; convert hw using 2; simp; ring
    exact hw'.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (hd5_neg_eq hx).symm)
  have heq_lim : -8 / 3 * c ^ 5 = 8 / 3 * c ^ 5 :=
    (tendsto_nhds_unique hcont5.continuousWithinAt htend_R).symm.trans
      (tendsto_nhds_unique hcont5.continuousWithinAt htend_L)
  exact pow_ne_zero 5 hc (by linarith)

/-- **Sharpness of $C^4$ regularity for `maternC4Kernel` on any nontrivial space**: on any
nontrivial normed space $E$ over $\mathbb{R}$ and any $c \ne 0$, $(x, z) \mapsto
K_{C^4, c}(x, z)$ does not belong to $C^5(E \times E, \mathbb{R})$. -/
theorem not_contDiff_five_maternC4Kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c : ℝ} (hc : c ≠ 0) :
    ¬ ContDiff ℝ 5 (fun p : E × E ↦ maternC4Kernel c p.1 p.2) := by
  intro hcd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv
  let γ : ℝ → E × E := fun t ↦ (t • e, 0)
  have hγ : ContDiff ℝ 5 γ :=
    ((contDiff_id.smul contDiff_const).prodMk contDiff_const)
  have hcomp : ContDiff ℝ 5 (fun t : ℝ ↦ maternC4Kernel c (γ t).1 (γ t).2) := hcd.comp hγ
  rw [show (fun t : ℝ ↦ maternC4Kernel c (γ t).1 (γ t).2) =
      fun t : ℝ ↦ maternC4Kernel c t 0 by
    ext t; simp [γ, maternC4Kernel_def, norm_smul, he_norm]] at hcomp
  exact not_contDiff_five_maternC4Kernel_diag hc hcomp

/-- **Sharpness of $c \ge 0$ for positive semidefiniteness of `maternC4Kernel`**: on any
nontrivial normed space $E$ over $\mathbb{R}$ and any $c < 0$, `maternC4Kernel c` is not positive
semidefinite. -/
theorem not_posSemidef_maternC4Kernel_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c : ℝ} (hc : c < 0) :
    ¬ Matrix.PosSemidef (maternC4Kernel c (E := E)) := by
  intro hpsd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv
  let b : E := (-3 / c) • e
  have hb_norm : ‖0 - b‖ = -3 / c := by
    have hpos : 0 < -3 / c := div_pos_of_neg_of_neg (by norm_num) hc
    rw [zero_sub, norm_neg, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hdiag : ∀ x : E, maternC4Kernel c x x = 1 := fun x ↦ maternC4Kernel_self c x
  have hle : ‖maternC4Kernel c 0 b‖ ≤ 1 :=
    hpsd.norm_le_one_of_apply_self_eq_one (hdiag 0) (hdiag b)
  have hval : maternC4Kernel c 0 b = Real.exp 3 := by
    rw [maternC4Kernel_def, maternC4Profile_def, hb_norm]
    have hc0 : c ≠ 0 := hc.ne
    have hmul1 : c * (-3 / c) = -3 := by field_simp [hc0]
    have hmul2 : c ^ 2 * (-3 / c) ^ 2 = 9 := by field_simp [hc0]; ring
    rw [hmul1, hmul2]
    norm_num
  have hgt : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
  rw [hval, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  linarith

/-- **Sharpness of $0 < c$ for strict positive definiteness of `maternC4Kernel`**: on any
nontrivial normed space $E$, `maternC4Kernel 0` is not strictly positive definite. -/
theorem not_isStrictlyPosDefKernel_maternC4Kernel_zero {E : Type*} [SeminormedAddCommGroup E]
    [Nontrivial E] :
    ¬ Matrix.IsStrictlyPosDefKernel (maternC4Kernel 0 (E := E)) := by
  intro hspd
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  let x : Fin 2 → E := ![a, b]
  have hx : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]
  let w : Fin 2 → ℝ := ![1, -1]
  have hw : w ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [w] at this
  have hpos := (Matrix.isStrictlyPosDefKernel_iff.mp hspd).2 1 x hx w hw
  have hzero : ∑ j : Fin 2, ∑ k : Fin 2, w j * w k * maternC4Kernel 0 (x j) (x k) = 0 := by
    simp [w, x, maternC4Kernel_def, Fin.sum_univ_two]
  linarith

end SharpnessWitnesses

end RadialBasis
