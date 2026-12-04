module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Sharpened Interior Schwarz Lemma, Apollonius Disks, and Extremal Maps

For holomorphic self-maps $f$ of the open unit disk `Metric.ball (0 : ℂ) 1` fixing the origin
(`Complex.IsSchwarzMap f`), this module establishes the rotation dichotomy in the classical Schwarz
lemma, the Apollonius circular-disk image of concentric subdisks under
$G_a(z) = \frac{z + a}{1 + a z}$, the sharpened unit-disk contraction bound
$\|g(z)\| \le \frac{\|z\| + \|g(0)\|}{1 + \|g(0)\| \|z\|}$, Osserman's interior Schwarz
inequality, and sharpness via the extremal family $f_a(z) = z \frac{z + a}{1 + a z}$.

## Main declarations

- `PaperLib.Complex.IsDiscRotation`, `PaperLib.Complex.norm_deriv_zero_le_one`,
  `PaperLib.Complex.norm_deriv_zero_eq_one_iff_isDiscRotation`.
- `PaperLib.Complex.ossermanLinearFrac`, `PaperLib.Complex.apolloniusCenter`,
  `PaperLib.Complex.apolloniusRadius`, `PaperLib.Complex.image_ossermanLinearFrac_ball`,
  `PaperLib.Complex.norm_le_add_div_one_add_mul`,
  `PaperLib.Complex.sub_div_one_sub_mul_le_norm`,
  `PaperLib.Complex.norm_le_ossermanInteriorBound`.
- `PaperLib.Complex.ossermanExtremal`, `PaperLib.Complex.ossermanPointedExtremal`,
  `PaperLib.Complex.isSchwarzMap_ossermanPointedExtremal`,
  `PaperLib.Complex.hasDerivAt_ossermanPointedExtremal`.

## References

- H. P. Boas, *Julius and Julia: Mastering the Art of the Schwarz Lemma*, Amer. Math. Monthly
  **117** (2010), no. 9, 770–785, DOI `10.4169/000298910x521643`.
- P. R. Mercer, *Sharpened Versions of the Schwarz Lemma*, J. Math. Anal. Appl. **205** (1997),
  no. 2, 508–511, DOI `10.1006/jmaa.1997.5217`.
- S. G. Krantz, *The Schwarz lemma at the boundary*, Complex Var. Elliptic Equ. **56** (2011),
  no. 5, 455–468, DOI `10.1080/17476931003728438`.
- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI `10.1007/978-3-662-02770-7`.
- J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
  DOI `10.1007/978-1-4612-6313-5`.
-/

public section

open Metric Set
open scoped ComplexConjugate

namespace PaperLib.Complex

open _root_.Complex

/-! ### Rotations of the open unit disk and the classical Schwarz dichotomy -/

/-- A map $f : \mathbb{C} \to \mathbb{C}$ is a rotation on the open unit disk
`Metric.ball (0 : ℂ) 1` if there exists a real angle $\alpha \in \mathbb{R}$ such that
$f(z) = e^{i \alpha} z$ for every $z$ with $\|z\| < 1$. -/
def IsDiscRotation (f : ℂ → ℂ) : Prop :=
  ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z) (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsDiscRotation`. -/
theorem isDiscRotation_def (f : ℂ → ℂ) :
    IsDiscRotation f =
      ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z) (ball (0 : ℂ) 1) := by
  rfl

/-- Logical equivalence unfolding `IsDiscRotation`. -/
@[grind =]
theorem isDiscRotation_iff {f : ℂ → ℂ} :
    IsDiscRotation f ↔
      ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z) (ball (0 : ℂ) 1) := by
  rfl

/-- Characterization of disk rotations via multiplication by a unimodular complex constant
$u \in \mathbb{C}$ with $\|u\| = 1$. -/
theorem isDiscRotation_iff_exists_norm_eq_one {f : ℂ → ℂ} :
    IsDiscRotation f ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z ↦ u * z) (ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨Complex.exp ((α : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I α, hα⟩
  · rintro ⟨u, hu, hfu⟩
    refine ⟨u.arg, hfu.trans fun z _ ↦ ?_⟩
    have hexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu, Complex.ofReal_one, one_mul] at h
    rw [hexp]

/-- Membership in `IsDiscRotation` is invariant under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscRotation.congr {f₁ f₂ : ℂ → ℂ} (hf : IsDiscRotation f₁)
    (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) : IsDiscRotation f₂ := by
  rcases hf with ⟨α, hα⟩
  exact ⟨α, heq.symm.trans hα⟩

/-- Every disk rotation belongs to the Schwarz class `Complex.IsSchwarzMap`. -/
theorem IsDiscRotation.isSchwarzMap {f : ℂ → ℂ} (hf : IsDiscRotation f) : IsSchwarzMap f := by
  rcases isDiscRotation_iff_exists_norm_eq_one.mp hf with ⟨u, hu, heq⟩
  have hlin : IsSchwarzMap (fun z : ℂ ↦ u * z) := by
    refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.const_mul u, fun z hz ↦ ?_, mul_zero u⟩
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  exact hlin.congr heq.symm

/-- Every disk rotation has derivative of modulus $1$ at the origin. -/
theorem IsDiscRotation.norm_deriv_zero {f : ℂ → ℂ} (hf : IsDiscRotation f) :
    ‖deriv f 0‖ = 1 := by
  rcases isDiscRotation_iff_exists_norm_eq_one.mp hf with ⟨u, hu, heq⟩
  have h0 : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hderiv : deriv f 0 = deriv (fun z : ℂ ↦ u * z) 0 := Filter.EventuallyEq.deriv_eq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, h0, heq⟩)
  rw [hderiv, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, hu]

/-- The identity map is a disk rotation. -/
theorem isDiscRotation_id : IsDiscRotation id :=
  ⟨0, fun z _ ↦ by simp⟩

/-- The constant zero map is not a disk rotation. -/
theorem not_isDiscRotation_zero : ¬ IsDiscRotation (fun _ ↦ 0) := by
  intro h
  have h1 := h.norm_deriv_zero
  rw [deriv_const (0 : ℂ) (0 : ℂ), norm_zero] at h1
  exact zero_ne_one h1

/-- Positive non-vacuity witness for `IsDiscRotation` on the nontrivial carrier `ℂ → ℂ`. -/
theorem exists_isDiscRotation : ∃ f : ℂ → ℂ, IsDiscRotation f :=
  ⟨id, isDiscRotation_id⟩

/-- Negative non-tautology witness: there exists a Schwarz map that is not a disk rotation. -/
theorem exists_isSchwarzMap_and_not_isDiscRotation :
    ∃ f : ℂ → ℂ, IsSchwarzMap f ∧ ¬ IsDiscRotation f :=
  ⟨fun _ ↦ 0, isSchwarzMap_zero, not_isDiscRotation_zero⟩

/-- Classical Schwarz derivative bound: every Schwarz map satisfies $\|f'(0)\| \le 1$. -/
theorem norm_deriv_zero_le_one {f : ℂ → ℂ} (hf : IsSchwarzMap f) : ‖deriv f 0‖ ≤ 1 := by
  simpa [dslope_same] using hf.norm_dslope_le_one (mem_ball_self one_pos)

/-- Exact equality characterization in the classical Schwarz derivative bound: for a Schwarz map
$f$, $\|f'(0)\| = 1$ if and only if $f$ is a rotation on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_deriv_zero_eq_one_iff_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f) :
    ‖deriv f 0‖ = 1 ↔ IsDiscRotation f := by
  constructor
  · intro heq
    have hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
      rw [hf.map_zero]
      exact hf.mapsTo.mono_right ball_subset_closedBall
    have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf.differentiableOn hmaps
      (mem_ball_self one_pos) (by simpa [dslope_same] using heq)
    refine isDiscRotation_iff_exists_norm_eq_one.mpr ⟨deriv f 0, heq, ?_⟩
    intro z hz
    have hz' := haff hz
    simpa [hf.map_zero, dslope_same, smul_eq_mul, mul_comm] using hz'
  · exact IsDiscRotation.norm_deriv_zero

/-- Strict inequality in the classical Schwarz derivative bound: $\|f'(0)\| < 1$ if and only if
$f$ is not a rotation on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_deriv_zero_lt_one_iff_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f) :
    ‖deriv f 0‖ < 1 ↔ ¬ IsDiscRotation f := by
  rw [← norm_deriv_zero_eq_one_iff_isDiscRotation hf]
  exact ⟨fun hlt heq ↦ hlt.ne heq, fun hne ↦ lt_of_le_of_ne (norm_deriv_zero_le_one hf) hne⟩

/-- When a Schwarz map $f$ is not a rotation, its difference quotient `dslope f 0` maps the open
unit disk strictly into the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_dslope_zero_ball_of_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ¬ IsDiscRotation f) :
    MapsTo (dslope f 0) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have hle : ‖dslope f 0 z‖ ≤ 1 := hf.norm_dslope_le_one hz
  refine lt_of_le_of_ne hle fun heq ↦ hrot ?_
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
    rw [hf.map_zero]
    exact hf.mapsTo.mono_right ball_subset_closedBall
  obtain ⟨C, hC, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hf.differentiableOn hmaps ⟨z, hz, by simpa using heq⟩
  refine isDiscRotation_iff_exists_norm_eq_one.mpr ⟨C, by simpa using hC, ?_⟩
  intro w hw
  have hw' := haff hw
  simpa [hf.map_zero, smul_eq_mul, mul_comm] using hw'

/-- Strict interior Schwarz inequality: if a Schwarz map $f$ is not a rotation, then
$\|f(z)\| < \|z\|$ at every nonzero point $z \in B(0, 1)$. -/
theorem norm_lt_norm_of_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ¬ IsDiscRotation f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖f z‖ < ‖z‖ := by
  have hd : ‖dslope f 0 z‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_dslope_zero_ball_of_not_isDiscRotation hf hrot hz)
  rw [dslope_of_ne f hz0, slope_def_module, hf.map_zero, sub_zero, sub_zero, smul_eq_mul,
    norm_mul, norm_inv] at hd
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  calc
    ‖f z‖ = ‖z‖ * (‖z‖⁻¹ * ‖f z‖) := by field_simp
    _ < ‖z‖ * 1 := mul_lt_mul_of_pos_left hd hznorm
    _ = ‖z‖ := mul_one _

/-! ### Linear-fractional map $G_a(z) = (z + a)/(1 + a z)$ and Apollonius disk images -/

/-- The real linear-fractional self-map $G_a(z) = \frac{z + a}{1 + a z}$ of the unit disk. -/
noncomputable def ossermanLinearFrac (a : ℝ) (z : ℂ) : ℂ :=
  (z + a) / (1 + a * z)

/-- Definitional unfolding of `ossermanLinearFrac`. -/
theorem ossermanLinearFrac_def (a : ℝ) (z : ℂ) :
    ossermanLinearFrac a z = (z + a) / (1 + a * z) := by
  rfl

/-- Simp evaluation formula for `ossermanLinearFrac`. -/
@[simp, grind =]
theorem ossermanLinearFrac_apply (a : ℝ) (z : ℂ) :
    ossermanLinearFrac a z = (z + a) / (1 + a * z) := by
  rfl

/-- Center $\frac{a(1 - r^2)}{1 - a^2 r^2}$ of the image disk $G_a(B(0, r))$. -/
noncomputable def apolloniusCenter (a r : ℝ) : ℂ :=
  ((a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `apolloniusCenter`. -/
theorem apolloniusCenter_def (a r : ℝ) :
    apolloniusCenter a r = ((a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2) : ℝ) : ℂ) := by
  rfl

/-- Radius $\frac{r(1 - a^2)}{1 - a^2 r^2}$ of the image disk $G_a(B(0, r))$. -/
noncomputable def apolloniusRadius (a r : ℝ) : ℝ :=
  r * (1 - a ^ 2) / (1 - a ^ 2 * r ^ 2)

/-- Definitional unfolding of `apolloniusRadius`. -/
theorem apolloniusRadius_def (a r : ℝ) :
    apolloniusRadius a r = r * (1 - a ^ 2) / (1 - a ^ 2 * r ^ 2) := by
  rfl

/-- Simp evaluation formula for `apolloniusRadius`. -/
@[simp, grind =]
theorem apolloniusRadius_apply (a r : ℝ) :
    apolloniusRadius a r = r * (1 - a ^ 2) / (1 - a ^ 2 * r ^ 2) := by
  rfl

private lemma one_add_mul_ne_zero_of_abs_lt_one {a : ℝ} (ha : |a| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 : ℂ) + a * z ≠ 0 := by
  intro h0
  have h1 : ‖(a : ℂ) * z‖ = 1 := by
    have heq : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have hlt : |a| * ‖z‖ < 1 := by
    nlinarith [abs_nonneg a, norm_nonneg z]
  exact hlt.ne h1

private lemma one_sub_mul_ne_zero_of_abs_lt_one {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 : ℂ) - a * w ≠ 0 := by
  intro h0
  have h1 : ‖(a : ℂ) * w‖ = 1 := by
    have heq : (a : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have hlt : |a| * ‖w‖ < 1 := by
    nlinarith [abs_nonneg a, norm_nonneg w]
  exact hlt.ne h1

private lemma norm_sq_sub_eq_re {w : ℂ} {c : ℝ} :
    ‖w - (c : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma norm_sq_one_sub_real_mul {a : ℝ} {w : ℂ} :
    ‖(1 : ℂ) - a * w‖ ^ 2 = 1 - 2 * a * w.re + a ^ 2 * ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- For $0 \le a < 1$ and $0 < r < 1$, the linear-fractional map $G_a(z) = \frac{z + a}{1 + a z}$
maps the concentric subdisk $B(0, r)$ onto the Apollonius circular disk
$B\bigl(\frac{a(1 - r^2)}{1 - a^2 r^2}, \frac{r(1 - a^2)}{1 - a^2 r^2}\bigr)$. -/
theorem image_ossermanLinearFrac_ball {a r : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hr : 0 < r) (hr1 : r < 1) :
    ossermanLinearFrac a '' ball (0 : ℂ) r =
      ball (apolloniusCenter a r) (apolloniusRadius a r) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have hden_pos : 0 < 1 - a ^ 2 * r ^ 2 := by
    have ha2 : a ^ 2 < 1 := by nlinarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg a, sq_nonneg r]
  have hrad_pos : 0 < apolloniusRadius a r := by
    rw [apolloniusRadius_def]
    exact div_pos (mul_pos hr (by nlinarith)) hden_pos
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have hzr : ‖z‖ < 1 := hz.trans hr1
    have h1az : (1 : ℂ) + a * z ≠ 0 := one_add_mul_ne_zero_of_abs_lt_one ha_abs.le hzr
    set ζ : ℂ := ossermanLinearFrac a z with hζ_def
    have h1aζ : (1 : ℂ) - a * ζ ≠ 0 := by
      rw [hζ_def, ossermanLinearFrac_apply]
      intro h0
      have h2 : (1 : ℂ) + a * z - a * (z + a) = 0 := by
        have hmul := congrArg (· * (1 + a * z)) h0
        rw [zero_mul, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1az] at hmul
        exact hmul
      have h3 : ((1 - a ^ 2 : ℝ) : ℂ) = 0 := by
        calc
          ((1 - a ^ 2 : ℝ) : ℂ) = (1 : ℂ) + a * z - a * (z + a) := by push_cast; ring
          _ = 0 := h2
      have h4 : 1 - a ^ 2 = 0 := Complex.ofReal_eq_zero.mp h3
      nlinarith
    have hinv : (ζ - a) / (1 - a * ζ) = z := by
      rw [div_eq_iff h1aζ, hζ_def, ossermanLinearFrac_apply]
      apply mul_right_cancel₀ h1az
      calc
        ((z + a) / (1 + a * z) - a) * (1 + a * z) =
            (z + a) / (1 + a * z) * (1 + a * z) - a * (1 + a * z) := by ring
        _ = (z + a) - a * (1 + a * z) := by rw [div_mul_cancel₀ _ h1az]
        _ = z * ((1 + a * z) - a * (z + a)) := by ring
        _ = z * ((1 - a * ((z + a) / (1 + a * z))) * (1 + a * z)) := by
          congr 1
          rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1az]
        _ = z * (1 - a * ((z + a) / (1 + a * z))) * (1 + a * z) := by ring
    have hnorm_lt : ‖ζ - a‖ ^ 2 < r ^ 2 * ‖(1 : ℂ) - a * ζ‖ ^ 2 := by
      have hquot : ‖(ζ - a) / (1 - a * ζ)‖ < r := by rwa [hinv]
      rw [norm_div] at hquot
      have hpos : 0 < ‖(1 : ℂ) - a * ζ‖ := norm_pos_iff.mpr h1aζ
      have hlt1 : ‖ζ - a‖ < r * ‖(1 : ℂ) - a * ζ‖ := (div_lt_iff₀ hpos).mp hquot
      nlinarith [norm_nonneg (ζ - a)]
    rw [norm_sq_sub_eq_re, norm_sq_one_sub_real_mul] at hnorm_lt
    rw [mem_ball, dist_eq_norm]
    have hdist_sq : ‖ζ - apolloniusCenter a r‖ ^ 2 < (apolloniusRadius a r) ^ 2 := by
      rw [apolloniusCenter_def, apolloniusRadius_def, norm_sq_sub_eq_re]
      have hkey :
          (1 - a ^ 2 * r ^ 2) ^ 2 *
              (‖ζ‖ ^ 2 - 2 * (a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2)) * ζ.re +
                (a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2)) ^ 2 -
                (r * (1 - a ^ 2) / (1 - a ^ 2 * r ^ 2)) ^ 2) =
            (1 - a ^ 2 * r ^ 2) *
              (‖ζ‖ ^ 2 - 2 * a * ζ.re + a ^ 2 -
                r ^ 2 * (1 - 2 * a * ζ.re + a ^ 2 * ‖ζ‖ ^ 2)) := by
        field_simp [hden_pos.ne']
        ring
      have hrhs_neg :
          (1 - a ^ 2 * r ^ 2) *
            (‖ζ‖ ^ 2 - 2 * a * ζ.re + a ^ 2 -
              r ^ 2 * (1 - 2 * a * ζ.re + a ^ 2 * ‖ζ‖ ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg hden_pos (by linarith)
      rw [← hkey] at hrhs_neg
      have hsq_pos : 0 < (1 - a ^ 2 * r ^ 2) ^ 2 := sq_pos_of_pos hden_pos
      nlinarith
    nlinarith [norm_nonneg (ζ - apolloniusCenter a r), hrad_pos]
  · intro hw
    rw [mem_ball, dist_eq_norm] at hw
    have hw_sq : ‖w - apolloniusCenter a r‖ ^ 2 < (apolloniusRadius a r) ^ 2 := by
      nlinarith [norm_nonneg (w - apolloniusCenter a r), hrad_pos]
    rw [apolloniusCenter_def, apolloniusRadius_def, norm_sq_sub_eq_re] at hw_sq
    have hkey :
        (1 - a ^ 2 * r ^ 2) *
            (‖w‖ ^ 2 - 2 * a * w.re + a ^ 2 -
              r ^ 2 * (1 - 2 * a * w.re + a ^ 2 * ‖w‖ ^ 2)) =
          (1 - a ^ 2 * r ^ 2) ^ 2 *
            (‖w‖ ^ 2 - 2 * (a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2)) * w.re +
              (a * (1 - r ^ 2) / (1 - a ^ 2 * r ^ 2)) ^ 2 -
              (r * (1 - a ^ 2) / (1 - a ^ 2 * r ^ 2)) ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    have hprod_neg :
        (1 - a ^ 2 * r ^ 2) *
          (‖w‖ ^ 2 - 2 * a * w.re + a ^ 2 -
            r ^ 2 * (1 - 2 * a * w.re + a ^ 2 * ‖w‖ ^ 2)) < 0 := by
      rw [hkey]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hden_pos) (by linarith)
    have hineq : ‖w - a‖ ^ 2 < r ^ 2 * ‖(1 : ℂ) - a * w‖ ^ 2 := by
      rw [norm_sq_sub_eq_re, norm_sq_one_sub_real_mul]
      have hinner :
          ‖w‖ ^ 2 - 2 * a * w.re + a ^ 2 - r ^ 2 * (1 - 2 * a * w.re + a ^ 2 * ‖w‖ ^ 2) < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonneg hden_pos.le hge]
      linarith
    have h1aw : (1 : ℂ) - a * w ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hineq
      linarith [sq_nonneg ‖w - a‖]
    let z : ℂ := (w - a) / (1 - a * w)
    have hzr : ‖z‖ < r := by
      have hpos : 0 < ‖(1 : ℂ) - a * w‖ := norm_pos_iff.mpr h1aw
      have hsq_lt : ‖w - a‖ ^ 2 < (r * ‖(1 : ℂ) - a * w‖) ^ 2 := by
        calc
          ‖w - a‖ ^ 2 < r ^ 2 * ‖(1 : ℂ) - a * w‖ ^ 2 := hineq
          _ = (r * ‖(1 : ℂ) - a * w‖) ^ 2 := by ring
      have hlt : ‖w - a‖ < r * ‖(1 : ℂ) - a * w‖ :=
        lt_of_pow_lt_pow_left₀ 2 (mul_pos hr hpos).le hsq_lt
      simpa [z, norm_div] using (div_lt_iff₀ hpos).mpr hlt
    have h1az : (1 : ℂ) + a * z ≠ 0 :=
      one_add_mul_ne_zero_of_abs_lt_one ha_abs.le (hzr.trans hr1)
    refine ⟨z, mem_ball_zero_iff.mpr hzr, ?_⟩
    rw [ossermanLinearFrac_apply, div_eq_iff h1az]
    dsimp only [z]
    apply mul_right_cancel₀ h1aw
    calc
      ((w - a) / (1 - a * w) + a) * (1 - a * w) =
          (w - a) / (1 - a * w) * (1 - a * w) + a * (1 - a * w) := by ring
      _ = (w - a) + a * (1 - a * w) := by rw [div_mul_cancel₀ _ h1aw]
      _ = w * ((1 - a * w) + a * (w - a)) := by ring
      _ = w * ((1 + a * ((w - a) / (1 - a * w))) * (1 - a * w)) := by
        congr 1
        rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1aw]
      _ = w * (1 + a * ((w - a) / (1 - a * w))) * (1 - a * w) := by ring

/-- The intersection of the Apollonius image disk $G_a(B(0, r))$ with the real axis is the open
diameter interval $\bigl(\frac{a - r}{1 - a r}, \frac{a + r}{1 + a r}\bigr)$. -/
theorem preimage_ofReal_apolloniusBall {a r : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hr : 0 < r) (hr1 : r < 1) :
    ((↑) : ℝ → ℂ) ⁻¹' ball (apolloniusCenter a r) (apolloniusRadius a r) =
      Ioo ((a - r) / (1 - a * r)) ((a + r) / (1 + a * r)) := by
  have har1 : 0 < 1 - a * r := by nlinarith
  have har2 : 0 < 1 + a * r := by nlinarith
  have hfac : 1 - a ^ 2 * r ^ 2 = (1 - a * r) * (1 + a * r) := by ring
  have hmid :
      apolloniusCenter a r =
        ((((a - r) / (1 - a * r) + (a + r) / (1 + a * r)) / 2 : ℝ) : ℂ) := by
    rw [apolloniusCenter_def, hfac]
    congr 1
    rw [div_add_div _ _ har1.ne' har2.ne', eq_div_iff two_ne_zero]
    have hne_prod : (1 - a * r) * (1 + a * r) ≠ 0 := mul_ne_zero har1.ne' har2.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hne_prod, div_mul_cancel₀ _ hne_prod]
    ring
  have hrad :
      apolloniusRadius a r =
        ((a + r) / (1 + a * r) - (a - r) / (1 - a * r)) / 2 := by
    rw [apolloniusRadius_def, hfac, div_sub_div _ _ har2.ne' har1.ne', eq_div_iff two_ne_zero]
    have hne_prod : (1 - a * r) * (1 + a * r) ≠ 0 := mul_ne_zero har1.ne' har2.ne'
    have hne_prod' : (1 + a * r) * (1 - a * r) ≠ 0 := mul_ne_zero har2.ne' har1.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hne_prod']
    have hcomm : (1 + a * r) * (1 - a * r) = (1 - a * r) * (1 + a * r) := mul_comm _ _
    rw [hcomm, div_mul_cancel₀ _ hne_prod]
    ring
  ext x
  simp only [mem_preimage, mem_ball, Complex.dist_eq, hmid, hrad, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, mem_Ioo, abs_lt]
  constructor <;> intro hx <;> constructor <;> linarith

/-- Schwarz--Pick subdisk inclusion into the Apollonius image: if $g : B(0, 1) \to B(0, 1)$ is
holomorphic with $g(0) = a \in [0, 1)$, then $g$ maps each concentric subdisk $B(0, r)$
($0 < r < 1$) into $G_a(B(0, r))$. -/
theorem mapsTo_apolloniusBall_of_mapsTo_ball {g : ℂ → ℂ} {a r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg0 : g 0 = a) (ha : 0 ≤ a) (ha1 : a < 1) (hr : 0 < r) (hr1 : r < 1) :
    MapsTo g (ball (0 : ℂ) r) (ossermanLinearFrac a '' ball (0 : ℂ) r) := by
  intro z hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg hmaps hz1 (mem_ball_self one_pos)
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, hg0] at hsp
  simp only [sub_zero, map_zero, zero_mul, div_one] at hsp
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  set w : ℂ := (g z - a) / (1 - (starRingEnd ℂ) (a : ℂ) * g z) with hw_def
  have hwr : ‖w‖ < r := hsp.trans_lt hzr
  have hgz_lt : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz1)
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have h1ag : (1 : ℂ) - a * g z ≠ 0 := one_sub_mul_ne_zero_of_abs_lt_one ha_abs hgz_lt.le
  have h1aw : (1 : ℂ) + a * w ≠ 0 :=
    one_add_mul_ne_zero_of_abs_lt_one ha_abs.le (hwr.trans hr1)
  refine ⟨w, mem_ball_zero_iff.mpr hwr, ?_⟩
  rw [ossermanLinearFrac_apply, div_eq_iff h1aw]
  have hw_simp : w = (g z - a) / (1 - a * g z) := by
    rw [hw_def, Complex.conj_ofReal]
  rw [hw_simp]
  apply mul_right_cancel₀ h1ag
  calc
    ((g z - a) / (1 - a * g z) + a) * (1 - a * g z) =
        (g z - a) / (1 - a * g z) * (1 - a * g z) + a * (1 - a * g z) := by ring
    _ = (g z - a) + a * (1 - a * g z) := by rw [div_mul_cancel₀ _ h1ag]
    _ = g z * ((1 - a * g z) + a * (g z - a)) := by ring
    _ = g z * ((1 + a * ((g z - a) / (1 - a * g z))) * (1 - a * g z)) := by
      congr 1
      rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1ag]
    _ = g z * (1 + a * ((g z - a) / (1 - a * g z))) * (1 - a * g z) := by ring

/-! ### Sharpened interior Schwarz inequalities -/

/-- Two-sided Möbius norm bound: for $w, c \in \mathbb{C}$ with $\|c\| < 1$ and $\|w\| < 1$,
$$\left\|\frac{w + c}{1 + \bar c w}\right\| \le \frac{\|w\| + \|c\|}{1 + \|c\| \|w\|}.$$ -/
private lemma norm_moebius_add_le {w c : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    ‖(w + c) / (1 + conj c * w)‖ ≤ (‖w‖ + ‖c‖) / (1 + ‖c‖ * ‖w‖) := by
  have h1cw_pos : 0 < 1 - ‖conj c * w‖ := by
    rw [norm_mul, norm_conj]
    nlinarith [norm_nonneg c, norm_nonneg w]
  have hden_pos : 0 < ‖(1 : ℂ) + conj c * w‖ := by
    have htri : 1 - ‖conj c * w‖ ≤ ‖(1 : ℂ) + conj c * w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-(conj c * w))
      simpa using h
    linarith
  have hreal_den_pos : 0 < 1 + ‖c‖ * ‖w‖ := by positivity
  rw [norm_div]
  have hsq_id :
      ‖(1 : ℂ) + conj c * w‖ ^ 2 - ‖w + c‖ ^ 2 = (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    repeat rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have htri_up : ‖(1 : ℂ) + conj c * w‖ ≤ 1 + ‖c‖ * ‖w‖ := by
    calc
      ‖(1 : ℂ) + conj c * w‖ ≤ ‖(1 : ℂ)‖ + ‖conj c * w‖ := norm_add_le _ _
      _ = 1 + ‖c‖ * ‖w‖ := by rw [norm_one, norm_mul, norm_conj]
  have hquot_sq :
      (‖w + c‖ / ‖(1 : ℂ) + conj c * w‖) ^ 2 ≤ ((‖w‖ + ‖c‖) / (1 + ‖c‖ * ‖w‖)) ^ 2 := by
    have hc2 : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1 :
        1 - (‖w + c‖ / ‖(1 : ℂ) + conj c * w‖) ^ 2 =
          (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖(1 : ℂ) + conj c * w‖ ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne'), hsq_id]
    have h2 :
        1 - ((‖w‖ + ‖c‖) / (1 + ‖c‖ * ‖w‖)) ^ 2 =
          (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 + ‖c‖ * ‖w‖) ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 hreal_den_pos.ne')]
      congr 1
      ring
    have h3 :
        (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 + ‖c‖ * ‖w‖) ^ 2 ≤
          (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖(1 : ℂ) + conj c * w‖ ^ 2 := by
      apply div_le_div_of_nonneg_left (mul_pos hc2 hw2).le (sq_pos_of_pos hden_pos)
      nlinarith
    linarith
  have hnonneg_r : 0 ≤ (‖w‖ + ‖c‖) / (1 + ‖c‖ * ‖w‖) := by positivity
  nlinarith [div_nonneg (norm_nonneg (w + c)) hden_pos.le]

/-- Sharpened unit-disk modulus upper bound: if $g$ is holomorphic on $B(0, 1)$ and maps $B(0, 1)$
into $\overline{B(0, 1)}$, then for every $z \in B(0, 1)$,
$$\|g(z)\| \le \frac{\|z\| + \|g(0)\|}{1 + \|g(0)\| \|z\|}.$$ -/
theorem norm_le_add_div_one_add_mul {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g z‖ ≤ (‖z‖ + ‖g 0‖) / (1 + ‖g 0‖ * ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hg0_le : ‖g 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rcases eq_or_lt_of_le hg0_le with hg0_eq | hg0_lt
  · rw [hg0_eq, one_mul, add_comm ‖z‖ 1, div_self (by positivity)]
    exact mem_closedBall_zero_iff.mp (hmaps hz)
  · have hmaps_open : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff]
      have hw_le : ‖g w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hw)
      refine lt_of_le_of_ne hw_le fun hw_eq ↦ ?_
      have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) w := fun ξ hξ ↦ by
        simp only [Function.comp_apply]
        rw [hw_eq]
        exact mem_closedBall_zero_iff.mp (hmaps hξ)
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg hw hmax (mem_ball_self one_pos)
      simp only [Function.comp_apply, Function.const_apply, hw_eq] at hconst
      exact hg0_lt.ne hconst
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg hmaps_open hz (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hsp
    simp only [sub_zero, map_zero, zero_mul, div_one] at hsp
    set w : ℂ := (g z - g 0) / (1 - conj (g 0) * g z) with hw_def
    have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hsp hz_lt
    have hgz_lt : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hmaps_open hz)
    have hden1 : (1 : ℂ) - conj (g 0) * g z ≠ 0 := by
      intro h0
      have h1 : ‖conj (g 0) * g z‖ = 1 := by
        have heq : conj (g 0) * g z = 1 := (sub_eq_zero.mp h0).symm
        rw [heq, norm_one]
      rw [norm_mul, norm_conj] at h1
      nlinarith [norm_nonneg (g 0), norm_nonneg (g z)]
    have hden2 : (1 : ℂ) + conj (g 0) * w ≠ 0 := by
      intro h0
      have h1 : ‖conj (g 0) * w‖ = 1 := by
        have heq : conj (g 0) * w = -1 := eq_neg_of_add_eq_zero_right h0
        rw [heq, norm_neg, norm_one]
      rw [norm_mul, norm_conj] at h1
      nlinarith [norm_nonneg (g 0), norm_nonneg w]
    have hrec : g z = (w + g 0) / (1 + conj (g 0) * w) := by
      symm
      rw [div_eq_iff hden2, hw_def]
      apply mul_right_cancel₀ hden1
      calc
        ((g z - g 0) / (1 - conj (g 0) * g z) + g 0) * (1 - conj (g 0) * g z) =
            (g z - g 0) / (1 - conj (g 0) * g z) * (1 - conj (g 0) * g z) +
              g 0 * (1 - conj (g 0) * g z) := by ring
        _ = (g z - g 0) + g 0 * (1 - conj (g 0) * g z) := by rw [div_mul_cancel₀ _ hden1]
        _ = g z * ((1 - conj (g 0) * g z) + conj (g 0) * (g z - g 0)) := by ring
        _ = g z * ((1 + conj (g 0) * ((g z - g 0) / (1 - conj (g 0) * g z))) *
              (1 - conj (g 0) * g z)) := by
          congr 1
          rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1]
        _ = g z * (1 + conj (g 0) * ((g z - g 0) / (1 - conj (g 0) * g z))) *
              (1 - conj (g 0) * g z) := by ring
    rw [hrec]
    calc
      ‖(w + g 0) / (1 + conj (g 0) * w)‖ ≤ (‖w‖ + ‖g 0‖) / (1 + ‖g 0‖ * ‖w‖) :=
        norm_moebius_add_le hg0_lt hw_lt
      _ ≤ (‖z‖ + ‖g 0‖) / (1 + ‖g 0‖ * ‖z‖) := by
        have hpos1 : 0 < 1 + ‖g 0‖ * ‖w‖ := by positivity
        have hpos2 : 0 < 1 + ‖g 0‖ * ‖z‖ := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        have hdiff :
            (‖z‖ + ‖g 0‖) * (1 + ‖g 0‖ * ‖w‖) - (‖w‖ + ‖g 0‖) * (1 + ‖g 0‖ * ‖z‖) =
              (1 - ‖g 0‖ ^ 2) * (‖z‖ - ‖w‖) := by ring
        have hnonneg : 0 ≤ (1 - ‖g 0‖ ^ 2) * (‖z‖ - ‖w‖) :=
          mul_nonneg (by nlinarith [norm_nonneg (g 0)]) (by linarith)
        linarith

/-- Companion lower bound to `norm_le_add_div_one_add_mul`: if $g$ is holomorphic on $B(0, 1)$ and
maps $B(0, 1)$ into $\overline{B(0, 1)}$, then for every $z \in B(0, 1)$,
$$\frac{\|g(0)\| - \|z\|}{1 - \|g(0)\| \|z\|} \le \|g(z)\|.$$ -/
theorem sub_div_one_sub_mul_le_norm {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (‖g 0‖ - ‖z‖) / (1 - ‖g 0‖ * ‖z‖) ≤ ‖g z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hg0_le : ‖g 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hden_pos : 0 < 1 - ‖g 0‖ * ‖z‖ := by nlinarith [norm_nonneg (g 0), norm_nonneg z]
  rcases eq_or_lt_of_le hg0_le with hg0_eq | hg0_lt
  · have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) 0 := fun ξ hξ ↦ by
      simp only [Function.comp_apply, hg0_eq]
      exact mem_closedBall_zero_iff.mp (hmaps hξ)
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg (mem_ball_self one_pos) hmax hz
    simp only [Function.comp_apply, Function.const_apply, hg0_eq] at hconst
    have h1z : 1 - ‖z‖ ≠ 0 := by linarith
    rw [hconst, hg0_eq, one_mul, div_self h1z]
  · have hmaps_open : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hmaps hw)) fun hw_eq ↦ ?_
      have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) w := fun ξ hξ ↦ by
        simp only [Function.comp_apply, hw_eq]
        exact mem_closedBall_zero_iff.mp (hmaps hξ)
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg hw hmax (mem_ball_self one_pos)
      simp only [Function.comp_apply, Function.const_apply, hw_eq] at hconst
      exact hg0_lt.ne hconst
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg hmaps_open hz (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hsp
    simp only [sub_zero, map_zero, zero_mul, div_one, norm_div] at hsp
    have hgz_lt : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hmaps_open hz)
    have h1cg_pos : 0 < ‖(1 : ℂ) - conj (g 0) * g z‖ := by
      have htri : 1 - ‖conj (g 0) * g z‖ ≤ ‖(1 : ℂ) - conj (g 0) * g z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (conj (g 0) * g z)
      rw [norm_mul, norm_conj] at htri
      nlinarith [norm_nonneg (g 0), norm_nonneg (g z)]
    by_cases hcmp : ‖g 0‖ ≤ ‖g z‖
    · have hle0 : (‖g 0‖ - ‖z‖) / (1 - ‖g 0‖ * ‖z‖) ≤ ‖g 0‖ := by
        rw [div_le_iff₀ hden_pos]
        have hdiff : ‖g 0‖ * (1 - ‖g 0‖ * ‖z‖) - (‖g 0‖ - ‖z‖) = ‖z‖ * (1 - ‖g 0‖ ^ 2) := by
          ring
        have hnonneg : 0 ≤ ‖z‖ * (1 - ‖g 0‖ ^ 2) :=
          mul_nonneg (norm_nonneg z) (by nlinarith [norm_nonneg (g 0)])
        linarith
      exact hle0.trans hcmp
    · push Not at hcmp
      have hsq_id :
          ‖(1 : ℂ) - conj (g 0) * g z‖ ^ 2 - ‖g z - g 0‖ ^ 2 =
            (1 - ‖g 0‖ ^ 2) * (1 - ‖g z‖ ^ 2) := by
        repeat rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        ring
      have htri_low : 1 - ‖g 0‖ * ‖g z‖ ≤ ‖(1 : ℂ) - conj (g 0) * g z‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (conj (g 0) * g z)
        simpa [norm_mul, norm_conj] using h
      have h1cg_real_pos : 0 < 1 - ‖g 0‖ * ‖g z‖ := by
        nlinarith [norm_nonneg (g 0), norm_nonneg (g z)]
      have hquot_sq :
          ((‖g 0‖ - ‖g z‖) / (1 - ‖g 0‖ * ‖g z‖)) ^ 2 ≤
            (‖g z - g 0‖ / ‖(1 : ℂ) - conj (g 0) * g z‖) ^ 2 := by
        have h1 :
            1 - (‖g z - g 0‖ / ‖(1 : ℂ) - conj (g 0) * g z‖) ^ 2 =
              (1 - ‖g 0‖ ^ 2) * (1 - ‖g z‖ ^ 2) / ‖(1 : ℂ) - conj (g 0) * g z‖ ^ 2 := by
          rw [div_pow, one_sub_div (pow_ne_zero 2 h1cg_pos.ne'), hsq_id]
        have h2 :
            1 - ((‖g 0‖ - ‖g z‖) / (1 - ‖g 0‖ * ‖g z‖)) ^ 2 =
              (1 - ‖g 0‖ ^ 2) * (1 - ‖g z‖ ^ 2) / (1 - ‖g 0‖ * ‖g z‖) ^ 2 := by
          rw [div_pow, one_sub_div (pow_ne_zero 2 h1cg_real_pos.ne')]
          congr 1
          ring
        have hc2 : 0 < 1 - ‖g 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
        have hw2 : 0 < 1 - ‖g z‖ ^ 2 := by nlinarith [norm_nonneg (g z)]
        have h3 :
            (1 - ‖g 0‖ ^ 2) * (1 - ‖g z‖ ^ 2) / ‖(1 : ℂ) - conj (g 0) * g z‖ ^ 2 ≤
              (1 - ‖g 0‖ ^ 2) * (1 - ‖g z‖ ^ 2) / (1 - ‖g 0‖ * ‖g z‖) ^ 2 := by
          apply div_le_div_of_nonneg_left (mul_pos hc2 hw2).le (sq_pos_of_pos h1cg_real_pos)
          nlinarith
        linarith
      have hlow_pos : 0 ≤ (‖g 0‖ - ‖g z‖) / (1 - ‖g 0‖ * ‖g z‖) :=
        div_nonneg (sub_nonneg.mpr hcmp.le) h1cg_real_pos.le
      have hlow_le_z : (‖g 0‖ - ‖g z‖) / (1 - ‖g 0‖ * ‖g z‖) ≤ ‖z‖ := by
        have hq_le :
            (‖g 0‖ - ‖g z‖) / (1 - ‖g 0‖ * ‖g z‖) ≤
              ‖g z - g 0‖ / ‖(1 : ℂ) - conj (g 0) * g z‖ := by
          nlinarith [div_nonneg (norm_nonneg (g z - g 0)) h1cg_pos.le]
        exact hq_le.trans hsp
      rw [div_le_iff₀ hden_pos]
      have hstep3 : ‖g 0‖ - ‖g z‖ ≤ ‖z‖ * (1 - ‖g 0‖ * ‖g z‖) :=
        (div_le_iff₀ h1cg_real_pos).mp hlow_le_z
      linarith

/-- **Osserman's sharpened interior Schwarz inequality**: if $f$ is holomorphic on $B(0, 1)$, maps
$B(0, 1)$ into $B(0, 1)$, and satisfies $f(0) = 0$ (`Complex.IsSchwarzMap f`), then for every
$z \in B(0, 1)$,
$$\|f(z)\| \le \|z\| \frac{\|z\| + \|f'(0)\|}{1 + \|f'(0)\| \|z\|}.$$ -/
theorem norm_le_ossermanInteriorBound {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ * ((‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.map_zero]
  · have hdiff_g : DifferentiableOn ℂ (dslope f 0) (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr hf.differentiableOn
    have hmaps_g : MapsTo (dslope f 0) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      fun w hw ↦ mem_closedBall_zero_iff.mpr (hf.norm_dslope_le_one hw)
    have hg_bound := norm_le_add_div_one_add_mul hdiff_g hmaps_g hz
    rw [dslope_same] at hg_bound
    have hfz : f z = z * dslope f 0 z := by
      have hsub := sub_smul_dslope f 0 z
      rw [hf.map_zero, sub_zero, sub_zero, smul_eq_mul] at hsub
      exact hsub.symm
    rw [hfz, norm_mul]
    exact mul_le_mul_of_nonneg_left hg_bound (norm_nonneg z)

/-- When a Schwarz map $f$ is not a rotation, Osserman's interior bound is strictly smaller than
$\|z\|$ at every nonzero point $z \in B(0, 1)$. -/
theorem ossermanInteriorBound_lt_norm_of_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ¬ IsDiscRotation f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖z‖ * ((‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖)) < ‖z‖ := by
  have ha_lt : ‖deriv f 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hf).mpr hrot
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden_pos : 0 < 1 + ‖deriv f 0‖ * ‖z‖ := by positivity
  have hfrac_lt : (‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖) < 1 := by
    rw [div_lt_one hden_pos]
    have hgap : 1 + ‖deriv f 0‖ * ‖z‖ - (‖z‖ + ‖deriv f 0‖) =
        (1 - ‖deriv f 0‖) * (1 - ‖z‖) := by ring
    nlinarith
  calc
    ‖z‖ * ((‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖)) < ‖z‖ * 1 :=
      mul_lt_mul_of_pos_left hfrac_lt hz_pos
    _ = ‖z‖ := mul_one _

/-- Quantitative closed-subdisk shrinking: if a Schwarz map $f$ is not a rotation and
$0 < r < 1$, then $f$ maps the closed disk $\overline{B(0, r)}$ into the strictly smaller closed
disk $\overline{B\bigl(0, r \frac{r + \|f'(0)\|}{1 + \|f'(0)\| r}\bigr)}$ of radius strictly less
than $r$. -/
theorem mapsTo_closedBall_shrunk_of_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ¬ IsDiscRotation f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MapsTo f (closedBall (0 : ℂ) r)
        (closedBall (0 : ℂ) (r * ((r + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * r)))) ∧
      r * ((r + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * r)) < r := by
  have ha_lt : ‖deriv f 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hf).mpr hrot
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz ⊢
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hz hr1)
    have hfz := norm_le_ossermanInteriorBound hf hz_ball
    have hden1 : 0 < 1 + ‖deriv f 0‖ * ‖z‖ := by positivity
    have hden2 : 0 < 1 + ‖deriv f 0‖ * r := by positivity
    have hfrac_mono :
        (‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖) ≤
          (r + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * r) := by
      rw [div_le_div_iff₀ hden1 hden2]
      have hdiff :
          (r + ‖deriv f 0‖) * (1 + ‖deriv f 0‖ * ‖z‖) -
              (‖z‖ + ‖deriv f 0‖) * (1 + ‖deriv f 0‖ * r) =
            (1 - ‖deriv f 0‖ ^ 2) * (r - ‖z‖) := by ring
      have hnonneg : 0 ≤ (1 - ‖deriv f 0‖ ^ 2) * (r - ‖z‖) :=
        mul_nonneg (by nlinarith [norm_nonneg (deriv f 0)]) (by linarith)
      linarith
    calc
      ‖f z‖ ≤ ‖z‖ * ((‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖)) := hfz
      _ ≤ r * ((r + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * r)) :=
        mul_le_mul hz hfrac_mono (by positivity) hr0.le
  · have hden2 : 0 < 1 + ‖deriv f 0‖ * r := by positivity
    have hfrac_lt : (r + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * r) < 1 := by
      rw [div_lt_one hden2]
      nlinarith
    nlinarith

/-! ### Extremal family $f_a(z) = z (z + a)/(1 + a z)$ and pointed boundary extremals -/

/-- Osserman's extremal map $f_a(z) = z \frac{z + a}{1 + a z}$ attaining equality in both the
interior Schwarz bound (along $[0, 1)$) and the boundary Schwarz bound (at $b = 1$). -/
noncomputable def ossermanExtremal (a : ℝ) (z : ℂ) : ℂ :=
  z * ossermanLinearFrac a z

/-- Definitional unfolding of `ossermanExtremal`. -/
theorem ossermanExtremal_def (a : ℝ) (z : ℂ) :
    ossermanExtremal a z = z * ossermanLinearFrac a z := by
  rfl

/-- Simp evaluation formula for `ossermanExtremal`. -/
@[simp, grind =]
theorem ossermanExtremal_apply (a : ℝ) (z : ℂ) :
    ossermanExtremal a z = z * ((z + a) / (1 + a * z)) := by
  rfl

/-- Boundary-pointed Osserman extremal map
$f_{b, c, a}(z) = c \frac{z}{b} \frac{(z/b) + a}{1 + a (z/b)}$, sending $0 \mapsto 0$ with
$\|f'_{b, c, a}(0)\| = a$ and $b \mapsto c$ with $\|f'_{b, c, a}(b)\| = \frac{2}{1 + a}$. -/
noncomputable def ossermanPointedExtremal (b c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  c * ossermanExtremal a (z / b)

/-- Definitional unfolding of `ossermanPointedExtremal`. -/
theorem ossermanPointedExtremal_def (b c : ℂ) (a : ℝ) (z : ℂ) :
    ossermanPointedExtremal b c a z = c * ossermanExtremal a (z / b) := by
  rfl

/-- Simp evaluation formula for `ossermanPointedExtremal`. -/
@[simp, grind =]
theorem ossermanPointedExtremal_apply (b c : ℂ) (a : ℝ) (z : ℂ) :
    ossermanPointedExtremal b c a z = c * ((z / b) * (((z / b) + a) / (1 + a * (z / b)))) := by
  rfl

/-- `HasDerivAt` formula for `ossermanExtremal a` at any point $z$ where $1 + a z \ne 0$. -/
theorem hasDerivAt_ossermanExtremal {a : ℝ} {z : ℂ} (hden : (1 : ℂ) + a * z ≠ 0) :
    HasDerivAt (ossermanExtremal a)
      ((a * z ^ 2 + 2 * z + a) / (1 + a * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w + a) 1 z := (hasDerivAt_id' z).add_const (a : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + a * w) (a : ℂ) z := by
    simpa using ((hasDerivAt_id' z).const_mul (a : ℂ)).const_add (1 : ℂ)
  have hquot : HasDerivAt (fun w : ℂ ↦ (w + a) / (1 + a * w))
      ((1 * (1 + a * z) - (z + a) * a) / (1 + a * z) ^ 2) z := h1.div h2 hden
  have hprod : HasDerivAt (ossermanExtremal a)
      (1 * ((z + a) / (1 + a * z)) +
        z * ((1 * (1 + a * z) - (z + a) * a) / (1 + a * z) ^ 2)) z :=
    (hasDerivAt_id' z).mul hquot
  refine hprod.congr_deriv ?_
  field_simp [hden]
  ring

/-- For every $a \in [0, 1]$, `ossermanExtremal a` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_ossermanExtremal {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsSchwarzMap (ossermanExtremal a) := by
  have ha_abs : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  refine isSchwarzMap_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, by simp⟩
  · have hden := one_add_mul_ne_zero_of_abs_lt_one ha_abs (mem_ball_zero_iff.mp hz)
    exact (hasDerivAt_ossermanExtremal hden).differentiableAt.differentiableWithinAt
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [ossermanExtremal_apply, norm_mul]
    rcases eq_or_lt_of_le ha1 with rfl | ha_lt
    · have hden : (1 : ℂ) + (1 : ℝ) * z ≠ 0 :=
        one_add_mul_ne_zero_of_abs_lt_one (by norm_num) hz
      have hfrac : (z + (1 : ℝ)) / (1 + (1 : ℝ) * z) = 1 := by
        rw [Complex.ofReal_one, one_mul, add_comm z 1]
        exact div_self (by simpa [Complex.ofReal_one, one_mul] using hden)
      rw [hfrac, norm_one, mul_one]
      exact hz
    · have hfrac : ‖(z + a) / (1 + a * z)‖ < 1 := by
        have hle := norm_moebius_add_le (c := (a : ℂ))
          (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] using ha_lt) hz
        rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at hle
        have hpos : 0 < 1 + a * ‖z‖ := by positivity
        have hlt1 : (‖z‖ + a) / (1 + a * ‖z‖) < 1 := by
          rw [div_lt_one hpos]
          nlinarith
        exact lt_of_le_of_lt hle hlt1
      nlinarith [norm_nonneg z, norm_nonneg ((z + a) / (1 + a * z))]

/-- At the origin, `deriv (ossermanExtremal a) 0 = a`. -/
@[simp]
theorem deriv_ossermanExtremal_zero (a : ℝ) : deriv (ossermanExtremal a) 0 = a := by
  have hd := hasDerivAt_ossermanExtremal (a := a) (z := 0) (by simp)
  simpa using hd.deriv

/-- For $0 \le a$, the modulus of the derivative of `ossermanExtremal a` at $0$ is $a$. -/
theorem norm_deriv_ossermanExtremal_zero {a : ℝ} (ha0 : 0 ≤ a) :
    ‖deriv (ossermanExtremal a) 0‖ = a := by
  rw [deriv_ossermanExtremal_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]

/-- Sharpness of Osserman's interior Schwarz bound: for $a \in [0, 1]$ and $r \in [0, 1)$,
`ossermanExtremal a` attains exact equality at the nonnegative real point $z = r$. -/
theorem norm_ossermanExtremal_ofReal_eq {a r : ℝ} (ha0 : 0 ≤ a) (hr0 : 0 ≤ r) :
    ‖ossermanExtremal a r‖ =
      ‖(r : ℂ)‖ * ((‖(r : ℂ)‖ + ‖deriv (ossermanExtremal a) 0‖) /
        (1 + ‖deriv (ossermanExtremal a) 0‖ * ‖(r : ℂ)‖)) := by
  have hpos : 0 ≤ r * ((r + a) / (1 + a * r)) := by positivity
  rw [norm_deriv_ossermanExtremal_zero ha0, ossermanExtremal_apply]
  have hcast : (r : ℂ) * (((r : ℂ) + a) / (1 + a * (r : ℂ))) =
      ((r * ((r + a) / (1 + a * r)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hpos, abs_of_nonneg hr0]

/-- At the boundary point $b = 1$, `ossermanExtremal a 1 = 1` whenever $1 + a \ne 0$. -/
theorem ossermanExtremal_one {a : ℝ} (ha : 1 + a ≠ 0) : ossermanExtremal a 1 = 1 := by
  rw [ossermanExtremal_apply, one_mul, mul_one]
  exact div_self (by exact_mod_cast ha)

/-- At $b = 1$, `ossermanExtremal a` has complex derivative $\frac{2}{1 + a}$ whenever
$-1 < a$. -/
theorem hasDerivAt_ossermanExtremal_one {a : ℝ} (ha : -1 < a) :
    HasDerivAt (ossermanExtremal a) (((2 / (1 + a) : ℝ)) : ℂ) 1 := by
  have h1a : (1 : ℝ) + a ≠ 0 := by linarith
  have h1ac : (1 : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast h1a
  have hden : (1 : ℂ) + a * (1 : ℂ) ≠ 0 := by simpa using h1ac
  refine (hasDerivAt_ossermanExtremal hden).congr_deriv ?_
  push_cast
  field_simp [h1ac]
  ring

/-- For $\|b\| = 1$, $\|c\| = 1$, and $a \in [0, 1]$, the pointed extremal map
`ossermanPointedExtremal b c a` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_ossermanPointedExtremal {b c : ℂ} {a : ℝ}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsSchwarzMap (ossermanPointedExtremal b c a) := by
  have hext := isSchwarzMap_ossermanExtremal ha0 ha1
  refine isSchwarzMap_iff.mpr ⟨?_, ?_, by simp⟩
  · intro z hz
    have hzb : z / b ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, hb, div_one]
      exact mem_ball_zero_iff.mp hz
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w / b) z := differentiableAt_id.div_const b
    exact ((hext.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hzb)).comp z hd1
      |>.const_mul c).differentiableWithinAt
  · intro z hz
    have hzb : z / b ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, hb, div_one]
      exact mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff, ossermanPointedExtremal_def, norm_mul, hc, one_mul]
    exact mem_ball_zero_iff.mp (hext.mapsTo hzb)

/-- Boundary value and complex derivative of `ossermanPointedExtremal b c a` at $z = b$ and
$z = 0$. -/
theorem hasDerivAt_ossermanPointedExtremal {b c : ℂ} {a : ℝ}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ha0 : 0 ≤ a) :
    ossermanPointedExtremal b c a b = c ∧
      ‖deriv (ossermanPointedExtremal b c a) 0‖ = a ∧
      HasDerivAt (ossermanPointedExtremal b c a) (((2 / (1 + a) : ℝ) : ℂ) * (c / b)) b := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  have ha_gt : -1 < a := by linarith
  have h1a : 1 + a ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ossermanPointedExtremal_def, div_self hb0, ossermanExtremal_one h1a, mul_one]
  · let divB : ℂ → ℂ := fun z ↦ z / b
    have hd0 : HasDerivAt (ossermanPointedExtremal b c a) (c * ((a : ℂ) * b⁻¹)) 0 := by
      have hdiv : HasDerivAt divB b⁻¹ 0 := by
        simpa [divB, div_eq_mul_inv] using (hasDerivAt_id' (0 : ℂ)).mul_const b⁻¹
      have hext0 : HasDerivAt (ossermanExtremal a) (a : ℂ) (divB 0) := by
        dsimp only [divB]
        simpa using hasDerivAt_ossermanExtremal (a := a) (z := 0) (by simp)
      exact (hext0.comp (0 : ℂ) hdiv).const_mul c
    rw [hd0.deriv, norm_mul, norm_mul, hc, norm_inv, hb, inv_one, mul_one, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  · let divB : ℂ → ℂ := fun z ↦ z / b
    have hdiv : HasDerivAt divB b⁻¹ b := by
      simpa [divB, div_eq_mul_inv] using (hasDerivAt_id' b).mul_const b⁻¹
    have hext1 : HasDerivAt (ossermanExtremal a) (((2 / (1 + a) : ℝ)) : ℂ) (divB b) := by
      dsimp only [divB]
      rw [div_self hb0]
      exact hasDerivAt_ossermanExtremal_one ha_gt
    have hcomp : HasDerivAt (ossermanPointedExtremal b c a)
        (c * ((((2 / (1 + a) : ℝ)) : ℂ) * b⁻¹)) b :=
      (hext1.comp b hdiv).const_mul c
    refine hcomp.congr_deriv ?_
    ring

end PaperLib.Complex
