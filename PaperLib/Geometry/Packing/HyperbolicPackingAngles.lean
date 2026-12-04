module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hyperbolic Triangle Angles and Exact Half-Angle Identities

Develops the hyperbolic angle calculus for the Koebe--Andreev--Thurston circle packing theorem on
finite combinatorial triangulations with boundary:

Parameterizes a circle in $\overline{\mathbb{D}}$ by $s = e^{-2 r_{\mathbb{H}}} \in [0, 1)$ (with
$s = 0$ for boundary horocycles) and defines the hyperbolic angle $\alpha(s_0, s_1, s_2)$ at vertex
$0$ of a triple of mutually tangent circles. Establishes positivity, continuity, strict monotonicity
in each variable, exact half-angle cosine identities, strict monotonicity of the triangle angle sum
$\alpha_0 + \alpha_1 + \alpha_2 < \pi$ (hyperbolic area monotonicity without calculus), and
degeneration bounds as any nonempty subset of vertices approaches $s \to 1^-$.

## Main definitions

* `PaperLib.CirclePacking.hypAngle`: hyperbolic angle at vertex $0$ of a mutually tangent triple
  with parameters $(s_0, s_1, s_2) \in [0, 1)^3$.
* `PaperLib.CirclePacking.hypAngleSum`: sum of the three interior hyperbolic angles of a triangle.

## Main results

* `PaperLib.CirclePacking.hypAngle_strictMono_left`,
  `PaperLib.CirclePacking.hypAngle_strictAnti_mid`,
  `PaperLib.CirclePacking.hypAngle_strictAnti_right`: strict monotonicity of hyperbolic angles.
* `PaperLib.CirclePacking.cos_hypAngleSum_div_two`,
  `PaperLib.CirclePacking.hypAngleSum_lt_pi`,
  `PaperLib.CirclePacking.hypAngleSum_strictMono_left`: hyperbolic area monotonicity via the exact
  half-sum cosine factorization.
* `PaperLib.CirclePacking.cos_hypAngle_div_two_le`,
  `PaperLib.CirclePacking.cos_hypAngle_add_div_two_le`,
  `PaperLib.CirclePacking.cos_hypAngleSum_div_two_le`: uniform degeneration bounds as $s \to 1^-$.

## References

* W. P. Thurston (1978--1980), *The Geometry and Topology of Three-Manifolds*, Chapter 13
  (Theorem 13.6.2).
* K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapters 4--6 (ISBN `978-0-521-82356-2`).
* A. F. Beardon and K. Stephenson (1990), *The uniformization theorem for circle packings*,
  *Indiana University Mathematics Journal* **39**, no. 4, 1383--1425
  (DOI: `10.1512/iumj.1990.39.39062`).
-/

public section

namespace PaperLib.CirclePacking

/-! ### 1. Hyperbolic Triangle Angles and Exact Half-Angle Identities -/

section HyperbolicAngles

/-- The hyperbolic angle at vertex `0` of a hyperbolic triangle formed by three mutually tangent
circles in `𝔻` with hyperbolic radius parameters `s₀, s₁, s₂ ∈ [0, 1)` (where `s = e^{-2 r_ℍ}`
and `s = 0` corresponds to a horocycle tangent to `∂𝔻`). -/
noncomputable def hypAngle (s₀ s₁ s₂ : ℝ) : ℝ :=
  2 * Real.arcsin
    (Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))))

/-- Sum of the three hyperbolic interior angles of a mutually tangent triple with parameters
`(s₀, s₁, s₂)`. -/
noncomputable def hypAngleSum (s₀ s₁ s₂ : ℝ) : ℝ :=
  hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀ + hypAngle s₂ s₀ s₁

/-- Definitional unfolding of `hypAngle`. -/
lemma hypAngle_def (s₀ s₁ s₂ : ℝ) :
    hypAngle s₀ s₁ s₂ =
      2 * Real.arcsin
        (Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)))) := by rfl

/-- Definitional unfolding of `hypAngleSum`. -/
lemma hypAngleSum_def (s₀ s₁ s₂ : ℝ) :
    hypAngleSum s₀ s₁ s₂ = hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀ + hypAngle s₂ s₀ s₁ := by rfl

private lemma one_sub_mul_pos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (_hb0 : 0 ≤ b) (hb1 : b < 1) : 0 < 1 - a * b := by
  have : a * b < 1 := by nlinarith
  linarith

private lemma hypAngleArg_nonneg {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    0 ≤ s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := by
  apply div_nonneg
  · have : 0 ≤ 1 - s₁ := by linarith
    have : 0 ≤ 1 - s₂ := by linarith
    positivity
  · exact mul_nonneg (one_sub_mul_pos h₀ h₀' h₁ h₁').le (one_sub_mul_pos h₀ h₀' h₂ h₂').le

private lemma one_sub_hypAngleArg {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    1 - s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) =
      (1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := by
  have h1 : 1 - s₀ * s₁ ≠ 0 := (one_sub_mul_pos h₀ h₀' h₁ h₁').ne'
  have h2 : 1 - s₀ * s₂ ≠ 0 := (one_sub_mul_pos h₀ h₀' h₂ h₂').ne'
  field_simp
  ring

private lemma hypAngleArg_lt_one {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) < 1 := by
  have h1 : 0 < 1 - s₀ * s₁ * s₂ := by
    have h12 : s₁ * s₂ < 1 := by nlinarith
    have : s₀ * (s₁ * s₂) < 1 := by nlinarith
    linarith
  have hd : 0 < (1 - s₀ * s₁) * (1 - s₀ * s₂) :=
    mul_pos (one_sub_mul_pos h₀ h₀' h₁ h₁') (one_sub_mul_pos h₀ h₀' h₂ h₂')
  have hdiff : 0 < 1 - s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := by
    rw [one_sub_hypAngleArg h₀ h₀' h₁ h₁' h₂ h₂']
    exact div_pos (mul_pos (by linarith) h1) hd
  linarith

private lemma sqrt_hypAngleArg_lt_one {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact hypAngleArg_lt_one h₀ h₀' h₁ h₁' h₂ h₂'

/-- A boundary horocycle (`s₀ = 0`) contributes angle `0`. -/
@[simp]
lemma hypAngle_zero_left (s₁ s₂ : ℝ) : hypAngle 0 s₁ s₂ = 0 := by
  simp [hypAngle]

/-- Symmetry of `hypAngle` in the two opposite vertices. -/
lemma hypAngle_comm (s₀ s₁ s₂ : ℝ) : hypAngle s₀ s₁ s₂ = hypAngle s₀ s₂ s₁ := by
  simp only [hypAngle]
  congr 3
  ring

/-- `hypAngle` is non-negative on `[0, 1)^3`. -/
lemma hypAngle_nonneg (s₀ s₁ s₂ : ℝ) : 0 ≤ hypAngle s₀ s₁ s₂ := by
  unfold hypAngle
  have : 0 ≤ Real.arcsin (Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) /
      ((1 - s₀ * s₁) * (1 - s₀ * s₂)))) :=
    Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

/-- `hypAngle` is strictly positive when `s₀ > 0` and `s₀, s₁, s₂ ∈ [0, 1)`. -/
lemma hypAngle_pos {s₀ s₁ s₂ : ℝ} (h₀ : 0 < s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    0 < hypAngle s₀ s₁ s₂ := by
  unfold hypAngle
  have harg : 0 < s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) :=
    div_pos (mul_pos (mul_pos h₀ (by linarith)) (by linarith))
      (mul_pos (one_sub_mul_pos h₀.le h₀' h₁ h₁') (one_sub_mul_pos h₀.le h₀' h₂ h₂'))
  have hsq : 0 < Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) :=
    Real.sqrt_pos.mpr harg
  have ha : 0 < Real.arcsin _ := Real.arcsin_pos.mpr hsq
  linarith

/-- `hypAngle` is strictly less than `π` on `[0, 1)^3`. -/
lemma hypAngle_lt_pi {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁ s₂ < Real.pi := by
  unfold hypAngle
  have hlt : Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) < 1 :=
    sqrt_hypAngleArg_lt_one h₀ h₀' h₁ h₁' h₂ h₂'
  have ha : Real.arcsin (Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) /
      ((1 - s₀ * s₁) * (1 - s₀ * s₂)))) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (s₀ * (1 - s₁) * (1 - s₂) /
      ((1 - s₀ * s₁) * (1 - s₀ * s₂)))]) hlt le_rfl
  linarith

/-- Exact half-angle sine formula for `hypAngle`. -/
lemma sin_hypAngle_div_two {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.sin (hypAngle s₀ s₁ s₂ / 2) =
      Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) := by
  unfold hypAngle
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  apply Real.sin_arcsin
  · linarith [Real.sqrt_nonneg (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)))]
  · exact (sqrt_hypAngleArg_lt_one h₀ h₀' h₁ h₁' h₂ h₂').le

/-- Exact half-angle cosine formula for `hypAngle`. -/
lemma cos_hypAngle_div_two {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.cos (hypAngle s₀ s₁ s₂ / 2) =
      Real.sqrt ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) := by
  unfold hypAngle
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin,
    Real.sq_sqrt (hypAngleArg_nonneg h₀ h₀' h₁ h₁' h₂ h₂'),
    one_sub_hypAngleArg h₀ h₀' h₁ h₁' h₂ h₂']

/-- Uniform upper bound `hypAngle s₀ s₁ s₂ ≤ 2 * arcsin (√s₀)` independent of `s₁, s₂ ∈ [0, 1)`. -/
lemma hypAngle_le_two_arcsin_sqrt {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁ s₂ ≤ 2 * Real.arcsin (Real.sqrt s₀) := by
  unfold hypAngle
  have hd : 0 < (1 - s₀ * s₁) * (1 - s₀ * s₂) :=
    mul_pos (one_sub_mul_pos h₀ h₀' h₁ h₁') (one_sub_mul_pos h₀ h₀' h₂ h₂')
  have hle : s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) ≤ s₀ := by
    rw [div_le_iff₀ hd]
    have h1 : 1 - s₁ ≤ 1 - s₀ * s₁ := by nlinarith
    have h2 : 1 - s₂ ≤ 1 - s₀ * s₂ := by nlinarith
    have hmul : (1 - s₁) * (1 - s₂) ≤ (1 - s₀ * s₁) * (1 - s₀ * s₂) :=
      mul_le_mul h1 h2 (by linarith) (one_sub_mul_pos h₀ h₀' h₁ h₁').le
    calc s₀ * (1 - s₁) * (1 - s₂) = s₀ * ((1 - s₁) * (1 - s₂)) := by ring
      _ ≤ s₀ * ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := mul_le_mul_of_nonneg_left hmul h₀
  have hsq : Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) ≤
      Real.sqrt s₀ := Real.sqrt_le_sqrt hle
  linarith [Real.arcsin_le_arcsin hsq]

/-- `hypAngle s₀ s₁ s₂` is strictly increasing in `s₀ ∈ [0, 1)`. -/
lemma hypAngle_strictMono_left {s₀ s₀' s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (hlt : s₀ < s₀') (h₀' : s₀' < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁ s₂ < hypAngle s₀' s₁ s₂ := by
  unfold hypAngle
  have hlt_arg :
      s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) <
      s₀' * (1 - s₁) * (1 - s₂) / ((1 - s₀' * s₁) * (1 - s₀' * s₂)) := by
    have hd : 0 < (1 - s₀ * s₁) * (1 - s₀ * s₂) :=
      mul_pos (one_sub_mul_pos h₀ (hlt.trans h₀') h₁ h₁')
        (one_sub_mul_pos h₀ (hlt.trans h₀') h₂ h₂')
    have hd' : 0 < (1 - s₀' * s₁) * (1 - s₀' * s₂) :=
      mul_pos (one_sub_mul_pos (h₀.trans hlt.le) h₀' h₁ h₁')
        (one_sub_mul_pos (h₀.trans hlt.le) h₀' h₂ h₂')
    rw [div_lt_div_iff₀ hd hd']
    have hfac :
        s₀' * (1 - s₁) * (1 - s₂) * ((1 - s₀ * s₁) * (1 - s₀ * s₂)) -
        s₀ * (1 - s₁) * (1 - s₂) * ((1 - s₀' * s₁) * (1 - s₀' * s₂)) =
        (s₀' - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₀' * s₁ * s₂) := by ring
    have hprod : 0 < 1 - s₀ * s₀' * s₁ * s₂ := by
      have hss : s₀ * s₀' < 1 := by nlinarith
      have h12 : s₁ * s₂ < 1 := by nlinarith
      have : (s₀ * s₀') * (s₁ * s₂) < 1 := by nlinarith [mul_nonneg h₀ (h₀.trans hlt.le)]
      linarith
    have hpos : 0 < (s₀' - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₀' * s₁ * s₂) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hprod
    linarith
  have hsq : Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) <
      Real.sqrt (s₀' * (1 - s₁) * (1 - s₂) / ((1 - s₀' * s₁) * (1 - s₀' * s₂))) :=
    Real.sqrt_lt_sqrt (hypAngleArg_nonneg h₀ (hlt.trans h₀') h₁ h₁' h₂ h₂') hlt_arg
  have ha := Real.arcsin_lt_arcsin
    (by linarith [Real.sqrt_nonneg (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)))])
    hsq (sqrt_hypAngleArg_lt_one (h₀.trans hlt.le) h₀' h₁ h₁' h₂ h₂').le
  linarith

/-- `hypAngle s₀ s₁ s₂` is strictly decreasing in `s₁ ∈ [0, 1)` whenever `s₀ > 0`. -/
lemma hypAngle_strictAnti_mid {s₀ s₁ s₁' s₂ : ℝ} (h₀ : 0 < s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (hlt : s₁ < s₁') (h₁' : s₁' < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁' s₂ < hypAngle s₀ s₁ s₂ := by
  unfold hypAngle
  have hlt_arg :
      s₀ * (1 - s₁') * (1 - s₂) / ((1 - s₀ * s₁') * (1 - s₀ * s₂)) <
      s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := by
    have hd : 0 < (1 - s₀ * s₁) * (1 - s₀ * s₂) :=
      mul_pos (one_sub_mul_pos h₀.le h₀' h₁ (hlt.trans h₁')) (one_sub_mul_pos h₀.le h₀' h₂ h₂')
    have hd' : 0 < (1 - s₀ * s₁') * (1 - s₀ * s₂) :=
      mul_pos (one_sub_mul_pos h₀.le h₀' (h₁.trans hlt.le) h₁') (one_sub_mul_pos h₀.le h₀' h₂ h₂')
    rw [div_lt_div_iff₀ hd' hd]
    have hfac :
        s₀ * (1 - s₁) * (1 - s₂) * ((1 - s₀ * s₁') * (1 - s₀ * s₂)) -
        s₀ * (1 - s₁') * (1 - s₂) * ((1 - s₀ * s₁) * (1 - s₀ * s₂)) =
        s₀ * (1 - s₀) * (s₁' - s₁) * (1 - s₂) * (1 - s₀ * s₂) := by ring
    have hpos : 0 < s₀ * (1 - s₀) * (s₁' - s₁) * (1 - s₂) * (1 - s₀ * s₂) :=
      mul_pos (mul_pos (mul_pos (mul_pos h₀ (by linarith)) (by linarith)) (by linarith))
        (one_sub_mul_pos h₀.le h₀' h₂ h₂')
    linarith
  have hsq : Real.sqrt (s₀ * (1 - s₁') * (1 - s₂) / ((1 - s₀ * s₁') * (1 - s₀ * s₂))) <
      Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) :=
    Real.sqrt_lt_sqrt (hypAngleArg_nonneg h₀.le h₀' (h₁.trans hlt.le) h₁' h₂ h₂') hlt_arg
  have ha := Real.arcsin_lt_arcsin
    (by linarith [Real.sqrt_nonneg (s₀ * (1 - s₁') * (1 - s₂) / ((1 - s₀ * s₁') * (1 - s₀ * s₂)))])
    hsq (sqrt_hypAngleArg_lt_one h₀.le h₀' h₁ (hlt.trans h₁') h₂ h₂').le
  linarith

/-- `hypAngle s₀ s₁ s₂` is strictly decreasing in `s₂ ∈ [0, 1)` whenever `s₀ > 0`. -/
lemma hypAngle_strictAnti_right {s₀ s₁ s₂ s₂' : ℝ} (h₀ : 0 < s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (hlt : s₂ < s₂') (h₂' : s₂' < 1) :
    hypAngle s₀ s₁ s₂' < hypAngle s₀ s₁ s₂ := by
  rw [hypAngle_comm s₀ s₁ s₂', hypAngle_comm s₀ s₁ s₂]
  exact hypAngle_strictAnti_mid h₀ h₀' h₂ hlt h₂' h₁ h₁'

/-- Non-strict monotonicity of `hypAngle`: increasing in `s₀`, decreasing in `s₁` and `s₂`. -/
lemma hypAngle_mono {s₀ s₀' s₁ s₁' s₂ s₂' : ℝ}
    (h₀ : 0 ≤ s₀) (h₀le : s₀ ≤ s₀') (h₀' : s₀' < 1)
    (h₁ : 0 ≤ s₁') (h₁le : s₁' ≤ s₁) (h₁' : s₁ < 1)
    (h₂ : 0 ≤ s₂') (h₂le : s₂' ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁ s₂ ≤ hypAngle s₀' s₁' s₂' := by
  have hstep1 : hypAngle s₀ s₁ s₂ ≤ hypAngle s₀' s₁ s₂ := by
    rcases eq_or_lt_of_le h₀le with rfl | hlt
    · exact le_rfl
    · exact (hypAngle_strictMono_left h₀ hlt h₀' (h₁.trans h₁le) h₁' (h₂.trans h₂le) h₂').le
  have hstep2 : hypAngle s₀' s₁ s₂ ≤ hypAngle s₀' s₁' s₂ := by
    rcases eq_or_lt_of_le (h₀.trans h₀le) with hs0 | hs0
    · rw [← hs0]; simp
    · rcases eq_or_lt_of_le h₁le with rfl | hlt
      · exact le_rfl
      · exact (hypAngle_strictAnti_mid hs0 h₀' h₁ hlt h₁' (h₂.trans h₂le) h₂').le
  have hstep3 : hypAngle s₀' s₁' s₂ ≤ hypAngle s₀' s₁' s₂' := by
    rcases eq_or_lt_of_le (h₀.trans h₀le) with hs0 | hs0
    · rw [← hs0]; simp
    · rcases eq_or_lt_of_le h₂le with rfl | hlt
      · exact le_rfl
      · exact (hypAngle_strictAnti_right hs0 h₀' h₁ (h₁le.trans_lt h₁') h₂ hlt h₂').le
  exact (hstep1.trans hstep2).trans hstep3

/-- Continuity of `hypAngle` on `[0, 1)^3`. -/
lemma continuousOn_hypAngle :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ hypAngle p.1 p.2.1 p.2.2)
      (Set.Ico (0 : ℝ) 1 ×ˢ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) := by
  unfold hypAngle
  refine continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn ?_))
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · rintro ⟨s₀, s₁, s₂⟩ ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩
    exact (mul_pos (one_sub_mul_pos h₀ h₀' h₁ h₁') (one_sub_mul_pos h₀ h₀' h₂ h₂')).ne'

private lemma hypAngle_denoms_pos {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    0 < 1 - s₀ * s₁ ∧ 0 < 1 - s₀ * s₂ ∧ 0 < 1 - s₁ * s₂ ∧ 0 < 1 - s₀ * s₁ * s₂ := by
  refine ⟨one_sub_mul_pos h₀ h₀' h₁ h₁', one_sub_mul_pos h₀ h₀' h₂ h₂',
    one_sub_mul_pos h₁ h₁' h₂ h₂', ?_⟩
  have : s₁ * s₂ < 1 := by nlinarith
  have : s₀ * (s₁ * s₂) < 1 := by nlinarith
  linarith

/-- Exact half-sum cosine identity for two angles of a hyperbolic triangle. -/
lemma cos_hypAngle_add_div_two {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.cos ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) =
      Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂) /
        ((1 + Real.sqrt (s₀ * s₁)) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
  obtain ⟨h10, h02, h12, h012⟩ := hypAngle_denoms_pos h₀ h₀' h₁ h₁' h₂ h₂'
  have hsq01 : Real.sqrt (s₀ * s₁) ^ 2 = s₀ * s₁ := Real.sq_sqrt (mul_nonneg h₀ h₁)
  have hden1 : 1 - s₀ * s₁ = (1 - Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₀ * s₁)) := by
    nlinarith [hsq01]
  have hnum_fac :
      (1 - s₀ * s₁ * s₂) - Real.sqrt (s₀ * s₁) * (1 - s₂) =
        (1 - Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂) := by
    nlinarith [hsq01]
  have hadd : (hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2 =
      hypAngle s₀ s₁ s₂ / 2 + hypAngle s₁ s₂ s₀ / 2 := by ring
  rw [hadd, Real.cos_add,
    cos_hypAngle_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    cos_hypAngle_div_two h₁ h₁' h₂ h₂' h₀ h₀',
    sin_hypAngle_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    sin_hypAngle_div_two h₁ h₁' h₂ h₂' h₀ h₀']
  have hc_mul :
      Real.sqrt ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
      Real.sqrt ((1 - s₁) * (1 - s₁ * s₂ * s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
      Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 - s₀ * s₁ * s₂) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by linarith) h012.le) (mul_pos h10 h02).le)]
    have heq :
        ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
        ((1 - s₁) * (1 - s₁ * s₂ * s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
        ((1 - s₀) * (1 - s₁)) * (1 - s₀ * s₁ * s₂) ^ 2 /
          ((1 - s₀ * s₁) ^ 2 * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
      field_simp [h10.ne', h02.ne', h12.ne']
    rw [heq, Real.sqrt_div (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      Real.sqrt_sq h012.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h10.le]
  have hs_mul :
      Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
      Real.sqrt (s₁ * (1 - s₂) * (1 - s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
      Real.sqrt ((1 - s₀) * (1 - s₁)) * (Real.sqrt (s₀ * s₁) * (1 - s₂)) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    rw [← Real.sqrt_mul (hypAngleArg_nonneg h₀ h₀' h₁ h₁' h₂ h₂')]
    have heq :
        (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
        (s₁ * (1 - s₂) * (1 - s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
        ((1 - s₀) * (1 - s₁)) * ((s₀ * s₁) * (1 - s₂) ^ 2) /
          ((1 - s₀ * s₁) ^ 2 * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
      field_simp [h10.ne', h02.ne', h12.ne']
    rw [heq, Real.sqrt_div (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg h₀ h₁) (sq_nonneg _))),
      Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      Real.sqrt_mul (mul_nonneg h₀ h₁), Real.sqrt_sq (by linarith : 0 ≤ 1 - s₂),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h10.le]
  rw [hc_mul, hs_mul, ← sub_div]
  have h1m : 1 - Real.sqrt (s₀ * s₁) ≠ 0 := by
    have : Real.sqrt (s₀ * s₁) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]; nlinarith
    linarith
  have h1p : 0 < 1 + Real.sqrt (s₀ * s₁) := by positivity
  have hsq_den : Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos h02 h12)).ne'
  calc
    (Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 - s₀ * s₁ * s₂) -
        Real.sqrt ((1 - s₀) * (1 - s₁)) * (Real.sqrt (s₀ * s₁) * (1 - s₂))) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)))
      = Real.sqrt ((1 - s₀) * (1 - s₁)) *
          ((1 - s₀ * s₁ * s₂) - Real.sqrt (s₀ * s₁) * (1 - s₂)) /
          ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by ring
    _ = Real.sqrt ((1 - s₀) * (1 - s₁)) *
          ((1 - Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂)) /
          (((1 - Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₀ * s₁))) *
            Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by rw [hnum_fac, hden1]
    _ = Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂) /
          ((1 + Real.sqrt (s₀ * s₁)) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
        field_simp [h1m, h1p.ne', hsq_den]

private lemma sin_hypAngle_add_div_two {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.sin ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) =
      (Real.sqrt (s₀ * (1 - s₁) ^ 2) + Real.sqrt (s₁ * (1 - s₀) ^ 2)) *
        Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
  obtain ⟨h10, h02, h12, h012⟩ := hypAngle_denoms_pos h₀ h₀' h₁ h₁' h₂ h₂'
  have hadd : (hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2 =
      hypAngle s₀ s₁ s₂ / 2 + hypAngle s₁ s₂ s₀ / 2 := by ring
  rw [hadd, Real.sin_add,
    sin_hypAngle_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    cos_hypAngle_div_two h₁ h₁' h₂ h₂' h₀ h₀',
    cos_hypAngle_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    sin_hypAngle_div_two h₁ h₁' h₂ h₂' h₀ h₀']
  have ht1 :
      Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
      Real.sqrt ((1 - s₁) * (1 - s₁ * s₂ * s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
      Real.sqrt (s₀ * (1 - s₁) ^ 2) * Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    rw [← Real.sqrt_mul (hypAngleArg_nonneg h₀ h₀' h₁ h₁' h₂ h₂')]
    have heq :
        (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
        ((1 - s₁) * (1 - s₁ * s₂ * s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
        (s₀ * (1 - s₁) ^ 2) * ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
          ((1 - s₀ * s₁) ^ 2 * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
      field_simp [h10.ne', h02.ne', h12.ne']
    rw [heq, Real.sqrt_div (mul_nonneg (mul_nonneg h₀ (sq_nonneg _))
        (mul_nonneg (by linarith) h012.le)),
      Real.sqrt_mul (mul_nonneg h₀ (sq_nonneg _)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h10.le]
  have ht2 :
      Real.sqrt ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
      Real.sqrt (s₁ * (1 - s₂) * (1 - s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
      Real.sqrt (s₁ * (1 - s₀) ^ 2) * Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        ((1 - s₀ * s₁) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by linarith) h012.le) (mul_pos h10 h02).le)]
    have heq :
        ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) *
        (s₁ * (1 - s₂) * (1 - s₀) / ((1 - s₁ * s₂) * (1 - s₁ * s₀))) =
        (s₁ * (1 - s₀) ^ 2) * ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
          ((1 - s₀ * s₁) ^ 2 * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
      field_simp [h10.ne', h02.ne', h12.ne']
    rw [heq, Real.sqrt_div (mul_nonneg (mul_nonneg h₁ (sq_nonneg _))
        (mul_nonneg (by linarith) h012.le)),
      Real.sqrt_mul (mul_nonneg h₁ (sq_nonneg _)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h10.le]
  rw [ht1, ht2, ← add_div]
  ring

/-- The sum of any two angles of a hyperbolic triangle is strictly less than `π`. -/
lemma hypAngle_add_lt_pi {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀ < Real.pi := by
  have hcos : 0 < Real.cos ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) := by
    rw [cos_hypAngle_add_div_two h₀ h₀' h₁ h₁' h₂ h₂']
    have h02 := one_sub_mul_pos h₀ h₀' h₂ h₂'
    have h12 := one_sub_mul_pos h₁ h₁' h₂ h₂'
    positivity
  have hlt1 := hypAngle_lt_pi h₀ h₀' h₁ h₁' h₂ h₂'
  have hlt2 := hypAngle_lt_pi h₁ h₁' h₂ h₂' h₀ h₀'
  by_contra hge
  push Not at hge
  have hle : Real.cos ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  linarith

/-- Exact half-sum cosine factorization for the sum of all three hyperbolic angles. -/
lemma cos_hypAngleSum_div_two {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.cos (hypAngleSum s₀ s₁ s₂ / 2) =
      Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        ((1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) * (1 + Real.sqrt (s₂ * s₀))) := by
  set a := Real.sqrt s₀
  set b := Real.sqrt s₁
  set c := Real.sqrt s₂
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = s₀ := Real.sq_sqrt h₀
  have hb2 : b ^ 2 = s₁ := Real.sq_sqrt h₁
  have hc2 : c ^ 2 = s₂ := Real.sq_sqrt h₂
  have hab : Real.sqrt (s₀ * s₁) = a * b := Real.sqrt_mul h₀ s₁
  have hbc : Real.sqrt (s₁ * s₂) = b * c := Real.sqrt_mul h₁ s₂
  have hca : Real.sqrt (s₂ * s₀) = c * a := Real.sqrt_mul h₂ s₀
  obtain ⟨h10, h02, h12, h012⟩ := hypAngle_denoms_pos h₀ h₀' h₁ h₁' h₂ h₂'
  have hadd : hypAngleSum s₀ s₁ s₂ / 2 =
      (hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2 + hypAngle s₂ s₀ s₁ / 2 := by
    unfold hypAngleSum; ring
  rw [hadd, Real.cos_add,
    cos_hypAngle_add_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    sin_hypAngle_add_div_two h₀ h₀' h₁ h₁' h₂ h₂',
    cos_hypAngle_div_two h₂ h₂' h₀ h₀' h₁ h₁',
    sin_hypAngle_div_two h₂ h₂' h₀ h₀' h₁ h₁']
  have hsq1 : Real.sqrt (s₀ * (1 - s₁) ^ 2) = a * (1 - s₁) := by
    rw [Real.sqrt_mul h₀, Real.sqrt_sq (by linarith)]
  have hsq2 : Real.sqrt (s₁ * (1 - s₀) ^ 2) = b * (1 - s₀) := by
    rw [Real.sqrt_mul h₁, Real.sqrt_sq (by linarith)]
  rw [hsq1, hsq2]
  have hrad_c :
      Real.sqrt ((1 - s₀) * (1 - s₁)) *
        Real.sqrt ((1 - s₂) * (1 - s₂ * s₀ * s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁))) =
      Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) := by
    rw [Real.sqrt_div (mul_nonneg (by linarith) (by linarith : 0 ≤ 1 - s₂ * s₀ * s₁)),
      mul_div_assoc', ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
    congr 2 <;> ring
  have hrad_s :
      Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) *
        Real.sqrt (s₂ * (1 - s₀) * (1 - s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁))) =
      c * Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) := by
    rw [Real.sqrt_div (by
      have : 0 ≤ 1 - s₀ := by linarith
      have : 0 ≤ 1 - s₁ := by linarith
      positivity), mul_div_assoc',
      ← Real.sqrt_mul (mul_nonneg (by linarith) h012.le)]
    have heq :
        ((1 - s₂) * (1 - s₀ * s₁ * s₂)) * (s₂ * (1 - s₀) * (1 - s₁)) =
        s₂ * ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) := by ring
    rw [heq, Real.sqrt_mul h₂]
    congr 2; ring
  have hden_sq : Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) ^ 2 =
      (1 - s₀ * s₂) * (1 - s₁ * s₂) := Real.sq_sqrt (mul_pos h02 h12).le
  set R := Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂))
  set D := Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h02 h12)).ne'
  have hterm1 :
      Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂) /
        ((1 + Real.sqrt (s₀ * s₁)) * D) *
        Real.sqrt ((1 - s₂) * (1 - s₂ * s₀ * s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁))) =
      R * (1 + a * b * c ^ 2) / ((1 + a * b) * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    have h1pab : 1 + a * b ≠ 0 := by positivity
    calc _ = (1 + Real.sqrt (s₀ * s₁) * s₂) / ((1 + Real.sqrt (s₀ * s₁)) * D) *
            (Real.sqrt ((1 - s₀) * (1 - s₁)) *
              Real.sqrt ((1 - s₂) * (1 - s₂ * s₀ * s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁)))) := by
          ring
      _ = (1 + a * b * c ^ 2) / ((1 + a * b) * D) * (R / D) := by rw [hrad_c, hab, hc2]
      _ = R * (1 + a * b * c ^ 2) / ((1 + a * b) * D ^ 2) := by
          rw [div_mul_div_comm]; congr 1 <;> ring
      _ = R * (1 + a * b * c ^ 2) / ((1 + a * b) * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
          rw [hden_sq]
  have hterm2 :
      (a * (1 - s₁) + b * (1 - s₀)) * Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) /
        ((1 - s₀ * s₁) * D) *
        Real.sqrt (s₂ * (1 - s₀) * (1 - s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁))) =
      R * ((a + b) * c) / ((1 + a * b) * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by
    have hfac : a * (1 - s₁) + b * (1 - s₀) = (a + b) * (1 - a * b) := by
      rw [← ha2, ← hb2]; ring
    have h10_fac : 1 - s₀ * s₁ = (1 - a * b) * (1 + a * b) := by
      rw [← ha2, ← hb2]; ring
    have h1mab : 1 - a * b ≠ 0 := by
      have : a * b < 1 := by
        rw [← hab, Real.sqrt_lt' one_pos, one_pow]; nlinarith
      linarith
    have h1pab : (1 + a * b) ≠ 0 := by positivity
    calc _ = (a * (1 - s₁) + b * (1 - s₀)) / ((1 - s₀ * s₁) * D) *
            (Real.sqrt ((1 - s₂) * (1 - s₀ * s₁ * s₂)) *
              Real.sqrt (s₂ * (1 - s₀) * (1 - s₁) / ((1 - s₂ * s₀) * (1 - s₂ * s₁)))) := by ring
      _ = ((a + b) * (1 - a * b)) / (((1 - a * b) * (1 + a * b)) * D) * (c * R / D) := by
          rw [hfac, h10_fac, hrad_s]
      _ = (a + b) / ((1 + a * b) * D) * (c * R / D) := by
          have h1 : ((a + b) * (1 - a * b)) / (((1 - a * b) * (1 + a * b)) * D) =
              (a + b) / ((1 + a * b) * D) := by
            rw [mul_assoc, mul_comm (1 - a * b), mul_div_mul_right _ _ h1mab]
          rw [h1]
      _ = R * ((a + b) * c) / ((1 + a * b) * D ^ 2) := by
          rw [div_mul_div_comm]; congr 1 <;> ring
      _ = R * ((a + b) * c) / ((1 + a * b) * ((1 - s₀ * s₂) * (1 - s₁ * s₂))) := by rw [hden_sq]
  rw [hterm1, hterm2, ← sub_div, hab, hbc, hca]
  have hnum_eq :
      R * (1 + a * b * c ^ 2) - R * ((a + b) * c) = R * ((1 - b * c) * (1 - c * a)) := by ring
  have hden_eq :
      (1 - s₀ * s₂) * (1 - s₁ * s₂) =
        ((1 - b * c) * (1 - c * a)) * ((1 + b * c) * (1 + c * a)) := by
    rw [← ha2, ← hb2, ← hc2]; ring
  have h1mbc : 1 - b * c ≠ 0 := by
    have : b * c < 1 := by
      rw [← hbc, Real.sqrt_lt' one_pos, one_pow]; nlinarith
    linarith
  have h1mca : 1 - c * a ≠ 0 := by
    have : c * a < 1 := by
      rw [← hca, Real.sqrt_lt' one_pos, one_pow]; nlinarith
    linarith
  rw [hnum_eq, hden_eq]
  have hrearr : (1 + a * b) * (((1 - b * c) * (1 - c * a)) * ((1 + b * c) * (1 + c * a))) =
      ((1 + a * b) * (1 + b * c) * (1 + c * a)) * ((1 - b * c) * (1 - c * a)) := by ring
  rw [hrearr, mul_div_mul_right _ _ (mul_ne_zero h1mbc h1mca)]

/-- The sum of the three angles of a hyperbolic triangle is strictly less than `π`. -/
lemma hypAngleSum_lt_pi {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngleSum s₀ s₁ s₂ < Real.pi := by
  have hcos : 0 < Real.cos (hypAngleSum s₀ s₁ s₂ / 2) := by
    rw [cos_hypAngleSum_div_two h₀ h₀' h₁ h₁' h₂ h₂']
    have h012 : 0 < 1 - s₀ * s₁ * s₂ := by
      have : s₁ * s₂ < 1 := by nlinarith
      have : s₀ * (s₁ * s₂) < 1 := by nlinarith
      linarith
    have hnum : 0 < Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) h012)
    positivity
  have h12 := hypAngle_add_lt_pi h₀ h₀' h₁ h₁' h₂ h₂'
  have h3 := hypAngle_lt_pi h₂ h₂' h₀ h₀' h₁ h₁'
  by_contra hge
  push Not at hge
  have hle : Real.cos (hypAngleSum s₀ s₁ s₂ / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by unfold hypAngleSum; linarith [Real.pi_pos])
  linarith

/-- Cyclic symmetry of `hypAngleSum`. -/
lemma hypAngleSum_cyc (s₀ s₁ s₂ : ℝ) : hypAngleSum s₀ s₁ s₂ = hypAngleSum s₁ s₂ s₀ := by
  unfold hypAngleSum; ring

/-- Hyperbolic area monotonicity: `hypAngleSum s₀ s₁ s₂` is strictly increasing in `s₀ ∈ [0, 1)`. -/
lemma hypAngleSum_strictMono_left {s₀ s₀' s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (hlt : s₀ < s₀') (h₀' : s₀' < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    hypAngleSum s₀ s₁ s₂ < hypAngleSum s₀' s₁ s₂ := by
  have hsum_nn : 0 ≤ hypAngleSum s₀ s₁ s₂ / 2 := by
    unfold hypAngleSum
    linarith [hypAngle_nonneg s₀ s₁ s₂, hypAngle_nonneg s₁ s₂ s₀, hypAngle_nonneg s₂ s₀ s₁]
  have hsum_lt : hypAngleSum s₀ s₁ s₂ / 2 < Real.pi / 2 := by
    linarith [hypAngleSum_lt_pi h₀ (hlt.trans h₀') h₁ h₁' h₂ h₂']
  have hsum'_nn : 0 ≤ hypAngleSum s₀' s₁ s₂ / 2 := by
    unfold hypAngleSum
    linarith [hypAngle_nonneg s₀' s₁ s₂, hypAngle_nonneg s₁ s₂ s₀', hypAngle_nonneg s₂ s₀' s₁]
  have hsum'_lt : hypAngleSum s₀' s₁ s₂ / 2 < Real.pi / 2 := by
    linarith [hypAngleSum_lt_pi (h₀.trans hlt.le) h₀' h₁ h₁' h₂ h₂']
  have hcos_lt : Real.cos (hypAngleSum s₀' s₁ s₂ / 2) < Real.cos (hypAngleSum s₀ s₁ s₂ / 2) := by
    rw [cos_hypAngleSum_div_two (h₀.trans hlt.le) h₀' h₁ h₁' h₂ h₂',
      cos_hypAngleSum_div_two h₀ (hlt.trans h₀') h₁ h₁' h₂ h₂']
    have hnum_lt :
        Real.sqrt ((1 - s₀') * (1 - s₁) * (1 - s₂) * (1 - s₀' * s₁ * s₂)) <
        Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) := by
      have h012' : 0 < 1 - s₀' * s₁ * s₂ := by
        have : s₁ * s₂ < 1 := by nlinarith
        have : s₀' * (s₁ * s₂) < 1 := by nlinarith
        linarith
      apply Real.sqrt_lt_sqrt (by
        have : 0 ≤ 1 - s₀' := by linarith
        have : 0 ≤ 1 - s₁ := by linarith
        have : 0 ≤ 1 - s₂ := by linarith
        positivity)
      have h1 : (1 - s₀') * (1 - s₀' * s₁ * s₂) < (1 - s₀) * (1 - s₀ * s₁ * s₂) := by
        have hle2 : 1 - s₀' * s₁ * s₂ ≤ 1 - s₀ * s₁ * s₂ := by
          have : 0 ≤ s₁ * s₂ := mul_nonneg h₁ h₂
          nlinarith
        nlinarith
      have h12 : 0 < (1 - s₁) * (1 - s₂) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hden_le :
        (1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) * (1 + Real.sqrt (s₂ * s₀)) ≤
        (1 + Real.sqrt (s₀' * s₁)) * (1 + Real.sqrt (s₁ * s₂)) * (1 + Real.sqrt (s₂ * s₀')) := by
      have hsq1 : Real.sqrt (s₀ * s₁) ≤ Real.sqrt (s₀' * s₁) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt.le h₁)
      have hsq2 : Real.sqrt (s₂ * s₀) ≤ Real.sqrt (s₂ * s₀') :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlt.le h₂)
      have hp1 : 0 ≤ 1 + Real.sqrt (s₀ * s₁) := by positivity
      have hp2 : 0 ≤ 1 + Real.sqrt (s₁ * s₂) := by positivity
      have hp3 : 0 ≤ 1 + Real.sqrt (s₂ * s₀) := by positivity
      exact mul_le_mul
        (mul_le_mul (by linarith) le_rfl hp2 (by linarith))
        (by linarith) hp3 (by positivity)
    have hd_pos : 0 < (1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
        (1 + Real.sqrt (s₂ * s₀)) := by positivity
    have hd'_pos : 0 < (1 + Real.sqrt (s₀' * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
        (1 + Real.sqrt (s₂ * s₀')) := by positivity
    calc Real.sqrt ((1 - s₀') * (1 - s₁) * (1 - s₂) * (1 - s₀' * s₁ * s₂)) /
            ((1 + Real.sqrt (s₀' * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
              (1 + Real.sqrt (s₂ * s₀')))
        < Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) /
            ((1 + Real.sqrt (s₀' * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
              (1 + Real.sqrt (s₂ * s₀'))) := div_lt_div_of_pos_right hnum_lt hd'_pos
      _ ≤ Real.sqrt ((1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) /
            ((1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
              (1 + Real.sqrt (s₂ * s₀))) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hd_pos hden_le
  by_contra hge
  push Not at hge
  have hcos_ge : Real.cos (hypAngleSum s₀ s₁ s₂ / 2) ≤ Real.cos (hypAngleSum s₀' s₁ s₂ / 2) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hsum'_nn, by linarith⟩ ⟨hsum_nn, by linarith⟩ (by linarith)
  linarith

/-- Non-strict monotonicity of `hypAngleSum` in all three arguments. -/
lemma hypAngleSum_mono {s₀ s₀' s₁ s₁' s₂ s₂' : ℝ}
    (h₀ : 0 ≤ s₀) (h₀le : s₀ ≤ s₀') (h₀' : s₀' < 1)
    (h₁ : 0 ≤ s₁) (h₁le : s₁ ≤ s₁') (h₁' : s₁' < 1)
    (h₂ : 0 ≤ s₂) (h₂le : s₂ ≤ s₂') (h₂' : s₂' < 1) :
    hypAngleSum s₀ s₁ s₂ ≤ hypAngleSum s₀' s₁' s₂' := by
  have h1 : hypAngleSum s₀ s₁ s₂ ≤ hypAngleSum s₀' s₁ s₂ := by
    rcases eq_or_lt_of_le h₀le with rfl | hlt
    · exact le_rfl
    · exact (hypAngleSum_strictMono_left h₀ hlt h₀' h₁ (h₁le.trans_lt h₁') h₂
        (h₂le.trans_lt h₂')).le
  have h2 : hypAngleSum s₀' s₁ s₂ ≤ hypAngleSum s₀' s₁' s₂ := by
    rw [hypAngleSum_cyc s₀' s₁ s₂, hypAngleSum_cyc s₀' s₁' s₂]
    rcases eq_or_lt_of_le h₁le with rfl | hlt
    · exact le_rfl
    · exact (hypAngleSum_strictMono_left h₁ hlt h₁' h₂ (h₂le.trans_lt h₂')
        (h₀.trans h₀le) h₀').le
  have h3 : hypAngleSum s₀' s₁' s₂ ≤ hypAngleSum s₀' s₁' s₂' := by
    rw [hypAngleSum_cyc s₀' s₁' s₂, hypAngleSum_cyc s₁' s₂ s₀',
      hypAngleSum_cyc s₀' s₁' s₂', hypAngleSum_cyc s₁' s₂' s₀']
    rcases eq_or_lt_of_le h₂le with rfl | hlt
    · exact le_rfl
    · exact (hypAngleSum_strictMono_left h₂ hlt h₂' (h₀.trans h₀le) h₀' (h₁.trans h₁le) h₁').le
  exact (h1.trans h2).trans h3

/-- Degeneration bound (1 vertex): if `s₁, s₂ ≤ c < 1`, then
`cos (hypAngle s₀ s₁ s₂ / 2) ≤ √(1 - s₀) / (1 - c)`. -/
lemma cos_hypAngle_div_two_le {s₀ s₁ s₂ c : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁c : s₁ ≤ c) (h₂ : 0 ≤ s₂) (h₂c : s₂ ≤ c) (hc : c < 1) :
    Real.cos (hypAngle s₀ s₁ s₂ / 2) ≤ Real.sqrt (1 - s₀) / (1 - c) := by
  rw [cos_hypAngle_div_two h₀ h₀' h₁ (h₁c.trans_lt hc) h₂ (h₂c.trans_lt hc)]
  have h1c : 0 < 1 - c := by linarith
  have h1 : 1 - c ≤ 1 - s₀ * s₁ := by nlinarith
  have h2 : 1 - c ≤ 1 - s₀ * s₂ := by nlinarith
  have hd : (1 - c) ^ 2 ≤ (1 - s₀ * s₁) * (1 - s₀ * s₂) := by nlinarith
  have hnum : (1 - s₀) * (1 - s₀ * s₁ * s₂) ≤ 1 - s₀ := by
    have : 0 ≤ s₀ * s₁ * s₂ := by positivity
    nlinarith
  calc Real.sqrt ((1 - s₀) * (1 - s₀ * s₁ * s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)))
      ≤ Real.sqrt ((1 - s₀) / (1 - c) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact (div_le_div_of_nonneg_right hnum (mul_pos (by linarith) (by linarith)).le).trans
          (div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos h1c) hd)
    _ = Real.sqrt (1 - s₀) / (1 - c) := by
        rw [Real.sqrt_div (by linarith), Real.sqrt_sq h1c.le]

/-- Degeneration bound (2 vertices): if `s₂ ≤ c < 1`, then
`cos ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) ≤ 2 * √((1 - s₀) * (1 - s₁)) / (1 - c)`. -/
lemma cos_hypAngle_add_div_two_le {s₀ s₁ s₂ c : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂c : s₂ ≤ c) (hc : c < 1) :
    Real.cos ((hypAngle s₀ s₁ s₂ + hypAngle s₁ s₂ s₀) / 2) ≤
      2 * Real.sqrt ((1 - s₀) * (1 - s₁)) / (1 - c) := by
  rw [cos_hypAngle_add_div_two h₀ h₀' h₁ h₁' h₂ (h₂c.trans_lt hc)]
  have h1c : 0 < 1 - c := by linarith
  have hnum : 1 + Real.sqrt (s₀ * s₁) * s₂ ≤ 2 := by
    have hsq : Real.sqrt (s₀ * s₁) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    nlinarith [h₂c.trans_lt hc]
  have h1 : 1 - c ≤ 1 - s₀ * s₂ := by nlinarith
  have h2 : 1 - c ≤ 1 - s₁ * s₂ := by nlinarith
  have hden1 : 1 ≤ 1 + Real.sqrt (s₀ * s₁) := by linarith [Real.sqrt_nonneg (s₀ * s₁)]
  have hden2 : 1 - c ≤ Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) := by
    rw [← Real.sqrt_sq h1c.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hden : 1 - c ≤ (1 + Real.sqrt (s₀ * s₁)) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)) := by
    nlinarith
  calc Real.sqrt ((1 - s₀) * (1 - s₁)) * (1 + Real.sqrt (s₀ * s₁) * s₂) /
        ((1 + Real.sqrt (s₀ * s₁)) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂)))
      ≤ Real.sqrt ((1 - s₀) * (1 - s₁)) * 2 /
        ((1 + Real.sqrt (s₀ * s₁)) * Real.sqrt ((1 - s₀ * s₂) * (1 - s₁ * s₂))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg _))
          (by positivity)
    _ ≤ Real.sqrt ((1 - s₀) * (1 - s₁)) * 2 / (1 - c) :=
        div_le_div_of_nonneg_left (by positivity) h1c hden
    _ = 2 * Real.sqrt ((1 - s₀) * (1 - s₁)) / (1 - c) := by ring

/-- Degeneration bound (3 vertices): `cos (hypAngleSum s₀ s₁ s₂ / 2) ≤ √(1 - s₀)`. -/
lemma cos_hypAngleSum_div_two_le {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₀' : s₀ < 1)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ < 1) (h₂ : 0 ≤ s₂) (h₂' : s₂ < 1) :
    Real.cos (hypAngleSum s₀ s₁ s₂ / 2) ≤ Real.sqrt (1 - s₀) := by
  rw [cos_hypAngleSum_div_two h₀ h₀' h₁ h₁' h₂ h₂']
  have hden : 1 ≤ (1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) *
      (1 + Real.sqrt (s₂ * s₀)) := by
    have ha : 1 ≤ 1 + Real.sqrt (s₀ * s₁) := by linarith [Real.sqrt_nonneg (s₀ * s₁)]
    have hb : 1 ≤ 1 + Real.sqrt (s₁ * s₂) := by linarith [Real.sqrt_nonneg (s₁ * s₂)]
    have hc : 1 ≤ 1 + Real.sqrt (s₂ * s₀) := by linarith [Real.sqrt_nonneg (s₂ * s₀)]
    have hab : 1 ≤ (1 + Real.sqrt (s₀ * s₁)) * (1 + Real.sqrt (s₁ * s₂)) := by nlinarith
    nlinarith
  have hnum : (1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂) ≤ 1 - s₀ := by
    have h1 : (1 - s₁) * (1 - s₂) ≤ 1 := by nlinarith
    have h1nn : 0 ≤ (1 - s₁) * (1 - s₂) := mul_nonneg (by linarith) (by linarith)
    have h2 : 1 - s₀ * s₁ * s₂ ≤ 1 := by
      have : 0 ≤ s₀ * s₁ * s₂ := by positivity
      linarith
    have h012 : 0 ≤ 1 - s₀ * s₁ * s₂ := by
      have : s₁ * s₂ < 1 := by nlinarith
      have : s₀ * (s₁ * s₂) < 1 := by nlinarith
      linarith
    have h123 : (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂) ≤ 1 := by nlinarith
    have hrew : (1 - s₀) * (1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂) =
        (1 - s₀) * ((1 - s₁) * (1 - s₂) * (1 - s₀ * s₁ * s₂)) := by ring
    rw [hrew]
    nlinarith
  exact (div_le_self (Real.sqrt_nonneg _) hden).trans (Real.sqrt_le_sqrt hnum)

end HyperbolicAngles

end PaperLib.CirclePacking
