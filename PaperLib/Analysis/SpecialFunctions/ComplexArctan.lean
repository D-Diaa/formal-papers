module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Complex Arctangent on the Doubly Slit Plane and Integral Representations

This module develops the analytic and integral theory of the principal complex arctangent
`Complex.arctan` on the doubly slit plane
$\mathbb{C} \setminus (i[1, \infty) \cup i(-\infty, -1])$, denoted `Complex.arctanSlitPlane`.
It establishes the Cayley-transform equivalence with `Complex.slitPlane`, holomorphy and the
derivative formula $(\arctan z)' = (1 + z^2)^{-1}$, oddness on the slit plane (with a sharpness
witness on the branch cut), unconditional conjugation symmetry, the reciprocal identity
$\arctan z + \arctan(z^{-1}) = \pm\pi/2$ on the right and left half-planes, finite-interval and
shifted-line rational integral representations, asymptotic limits at $\pm\infty$, the half-line
rational integral, and explicit uniform vertical-line norm bounds.

## Main declarations

* `Complex.arctanSlitPlane`, `Complex.mem_arctanSlitPlane_iff`, `Complex.isOpen_arctanSlitPlane`,
  `Complex.one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff`,
  `Complex.div_mem_arctanSlitPlane_of_abs_im_lt_re`,
  `Complex.add_mul_I_div_mem_arctanSlitPlane`: doubly slit domain, Cayley characterization, and
  strip-quotient membership.
* `Complex.hasDerivAt_arctan_of_mem_arctanSlitPlane`,
  `Complex.differentiableOn_arctan_arctanSlitPlane`, `Complex.continuousOn_arctan_arctanSlitPlane`,
  `Complex.arctan_neg_of_mem_arctanSlitPlane`, `Complex.arctan_neg_two_mul_I_ne`,
  `Complex.arctan_conj`, `Complex.arctan_add_arctan_inv_of_re_pos`,
  `Complex.arctan_add_arctan_inv_of_re_neg`: derivative, holomorphy, symmetries, and reciprocal
  identities.
* `Complex.integral_div_sq_add_add_sq_eq_arctan`,
  `Complex.integral_div_sq_add_shifted_sq_eq_arctan`,
  `Complex.integral_neg_to_pos_div_sq_add_shifted_sq_eq_arctan`,
  `Complex.integral_div_sq_add_sq_eq_arctan`,
  `Complex.integral_neg_to_pos_div_sq_add_sq_eq_two_mul_arctan`,
  `Complex.integral_unitInterval_div_eq_arctan_div`: finite-interval and shifted-line rational
  integral representations.
* `Complex.tendsto_arctan_div_atTop`, `Complex.tendsto_arctan_div_atBot`,
  `Complex.integral_Ioi_div_sq_add_sq`, `Complex.norm_arctan_le`, `Complex.norm_arctan_div_le`,
  `Complex.exists_norm_arctan_div_le`, `Complex.exists_norm_arctan_ofReal_div_le`: asymptotics at
  $\pm\infty$, half-line integral, and vertical-line norm bounds.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

section SlitPlane

/-- The doubly slit complex plane $\mathbb{C} \setminus (i[1, \infty) \cup i(-\infty, -1])$,
the maximal open domain on which the principal branch of `Complex.arctan` is holomorphic. -/
def arctanSlitPlane : Set ℂ :=
  {z : ℂ | z.re ≠ 0 ∨ |z.im| < 1}

/-- Definitional unfolding of `Complex.arctanSlitPlane`. -/
lemma arctanSlitPlane_def : arctanSlitPlane = {z : ℂ | z.re ≠ 0 ∨ |z.im| < 1} := rfl

/-- Membership characterization for `Complex.arctanSlitPlane`. -/
@[simp, grind =]
lemma mem_arctanSlitPlane_iff {z : ℂ} : z ∈ arctanSlitPlane ↔ z.re ≠ 0 ∨ |z.im| < 1 := Iff.rfl

/-- The doubly slit plane `Complex.arctanSlitPlane` is open in $\mathbb{C}$. -/
theorem isOpen_arctanSlitPlane : IsOpen arctanSlitPlane :=
  (isOpen_ne.preimage continuous_re).union
    (isOpen_Iio.preimage (continuous_abs.comp continuous_im))

/-- Every real number lies in `Complex.arctanSlitPlane`. -/
theorem ofReal_mem_arctanSlitPlane (x : ℝ) : (x : ℂ) ∈ arctanSlitPlane := by simp

/-- The origin lies in `Complex.arctanSlitPlane`. -/
theorem zero_mem_arctanSlitPlane : (0 : ℂ) ∈ arctanSlitPlane := by simp

/-- The upper branch point $i$ does not lie in `Complex.arctanSlitPlane`. -/
theorem I_notMem_arctanSlitPlane : I ∉ arctanSlitPlane := by simp

/-- The lower branch point $-i$ does not lie in `Complex.arctanSlitPlane`. -/
theorem neg_I_notMem_arctanSlitPlane : -I ∉ arctanSlitPlane := by simp

/-- `Complex.arctanSlitPlane` is invariant under negation. -/
theorem neg_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) : -z ∈ arctanSlitPlane := by
  simpa using hz

/-- `Complex.arctanSlitPlane` is invariant under complex conjugation. -/
theorem conj_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    starRingEnd ℂ z ∈ arctanSlitPlane := by
  simpa using hz

/-- For $z \in \text{arctanSlitPlane}$, the factor $1 + i z$ is nonzero. -/
theorem one_add_mul_I_ne_zero_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    1 + z * I ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [add_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, zero_re,
    add_im, one_im, mul_im, zero_add, add_zero, zero_im] at hre him
  rcases mem_arctanSlitPlane_iff.mp hz with hzre | hzim
  · exact hzre him
  · rw [show z.im = 1 by linarith, abs_one] at hzim
    exact lt_irrefl 1 hzim

/-- For $z \in \text{arctanSlitPlane}$, the factor $1 - i z$ is nonzero. -/
theorem one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    1 - z * I ≠ 0 := by
  simpa [sub_eq_add_neg] using one_add_mul_I_ne_zero_of_mem_arctanSlitPlane
    (neg_mem_arctanSlitPlane hz)

/-- For $z \in \text{arctanSlitPlane}$, $1 + z^2 \ne 0$. -/
theorem one_add_sq_ne_zero_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    1 + z ^ 2 ≠ 0 := by
  have hfac : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by linear_combination z ^ 2 * I_sq
  rw [hfac]
  exact mul_ne_zero (one_add_mul_I_ne_zero_of_mem_arctanSlitPlane hz)
    (one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane hz)

private lemma sq_add_sq_ne_zero_of_div_mem {w u : ℂ} (hw : w ≠ 0)
    (hmem : u / w ∈ arctanSlitPlane) : w ^ 2 + u ^ 2 ≠ 0 := by
  have heq : w ^ 2 + u ^ 2 = w ^ 2 * (1 + (u / w) ^ 2) := by field_simp [hw]
  rw [heq]
  exact mul_ne_zero (pow_ne_zero 2 hw) (one_add_sq_ne_zero_of_mem_arctanSlitPlane hmem)

private lemma cayley_re (z : ℂ) :
    ((1 + z * I) / (1 - z * I)).re = (1 - z.re ^ 2 - z.im ^ 2) / normSq (1 - z * I) := by
  rw [div_re, normSq_apply]
  simp only [add_re, sub_re, one_re, mul_re, I_re, I_im, add_im, sub_im, one_im, mul_im,
    mul_zero, mul_one, zero_sub, zero_add]; ring

private lemma cayley_im (z : ℂ) :
    ((1 + z * I) / (1 - z * I)).im = (2 * z.re) / normSq (1 - z * I) := by
  rw [div_im, normSq_apply]
  simp only [add_re, sub_re, one_re, mul_re, I_re, I_im, add_im, sub_im, one_im, mul_im,
    mul_zero, mul_one, zero_sub, zero_add]; ring

/-- The Cayley transform $(1 + i z) / (1 - i z)$ lies in `Complex.slitPlane` if and only if
$z \in \text{arctanSlitPlane}$. -/
theorem one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff {z : ℂ} :
    (1 + z * I) / (1 - z * I) ∈ slitPlane ↔ z ∈ arctanSlitPlane := by
  rw [mem_slitPlane_iff, mem_arctanSlitPlane_iff, cayley_re, cayley_im]
  by_cases hden : 1 - z * I = 0
  · have hre := congr_arg Complex.re hden
    have him := congr_arg Complex.im hden
    simp only [sub_re, one_re, mul_re, I_re, I_im, sub_im, one_im, mul_im,
      mul_zero, mul_one, zero_sub, zero_re, zero_im] at hre him
    simp [hden, show z.re = 0 by linarith, show z.im = -1 by linarith]
  · have hpos : 0 < normSq (1 - z * I) := normSq_pos.mpr hden
    constructor
    · rintro (hre | him)
      · by_cases hzre : z.re = 0
        · right
          rw [hzre, sq, mul_zero, sub_zero, div_pos_iff_of_pos_right hpos] at hre
          nlinarith [sq_abs z.im]
        · exact Or.inl hzre
      · exact Or.inl fun hzre ↦ by simp [hzre] at him
    · rintro (hzre | hzim)
      · exact Or.inr (div_ne_zero (mul_ne_zero two_ne_zero hzre) hpos.ne')
      · by_cases hzre : z.re = 0
        · left
          rw [hzre, sq, mul_zero, sub_zero, div_pos_iff_of_pos_right hpos]
          nlinarith [sq_abs z.im, abs_nonneg z.im]
        · exact Or.inr (div_ne_zero (mul_ne_zero two_ne_zero hzre) hpos.ne')

/-- If $|\mathrm{Im}\, z| < \mathrm{Re}\, w$, then $z / w \in \text{arctanSlitPlane}$. -/
theorem div_mem_arctanSlitPlane_of_abs_im_lt_re {z w : ℂ} (h : |z.im| < w.re) :
    z / w ∈ arctanSlitPlane := by
  have hw_pos : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) h
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
  rw [mem_arctanSlitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre0, him_ge⟩ := hnot
  have hzim : z.im = (z / w).im * w.re := by
    simpa [mul_im, hre0] using congr_arg Complex.im (div_mul_cancel₀ z hw_ne).symm
  have habs : |z.im| = |(z / w).im| * w.re := by rw [hzim, abs_mul, abs_of_pos hw_pos]
  nlinarith

/-- If $|\eta| < \mathrm{Re}\, w$, then $(t + \eta i) / w \in \text{arctanSlitPlane}$ for every
$t \in \mathbb{R}$. -/
theorem add_mul_I_div_mem_arctanSlitPlane {w : ℂ} {η : ℝ} (hw : |η| < w.re) (t : ℝ) :
    ((t : ℂ) + (η : ℂ) * I) / w ∈ arctanSlitPlane :=
  div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using hw)

end SlitPlane

section DerivativesAndSymmetries

/-- The complex arctangent vanishes at the origin: $\arctan 0 = 0$. -/
@[simp, grind =]
theorem arctan_zero : arctan 0 = 0 := by
  rw [← ofReal_zero, ← ofReal_arctan, Real.arctan_zero, ofReal_zero]

/-- On `Complex.arctanSlitPlane`, `Complex.arctan` is complex differentiable with derivative
$(1 + z^2)^{-1}$. -/
theorem hasDerivAt_arctan_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    HasDerivAt arctan (1 / (1 + z ^ 2)) z := by
  have h1 : 1 + z * I ≠ 0 := one_add_mul_I_ne_zero_of_mem_arctanSlitPlane hz
  have h2 : 1 - z * I ≠ 0 := one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane hz
  have hslit : (1 + z * I) / (1 - z * I) ∈ slitPlane :=
    one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff.mpr hz
  have hd_num : HasDerivAt (fun w : ℂ ↦ 1 + w * I) I z := by
    simpa using ((hasDerivAt_id z).mul_const I).const_add (1 : ℂ)
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w * I) (-I) z := by
    simpa using ((hasDerivAt_id z).mul_const I).const_sub (1 : ℂ)
  have hd_arc := ((hasDerivAt_log hslit).comp z (hd_num.div hd_den h2)).const_mul (-I / 2)
  refine hd_arc.congr_deriv ?_
  have hfac : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by linear_combination z ^ 2 * I_sq
  have hnum : I * (1 - z * I) - (1 + z * I) * -I = 2 * I := by ring
  rw [inv_div, hnum, hfac, div_mul_div_comm, div_mul_div_comm,
    show -I * ((1 - z * I) * (2 * I)) = 2 * (1 - z * I) * (-I * I) by ring,
    show 2 * ((1 + z * I) * (1 - z * I) ^ 2) = 2 * (1 - z * I) * ((1 + z * I) * (1 - z * I)) by
      ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero h2), neg_mul, I_mul_I, neg_neg]

/-- `Complex.arctan` is complex differentiable at every point of `Complex.arctanSlitPlane`. -/
theorem differentiableAt_arctan_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    DifferentiableAt ℂ arctan z :=
  (hasDerivAt_arctan_of_mem_arctanSlitPlane hz).differentiableAt

/-- `Complex.arctan` is holomorphic on `Complex.arctanSlitPlane`. -/
theorem differentiableOn_arctan_arctanSlitPlane : DifferentiableOn ℂ arctan arctanSlitPlane :=
  fun _ hz ↦ (differentiableAt_arctan_of_mem_arctanSlitPlane hz).differentiableWithinAt

/-- `Complex.arctan` is continuous at every point of `Complex.arctanSlitPlane`. -/
theorem continuousAt_arctan_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    ContinuousAt arctan z :=
  (differentiableAt_arctan_of_mem_arctanSlitPlane hz).continuousAt

/-- `Complex.arctan` is continuous on `Complex.arctanSlitPlane`. -/
theorem continuousOn_arctan_arctanSlitPlane : ContinuousOn arctan arctanSlitPlane :=
  differentiableOn_arctan_arctanSlitPlane.continuousOn

/-- Real-parameter derivative along a horizontal translate divided by $w \ne 0$: if
$(z_0 + u) / w \in \text{arctanSlitPlane}$, then
$\frac{d}{du} \arctan\bigl((z_0 + u) / w\bigr) = w / (w^2 + (z_0 + u)^2)$. -/
theorem hasDerivAt_arctan_add_ofReal_div {z₀ w : ℂ} {u : ℝ} (hw : w ≠ 0)
    (hmem : (z₀ + (u : ℂ)) / w ∈ arctanSlitPlane) :
    HasDerivAt (fun v : ℝ ↦ arctan ((z₀ + (v : ℂ)) / w))
      (w / (w ^ 2 + (z₀ + (u : ℂ)) ^ 2)) u := by
  have hd_inner : HasDerivAt (fun v : ℝ ↦ (z₀ + (v : ℂ)) / w) (1 / w) u := by
    simpa using ((ofRealCLM.hasDerivAt (x := u)).const_add z₀).div_const w
  have hd_comp := (hasDerivAt_arctan_of_mem_arctanSlitPlane hmem).scomp u hd_inner
  refine hd_comp.congr_deriv ?_
  have hne1 : 1 + ((z₀ + (u : ℂ)) / w) ^ 2 ≠ 0 :=
    one_add_sq_ne_zero_of_mem_arctanSlitPlane hmem
  have hne2 : w ^ 2 + (z₀ + (u : ℂ)) ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_div_mem hw hmem
  simp only [smul_eq_mul]
  field_simp [hw, hne1, hne2]

/-- On `Complex.arctanSlitPlane`, `Complex.arctan` is an odd function:
$\arctan(-z) = -\arctan z$. -/
theorem arctan_neg_of_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ arctanSlitPlane) :
    arctan (-z) = -arctan z := by
  have hslit : (1 + z * I) / (1 - z * I) ∈ slitPlane :=
    one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff.mpr hz
  have harg : ((1 + z * I) / (1 - z * I)).arg ≠ π := (mem_slitPlane_iff_arg.mp hslit).1
  rw [arctan, arctan]
  have hinv : (1 + -z * I) / (1 - -z * I) = ((1 + z * I) / (1 - z * I))⁻¹ := by
    rw [inv_div]; ring_nf
  rw [hinv, log_inv _ harg]
  ring

private lemma re_neg_I_div_two_mul_log_ofReal_neg {r : ℝ} (hr : r < 0) :
    (-I / 2 * log (r : ℂ)).re = π / 2 := by
  rw [log, arg_ofReal_of_neg hr]
  simp only [neg_div, mul_re, neg_re, div_ofNat_re, I_re, zero_div, neg_zero, add_re,
    ofReal_re, mul_im, I_im, mul_one, ofReal_im, mul_zero, add_zero, zero_mul, sub_zero,
    neg_im, div_ofNat_im, add_im, zero_add]
  ring

/-- Sharpness witness for `Complex.arctan_neg_of_mem_arctanSlitPlane`: on the branch cut at
$z = 2 i \notin \text{arctanSlitPlane}$, oddness fails because
$\mathrm{Re}\,\arctan(2 i) = \mathrm{Re}\,\arctan(-2 i) = \pi / 2$. -/
theorem arctan_neg_two_mul_I_ne : arctan (-(2 * I)) ≠ -arctan (2 * I) := by
  have hpos : (1 + (2 * I) * I) / (1 - (2 * I) * I) = ((-(1 / 3) : ℝ) : ℂ) := by
    have : (2 * I) * I = -2 := by linear_combination 2 * I_sq
    rw [this]; push_cast; norm_num
  have hneg : (1 + -(2 * I) * I) / (1 - -(2 * I) * I) = (((-3 : ℝ) : ℂ)) := by
    have : -(2 * I) * I = 2 := by linear_combination -2 * I_sq
    rw [this]; push_cast; norm_num
  have hre1 : (arctan (2 * I)).re = π / 2 := by
    rw [arctan, hpos]; exact re_neg_I_div_two_mul_log_ofReal_neg (by norm_num)
  have hre2 : (arctan (-(2 * I))).re = π / 2 := by
    rw [arctan, hneg]; exact re_neg_I_div_two_mul_log_ofReal_neg (by norm_num)
  intro heq
  have hre := congr_arg Complex.re heq
  rw [neg_re, hre1, hre2] at hre
  linarith [Real.pi_pos]

/-- `Complex.arctan` commutes unconditionally with complex conjugation for all $z \in \mathbb{C}$:
$\arctan(\overline{z}) = \overline{\arctan z}$. -/
theorem arctan_conj (z : ℂ) : arctan (starRingEnd ℂ z) = starRingEnd ℂ (arctan z) := by
  rw [arctan, arctan]
  set q : ℂ := (1 + z * I) / (1 - z * I)
  have hq : (1 + starRingEnd ℂ z * I) / (1 - starRingEnd ℂ z * I) = starRingEnd ℂ q⁻¹ := by
    simp only [q, inv_div, map_div₀, map_add, map_sub, map_one, map_mul, conj_I]; ring
  rw [hq]
  have hlog : log (starRingEnd ℂ q⁻¹) = -starRingEnd ℂ (log q) := by
    by_cases harg : q.arg = π
    · have hconj_inv : starRingEnd ℂ q⁻¹ = q⁻¹ := by
        rw [map_inv₀, conj_eq_iff_im.mpr (arg_eq_pi_iff.mp harg).2]
      rw [hconj_inv, log_inv_eq_ite]
      simp [harg]
    · have hinv_arg : q⁻¹.arg ≠ π := by
        rw [arg_inv]
        simp only [harg, ↓reduceIte]
        linarith [neg_pi_lt_arg q]
      rw [log_conj q⁻¹ hinv_arg, log_inv q harg, map_neg]
  rw [hlog]
  simp only [map_mul, map_div₀, map_neg, conj_I, map_ofNat]
  ring

/-- Reciprocal identity on the open right half-plane: if $\mathrm{Re}\, z > 0$, then
$\arctan z + \arctan(z^{-1}) = \pi / 2$. -/
theorem arctan_add_arctan_inv_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    arctan z + arctan z⁻¹ = ((π / 2 : ℝ) : ℂ) := by
  have hz_mem : z ∈ arctanSlitPlane := Or.inl hz.ne'
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 : 1 + z * I ≠ 0 := one_add_mul_I_ne_zero_of_mem_arctanSlitPlane hz_mem
  have h2 : 1 - z * I ≠ 0 := one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane hz_mem
  have hz_sub_I : z - I ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  set q : ℂ := (1 + z * I) / (1 - z * I)
  have hq_im : 0 < q.im := by
    dsimp [q]; rw [cayley_im]; exact div_pos (by linarith) (normSq_pos.mpr h2)
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_im
  have hq_arg_ne : q.arg ≠ π := fun h ↦ by linarith [(arg_eq_pi_iff.mp h).2]
  have hq_inv_im : q⁻¹.im < 0 := by
    rw [inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hq_im) (normSq_pos.mpr hq_ne)
  have hinv_eq : (1 + z⁻¹ * I) / (1 - z⁻¹ * I) = -q⁻¹ := by
    have hstep : (1 + z⁻¹ * I) / (1 - z⁻¹ * I) = (z + I) / (z - I) := by
      have h3 : 1 - z⁻¹ * I ≠ 0 := by
        intro h; apply hz_sub_I
        have := congr_arg (fun w ↦ z * w) h
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul, mul_zero] at this
        exact this
      rw [div_eq_div_iff h3 hz_sub_I]
      field_simp [hz_ne]
    rw [hstep, show -q⁻¹ = -(1 - z * I) / (1 + z * I) by dsimp [q]; rw [inv_div, neg_div]]
    rw [div_eq_div_iff hz_sub_I h1]
    linear_combination 2 * z * I_sq
  have hlog : log (-q⁻¹) = -log q + (π : ℂ) * I := by
    rw [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hq_inv_im, ofReal_add, add_mul,
      ← add_assoc, ← log, log_inv q hq_arg_ne]
  rw [arctan, arctan, hinv_eq, hlog]
  push_cast
  linear_combination -(π / 2 : ℂ) * I_sq

/-- Reciprocal identity on the open left half-plane: if $\mathrm{Re}\, z < 0$, then
$\arctan z + \arctan(z^{-1}) = -\pi / 2$. -/
theorem arctan_add_arctan_inv_of_re_neg {z : ℂ} (hz : z.re < 0) :
    arctan z + arctan z⁻¹ = (-(π / 2 : ℝ) : ℂ) := by
  have hz_mem : z ∈ arctanSlitPlane := Or.inl hz.ne
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzinv_mem : z⁻¹ ∈ arctanSlitPlane :=
    Or.inl (by rw [inv_re]; exact div_ne_zero hz.ne (normSq_pos.mpr hz_ne).ne')
  have hpos := arctan_add_arctan_inv_of_re_pos (z := -z) (by simpa using hz)
  rw [inv_neg, arctan_neg_of_mem_arctanSlitPlane hz_mem,
    arctan_neg_of_mem_arctanSlitPlane hzinv_mem] at hpos
  have hneg := congr_arg Neg.neg hpos
  simpa [neg_add, ofReal_neg, add_comm] using hneg

end DerivativesAndSymmetries

section IntegralRepresentations

/-- General finite-interval shifted rational integral representation of `Complex.arctan`:
for $|\mathrm{Im}\, z_0| < \mathrm{Re}\, w$ and $a, b \in \mathbb{R}$,
$\int_a^b \frac{w}{w^2 + (z_0 + t)^2}\,dt = \arctan\bigl(\frac{z_0 + b}{w}\bigr) -
\arctan\bigl(\frac{z_0 + a}{w}\bigr)$. -/
theorem integral_div_sq_add_add_sq_eq_arctan {z₀ w : ℂ} (h : |z₀.im| < w.re) (a b : ℝ) :
    ∫ t in a..b, w / (w ^ 2 + (z₀ + (t : ℂ)) ^ 2) =
      arctan ((z₀ + (b : ℂ)) / w) - arctan ((z₀ + (a : ℂ)) / w) := by
  have hw_pos : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) h
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
  have hmem : ∀ t : ℝ, (z₀ + (t : ℂ)) / w ∈ arctanSlitPlane := fun t ↦
    div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using h)
  have hcont : Continuous (fun t : ℝ ↦ w / (w ^ 2 + (z₀ + (t : ℂ)) ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦ sq_add_sq_ne_zero_of_div_mem hw_ne (hmem t)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_arctan_add_ofReal_div hw_ne (hmem t))
    (hcont.intervalIntegrable a b)

/-- Finite-interval shifted-line rational integral on $[0, T]$: for $|\eta| < \mathrm{Re}\, w$ and
$T \in \mathbb{R}$,
$\int_0^T \frac{w}{w^2 + (t + \eta i)^2}\,dt =
\arctan\bigl(\frac{T + \eta i}{w}\bigr) - \arctan\bigl(\frac{\eta i}{w}\bigr)$. -/
theorem integral_div_sq_add_shifted_sq_eq_arctan {w : ℂ} {η : ℝ} (hw : |η| < w.re) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, w / (w ^ 2 + ((t : ℂ) + (η : ℂ) * I) ^ 2) =
      arctan (((T : ℂ) + (η : ℂ) * I) / w) - arctan (((η : ℂ) * I) / w) := by
  have h := integral_div_sq_add_add_sq_eq_arctan (z₀ := (η : ℂ) * I) (w := w)
    (by simpa using hw) 0 T
  rw [ofReal_zero, add_zero, add_comm ((η : ℂ) * I) (T : ℂ)] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm ((t : ℂ)) ((η : ℂ) * I)]

/-- Symmetric finite-interval shifted-line rational integral on $[-T, T]$: for
$|\eta| < \mathrm{Re}\, w$ and $T \in \mathbb{R}$,
$\int_{-T}^T \frac{w}{w^2 + (t + \eta i)^2}\,dt =
\arctan\bigl(\frac{T + \eta i}{w}\bigr) - \arctan\bigl(\frac{-T + \eta i}{w}\bigr)$. -/
theorem integral_neg_to_pos_div_sq_add_shifted_sq_eq_arctan {w : ℂ} {η : ℝ} (hw : |η| < w.re)
    (T : ℝ) :
    ∫ t in (-T)..T, w / (w ^ 2 + ((t : ℂ) + (η : ℂ) * I) ^ 2) =
      arctan (((T : ℂ) + (η : ℂ) * I) / w) - arctan (((-T : ℂ) + (η : ℂ) * I) / w) := by
  have h := integral_div_sq_add_add_sq_eq_arctan (z₀ := (η : ℂ) * I) (w := w)
    (by simpa using hw) (-T) T
  rw [ofReal_neg, add_comm ((η : ℂ) * I) (T : ℂ), add_comm ((η : ℂ) * I) (-(T : ℂ))] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm ((t : ℂ)) ((η : ℂ) * I)]

/-- Finite-interval rational integral representation on $[0, T]$: for $\mathrm{Re}\, w > 0$ and
$T \in \mathbb{R}$, $\int_0^T \frac{w}{w^2 + t^2}\,dt = \arctan(T / w)$. -/
theorem integral_div_sq_add_sq_eq_arctan {w : ℂ} (hw : 0 < w.re) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, w / (w ^ 2 + (t : ℂ) ^ 2) = arctan ((T : ℂ) / w) := by
  simpa using integral_div_sq_add_shifted_sq_eq_arctan (w := w) (η := 0) (by simpa using hw) T

/-- Symmetric finite-interval rational integral on $[-T, T]$: for $\mathrm{Re}\, w > 0$ and
$T \in \mathbb{R}$, $\int_{-T}^T \frac{w}{w^2 + t^2}\,dt = 2 \arctan(T / w)$. -/
theorem integral_neg_to_pos_div_sq_add_sq_eq_two_mul_arctan {w : ℂ} (hw : 0 < w.re) (T : ℝ) :
    ∫ t in (-T)..T, w / (w ^ 2 + (t : ℂ) ^ 2) = 2 * arctan ((T : ℂ) / w) := by
  have h := integral_neg_to_pos_div_sq_add_shifted_sq_eq_arctan (w := w) (η := 0)
    (by simpa using hw) T
  simp only [ofReal_zero, zero_mul, add_zero] at h
  have hmem : (T : ℂ) / w ∈ arctanSlitPlane :=
    div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using hw)
  rw [h, neg_div, arctan_neg_of_mem_arctanSlitPlane hmem]
  ring

/-- Unit-interval parametric integral representation of `Complex.arctan (z / w) / w`: for
$|\mathrm{Im}\, z| < \mathrm{Re}\, w$,
$\int_0^1 \frac{z}{w^2 + (s z)^2}\,ds = \frac{1}{w} \arctan(z / w)$. -/
theorem integral_unitInterval_div_eq_arctan_div {z w : ℂ} (h : |z.im| < w.re) :
    ∫ s in (0 : ℝ)..1, z / (w ^ 2 + ((s : ℂ) * z) ^ 2) = arctan (z / w) / w := by
  have hw_pos : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) h
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
  have hmem : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ((s : ℂ) * z) / w ∈ arctanSlitPlane := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    refine div_mem_arctanSlitPlane_of_abs_im_lt_re ?_
    have him : ((s : ℂ) * z).im = s * z.im := by simp
    rw [him, abs_mul, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2) h
  have hden : ∀ s ∈ Set.uIcc (0 : ℝ) 1, w ^ 2 + ((s : ℂ) * z) ^ 2 ≠ 0 := fun s hs ↦
    sq_add_sq_ne_zero_of_div_mem hw_ne (hmem s hs)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ arctan (((u : ℂ) * z) / w) / w)
        (z / (w ^ 2 + ((s : ℂ) * z) ^ 2)) s := fun s hs ↦ by
    have hd_in : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) * z) / w) (z / w) s := by
      simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const z).div_const w
    have hd_comp := ((hasDerivAt_arctan_of_mem_arctanSlitPlane (hmem s hs)).scomp s
      hd_in).div_const w
    refine hd_comp.congr_deriv ?_
    have hne1 : 1 + (((s : ℂ) * z) / w) ^ 2 ≠ 0 :=
      one_add_sq_ne_zero_of_mem_arctanSlitPlane (hmem s hs)
    have hne2 : w ^ 2 + ((s : ℂ) * z) ^ 2 ≠ 0 := hden s hs
    simp only [smul_eq_mul]
    field_simp [hw_ne, hne1, hne2]
  have hcont : ContinuousOn (fun s : ℝ ↦ z / (w ^ 2 + ((s : ℂ) * z) ^ 2)) (Set.uIcc 0 1) :=
    continuousOn_const.div (Continuous.continuousOn (by fun_prop)) hden
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

end IntegralRepresentations

section AsymptoticsAndBounds

private lemma eventually_re_add_mul_I_div_pos {w : ℂ} (hw : 0 < w.re) (η : ℝ) :
    ∀ᶠ T : ℝ in atTop, 0 < (((T : ℂ) + (η : ℂ) * I) / w).re := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hlin : Tendsto (fun T : ℝ ↦ T * w.re + η * w.im) atTop atTop :=
    (tendsto_id.atTop_mul_const hw).atTop_add tendsto_const_nhds
  filter_upwards [hlin.eventually_gt_atTop 0] with T hT
  rw [div_re, ← add_div]
  have hnum : ((T : ℂ) + (η : ℂ) * I).re * w.re + ((T : ℂ) + (η : ℂ) * I).im * w.im =
      T * w.re + η * w.im := by simp
  rw [hnum]
  exact div_pos hT (normSq_pos.mpr hw_ne)

/-- Asymptotic limit at $+\infty$: for $\mathrm{Re}\, w > 0$ and $\eta \in \mathbb{R}$,
$\arctan\bigl((T + \eta i) / w\bigr) \to \pi / 2$ as $T \to +\infty$. -/
theorem tendsto_arctan_div_atTop {w : ℂ} (hw : 0 < w.re) (η : ℝ) :
    Tendsto (fun T : ℝ ↦ arctan (((T : ℂ) + (η : ℂ) * I) / w))
      atTop (𝓝 ((π / 2 : ℝ) : ℂ)) := by
  have hinv_zero : Tendsto (fun T : ℝ ↦ (((T : ℂ) + (η : ℂ) * I) / w)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_ge : ∀ᶠ T : ℝ in atTop, ‖(((T : ℂ) + (η : ℂ) * I) / w)⁻¹‖ ≤ ‖w‖ / T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [inv_div, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg w) hT
        (by simpa using re_le_norm ((T : ℂ) + (η : ℂ) * I))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ge
      (tendsto_const_nhds.div_atTop tendsto_id)
  have harc_inv : Tendsto (fun T : ℝ ↦ arctan ((((T : ℂ) + (η : ℂ) * I) / w)⁻¹))
      atTop (𝓝 0) := by
    have hc := (continuousAt_arctan_of_mem_arctanSlitPlane zero_mem_arctanSlitPlane).tendsto
    rw [arctan_zero] at hc
    exact hc.comp hinv_zero
  have hsub : Tendsto (fun T : ℝ ↦ ((π / 2 : ℝ) : ℂ) - arctan ((((T : ℂ) + (η : ℂ) * I) / w)⁻¹))
      atTop (𝓝 ((π / 2 : ℝ) : ℂ)) := by
    simpa using tendsto_const_nhds.sub harc_inv
  refine hsub.congr' ?_
  filter_upwards [eventually_re_add_mul_I_div_pos hw η] with T hT
  linear_combination -(arctan_add_arctan_inv_of_re_pos hT)

/-- Asymptotic limit at $-\infty$: for $\mathrm{Re}\, w > 0$ and $\eta \in \mathbb{R}$,
$\arctan\bigl((T + \eta i) / w\bigr) \to -\pi / 2$ as $T \to -\infty$. -/
theorem tendsto_arctan_div_atBot {w : ℂ} (hw : 0 < w.re) (η : ℝ) :
    Tendsto (fun T : ℝ ↦ arctan (((T : ℂ) + (η : ℂ) * I) / w))
      atBot (𝓝 (-(π / 2 : ℝ) : ℂ)) := by
  have htop := (tendsto_arctan_div_atTop hw (-η)).comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun T : ℝ ↦ -arctan ((((-T : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) / w))
      atBot (𝓝 (-(π / 2 : ℝ) : ℂ)) := by
    simpa [ofReal_neg] using htop.neg
  refine hneg.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop.eventually
    (eventually_re_add_mul_I_div_pos hw (-η))] with T hT
  have hmem : ((((-T : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) / w) ∈ arctanSlitPlane := Or.inl hT.ne'
  rw [← arctan_neg_of_mem_arctanSlitPlane hmem]
  congr 1; push_cast; ring

/-- For $\mathrm{Re}\, w > 0$, the rational function $t \mapsto w / (w^2 + t^2)$ is Bochner
integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_div_sq_add_sq {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ w / (w ^ 2 + (t : ℂ) ^ 2)) (Ioi (0 : ℝ)) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hcont : Continuous (fun t : ℝ ↦ w / (w ^ 2 + (t : ℂ) ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦
      sq_add_sq_ne_zero_of_div_mem hw_ne
        (div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using hw))
  set R : ℝ := max 1 (2 * ‖w‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hIoc : IntegrableOn (fun t : ℝ ↦ w / (w ^ 2 + (t : ℂ) ^ 2)) (Ioc (0 : ℝ) R) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIoiR : IntegrableOn (fun t : ℝ ↦ w / (w ^ 2 + (t : ℂ) ^ 2)) (Ioi R) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ (4 / 3 * ‖w‖) * t ^ (-2 : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hR_pos).const_mul _
    refine hrpow.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : R < t)
    have ht_pos : 0 < t := hR_pos.trans ht
    have h2w : 2 * ‖w‖ ≤ t := (le_max_right _ _).trans ht.le
    have hsq_lb : (3 / 4 : ℝ) * t ^ 2 ≤ ‖w ^ 2 + (t : ℂ) ^ 2‖ := by
      have htri := norm_sub_norm_le ((t : ℂ) ^ 2) (-w ^ 2)
      rw [norm_neg, sub_neg_eq_add, add_comm ((t : ℂ) ^ 2), norm_pow, norm_pow, norm_real,
        Real.norm_of_nonneg ht_pos.le] at htri
      nlinarith [norm_nonneg w]
    rw [norm_div, show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]]
    calc ‖w‖ / ‖w ^ 2 + (t : ℂ) ^ 2‖
      _ ≤ ‖w‖ / ((3 / 4 : ℝ) * t ^ 2) :=
          div_le_div_of_nonneg_left (norm_nonneg w) (by positivity) hsq_lb
      _ = (4 / 3 * ‖w‖) * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']
  rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
  exact hIoc.union hIoiR

/-- Half-line complex rational integral: for $\mathrm{Re}\, w > 0$,
$\int_0^\infty \frac{w}{w^2 + t^2}\,dt = \pi / 2$. -/
theorem integral_Ioi_div_sq_add_sq {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), w / (w ^ 2 + (t : ℂ) ^ 2) = ((π / 2 : ℝ) : ℂ) := by
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_Ioi_div_sq_add_sq hw) tendsto_id
  have hlim2 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, w / (w ^ 2 + (t : ℂ) ^ 2))
      atTop (𝓝 ((π / 2 : ℝ) : ℂ)) := by
    have htop := tendsto_arctan_div_atTop hw 0
    simp only [ofReal_zero, zero_mul, add_zero] at htop
    exact htop.congr fun T ↦ (integral_div_sq_add_sq_eq_arctan hw T).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- General pointwise norm bound for `Complex.arctan`: for every $z \in \mathbb{C}$,
$\|\arctan z\| \le \frac{\pi}{2} + \frac{1}{2} \bigl|\log(\|1 + i z\| / \|1 - i z\|)\bigr|$. -/
theorem norm_arctan_le (z : ℂ) :
    ‖arctan z‖ ≤ π / 2 + (1 / 2) * |Real.log (‖1 + I * z‖ / ‖1 - I * z‖)| := by
  rw [arctan, norm_mul, norm_div, norm_neg, norm_I, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  set q : ℂ := (1 + z * I) / (1 - z * I)
  have hlog : ‖log q‖ ≤ |Real.log ‖q‖| + π := by
    rw [log]
    calc ‖(Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * I‖
      _ ≤ ‖(Real.log ‖q‖ : ℂ)‖ + ‖(q.arg : ℂ) * I‖ := norm_add_le _ _
      _ = |Real.log ‖q‖| + |q.arg| := by simp [norm_real, Real.norm_eq_abs]
      _ ≤ |Real.log ‖q‖| + π := by linarith [abs_arg_le_pi q]
  rw [show ‖q‖ = ‖1 + I * z‖ / ‖1 - I * z‖ by dsimp [q]; rw [norm_div, mul_comm z I]] at hlog
  linarith

/-- Explicit uniform norm bound for `Complex.arctan (z / w)` in the strip
$|\mathrm{Im}\, z| < \mathrm{Re}\, w$:
$\|\arctan(z / w)\| \le \|z\| / (\mathrm{Re}\, w - |\mathrm{Im}\, z|)$. -/
theorem norm_arctan_div_le {z w : ℂ} (h : |z.im| < w.re) :
    ‖arctan (z / w)‖ ≤ ‖z‖ / (w.re - |z.im|) := by
  have hδ : 0 < w.re - |z.im| := sub_pos.mpr h
  have hw_pos : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) h
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
  have harc : arctan (z / w) = ∫ s in (0 : ℝ)..1, (z * w) / (w ^ 2 + ((s : ℂ) * z) ^ 2) := by
    rw [← div_mul_cancel₀ (arctan (z / w)) hw_ne, ← integral_unitInterval_div_eq_arctan_div h,
      ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ ↦ div_mul_eq_mul_div _ _ _
  rw [harc]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖(z * w) / (w ^ 2 + ((s : ℂ) * z) ^ 2)‖ ≤ ‖z‖ / (w.re - |z.im|) := fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    set u : ℂ := (s : ℂ) * z
    have hu_im : |s * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_pos hs.1]; exact mul_le_of_le_one_left (abs_nonneg _) hs.2
    have hIu_re : (I * u).re = -(s * z.im) := by simp [u]
    have hre1 : w.re - |z.im| ≤ ‖w + I * u‖ :=
      (by rw [add_re, hIu_re]; linarith [le_abs_self (s * z.im), hu_im] :
        w.re - |z.im| ≤ (w + I * u).re).trans (re_le_norm _)
    have hre2 : w.re - |z.im| ≤ ‖w - I * u‖ :=
      (by rw [sub_re, hIu_re]; linarith [neg_abs_le (s * z.im), hu_im] :
        w.re - |z.im| ≤ (w - I * u).re).trans (re_le_norm _)
    have hne1 : w + I * u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hre1; linarith
    have hne2 : w - I * u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hre2; linarith
    have hpf : w / (w ^ 2 + u ^ 2) = (1 / 2 : ℂ) * (1 / (w + I * u) + 1 / (w - I * u)) := by
      rw [show w ^ 2 + u ^ 2 = (w + I * u) * (w - I * u) by linear_combination u ^ 2 * I_sq]
      field_simp [hne1, hne2]; ring
    have hrat : ‖w / (w ^ 2 + u ^ 2)‖ ≤ 1 / (w.re - |z.im|) := by
      rw [hpf, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have htri := norm_add_le (1 / (w + I * u)) (1 / (w - I * u))
      rw [norm_div, norm_one, norm_div, norm_one] at htri
      linarith [div_le_div_of_nonneg_left zero_le_one hδ hre1,
        div_le_div_of_nonneg_left zero_le_one hδ hre2]
    rw [mul_div_assoc, norm_mul]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrat (norm_nonneg z)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ / (w.re - |z.im|)) hpt

/-- Continuity along a vertical line: for $|\mathrm{Im}\, z| < c$, the map
$t \mapsto \arctan\bigl(z / (c + i t)\bigr)$ is continuous on $\mathbb{R}$. -/
theorem continuous_arctan_div_ofReal_add_I_mul {z : ℂ} {c : ℝ} (hc : |z.im| < c) :
    Continuous (fun t : ℝ ↦ arctan (z / ((c : ℂ) + I * (t : ℂ)))) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (abs_nonneg _) hc
  have hden : ∀ t : ℝ, (c : ℂ) + I * (t : ℂ) ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this; linarith
  exact continuousOn_arctan_arctanSlitPlane.comp_continuous
    (continuous_const.div (by fun_prop) hden) fun t ↦
      div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using hc)

/-- Uniform vertical-line norm bound: for $|\mathrm{Im}\, z| < c$, there exists $C > 0$ such that
$\|\arctan\bigl(z / (c + i t)\bigr)\| \le C$ for all $t \in \mathbb{R}$. -/
theorem exists_norm_arctan_div_le (z : ℂ) {c : ℝ} (hc : |z.im| < c) :
    ∃ C > 0, ∀ t : ℝ, ‖arctan (z / ((c : ℂ) + I * (t : ℂ)))‖ ≤ C := by
  refine ⟨‖z‖ / (c - |z.im|) + 1, by positivity, fun t ↦ ?_⟩
  have h := norm_arctan_div_le (z := z) (w := (c : ℂ) + I * (t : ℂ)) (by simpa using hc)
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  linarith [hre ▸ h]

/-- Uniform vertical-line norm bound for a real numerator $a \in \mathbb{R}$ and $c > 0$:
there exists $C > 0$ such that $\|\arctan\bigl(a / (c + t i)\bigr)\| \le C$ for all
$t \in \mathbb{R}$. -/
theorem exists_norm_arctan_ofReal_div_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ, ‖arctan ((a : ℂ) / ((c : ℂ) + (t : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_arctan_div_le (a : ℂ) (by simpa using hc)
  exact ⟨C, hC_pos, fun t ↦ by simpa [mul_comm I (t : ℂ)] using hC t⟩

end AsymptoticsAndBounds

end Complex
