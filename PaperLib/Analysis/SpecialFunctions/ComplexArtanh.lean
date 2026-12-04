module

public import PaperLib.Analysis.SpecialFunctions.ComplexArctan
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Complex Hyperbolic Arctangent on the Doubly Slit Plane

This module defines the principal complex hyperbolic arctangent `Complex.artanh` on `ℂ` via
$$\mathrm{artanh}\,z = \frac{1}{2} \log \frac{1 + z}{1 - z},$$
introduces the doubly slit domain `Complex.artanhSlitPlane` given by
$\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$, proves the exact rotation bridges
$\arctan z = -i\,\mathrm{artanh}(i z)$ and $\mathrm{artanh}\,z = i\,\arctan(-i z)$ on all of
$\mathbb{C}$, establishes holomorphy with derivative $(1 - z^2)^{-1}$, hyperbolic inversion, and
symmetries on `Complex.artanhSlitPlane` (together with sharpness witnesses on the branch cut and
outside $(-1, 1)$), and derives the power series expansion on the open unit disk.

## Main declarations

* `Complex.artanh`, `Complex.artanh_def`, `Complex.artanh_zero`: principal branch definition
  and vanishing at the origin.
* `Complex.artanhSlitPlane`, `Complex.artanhSlitPlane_def`, `Complex.mem_artanhSlitPlane_iff`,
  `Complex.isOpen_artanhSlitPlane`, `Complex.zero_mem_artanhSlitPlane`,
  `Complex.one_notMem_artanhSlitPlane`, `Complex.neg_one_notMem_artanhSlitPlane`,
  `Complex.ofReal_mem_artanhSlitPlane_iff`, `Complex.neg_mem_artanhSlitPlane`,
  `Complex.conj_mem_artanhSlitPlane`, `Complex.ball_subset_artanhSlitPlane`,
  `Complex.neg_I_mul_mem_arctanSlitPlane_iff`, `Complex.I_mul_mem_artanhSlitPlane_iff`,
  `Complex.one_add_div_one_sub_mem_slitPlane_iff`,
  `Complex.one_add_ne_zero_of_mem_artanhSlitPlane`,
  `Complex.one_sub_ne_zero_of_mem_artanhSlitPlane`,
  `Complex.one_sub_sq_ne_zero_of_mem_artanhSlitPlane`: doubly slit domain, rotation equivalence
  with `Complex.arctanSlitPlane`, Cayley characterization with `Complex.slitPlane`, and
  nonvanishing properties.
* `Complex.arctan_eq_neg_I_mul_artanh`, `Complex.artanh_eq_I_mul_arctan`, `Complex.ofReal_artanh`,
  `Complex.ofReal_artanh_two_ne`: unconditional complex-trigonometric bridges and real-axis
  restriction to `Real.artanh` with sharpness witness at `2`.
* `Complex.hasDerivAt_artanh_of_mem_artanhSlitPlane`, `Complex.deriv_artanh_of_mem_artanhSlitPlane`,
  `Complex.differentiableAt_artanh_of_mem_artanhSlitPlane`,
  `Complex.differentiableOn_artanh_artanhSlitPlane`,
  `Complex.continuousAt_artanh_of_mem_artanhSlitPlane`,
  `Complex.continuousOn_artanh_artanhSlitPlane`, `Complex.tanh_artanh`, `Complex.artanh_tanh`,
  `Complex.artanh_neg_of_mem_artanhSlitPlane`, `Complex.artanh_neg_two_ne`,
  `Complex.artanh_conj_of_mem_artanhSlitPlane`, `Complex.artanh_conj_two_ne`: complex
  differentiability, continuity, inversion with `Complex.tanh`, oddness, and Schwarz reflection
  on `Complex.artanhSlitPlane`, with branch-cut sharpness witnesses at `±2`.
* `Complex.hasSum_artanh`, `Complex.tsum_artanh`: Maclaurin power series expansion on the open
  unit disk.
-/

public section

open scoped Real Topology

namespace Complex

section DefinitionAndDomain

/-- Principal complex hyperbolic arctangent on `ℂ`, defined by
`artanh z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))`. -/
noncomputable def artanh (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * log ((1 + z) / (1 - z))

/-- Definitional unfolding of `Complex.artanh`. -/
theorem artanh_def (z : ℂ) : artanh z = (1 / 2 : ℂ) * log ((1 + z) / (1 - z)) := by rfl

/-- The doubly slit complex plane $\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$,
the maximal open domain on which the principal branch `Complex.artanh` is holomorphic. -/
def artanhSlitPlane : Set ℂ :=
  {z : ℂ | z.im ≠ 0 ∨ |z.re| < 1}

/-- Definitional unfolding of `Complex.artanhSlitPlane`. -/
lemma artanhSlitPlane_def : artanhSlitPlane = {z : ℂ | z.im ≠ 0 ∨ |z.re| < 1} := by rfl

/-- Membership characterization for `Complex.artanhSlitPlane`. -/
lemma mem_artanhSlitPlane_iff {z : ℂ} :
    z ∈ artanhSlitPlane ↔ z.im ≠ 0 ∨ |z.re| < 1 := by rfl

/-- The doubly slit plane `Complex.artanhSlitPlane` is open in $\mathbb{C}$. -/
theorem isOpen_artanhSlitPlane : IsOpen artanhSlitPlane :=
  (isOpen_ne.preimage continuous_im).union
    (isOpen_Iio.preimage (continuous_abs.comp continuous_re))

/-- The origin lies in `Complex.artanhSlitPlane`. -/
theorem zero_mem_artanhSlitPlane : (0 : ℂ) ∈ artanhSlitPlane := by
  simp [mem_artanhSlitPlane_iff]

/-- The right branch point `1` does not lie in `Complex.artanhSlitPlane`. -/
theorem one_notMem_artanhSlitPlane : (1 : ℂ) ∉ artanhSlitPlane := by
  simp [mem_artanhSlitPlane_iff]

/-- The left branch point `-1` does not lie in `Complex.artanhSlitPlane`. -/
theorem neg_one_notMem_artanhSlitPlane : (-1 : ℂ) ∉ artanhSlitPlane := by
  simp [mem_artanhSlitPlane_iff]

/-- A real number `(x : ℂ)` lies in `Complex.artanhSlitPlane` iff `|x| < 1`. -/
theorem ofReal_mem_artanhSlitPlane_iff {x : ℝ} : (x : ℂ) ∈ artanhSlitPlane ↔ |x| < 1 := by
  simp [mem_artanhSlitPlane_iff]

/-- `Complex.artanhSlitPlane` is invariant under negation. -/
theorem neg_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    -z ∈ artanhSlitPlane := by
  simpa [mem_artanhSlitPlane_iff] using hz

/-- `Complex.artanhSlitPlane` is invariant under complex conjugation. -/
theorem conj_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    starRingEnd ℂ z ∈ artanhSlitPlane := by
  simpa [mem_artanhSlitPlane_iff] using hz

/-- The open unit disk `Metric.ball 0 1` is contained in `Complex.artanhSlitPlane`. -/
theorem ball_subset_artanhSlitPlane : Metric.ball (0 : ℂ) 1 ⊆ artanhSlitPlane := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact Or.inr ((abs_re_le_norm z).trans_lt hz)

/-- Rotation by `-I` maps `Complex.artanhSlitPlane` onto `Complex.arctanSlitPlane`. -/
theorem neg_I_mul_mem_arctanSlitPlane_iff {z : ℂ} :
    -I * z ∈ arctanSlitPlane ↔ z ∈ artanhSlitPlane := by
  simp [mem_arctanSlitPlane_iff, mem_artanhSlitPlane_iff]

/-- Rotation by `I` maps `Complex.arctanSlitPlane` onto `Complex.artanhSlitPlane`. -/
theorem I_mul_mem_artanhSlitPlane_iff {z : ℂ} :
    I * z ∈ artanhSlitPlane ↔ z ∈ arctanSlitPlane := by
  simp [mem_artanhSlitPlane_iff, mem_arctanSlitPlane_iff]

/-- The Cayley transform `(1 + z) / (1 - z)` lies in `Complex.slitPlane` if and only if
`z ∈ Complex.artanhSlitPlane`. -/
theorem one_add_div_one_sub_mem_slitPlane_iff {z : ℂ} :
    (1 + z) / (1 - z) ∈ slitPlane ↔ z ∈ artanhSlitPlane := by
  have hmul : (-I * z) * I = z := by linear_combination -z * I_sq
  have heq : (1 + z) / (1 - z) = (1 + (-I * z) * I) / (1 - (-I * z) * I) := by rw [hmul]
  rw [heq, one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff, neg_I_mul_mem_arctanSlitPlane_iff]

/-- For `z ∈ Complex.artanhSlitPlane`, `1 + z ≠ 0`. -/
theorem one_add_ne_zero_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    1 + z ≠ 0 := by
  have hmul : (-I * z) * I = z := by linear_combination -z * I_sq
  rw [← hmul]
  exact one_add_mul_I_ne_zero_of_mem_arctanSlitPlane (neg_I_mul_mem_arctanSlitPlane_iff.mpr hz)

/-- For `z ∈ Complex.artanhSlitPlane`, `1 - z ≠ 0`. -/
theorem one_sub_ne_zero_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    1 - z ≠ 0 := by
  have hmul : (-I * z) * I = z := by linear_combination -z * I_sq
  rw [← hmul]
  exact one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane (neg_I_mul_mem_arctanSlitPlane_iff.mpr hz)

/-- For `z ∈ Complex.artanhSlitPlane`, `1 - z ^ 2 ≠ 0`. -/
theorem one_sub_sq_ne_zero_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    1 - z ^ 2 ≠ 0 := by
  have hfac : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [hfac]
  exact mul_ne_zero (one_add_ne_zero_of_mem_artanhSlitPlane hz)
    (one_sub_ne_zero_of_mem_artanhSlitPlane hz)

end DefinitionAndDomain

section Bridges

/-- Unconditional complex bridge between `Complex.arctan` and `Complex.artanh`:
`arctan z = -I * artanh (I * z)` for all `z : ℂ`. -/
theorem arctan_eq_neg_I_mul_artanh (z : ℂ) : arctan z = -I * artanh (I * z) := by
  rw [arctan, artanh_def]
  simp only [mul_comm z I]
  ring

/-- Unconditional complex bridge between `Complex.artanh` and `Complex.arctan`:
`artanh z = I * arctan (-I * z)` for all `z : ℂ`. -/
theorem artanh_eq_I_mul_arctan (z : ℂ) : artanh z = I * arctan (-I * z) := by
  rw [artanh_def, arctan]
  have hmul : (-I * z) * I = z := by linear_combination -z * I_sq
  rw [hmul, ← mul_assoc, mul_div_assoc', mul_neg, I_mul_I, neg_neg]

/-- The complex hyperbolic arctangent vanishes at the origin: `artanh 0 = 0`. -/
@[simp, grind =]
theorem artanh_zero : artanh 0 = 0 := by
  simp [artanh_def]

/-- On `(-1, 1)`, `Complex.artanh` agrees with `Real.artanh`. -/
theorem ofReal_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Real.artanh x : ℂ) = artanh x := by
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx), artanh_def,
    ofReal_mul, ofReal_log hpos.le]
  push_cast
  rfl

private lemma im_half_log_ofReal_neg {r : ℝ} (hr : r < 0) :
    ((1 / 2 : ℂ) * log (r : ℂ)).im = π / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, log, arg_ofReal_of_neg hr]
  simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma im_artanh_two : (artanh (2 : ℂ)).im = π / 2 := by
  have hq : (1 + (2 : ℂ)) / (1 - (2 : ℂ)) = ((-3 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [artanh_def, hq]
  exact im_half_log_ofReal_neg (by norm_num)

private lemma im_artanh_neg_two : (artanh (-2 : ℂ)).im = π / 2 := by
  have hq : (1 + (-2 : ℂ)) / (1 - (-2 : ℂ)) = ((-(1 / 3) : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [artanh_def, hq]
  exact im_half_log_ofReal_neg (by norm_num)

/-- Sharpness witness for `Complex.ofReal_artanh`: at `x = 2 ∉ (-1, 1)`, `Real.artanh 2 = 0`
whereas `(artanh 2).im = π / 2 ≠ 0`. -/
theorem ofReal_artanh_two_ne : (Real.artanh (2 : ℝ) : ℂ) ≠ artanh (2 : ℂ) := by
  have hreal : Real.artanh (2 : ℝ) = 0 :=
    Real.artanh_eq_zero_iff.mpr (Or.inr (Or.inr (by norm_num)))
  intro heq
  have him := congr_arg Complex.im heq
  rw [hreal, ofReal_zero, zero_im, im_artanh_two] at him
  linarith [Real.pi_pos]

end Bridges

section CalculusAndSymmetries

/-- On `Complex.artanhSlitPlane`, `Complex.artanh` is complex differentiable with derivative
`(1 - z ^ 2)⁻¹`. -/
theorem hasDerivAt_artanh_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    HasDerivAt artanh ((1 - z ^ 2)⁻¹) z := by
  have hmem : -I * z ∈ arctanSlitPlane := neg_I_mul_mem_arctanSlitPlane_iff.mpr hz
  have hd_arc := hasDerivAt_arctan_of_mem_arctanSlitPlane hmem
  have hd_in : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) z := by
    simpa using (hasDerivAt_id z).const_mul (-I)
  have hd_comp : HasDerivAt (fun w : ℂ ↦ I * arctan (-I * w))
      (I * (1 / (1 + (-I * z) ^ 2) * -I)) z :=
    (hd_arc.comp z hd_in).const_mul I
  have heq : (fun w : ℂ ↦ I * arctan (-I * w)) = artanh := by
    ext w
    exact (artanh_eq_I_mul_arctan w).symm
  rw [heq] at hd_comp
  refine hd_comp.congr_deriv ?_
  have hsq : (-I * z) ^ 2 = -z ^ 2 := by linear_combination z ^ 2 * I_sq
  rw [hsq, ← sub_eq_add_neg, one_div]
  have him : I * ((1 - z ^ 2)⁻¹ * -I) = -(I * I) * (1 - z ^ 2)⁻¹ := by ring
  rw [him, I_mul_I, neg_neg, one_mul]

/-- Derivative of `Complex.artanh` on `Complex.artanhSlitPlane`. -/
theorem deriv_artanh_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    deriv artanh z = (1 - z ^ 2)⁻¹ :=
  (hasDerivAt_artanh_of_mem_artanhSlitPlane hz).deriv

/-- `Complex.artanh` is complex differentiable at every point of `Complex.artanhSlitPlane`. -/
theorem differentiableAt_artanh_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    DifferentiableAt ℂ artanh z :=
  (hasDerivAt_artanh_of_mem_artanhSlitPlane hz).differentiableAt

/-- `Complex.artanh` is holomorphic on `Complex.artanhSlitPlane`. -/
theorem differentiableOn_artanh_artanhSlitPlane : DifferentiableOn ℂ artanh artanhSlitPlane :=
  fun _ hz ↦ (differentiableAt_artanh_of_mem_artanhSlitPlane hz).differentiableWithinAt

/-- `Complex.artanh` is continuous at every point of `Complex.artanhSlitPlane`. -/
theorem continuousAt_artanh_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    ContinuousAt artanh z :=
  (differentiableAt_artanh_of_mem_artanhSlitPlane hz).continuousAt

/-- `Complex.artanh` is continuous on `Complex.artanhSlitPlane`. -/
theorem continuousOn_artanh_artanhSlitPlane : ContinuousOn artanh artanhSlitPlane :=
  differentiableOn_artanh_artanhSlitPlane.continuousOn

/-- Right-inversion of `Complex.tanh`: for all `z ≠ 1` and `z ≠ -1`, `tanh (artanh z) = z`. -/
theorem tanh_artanh {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) : tanh (artanh z) = z := by
  have hi₁ : -I * z ≠ I := by
    intro h
    apply h₂
    have hmul := congr_arg (fun w ↦ I * w) h
    simpa [← mul_assoc, I_mul_I] using hmul
  have hi₂ : -I * z ≠ -I := by
    intro h
    apply h₁
    have hmul := congr_arg (fun w ↦ I * w) h
    simpa [← mul_assoc, I_mul_I] using hmul
  have hrot : (-I * artanh z) * I = artanh z := by
    calc (-I * artanh z) * I
      _ = -(I * I) * artanh z := by ring
      _ = artanh z := by rw [I_mul_I, neg_neg, one_mul]
  have harg : -I * artanh z = arctan (-I * z) := by
    rw [artanh_eq_I_mul_arctan, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  calc tanh (artanh z)
    _ = tanh ((-I * artanh z) * I) := by rw [hrot]
    _ = tan (-I * artanh z) * I := tanh_mul_I (-I * artanh z)
    _ = tan (arctan (-I * z)) * I := by rw [harg]
    _ = (-I * z) * I := by rw [tan_arctan hi₁ hi₂]
    _ = z := by
        calc (-I * z) * I
          _ = -(I * I) * z := by ring
          _ = z := by rw [I_mul_I, neg_neg, one_mul]

/-- Left-inversion of `Complex.tanh` on the horizontal strip `-(π / 2) < z.im ≤ π / 2` away
from `I * (π / 2)`: `artanh (tanh z) = z`. -/
theorem artanh_tanh {z : ℂ} (h₀ : z ≠ I * (π / 2))
    (h₁ : -(π / 2) < z.im) (h₂ : z.im ≤ π / 2) : artanh (tanh z) = z := by
  have hw₀ : -I * z ≠ π / 2 := by
    intro h
    apply h₀
    have hmul := congr_arg (fun w ↦ I * w) h
    simpa [← mul_assoc, I_mul_I] using hmul
  have hw₁ : -(π / 2) < (-I * z).re := by simpa using h₁
  have hw₂ : (-I * z).re ≤ π / 2 := by simpa using h₂
  have hrot : (-I * z) * I = z := by
    calc (-I * z) * I
      _ = -(I * I) * z := by ring
      _ = z := by rw [I_mul_I, neg_neg, one_mul]
  have htan : -I * tanh z = tan (-I * z) := by
    conv_lhs => rw [← hrot, tanh_mul_I]
    calc -I * (tan (-I * z) * I)
      _ = -(I * I) * tan (-I * z) := by ring
      _ = tan (-I * z) := by rw [I_mul_I, neg_neg, one_mul]
  rw [artanh_eq_I_mul_arctan, htan, arctan_tan hw₀ hw₁ hw₂]
  calc I * (-I * z)
    _ = -(I * I) * z := by ring
    _ = z := by rw [I_mul_I, neg_neg, one_mul]

/-- On `Complex.artanhSlitPlane`, `Complex.artanh` is an odd function:
`artanh (-z) = -artanh z`. -/
theorem artanh_neg_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    artanh (-z) = -artanh z := by
  have hmem : -I * z ∈ arctanSlitPlane := neg_I_mul_mem_arctanSlitPlane_iff.mpr hz
  rw [artanh_eq_I_mul_arctan, artanh_eq_I_mul_arctan, mul_neg,
    arctan_neg_of_mem_arctanSlitPlane hmem, mul_neg]

/-- Sharpness witness for `Complex.artanh_neg_of_mem_artanhSlitPlane`: on the branch cut at
`z = 2 ∉ Complex.artanhSlitPlane`, oddness fails because
`(artanh (-2)).im = (artanh 2).im = π / 2`. -/
theorem artanh_neg_two_ne : artanh (-2) ≠ -artanh 2 := by
  intro heq
  have him := congr_arg Complex.im heq
  rw [neg_im, im_artanh_neg_two, im_artanh_two] at him
  linarith [Real.pi_pos]

/-- On `Complex.artanhSlitPlane`, `Complex.artanh` commutes with complex conjugation:
`artanh (starRingEnd ℂ z) = starRingEnd ℂ (artanh z)`. -/
theorem artanh_conj_of_mem_artanhSlitPlane {z : ℂ} (hz : z ∈ artanhSlitPlane) :
    artanh (starRingEnd ℂ z) = starRingEnd ℂ (artanh z) := by
  have hmem : starRingEnd ℂ (-I * z) ∈ arctanSlitPlane :=
    conj_mem_arctanSlitPlane (neg_I_mul_mem_arctanSlitPlane_iff.mpr hz)
  have hrot : -I * starRingEnd ℂ z = -starRingEnd ℂ (-I * z) := by
    simp only [map_mul, map_neg, conj_I, neg_neg]
    ring
  rw [artanh_eq_I_mul_arctan, hrot, arctan_neg_of_mem_arctanSlitPlane hmem, arctan_conj,
    artanh_eq_I_mul_arctan, map_mul, conj_I]
  ring

/-- Sharpness witness for `Complex.artanh_conj_of_mem_artanhSlitPlane`: on the branch cut at
`z = 2 ∉ Complex.artanhSlitPlane`, conjugation symmetry fails because
`(artanh 2).im = π / 2` while `(starRingEnd ℂ (artanh 2)).im = -(π / 2)`. -/
theorem artanh_conj_two_ne : artanh (starRingEnd ℂ 2) ≠ starRingEnd ℂ (artanh 2) := by
  intro heq
  have him := congr_arg Complex.im heq
  rw [map_ofNat, conj_im, im_artanh_two] at him
  linarith [Real.pi_pos]

end CalculusAndSymmetries

section PowerSeries

/-- Maclaurin power series expansion of `Complex.artanh` on the open unit disk `‖z‖ < 1`:
`HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ)) (artanh z)`. -/
theorem hasSum_artanh {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ)) (artanh z) := by
  have hz' : ‖-I * z‖ < 1 := by simpa using hz
  have hsum := (hasSum_arctan hz').mul_left I
  rw [← artanh_eq_I_mul_arctan] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hpow : (-I) ^ (2 * n + 1) = (-1 : ℂ) ^ n * -I := by
    rw [pow_succ, pow_mul, neg_sq, I_sq]
  rw [mul_pow, hpow]
  have hcoef : I * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * -I)) = 1 := by
    calc I * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * -I))
      _ = -(I * I) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by ring
      _ = 1 * ((-1 : ℂ) * (-1 : ℂ)) ^ n := by rw [I_mul_I, neg_neg, mul_pow]
      _ = 1 := by norm_num
  calc z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ)
    _ = (I * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * -I))) *
          (z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ)) := by rw [hcoef, one_mul]
    _ = I * ((-1 : ℂ) ^ n * (((-1 : ℂ) ^ n * -I) * z ^ (2 * n + 1)) / ↑(2 * n + 1)) := by
        ring

/-- Infinite-sum identity for `Complex.artanh` on the open unit disk `‖z‖ < 1`. -/
theorem tsum_artanh {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ) = artanh z :=
  (hasSum_artanh hz).tsum_eq

end PowerSeries

end Complex
