module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Kontsevich Harmonic Angle Function and Propagator Densities

This module develops the Kontsevich harmonic angle function on the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, its boundary limits, sign
identities, coordinate partial derivatives, and wedge and wheel $2$-form densities:

1. **Positive-branch argument (`argPos`)**: branch in $(0, 2\pi]$ with branch cut $[0, \infty)$.
2. **Harmonic angle (`harmonicAngle`, `boundaryHarmonicAngle`)**:
   $\varphi(u, v) = \arg_+((v - u)/(v - \bar{u}))$, exponential identity, $G^{(1)}$-affine
   invariance under $z \mapsto a z + b$ ($a > 0$, $b \in \mathbb{R}$), and boundary limits.
3. **Sign functions (`reSign`, `reStep`)**: $[x; y]$ and $(x; q)$ with symmetry/boundary
   identities for $\varphi(x, y) - \varphi(y, x) + [x; y]\pi$ and
   $\varphi(x, q) - \varphi_\partial(q, x) + [x; q]\pi$.
4. **Propagator and 2-form densities (`propKernel`, `dHarmonicAngleLeftRe`,
   `dHarmonicAngleLeftIm`, `dHarmonicAngleRightRe`, `dHarmonicAngleRightIm`, `wedgeDensity`,
   `wheelDensity`)**: coordinate formulas, `HasDerivAt` partial derivatives off the cut,
   $G^{(1)}$-scaling laws, and `wheelDensity Complex.I y`.

## Main declarations

- `argPos`, `argPos_pos`, `argPos_le_two_pi`, `argPos_conj`, `exp_I_mul_argPos`,
  `argPos_eq_two_pi_of_pos_real`, `argPos_eq_pi_of_neg_real`.
- `harmonicAngle`, `exp_two_I_mul_harmonicAngle`, `harmonicAngle_affine`,
  `harmonicAngle_exp_I_zero`, `boundaryHarmonicAngle`, `tendsto_harmonicAngle_boundary`,
  `tendsto_harmonicAngle_real_lt`, `tendsto_harmonicAngle_real_gt`.
- `reSign`, `reStep`, `reSign_swap`, `reSign_eq_two_mul_reStep_sub_one`, `reSign_sq`,
  `reStep_pow`, `harmonicAngle_sub_swap_add_reSign`, `harmonicAngle_sub_boundary_add_reSign`,
  `pi_sub_two_arg_zero_sub_conj_exp`.
- `propKernel`, `propKernel_eq_div`, `dHarmonicAngleLeftRe`, `dHarmonicAngleLeftIm`,
  `hasDerivAt_harmonicAngle_left_re`, `hasDerivAt_harmonicAngle_left_im`, `wedgeDensity`,
  `wedgeDensity_eq_im_mul_conj`, `wedgeDensity_affine`, `dHarmonicAngleRightRe`,
  `dHarmonicAngleRightIm`, `hasDerivAt_harmonicAngle_right_re`,
  `hasDerivAt_harmonicAngle_right_im`, `wheelDensity`, `wheelDensity_I`, `wheelDensity_affine`.

## Source correspondence

- M. Kontsevich, *Deformation quantization of Poisson manifolds*, Lett. Math. Phys. 66 (2003),
  157–216.
- M. Van den Bergh, *The Kontsevich weight of a wheel with spokes pointing outward*, Algebr.
  Represent. Theory 12 (2009), 443–479.
- P. Banks, E. Panzer, and B. Pym, *Multiple zeta values in deformation quantization*, Invent.
  Math. 222 (2020), 79–159.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace KontsevichWeights

/-! ### Positive-Branch Argument `argPos` -/

/-- Positive-branch complex argument in `(0, 2 * Real.pi]`, with branch cut `[0, ∞)`. -/
def argPos (w : ℂ) : ℝ := if 0 < Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi

theorem argPos_def (w : ℂ) :
    argPos w = if 0 < Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi := rfl

/-- `argPos w` is strictly positive for all `w : ℂ`. -/
theorem argPos_pos (w : ℂ) : 0 < argPos w := by
  rw [argPos_def]; split_ifs with h <;> [exact h; linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]]

/-- `argPos w` is bounded above by `2 * Real.pi` for all `w : ℂ`. -/
theorem argPos_le_two_pi (w : ℂ) : argPos w ≤ 2 * Real.pi := by
  rw [argPos_def]; split_ifs with h <;>
    [linarith [Complex.arg_le_pi w, Real.pi_pos]; linarith [not_lt.mp h]]

/-- `argPos w` agrees with `Complex.arg w` when `0 < Complex.arg w`. -/
theorem argPos_eq_arg_of_pos {w : ℂ} (hw : 0 < Complex.arg w) : argPos w = Complex.arg w :=
  ite_eq_left hw

/-- `argPos w` shifts `Complex.arg w` by `2 * Real.pi` when `Complex.arg w ≤ 0`. -/
theorem argPos_eq_arg_add_two_pi_of_nonpos {w : ℂ} (hw : Complex.arg w ≤ 0) :
    argPos w = Complex.arg w + 2 * Real.pi := ite_eq_right (not_lt_of_ge hw)

/-- `argPos w` agrees with `Complex.arg w` when `0 < w.im`. -/
theorem argPos_eq_arg_of_im_pos {w : ℂ} (hw : 0 < w.im) : argPos w = Complex.arg w :=
  argPos_eq_arg_of_pos <| (Complex.arg_nonneg_iff.mpr hw.le).lt_of_ne' fun h0 ↦
    by linarith [(Complex.arg_eq_zero_iff.mp h0).2]

/-- `argPos w` shifts `Complex.arg w` by `2 * Real.pi` when `w.im < 0`. -/
theorem argPos_eq_arg_add_two_pi_of_im_neg {w : ℂ} (hw : w.im < 0) :
    argPos w = Complex.arg w + 2 * Real.pi :=
  argPos_eq_arg_add_two_pi_of_nonpos (Complex.arg_neg_iff.mpr hw).le

/-- Reflection identity for `argPos` under complex conjugation off the real axis. -/
theorem argPos_conj {w : ℂ} (hw : w.im ≠ 0) :
    argPos (starRingEnd ℂ w) = 2 * Real.pi - argPos w := by
  have hconj : Complex.arg (starRingEnd ℂ w) = -Complex.arg w := by
    rw [Complex.arg_conj, ite_eq_right (Complex.arg_lt_pi_iff.mpr (Or.inr hw)).ne]
  rcases lt_or_gt_of_ne hw with him | him
  · rw [argPos_eq_arg_add_two_pi_of_im_neg him,
      argPos_eq_arg_of_im_pos (by simpa using him : 0 < (starRingEnd ℂ w).im), hconj]; ring
  · rw [argPos_eq_arg_of_im_pos him,
      argPos_eq_arg_add_two_pi_of_im_neg (by simpa using him : (starRingEnd ℂ w).im < 0), hconj]
    ring

/-- On positive real numbers, `argPos` evaluates to `2 * Real.pi`. -/
@[simp] theorem argPos_eq_two_pi_of_pos_real {r : ℝ} (hr : 0 < r) : argPos r = 2 * Real.pi := by
  rw [argPos_eq_arg_add_two_pi_of_nonpos] <;> simp [Complex.arg_ofReal_of_nonneg hr.le]

/-- On negative real numbers, `argPos` evaluates to `Real.pi`. -/
@[simp] theorem argPos_eq_pi_of_neg_real {r : ℝ} (hr : r < 0) : argPos r = Real.pi := by
  rw [argPos_eq_arg_of_pos (by rw [Complex.arg_ofReal_of_neg hr]; exact Real.pi_pos),
    Complex.arg_ofReal_of_neg hr]

/-- Unit-circle normalization of a nonzero complex number via `argPos`. -/
theorem exp_I_mul_argPos {w : ℂ} (hw : w ≠ 0) : Complex.exp (Complex.I * argPos w) = w / ‖w‖ := by
  have hexp : Complex.exp (Complex.arg w * Complex.I) = w / ‖w‖ := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  rw [argPos_def]; split_ifs
  · simpa [mul_comm Complex.I] using hexp
  · rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
        simpa [mul_comm Complex.I, mul_assoc] using Complex.exp_two_pi_mul_I, mul_one]
    simpa [mul_comm Complex.I] using hexp

/-- Off `[0, ∞)` (`-w ∈ Complex.slitPlane`), `argPos w = Complex.arg (-w) + Real.pi`. -/
theorem argPos_eq_arg_neg_add_pi {w : ℂ} (hw : -w ∈ Complex.slitPlane) :
    argPos w = Complex.arg (-w) + Real.pi := by
  rcases lt_trichotomy w.im 0 with him | him | him
  · rw [argPos_eq_arg_add_two_pi_of_im_neg him, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]; ring
  · have hre : w.re < 0 := (Complex.mem_slitPlane_iff.mp hw).elim (by simp) fun h ↦
      False.elim (h (by simp [him]))
    rw [show w = (w.re : ℂ) from Complex.ext rfl him, argPos_eq_pi_of_neg_real hre,
      ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (neg_pos.mpr hre).le, zero_add]
  · rw [argPos_eq_arg_of_im_pos him, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]; ring

/-! ### Kontsevich Harmonic Angle Function -/

/-- Kontsevich harmonic angle $\varphi(u, v) = \arg_+((v - u)/(v - \bar{u})) \in (0, 2\pi]$. -/
def harmonicAngle (u v : ℂ) : ℝ := argPos ((v - u) / (v - starRingEnd ℂ u))

theorem harmonicAngle_def (u v : ℂ) :
    harmonicAngle u v = argPos ((v - u) / (v - starRingEnd ℂ u)) := rfl

/-- `harmonicAngle u v` is strictly positive for all `u v : ℂ`. -/
theorem harmonicAngle_pos (u v : ℂ) : 0 < harmonicAngle u v := argPos_pos _

/-- `harmonicAngle u v` is at most `2 * Real.pi` for all `u v : ℂ`. -/
theorem harmonicAngle_le_two_pi (u v : ℂ) : harmonicAngle u v ≤ 2 * Real.pi := argPos_le_two_pi _

/-- Exponential/logarithmic identity for `harmonicAngle`. -/
theorem exp_two_I_mul_harmonicAngle {u v : ℂ} (h1 : v ≠ u) (h2 : v ≠ starRingEnd ℂ u) :
    Complex.exp (2 * Complex.I * harmonicAngle u v) =
      ((v - u) * (starRingEnd ℂ v - u)) /
        ((v - starRingEnd ℂ u) * (starRingEnd ℂ v - starRingEnd ℂ u)) := by
  set w : ℂ := (v - u) / (v - starRingEnd ℂ u)
  have hcvu : starRingEnd ℂ v - u ≠ 0 :=
    fun h ↦ h2 (by simpa [map_sub, sub_eq_zero] using congrArg (starRingEnd ℂ) h)
  have hcvcu : starRingEnd ℂ v - starRingEnd ℂ u ≠ 0 :=
    fun h ↦ h1 (by simpa [map_sub, sub_eq_zero] using congrArg (starRingEnd ℂ) h)
  have hw0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  rw [show Complex.exp (2 * Complex.I * harmonicAngle u v) =
      (Complex.exp (Complex.I * argPos w)) ^ 2 by
      rw [harmonicAngle_def, sq, ← Complex.exp_add]; congr 1; ring,
    exp_I_mul_argPos hw0, div_pow, ← Complex.mul_conj', sq, mul_div_mul_left _ _ hw0,
    show starRingEnd ℂ w = (starRingEnd ℂ v - starRingEnd ℂ u) / (starRingEnd ℂ v - u) by
      simp [w, map_div₀, map_sub]]
  simp only [w]; field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr h2]

/-- `G^(1)`-affine invariance of `harmonicAngle` under `z ↦ a * z + b` for `a > 0`, `b : ℝ`. -/
theorem harmonicAngle_affine {a b : ℝ} (ha : 0 < a) (u v : ℂ) :
    harmonicAngle (a * u + b) (a * v + b) = harmonicAngle u v := by
  rw [harmonicAngle_def, harmonicAngle_def]; congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal]
  rw [show (a : ℂ) * v + b - (a * u + b) = a * (v - u) by ring,
    show (a : ℂ) * v + b - (a * starRingEnd ℂ u + b) = a * (v - starRingEnd ℂ u) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]

/-- Boundary value of `harmonicAngle` at `v = 0` for `u = exp (I * α)` with `0 < α < π`. -/
theorem harmonicAngle_exp_I_zero {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    harmonicAngle (Complex.exp (Complex.I * α)) 0 = 2 * α := by
  rw [harmonicAngle_def, show (0 - Complex.exp (Complex.I * α)) /
      (0 - starRingEnd ℂ (Complex.exp (Complex.I * α))) =
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) by
      rw [zero_sub, zero_sub, neg_div_neg_eq, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, ← Complex.exp_sub]; congr 1; push_cast; ring]
  rcases le_or_gt (2 * α) Real.pi with hle | hgt
  · have harg : Complex.arg (Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)) = 2 * α := by
      rw [Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hα.1, Real.pi_pos], by linarith⟩
    rw [argPos_eq_arg_of_pos (by rw [harg]; linarith [hα.1]), harg]
  · have harg : Complex.arg (Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)) =
        2 * α - 2 * Real.pi := by
      rw [show Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * α - 2 * Real.pi : ℝ) : ℂ) * Complex.I) by
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
            show Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 by
              simpa [mul_assoc] using Complex.exp_two_pi_mul_I, div_one], Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hgt], by linarith [hα.2]⟩
    rw [argPos_eq_arg_add_two_pi_of_nonpos (by rw [harg]; linarith [hα.2]), harg]; ring

/-- Limiting boundary value of `harmonicAngle (q + ε * I) x` as `ε → 0⁺`. -/
def boundaryHarmonicAngle (q : ℝ) (x : ℂ) : ℝ := if q < x.re then 2 * Real.pi else 0

theorem boundaryHarmonicAngle_def (q : ℝ) (x : ℂ) :
    boundaryHarmonicAngle q x = if q < x.re then 2 * Real.pi else 0 := rfl

private theorem tendsto_harmonicAngle_of_re_ne {x : ℂ} {q : ℝ} (hx_ne : x - q ≠ 0)
    (hxq : x.re ≠ q) :
    Tendsto (fun ε : ℝ ↦ harmonicAngle (q + ε * Complex.I) x)
      (𝓝[Set.Ioi 0] 0) (𝓝 (boundaryHarmonicAngle q x)) := by
  let w : ℝ → ℂ := fun ε ↦ (x - (q + ε * Complex.I)) / (x - starRingEnd ℂ (q + ε * Complex.I))
  have h0 : Tendsto (fun ε : ℝ ↦ (q : ℂ) + ε * Complex.I) (𝓝 0) (𝓝 (q : ℂ)) := by
    simpa using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds)
  have h0c : Tendsto (fun ε : ℝ ↦ x - starRingEnd ℂ ((q : ℂ) + ε * Complex.I)) (𝓝 0)
      (𝓝 (x - q)) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (Complex.continuous_conj.continuousAt.tendsto.comp h0)
  have harg : Tendsto (fun ε : ℝ ↦ Complex.arg (w ε)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa [Function.comp_def, Complex.arg_one] using
      (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])).tendsto.comp
        ((by simpa [w, div_self hx_ne, Pi.div_def] using
          ((tendsto_const_nhds (x := x)).sub h0).div h0c hx_ne :
            Tendsto w (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds)
  have hw_im : ∀ ε : ℝ, (w ε).im =
      (-2 * (x.re - q) * ε) / Complex.normSq (x - starRingEnd ℂ (q + ε * Complex.I)) := fun ε ↦ by
    simp only [w, Complex.div_im, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, mul_one, mul_zero, sub_zero, add_zero]; ring
  have hden : ∀ ε : ℝ, 0 < Complex.normSq (x - starRingEnd ℂ (q + ε * Complex.I)) := fun ε ↦
    Complex.normSq_pos.mpr fun h0 ↦ hxq (by simpa [sub_eq_zero] using congrArg Complex.re h0)
  rcases lt_or_gt_of_ne hxq with hlt | hgt
  · rw [boundaryHarmonicAngle_def, ite_eq_right (not_lt.mpr hlt.le)]
    refine harg.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (argPos_eq_arg_of_im_pos (by rw [hw_im]; exact div_pos (by nlinarith) (hden ε))).symm
  · rw [boundaryHarmonicAngle_def, ite_eq_left hgt]
    refine (by simpa using harg.add_const (2 * Real.pi) :
      Tendsto (fun ε : ℝ ↦ Complex.arg (w ε) + 2 * Real.pi) _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (argPos_eq_arg_add_two_pi_of_im_neg
      (by rw [hw_im]; exact div_neg_of_neg_of_pos (by nlinarith) (hden ε))).symm

/-- Boundary limit of `harmonicAngle (q + ε * I) x` as `ε → 0⁺` for `x ∈ ℍ` with `x.re ≠ q`. -/
theorem tendsto_harmonicAngle_boundary {x : ℂ} (hx : 0 < x.im) {q : ℝ} (hxq : x.re ≠ q) :
    Tendsto (fun ε : ℝ ↦ harmonicAngle (q + ε * Complex.I) x)
      (𝓝[Set.Ioi 0] 0) (𝓝 (boundaryHarmonicAngle q x)) :=
  tendsto_harmonicAngle_of_re_ne
    (fun h ↦ hx.ne' (by simpa [sub_eq_zero] using congrArg Complex.im h)) hxq

/-- Boundary limit `harmonicAngle (p + ε * I) q → 2 * π` as `ε → 0⁺` for real `p < q`. -/
theorem tendsto_harmonicAngle_real_lt {p q : ℝ} (hpq : p < q) :
    Tendsto (fun ε : ℝ ↦ harmonicAngle (p + ε * Complex.I) q)
      (𝓝[Set.Ioi 0] 0) (𝓝 (2 * Real.pi)) := by
  simpa [boundaryHarmonicAngle_def, hpq] using
    tendsto_harmonicAngle_of_re_ne (x := (q : ℂ)) (q := p)
      (by exact_mod_cast sub_ne_zero.mpr hpq.ne') (by simpa using hpq.ne')

/-- Boundary limit `harmonicAngle (q + ε * I) p → 0` as `ε → 0⁺` for real `p < q`. -/
theorem tendsto_harmonicAngle_real_gt {p q : ℝ} (hpq : p < q) :
    Tendsto (fun ε : ℝ ↦ harmonicAngle (q + ε * Complex.I) p) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  simpa [boundaryHarmonicAngle_def, hpq.not_gt] using
    tendsto_harmonicAngle_of_re_ne (x := (p : ℂ)) (q := q)
      (by exact_mod_cast sub_ne_zero.mpr hpq.ne) (by simpa using hpq.ne)

/-! ### Sign Functions `[x; y]` and `(x; q)` and Fundamental Identities -/

/-- The signed real-part comparison `[x; y]`. -/
def reSign (x y : ℂ) : ℝ := if y.re < x.re then 1 else if x.re < y.re then -1 else 0

theorem reSign_def (x y : ℂ) :
    reSign x y = if y.re < x.re then 1 else if x.re < y.re then -1 else 0 := rfl

/-- The boundary step indicator `(x; q)` (`1` if `x.re > q`, `0` otherwise). -/
def reStep (x : ℂ) (q : ℝ) : ℝ := if q < x.re then 1 else 0

theorem reStep_def (x : ℂ) (q : ℝ) : reStep x q = if q < x.re then 1 else 0 := rfl

@[simp] theorem reSign_self (x : ℂ) : reSign x x = 0 := by simp [reSign_def]

@[simp] theorem reStep_self (x : ℂ) : reStep x x.re = 0 := by simp [reStep_def]

/-- Antisymmetry `[x; y] = -[y; x]`. -/
theorem reSign_swap (x y : ℂ) : reSign x y = -reSign y x := by
  rw [reSign_def, reSign_def]; rcases lt_trichotomy y.re x.re with h | h | h <;> simp [h, h.not_gt]

/-- Relation `[x; q] = 2 * (x; q) - 1` when `x.re ≠ q`. -/
theorem reSign_eq_two_mul_reStep_sub_one {x : ℂ} {q : ℝ} (hxq : x.re ≠ q) :
    reSign x q = 2 * reStep x q - 1 := by
  rw [reSign_def, reStep_def]
  rcases lt_or_gt_of_ne hxq with h | h <;> simp [h, h.not_gt]; norm_num

/-- `[x; y] ^ 2 = 1` whenever `x.re ≠ y.re`. -/
theorem reSign_sq {x y : ℂ} (hxy : x.re ≠ y.re) : reSign x y ^ 2 = 1 := by
  rw [reSign_def]; rcases lt_or_gt_of_ne hxy with h | h <;> simp [h, h.not_gt]

/-- `(x; q) ^ k = (x; q)` for every `k ≥ 1`. -/
theorem reStep_pow (x : ℂ) (q : ℝ) {k : ℕ} (hk : 1 ≤ k) : reStep x q ^ k = reStep x q := by
  rw [reStep_def]; split_ifs <;> [exact one_pow k; exact zero_pow (by omega)]

private theorem eq_of_exp_I_mul_eq_one_of_abs_lt_two_pi {θ : ℝ}
    (hexp : Complex.exp (Complex.I * θ) = 1) (habs : |θ| < 2 * Real.pi) : θ = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : θ = (n : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using congrArg Complex.im hn
  rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at habs
  have hlt : |n| < 1 := by exact_mod_cast (by nlinarith [Real.two_pi_pos] : |(n : ℝ)| < 1)
  simp [him, Int.abs_lt_one_iff.mp hlt]

private theorem exp_two_mul_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (2 * Complex.arg z)) = z / starRingEnd ℂ z := by
  have hz_exp : Complex.exp (Complex.arg z * Complex.I) = z / ‖z‖ := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  rw [show Complex.I * (2 * (Complex.arg z : ℂ)) = 2 * (Complex.arg z * Complex.I) by ring,
    two_mul, Complex.exp_add, hz_exp, ← sq, div_pow, ← Complex.mul_conj']
  field_simp [hz, (map_ne_zero (starRingEnd ℂ)).mpr hz]

private theorem arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < Real.pi :=
  ⟨(Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne' fun h0 ↦
    hz.ne' (Complex.arg_eq_zero_iff.mp h0).2, Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private theorem harmonicAngle_bounds_of_im_pos {u v : ℂ} (hu : 0 < u.im) (hne : u.re ≠ v.re) :
    (u.re < v.re → Real.pi < harmonicAngle u v ∧ harmonicAngle u v < 2 * Real.pi) ∧
    (v.re < u.re → 0 < harmonicAngle u v ∧ harmonicAngle u v < Real.pi) := by
  set w : ℂ := (v - u) / (v - starRingEnd ℂ u)
  have him_eq : w.im = (2 * u.im * (u.re - v.re)) / Complex.normSq (v - starRingEnd ℂ u) := by
    simp only [w, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hden : 0 < Complex.normSq (v - starRingEnd ℂ u) := Complex.normSq_pos.mpr fun h0 ↦
    hne (by simpa [sub_eq_zero, eq_comm] using congrArg Complex.re h0)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hw : w.im < 0 := by rw [him_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hden
    rw [harmonicAngle_def, argPos_eq_arg_add_two_pi_of_im_neg hw]
    exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_neg_iff.mpr hw]⟩
  · have hw : 0 < w.im := by rw [him_eq]; exact div_pos (by nlinarith) hden
    rw [harmonicAngle_def, argPos_eq_arg_of_im_pos hw]
    exact ⟨by rw [← argPos_eq_arg_of_im_pos hw]; exact argPos_pos w,
      Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

/-- Fundamental symmetry identity on `ℍ`:
`φ(x, y) - φ(y, x) + [x; y] * π = π - 2 * arg(y - conj x)`. -/
theorem harmonicAngle_sub_swap_add_reSign {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    (hxy : x.re ≠ y.re) :
    harmonicAngle x y - harmonicAngle y x + reSign x y * Real.pi =
      Real.pi - 2 * Complex.arg (y - starRingEnd ℂ x) := by
  set w1 : ℂ := (y - x) / (y - starRingEnd ℂ x)
  set w2 : ℂ := (x - y) / (x - starRingEnd ℂ y)
  set z : ℂ := y - starRingEnd ℂ x
  have hz_im : 0 < z.im := by simpa [z] using add_pos hy hx
  have hz0 : z ≠ 0 := fun h ↦ hz_im.ne' (by simpa using congrArg Complex.im h)
  obtain ⟨_, _⟩ := arg_mem_Ioo_of_im_pos hz_im
  have hyx_ne : x - y ≠ 0 := fun h ↦ hxy (by simpa [sub_eq_zero] using congrArg Complex.re h)
  have hw1_ne : w1 ≠ 0 := div_ne_zero
    (fun h ↦ hxy (by simpa [sub_eq_zero, eq_comm] using congrArg Complex.re h)) hz0
  have hw2_ne : w2 ≠ 0 := div_ne_zero hyx_ne
    (fun h ↦ (add_pos hx hy).ne' (by simpa using congrArg Complex.im h))
  have hconj_z : starRingEnd ℂ z = -(x - starRingEnd ℂ y) := by simp [z, map_sub]
  have hnorm_w : ‖w1‖ = ‖w2‖ := by
    simp only [w1, w2, norm_div, norm_sub_rev x y]
    rw [← norm_neg (x - starRingEnd ℂ y), ← hconj_z, Complex.norm_conj]
  have hexp_diff : Complex.exp (Complex.I * (((harmonicAngle x y - harmonicAngle y x +
      reSign x y * Real.pi) - (Real.pi - 2 * Complex.arg z) : ℝ) : ℂ)) = 1 := by
    have hnorm_w1 : (‖w1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw1_ne)
    rw [show (((harmonicAngle x y - harmonicAngle y x + reSign x y * Real.pi) -
        (Real.pi - 2 * Complex.arg z) : ℝ) : ℂ) = harmonicAngle x y - harmonicAngle y x +
        ((reSign x y - 1 : ℝ) * Real.pi : ℝ) + 2 * Complex.arg z by push_cast; ring,
      mul_add, mul_add, mul_sub, Complex.exp_add, Complex.exp_add, Complex.exp_sub,
      harmonicAngle_def x y, harmonicAngle_def y x, exp_I_mul_argPos hw1_ne,
      exp_I_mul_argPos hw2_ne, exp_two_mul_arg_mul_I hz0, show
        Complex.exp (Complex.I * ((reSign x y - 1 : ℝ) * Real.pi : ℝ)) = 1 by
          rw [reSign_def]; rcases lt_or_gt_of_ne hxy with h | h
          · simp only [h, ↓reduceIte, h.not_gt]
            rw [show Complex.I * (((-1 - 1 : ℝ) * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by
                push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
          · simp [h],
      hnorm_w, mul_one, div_div_div_cancel_right₀ (by rwa [← hnorm_w]),
      show w1 / w2 = starRingEnd ℂ z / z by
        simp only [w1, w2, z, hconj_z, show y - x = -(x - y) by ring]; field_simp]
    field_simp [hz0, (map_ne_zero (starRingEnd ℂ)).mpr hz0]
  refine sub_eq_zero.mp (eq_of_exp_I_mul_eq_one_of_abs_lt_two_pi hexp_diff ?_)
  rw [abs_lt]; rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨_, _⟩ := (harmonicAngle_bounds_of_im_pos hx hxy).1 hlt
    obtain ⟨_, _⟩ := (harmonicAngle_bounds_of_im_pos hy hxy.symm).2 hlt
    rw [show reSign x y = -1 by simp [reSign_def, hlt, hlt.not_gt]]; constructor <;> linarith
  · obtain ⟨_, _⟩ := (harmonicAngle_bounds_of_im_pos hx hxy).2 hgt
    obtain ⟨_, _⟩ := (harmonicAngle_bounds_of_im_pos hy hxy.symm).1 hgt
    rw [show reSign x y = 1 by simp [reSign_def, hgt]]; constructor <;> linarith

/-- Boundary counterpart of the symmetry identity for `x ∈ ℍ` and `q ∈ ℝ` with `x.re ≠ q`:
`φ(x, q) - φ_∂(q, x) + [x; q] * π = π - 2 * arg(q - conj x)`. -/
theorem harmonicAngle_sub_boundary_add_reSign {x : ℂ} (hx : 0 < x.im) {q : ℝ} (hxq : x.re ≠ q) :
    harmonicAngle x q - boundaryHarmonicAngle q x + reSign x q * Real.pi =
      Real.pi - 2 * Complex.arg ((q : ℂ) - starRingEnd ℂ x) := by
  set z : ℂ := (q : ℂ) - starRingEnd ℂ x
  set w : ℂ := ((q : ℂ) - x) / z
  have hz0 : z ≠ 0 := fun h ↦ hx.ne' (by simpa [z] using congrArg Complex.im h)
  obtain ⟨_, _⟩ := arg_mem_Ioo_of_im_pos (by simpa [z] using hx : 0 < z.im)
  have hw_ne : w ≠ 0 := div_ne_zero (fun h ↦ hx.ne' (by simpa using congrArg Complex.im h)) hz0
  have hconj_z : (q : ℂ) - x = starRingEnd ℂ z := by simp [z, map_sub]
  have hdiff_eq : harmonicAngle x q - boundaryHarmonicAngle q x + reSign x q * Real.pi -
      (Real.pi - 2 * Complex.arg z) = harmonicAngle x q + 2 * Complex.arg z - 2 * Real.pi := by
    have hbd : boundaryHarmonicAngle q x - reSign x q * Real.pi = Real.pi := by
      rw [boundaryHarmonicAngle_def, reSign_def]
      rcases lt_or_gt_of_ne hxq with h | h <;> simp [h, h.not_gt]; ring
    linarith
  have hexp_diff : Complex.exp (Complex.I * (((harmonicAngle x q - boundaryHarmonicAngle q x +
      reSign x q * Real.pi) - (Real.pi - 2 * Complex.arg z) : ℝ) : ℂ)) = 1 := by
    rw [show (((harmonicAngle x q - boundaryHarmonicAngle q x + reSign x q * Real.pi) -
        (Real.pi - 2 * Complex.arg z) : ℝ) : ℂ) =
        harmonicAngle x q + (-2 * Real.pi) + 2 * Complex.arg z by rw [hdiff_eq]; push_cast; ring,
      mul_add, mul_add, Complex.exp_add, Complex.exp_add,
      show Complex.exp (Complex.I * harmonicAngle x q) = w by
        rw [harmonicAngle_def]; simpa [w, hconj_z, norm_ne_zero_iff.mpr hz0] using
          exp_I_mul_argPos hw_ne,
      show Complex.exp (Complex.I * (-2 * Real.pi)) = 1 by
        rw [show Complex.I * (-2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one], mul_one, exp_two_mul_arg_mul_I hz0]
    simp only [w, hconj_z]; field_simp [hz0, (map_ne_zero (starRingEnd ℂ)).mpr hz0]
  refine sub_eq_zero.mp (eq_of_exp_I_mul_eq_one_of_abs_lt_two_pi hexp_diff ?_)
  rw [hdiff_eq, abs_lt]
  exact ⟨by linarith [harmonicAngle_pos x q], by linarith [harmonicAngle_le_two_pi x q]⟩

/-- Evaluation of `π - 2 * arg(0 - conj(exp(iα)))` for `0 < α < π`. -/
theorem pi_sub_two_arg_zero_sub_conj_exp {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    Real.pi - 2 * Complex.arg (0 - starRingEnd ℂ (Complex.exp (Complex.I * α))) =
      2 * α - Real.pi := by
  have harg : Complex.arg (0 - starRingEnd ℂ (Complex.exp (Complex.I * α))) = Real.pi - α := by
    rw [show 0 - starRingEnd ℂ (Complex.exp (Complex.I * α)) =
        Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) by
        rw [zero_sub, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv,
          neg_one_mul, ← Complex.exp_neg]; congr 1; ring_nf, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1]⟩
  rw [harg]; ring

/-! ### Propagator Kernel, Partial Derivatives, and 2-Form Densities -/

/-- The propagator kernel `(u - z)⁻¹ + (starRingEnd ℂ u - z)⁻¹`. -/
def propKernel (u z : ℂ) : ℂ := (u - z)⁻¹ + (starRingEnd ℂ u - z)⁻¹

theorem propKernel_def (u z : ℂ) : propKernel u z = (u - z)⁻¹ + (starRingEnd ℂ u - z)⁻¹ := rfl

/-- Single-fraction form of `propKernel u z` away from `z = u` and `z = starRingEnd ℂ u`. -/
theorem propKernel_eq_div {u z : ℂ} (h1 : u ≠ z) (h2 : starRingEnd ℂ u ≠ z) :
    propKernel u z = -2 * (z - u.re) / ((z - u.re) ^ 2 + (u.im : ℂ) ^ 2) := by
  have hprod : (u - z) * (starRingEnd ℂ u - z) = (z - u.re) ^ 2 + (u.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [sq] <;> ring
  have hden0 : (z - u.re) ^ 2 + (u.im : ℂ) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  rw [propKernel_def]; field_simp; rw [hprod]; apply Complex.ext <;> simp [sq] <;> ring

private theorem propKernel_affine (a b : ℝ) (u z : ℂ) :
    propKernel (a * u + b) (a * z + b) = (a : ℂ)⁻¹ * propKernel u z := by
  rw [propKernel_def, propKernel_def]; simp only [map_add, map_mul, Complex.conj_ofReal]
  rw [show (a : ℂ) * u + b - (a * z + b) = a * (u - z) by ring,
    show (a : ℂ) * starRingEnd ℂ u + b - (a * z + b) = a * (starRingEnd ℂ u - z) by ring,
    mul_inv, mul_inv, mul_add]

/-- Partial derivative `∂_{z.re} harmonicAngle z u` away from the branch cut. -/
def dHarmonicAngleLeftRe (z u : ℂ) : ℝ := -(propKernel u z).im

theorem dHarmonicAngleLeftRe_def (z u : ℂ) : dHarmonicAngleLeftRe z u = -(propKernel u z).im := rfl

/-- Partial derivative `∂_{z.im} harmonicAngle z u` away from the branch cut. -/
def dHarmonicAngleLeftIm (z u : ℂ) : ℝ := -(propKernel u z).re

theorem dHarmonicAngleLeftIm_def (z u : ℂ) : dHarmonicAngleLeftIm z u = -(propKernel u z).re := rfl

private theorem norm_conj_sub (u z : ℂ) : ‖starRingEnd ℂ u - z‖ = ‖u - starRingEnd ℂ z‖ := by
  rw [← show starRingEnd ℂ (u - starRingEnd ℂ z) = starRingEnd ℂ u - z by simp [map_sub],
    Complex.norm_conj]

/-- Coordinate formula for `dHarmonicAngleLeftRe`. -/
theorem dHarmonicAngleLeftRe_eq (z u : ℂ) :
    dHarmonicAngleLeftRe z u =
      (u.im - z.im) / ‖u - z‖ ^ 2 - (u.im + z.im) / ‖u - starRingEnd ℂ z‖ ^ 2 := by
  rw [dHarmonicAngleLeftRe_def, propKernel_def, Complex.add_im, Complex.inv_im, Complex.inv_im,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_conj_sub]
  simp only [Complex.sub_im, Complex.conj_im]; ring

/-- Coordinate formula for `dHarmonicAngleLeftIm`. -/
theorem dHarmonicAngleLeftIm_eq (z u : ℂ) :
    dHarmonicAngleLeftIm z u =
      -(u.re - z.re) / ‖u - z‖ ^ 2 - (u.re - z.re) / ‖u - starRingEnd ℂ z‖ ^ 2 := by
  rw [dHarmonicAngleLeftIm_def, propKernel_def, Complex.add_re, Complex.inv_re, Complex.inv_re,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_conj_sub]
  simp only [Complex.sub_re, Complex.conj_re]; ring

private theorem hasDerivAt_argPos_div {g h : ℝ → ℂ} {g' h' : ℂ} {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) (hh : HasDerivAt h h' t₀)
    (hcut : -(g t₀ / h t₀) ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ argPos (g t / h t)) (g' / g t₀ - h' / h t₀).im t₀ := by
  obtain ⟨_, hh0⟩ := div_ne_zero_iff.mp (neg_ne_zero.mp (Complex.slitPlane_ne_zero hcut))
  have hdiv : HasDerivAt (fun t ↦ g t / h t) ((g' * h t₀ - g t₀ * h') / (h t₀) ^ 2) t₀ :=
    hg.div hh hh0
  have hlog : HasDerivAt (fun t ↦ Complex.log (-(g t / h t))) (g' / g t₀ - h' / h t₀) t₀ := by
    have hneg : HasDerivAt (fun t ↦ -(g t / h t)) (-((g' * h t₀ - g t₀ * h') / (h t₀) ^ 2)) t₀ :=
      hdiv.neg
    have hl := HasDerivAt.clog_real hneg hcut
    rwa [show (-((g' * h t₀ - g t₀ * h') / (h t₀) ^ 2)) / (-(g t₀ / h t₀)) =
      g' / g t₀ - h' / h t₀ by field_simp] at hl
  refine (by simpa [Complex.imCLM_apply] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hlog).add_const Real.pi :
      HasDerivAt (fun t ↦ (Complex.log (-(g t / h t))).im + Real.pi)
        (g' / g t₀ - h' / h t₀).im t₀).congr_of_eventuallyEq ?_
  filter_upwards [hdiv.neg.continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hcut)] with t ht
  rw [argPos_eq_arg_neg_add_pi ht, Complex.log_im]

private theorem hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  have h : HasDerivAt (fun t : ℝ ↦ Complex.ofRealCLM t) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa only [Complex.ofRealCLM_apply] using h

private theorem hasDerivAt_re_add_im (b a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + b * Complex.I) 1 a := by
  simpa using (hasDerivAt_ofReal a).add_const ((b : ℂ) * Complex.I)

private theorem hasDerivAt_add_re_im (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a : ℂ) + t * Complex.I) Complex.I b := by
  simpa using ((hasDerivAt_ofReal b).mul_const Complex.I).const_add (a : ℂ)

private theorem slitPlane_of_cut {w : ℂ} (h : w.im ≠ 0 ∨ w.re < 0) : -w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (h.symm.imp neg_pos.mpr neg_ne_zero.mpr)

private theorem inv_sub_conj_eq (u z : ℂ) :
    (u - starRingEnd ℂ z)⁻¹ = starRingEnd ℂ (starRingEnd ℂ u - z)⁻¹ := by
  rw [show u - starRingEnd ℂ z = starRingEnd ℂ (starRingEnd ℂ u - z) by simp [map_sub], map_inv₀]

/-- Upper half-plane branch-cut criterion for `(b - a) / (b - conj a)`. -/
theorem harmonicRatio_off_cut {a b : ℂ} (ha : 0 < a.im) (hb : 0 ≤ b.im)
    (h : a.re ≠ b.re ∨ b.im < a.im) :
    ((b - a) / (b - starRingEnd ℂ a)).im ≠ 0 ∨ ((b - a) / (b - starRingEnd ℂ a)).re < 0 := by
  have hden : 0 < Complex.normSq (b - starRingEnd ℂ a) := Complex.normSq_pos.mpr fun h0 ↦
    (add_pos_of_nonneg_of_pos hb ha).ne' (by simpa using congrArg Complex.im h0)
  by_cases hre : a.re = b.re
  · right; have him : b.im < a.im := h.resolve_left (not_not.mpr hre)
    rw [show ((b - a) / (b - starRingEnd ℂ a)).re = ((b.re - a.re) ^ 2 + (b.im - a.im) *
        (b.im + a.im)) / Complex.normSq (b - starRingEnd ℂ a) by
        simp only [Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        ring, hre, sub_self, zero_pow two_ne_zero, zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr him) (by linarith)) hden
  · left; rw [show ((b - a) / (b - starRingEnd ℂ a)).im = (2 * a.im * (a.re - b.re)) /
        Complex.normSq (b - starRingEnd ℂ a) by
        simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') (sub_ne_zero.mpr hre)) hden.ne'

/-- Left-variable real partial derivative of `harmonicAngle (a + b * I) u` off the branch cut. -/
theorem hasDerivAt_harmonicAngle_left_re {a b : ℝ} {u : ℂ}
    (hcut : ((u - (a + b * Complex.I)) / (u - starRingEnd ℂ (a + b * Complex.I))).im ≠ 0 ∨
      ((u - (a + b * Complex.I)) / (u - starRingEnd ℂ (a + b * Complex.I))).re < 0) :
    HasDerivAt (fun t : ℝ ↦ harmonicAngle (t + b * Complex.I) u)
      (dHarmonicAngleLeftRe (a + b * Complex.I) u) a := by
  have hh : HasDerivAt (fun t : ℝ ↦ u - starRingEnd ℂ (t + b * Complex.I)) (-1) a := by
    rw [show (fun t : ℝ ↦ u - starRingEnd ℂ (t + b * Complex.I)) =
        fun t : ℝ ↦ u - (t + (-b : ℝ) * Complex.I) from funext fun t ↦ by simp [map_add, map_mul]]
    exact (hasDerivAt_re_add_im (-b) a).const_sub u
  have hd := hasDerivAt_argPos_div ((hasDerivAt_re_add_im b a).const_sub u) hh
    (slitPlane_of_cut hcut)
  rw [show (-1 / (u - (a + b * Complex.I)) - -1 / (u - starRingEnd ℂ (a + b * Complex.I))).im =
      dHarmonicAngleLeftRe (a + b * Complex.I) u by
      rw [dHarmonicAngleLeftRe_def, propKernel_def, neg_div, one_div, neg_div, one_div,
        inv_sub_conj_eq]; simp only [Complex.sub_im, Complex.neg_im, Complex.conj_im,
          Complex.add_im]; ring] at hd
  simpa [harmonicAngle_def] using hd

/-- Left-variable imaginary partial derivative of `harmonicAngle (a + b * I) u` off the cut. -/
theorem hasDerivAt_harmonicAngle_left_im {a b : ℝ} {u : ℂ}
    (hcut : ((u - (a + b * Complex.I)) / (u - starRingEnd ℂ (a + b * Complex.I))).im ≠ 0 ∨
      ((u - (a + b * Complex.I)) / (u - starRingEnd ℂ (a + b * Complex.I))).re < 0) :
    HasDerivAt (fun t : ℝ ↦ harmonicAngle (a + t * Complex.I) u)
      (dHarmonicAngleLeftIm (a + b * Complex.I) u) b := by
  have hh : HasDerivAt (fun t : ℝ ↦ u - starRingEnd ℂ (a + t * Complex.I)) Complex.I b := by
    rw [show (fun t : ℝ ↦ u - starRingEnd ℂ (a + t * Complex.I)) =
        fun t : ℝ ↦ u - ((a : ℂ) + (-t : ℝ) * Complex.I) from
        funext fun t ↦ by simp [map_add, map_mul]]
    simpa using ((((hasDerivAt_ofReal b).neg).mul_const Complex.I).const_add (a : ℂ)).const_sub u
  have hd := hasDerivAt_argPos_div ((hasDerivAt_add_re_im a b).const_sub u) hh
    (slitPlane_of_cut hcut)
  rw [show (-Complex.I / (u - (a + b * Complex.I)) -
      Complex.I / (u - starRingEnd ℂ (a + b * Complex.I))).im =
      dHarmonicAngleLeftIm (a + b * Complex.I) u by
      rw [dHarmonicAngleLeftIm_def, propKernel_def, div_eq_mul_inv, neg_mul, div_eq_mul_inv,
        inv_sub_conj_eq]; simp only [Complex.sub_im, Complex.neg_im, Complex.I_mul_im,
          Complex.conj_re, Complex.add_re]; ring] at hd
  simpa [harmonicAngle_def] using hd

/-- Wedge $2$-form density of `dφ(z, u)` and `dφ(z, v)`. -/
def wedgeDensity (u v z : ℂ) : ℝ :=
  dHarmonicAngleLeftRe z u * dHarmonicAngleLeftIm z v -
    dHarmonicAngleLeftIm z u * dHarmonicAngleLeftRe z v

theorem wedgeDensity_def (u v z : ℂ) :
    wedgeDensity u v z = dHarmonicAngleLeftRe z u * dHarmonicAngleLeftIm z v -
      dHarmonicAngleLeftIm z u * dHarmonicAngleLeftRe z v := rfl

@[simp]
theorem wedgeDensity_self (u z : ℂ) : wedgeDensity u u z = 0 := by rw [wedgeDensity_def]; ring

/-- Complex representation `(propKernel u z * starRingEnd ℂ (propKernel v z)).im`. -/
theorem wedgeDensity_eq_im_mul_conj (u v z : ℂ) :
    wedgeDensity u v z = (propKernel u z * starRingEnd ℂ (propKernel v z)).im := by
  simp only [wedgeDensity_def, dHarmonicAngleLeftRe_def, dHarmonicAngleLeftIm_def,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Antisymmetry of `wedgeDensity` in `u` and `v`. -/
theorem wedgeDensity_swap (u v z : ℂ) : wedgeDensity u v z = -wedgeDensity v u z := by
  rw [wedgeDensity_def, wedgeDensity_def]; ring

/-- `G^(1)`-affine scaling of `wedgeDensity` with weight `a⁻¹ ^ 2`. -/
theorem wedgeDensity_affine {a b : ℝ} (ha : 0 < a) (u v z : ℂ) :
    wedgeDensity (a * u + b) (a * v + b) (a * z + b) = a⁻¹ ^ 2 * wedgeDensity u v z := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [wedgeDensity_eq_im_mul_conj, wedgeDensity_eq_im_mul_conj, propKernel_affine,
    propKernel_affine, show starRingEnd ℂ ((a : ℂ)⁻¹ * propKernel v z) =
      (a : ℂ)⁻¹ * starRingEnd ℂ (propKernel v z) by simp [map_mul, map_inv₀],
    show ((a : ℂ)⁻¹ * propKernel u z) * ((a : ℂ)⁻¹ * starRingEnd ℂ (propKernel v z)) =
      ((a⁻¹ ^ 2 : ℝ) : ℂ) * (propKernel u z * starRingEnd ℂ (propKernel v z)) by
      push_cast; field_simp, Complex.im_ofReal_mul]

/-- Right-variable real partial derivative `∂_{v.re} harmonicAngle u v` off the branch cut. -/
def dHarmonicAngleRightRe (u v : ℂ) : ℝ :=
  -(v.im - u.im) / ‖v - u‖ ^ 2 + (v.im + u.im) / ‖v - starRingEnd ℂ u‖ ^ 2

theorem dHarmonicAngleRightRe_def (u v : ℂ) :
    dHarmonicAngleRightRe u v =
      -(v.im - u.im) / ‖v - u‖ ^ 2 + (v.im + u.im) / ‖v - starRingEnd ℂ u‖ ^ 2 := rfl

/-- Right-variable imaginary partial derivative `∂_{v.im} harmonicAngle u v` off the cut. -/
def dHarmonicAngleRightIm (u v : ℂ) : ℝ :=
  (v.re - u.re) / ‖v - u‖ ^ 2 - (v.re - u.re) / ‖v - starRingEnd ℂ u‖ ^ 2

theorem dHarmonicAngleRightIm_def (u v : ℂ) :
    dHarmonicAngleRightIm u v =
      (v.re - u.re) / ‖v - u‖ ^ 2 - (v.re - u.re) / ‖v - starRingEnd ℂ u‖ ^ 2 := rfl

/-- Right-variable real partial derivative of `harmonicAngle u (a + b * I)` off the branch cut. -/
theorem hasDerivAt_harmonicAngle_right_re {u : ℂ} {a b : ℝ}
    (hcut : ((a + b * Complex.I - u) / (a + b * Complex.I - starRingEnd ℂ u)).im ≠ 0 ∨
      ((a + b * Complex.I - u) / (a + b * Complex.I - starRingEnd ℂ u)).re < 0) :
    HasDerivAt (fun t : ℝ ↦ harmonicAngle u (t + b * Complex.I))
      (dHarmonicAngleRightRe u (a + b * Complex.I)) a := by
  have hd := hasDerivAt_argPos_div ((hasDerivAt_re_add_im b a).sub_const u)
    ((hasDerivAt_re_add_im b a).sub_const (starRingEnd ℂ u)) (slitPlane_of_cut hcut)
  rw [show (1 / (a + b * Complex.I - u) - 1 / (a + b * Complex.I - starRingEnd ℂ u)).im =
      dHarmonicAngleRightRe u (a + b * Complex.I) by
      rw [dHarmonicAngleRightRe_def]; simp only [one_div, Complex.sub_im, Complex.inv_im,
        Complex.normSq_eq_norm_sq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, Complex.conj_im]
      ring] at hd
  simpa [harmonicAngle_def] using hd

/-- Right-variable imaginary partial derivative of `harmonicAngle u (a + b * I)` off the cut. -/
theorem hasDerivAt_harmonicAngle_right_im {u : ℂ} {a b : ℝ}
    (hcut : ((a + b * Complex.I - u) / (a + b * Complex.I - starRingEnd ℂ u)).im ≠ 0 ∨
      ((a + b * Complex.I - u) / (a + b * Complex.I - starRingEnd ℂ u)).re < 0) :
    HasDerivAt (fun t : ℝ ↦ harmonicAngle u (a + t * Complex.I))
      (dHarmonicAngleRightIm u (a + b * Complex.I)) b := by
  have hd := hasDerivAt_argPos_div ((hasDerivAt_add_re_im a b).sub_const u)
    ((hasDerivAt_add_re_im a b).sub_const (starRingEnd ℂ u)) (slitPlane_of_cut hcut)
  rw [show (Complex.I / (a + b * Complex.I - u) -
      Complex.I / (a + b * Complex.I - starRingEnd ℂ u)).im =
      dHarmonicAngleRightIm u (a + b * Complex.I) by
      rw [dHarmonicAngleRightIm_def]; simp only [Complex.sub_im, div_eq_mul_inv, Complex.I_mul_im,
        Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.conj_re, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero]] at hd
  simpa [harmonicAngle_def] using hd

/-- Wheel $2$-form density of `dφ(x, y)` and `dφ(y, x)`. -/
def wheelDensity (x y : ℂ) : ℝ :=
  dHarmonicAngleRightRe x y * dHarmonicAngleLeftIm y x -
    dHarmonicAngleRightIm x y * dHarmonicAngleLeftRe y x

theorem wheelDensity_def (x y : ℂ) :
    wheelDensity x y = dHarmonicAngleRightRe x y * dHarmonicAngleLeftIm y x -
      dHarmonicAngleRightIm x y * dHarmonicAngleLeftRe y x := rfl

/-- Explicit rational formula for `wheelDensity Complex.I y` when `y ≠ I` and `y ≠ -I`. -/
theorem wheelDensity_I {y : ℂ} (hy₁ : y ≠ Complex.I) (hy₂ : y ≠ -Complex.I) :
    wheelDensity Complex.I y = 4 * y.re / (‖y - Complex.I‖ ^ 2 * ‖y + Complex.I‖ ^ 2) := by
  have hd1 : ‖y - Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy₁))
  have hd2 : ‖y + Complex.I‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hy₂ (eq_neg_of_add_eq_zero_left h))
  rw [wheelDensity_def, dHarmonicAngleRightRe_def, dHarmonicAngleRightIm_def,
    dHarmonicAngleLeftRe_eq, dHarmonicAngleLeftIm_eq, norm_sub_rev Complex.I y,
    show ‖Complex.I - starRingEnd ℂ y‖ = ‖y + Complex.I‖ by
      rw [← Complex.norm_conj, show starRingEnd ℂ (Complex.I - starRingEnd ℂ y) =
        -(y + Complex.I) by simp [map_sub]; ring, norm_neg],
    show ‖y - starRingEnd ℂ Complex.I‖ = ‖y + Complex.I‖ by simp [sub_eq_add_neg]]
  simp only [Complex.I_re, Complex.I_im, zero_sub, sub_zero]; field_simp; ring

/-- `G^(1)`-affine scaling of `wheelDensity` with weight `a⁻¹ ^ 2`. -/
theorem wheelDensity_affine {a b : ℝ} (ha : 0 < a) (x y : ℂ) :
    wheelDensity (a * x + b) (a * y + b) = a⁻¹ ^ 2 * wheelDensity x y := by
  have ha0 : a ≠ 0 := ha.ne'
  have hnorm_sub : ‖(a : ℂ) * y + b - (a * x + b)‖ ^ 2 = a ^ 2 * ‖y - x‖ ^ 2 := by
    rw [show (a : ℂ) * y + b - (a * x + b) = a * (y - x) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_pow]
  have hnorm_conj : ‖(a : ℂ) * y + b - starRingEnd ℂ (a * x + b)‖ ^ 2 =
      a ^ 2 * ‖y - starRingEnd ℂ x‖ ^ 2 := by
    rw [show (a : ℂ) * y + b - starRingEnd ℂ (a * x + b) = a * (y - starRingEnd ℂ x) by
        simp [map_add, map_mul]; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_pow]
  rw [wheelDensity_def, wheelDensity_def,
    show dHarmonicAngleLeftRe (a * y + b) (a * x + b) = a⁻¹ * dHarmonicAngleLeftRe y x by
      rw [dHarmonicAngleLeftRe_def, dHarmonicAngleLeftRe_def, propKernel_affine]; simp,
    show dHarmonicAngleLeftIm (a * y + b) (a * x + b) = a⁻¹ * dHarmonicAngleLeftIm y x by
      rw [dHarmonicAngleLeftIm_def, dHarmonicAngleLeftIm_def, propKernel_affine]; simp,
    show dHarmonicAngleRightRe (a * x + b) (a * y + b) = a⁻¹ * dHarmonicAngleRightRe x y by
      rw [dHarmonicAngleRightRe_def, dHarmonicAngleRightRe_def, hnorm_sub, hnorm_conj]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]; field_simp,
    show dHarmonicAngleRightIm (a * x + b) (a * y + b) = a⁻¹ * dHarmonicAngleRightIm x y by
      rw [dHarmonicAngleRightIm_def, dHarmonicAngleRightIm_def, hnorm_sub, hnorm_conj]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]; field_simp; ring]
  ring

end KontsevichWeights
