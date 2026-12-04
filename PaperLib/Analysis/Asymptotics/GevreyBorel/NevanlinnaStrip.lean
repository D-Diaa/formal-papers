module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation

import PaperLib.Analysis.Asymptotics.GevreyBorel.StripBorel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rounded Borel Strips and Nevanlinna–Sokal Remainders

This module defines the rounded Borel strip (`Asymptotics.nevanlinnaStrip`, the tubular
$\delta$-neighborhood of $[0, \infty)$ in $\mathbb{C}$) and the uniform Gevrey-$1$ asymptotic
remainder predicate (`Asymptotics.HasNevanlinnaRemainder`) on reciprocal right half-planes
`laplaceHalfPlane R⁻¹`, following F. Nevanlinna, *Zur Theorie der asymptotischen Potenzreihen*,
Ann. Acad. Sci. Fenn. Ser. A **12** (1919), no. 3, 1–81, and A. D. Sokal, *An improvement of
Watson's theorem on Borel summability*, J. Math. Phys. **21** (1980), 261–263. All results are
proved under standard Lean axioms.

## Main declarations

- `Asymptotics.nevanlinnaStrip`: the rounded Borel strip
  $S_\delta^{\mathrm{tub}} = \{t \in \mathbb{C} \mid \exists x \ge 0,\; \|t - x\| < \delta\}
  = \bigcup_{x \ge 0} B(x, \delta)$, together with openness (`isOpen_nevanlinnaStrip`), convexity
  (`convex_nevanlinnaStrip`), preconnectedness (`isPreconnected_nevanlinnaStrip`), closest-point
  projection onto $[0, \infty)$ (`mem_nevanlinnaStrip_iff_norm_sub_max_re_zero_lt`,
  `max_re_zero_spec_of_mem_nevanlinnaStrip`), shrunken closed-ball containment
  (`closedBall_subset_nevanlinnaStrip_of_mem`), and two-sided comparison with `borelStrip`
  (`nevanlinnaStrip_subset_borelStrip`, `borelStrip_half_subset_nevanlinnaStrip`).
- `Asymptotics.HasNevanlinnaRemainder`: uniform Gevrey-$1$ asymptotic remainder predicate on
  `laplaceHalfPlane R⁻¹`, together with the sharp factorial coefficient bound
  (`HasNevanlinnaRemainder.norm_coeff_le`) and open-disk convergence of `borelTransformℂ`
  (`HasNevanlinnaRemainder.hasSum_borelTransformℂ`).
- `Asymptotics.hasNevanlinnaRemainder_eulerSeries`,
  `Asymptotics.nevanlinnaSokal_euler_not_summable_boundary`: Euler's alternating factorial series
  satisfies `HasNevanlinnaRemainder` on `laplaceHalfPlane R⁻¹` with $A = 2$ and $\sigma = 1$ for
  every $R > 0$, while its formal Borel series diverges at the boundary point $t = 1$
  ($\|t\| = \sigma^{-1} = 1$).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Rounded Borel Strip `nevanlinnaStrip` -/

section NevanlinnaStrip

/-- The rounded Borel strip (tubular $\delta$-neighborhood of $[0, \infty)$ in $\mathbb{C}$),
$\{t \in \mathbb{C} \mid \exists x \ge 0,\; \|t - x\| < \delta\}$. -/
def nevanlinnaStrip (δ : ℝ) : Set ℂ :=
  {t : ℂ | ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < δ}

/-- Definitional unfolding of `nevanlinnaStrip`. -/
lemma nevanlinnaStrip_def :
    nevanlinnaStrip = fun δ : ℝ ↦ {t : ℂ | ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < δ} := by
  rfl

/-- Membership characterization for `nevanlinnaStrip δ`. -/
@[simp, grind =]
lemma mem_nevanlinnaStrip_iff {δ : ℝ} {t : ℂ} :
    t ∈ nevanlinnaStrip δ ↔ ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < δ := by
  rfl

/-- Representation of `nevanlinnaStrip δ` as the union of open disks $B(x, \delta)$ over
$x \in [0, \infty)$. -/
theorem nevanlinnaStrip_eq_iUnion_ball (δ : ℝ) :
    nevanlinnaStrip δ = ⋃ x ∈ Ici (0 : ℝ), Metric.ball (x : ℂ) δ := by
  ext t
  simp [Metric.mem_ball, dist_eq_norm]

/-- `nevanlinnaStrip δ` is open in $\mathbb{C}$. -/
theorem isOpen_nevanlinnaStrip (δ : ℝ) : IsOpen (nevanlinnaStrip δ) := by
  rw [nevanlinnaStrip_eq_iUnion_ball]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- `nevanlinnaStrip δ` is real-convex. -/
theorem convex_nevanlinnaStrip (δ : ℝ) : Convex ℝ (nevanlinnaStrip δ) := by
  rintro t₁ ⟨x₁, hx₁, ht₁⟩ t₂ ⟨x₂, hx₂, ht₂⟩ a b ha hb hab
  refine ⟨a * x₁ + b * x₂, add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂), ?_⟩
  have hsub : (a • t₁ + b • t₂) - ((a * x₁ + b * x₂ : ℝ) : ℂ) =
      (a : ℂ) * (t₁ - (x₁ : ℂ)) + (b : ℂ) * (t₂ - (x₂ : ℂ)) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hsub]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht₂
  · calc ‖(a : ℂ) * (t₁ - (x₁ : ℂ)) + (b : ℂ) * (t₂ - (x₂ : ℂ))‖
        ≤ ‖(a : ℂ) * (t₁ - (x₁ : ℂ))‖ + ‖(b : ℂ) * (t₂ - (x₂ : ℂ))‖ := norm_add_le _ _
      _ = a * ‖t₁ - (x₁ : ℂ)‖ + b * ‖t₂ - (x₂ : ℂ)‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
            Real.norm_of_nonneg hb]
      _ < a * δ + b * δ :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha_pos)
            (mul_le_mul_of_nonneg_left ht₂.le hb)
      _ = δ := by linear_combination δ * hab

/-- `nevanlinnaStrip δ` is preconnected. -/
theorem isPreconnected_nevanlinnaStrip (δ : ℝ) : IsPreconnected (nevanlinnaStrip δ) :=
  (convex_nevanlinnaStrip δ).isPreconnected

/-- Every disk $B(x, \delta)$ centered at a nonnegative real $x \ge 0$ lies in
`nevanlinnaStrip δ`. -/
lemma ball_ofReal_subset_nevanlinnaStrip {δ x : ℝ} (hx : 0 ≤ x) :
    Metric.ball (x : ℂ) δ ⊆ nevanlinnaStrip δ :=
  fun _ ht ↦ ⟨x, hx, by simpa [Metric.mem_ball, dist_eq_norm] using ht⟩

/-- The open disk $B(0, \delta)$ at the origin lies in `nevanlinnaStrip δ`. -/
lemma ball_subset_nevanlinnaStrip (δ : ℝ) : Metric.ball (0 : ℂ) δ ⊆ nevanlinnaStrip δ := by
  simpa using ball_ofReal_subset_nevanlinnaStrip (δ := δ) le_rfl

/-- When $\delta > 0$, the origin belongs to `nevanlinnaStrip δ`. -/
lemma zero_mem_nevanlinnaStrip {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ nevanlinnaStrip δ :=
  ⟨0, le_rfl, by simpa using hδ⟩

/-- Every nonnegative real $x \ge 0$ belongs to `nevanlinnaStrip δ` when $\delta > 0$. -/
lemma ofReal_mem_nevanlinnaStrip {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (x : ℂ) ∈ nevanlinnaStrip δ :=
  ⟨x, hx, by simpa using hδ⟩

/-- Monotonicity of `nevanlinnaStrip` in $\delta$. -/
lemma nevanlinnaStrip_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    nevanlinnaStrip δ₁ ⊆ nevanlinnaStrip δ₂ :=
  fun _ ⟨x, hx, ht⟩ ↦ ⟨x, hx, ht.trans_le h⟩

/-- `nevanlinnaStrip δ` is contained in the rectangular strip `borelStrip δ`. -/
theorem nevanlinnaStrip_subset_borelStrip (δ : ℝ) : nevanlinnaStrip δ ⊆ borelStrip δ := by
  rintro t ⟨x, hx, ht⟩
  have hre : |t.re - x| < δ := (Complex.abs_re_le_norm (t - (x : ℂ))).trans_lt ht
  have him : |t.im| < δ := by
    simpa using (Complex.abs_im_le_norm (t - (x : ℂ))).trans_lt ht
  rw [abs_lt] at hre
  exact ⟨by linarith, him⟩

/-- The half-width rectangular strip `borelStrip (δ / 2)` is contained in `nevanlinnaStrip δ`. -/
theorem borelStrip_half_subset_nevanlinnaStrip (δ : ℝ) :
    borelStrip (δ / 2) ⊆ nevanlinnaStrip δ := by
  intro t ht
  rw [mem_borelStrip_iff] at ht
  have hδ : 0 < δ := by linarith [abs_nonneg t.im, ht.2]
  rcases le_or_gt 0 t.re with hre | hre
  · refine ⟨t.re, hre, ?_⟩
    have hsub : t - (t.re : ℂ) = (t.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [ht.2]
  · refine ⟨0, le_rfl, ?_⟩
    have habs_re : |t.re| < δ / 2 := abs_lt.mpr ⟨ht.1, by linarith⟩
    calc ‖t - ((0 : ℝ) : ℂ)‖ = ‖t‖ := by simp
      _ ≤ |t.re| + |t.im| := Complex.norm_le_abs_re_add_abs_im t
      _ < δ / 2 + δ / 2 := add_lt_add habs_re ht.2
      _ = δ := add_halves δ

/-- If $t \in \mathrm{nevanlinnaStrip}\,\delta'$, then the closed disk
$\overline{B}(t, \delta - \delta')$ is contained in `nevanlinnaStrip δ`. -/
lemma closedBall_subset_nevanlinnaStrip_of_mem {δ' δ : ℝ} {t : ℂ}
    (ht : t ∈ nevanlinnaStrip δ') : Metric.closedBall t (δ - δ') ⊆ nevanlinnaStrip δ := by
  rcases ht with ⟨x, hx, htx⟩
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  refine ⟨x, hx, ?_⟩
  calc ‖u - (x : ℂ)‖ = ‖(u - t) + (t - (x : ℂ))‖ := by abel_nf
    _ ≤ ‖u - t‖ + ‖t - (x : ℂ)‖ := norm_add_le _ _
    _ < (δ - δ') + δ' := add_lt_add_of_le_of_lt hu htx
    _ = δ := sub_add_cancel δ δ'

private lemma norm_sub_max_re_zero_le (t : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖t - ((max t.re 0 : ℝ) : ℂ)‖ ≤ ‖t - (y : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  rcases le_or_gt 0 t.re with hre | hre
  · rw [max_eq_left hre, sub_self, zero_mul, zero_add]
    nlinarith [sq_nonneg (t.re - y)]
  · rw [max_eq_right hre.le, sub_zero]
    nlinarith

/-- Closest-point characterization of `nevanlinnaStrip δ`: a point $t \in \mathbb{C}$ lies in
`nevanlinnaStrip δ` if and only if its distance to $x_*(t) = \max(\mathrm{Re}\,t, 0)$ is strictly
less than $\delta$. -/
theorem mem_nevanlinnaStrip_iff_norm_sub_max_re_zero_lt {δ : ℝ} {t : ℂ} :
    t ∈ nevanlinnaStrip δ ↔ ‖t - ((max t.re 0 : ℝ) : ℂ)‖ < δ := by
  constructor
  · rintro ⟨y, hy, hty⟩
    exact (norm_sub_max_re_zero_le t hy).trans_lt hty
  · exact fun h ↦ ⟨max t.re 0, le_max_right _ _, h⟩

/-- Closest-point projection onto $[0, \infty)$: for every $t \in \mathrm{nevanlinnaStrip}\,\delta$,
$x = \max(\mathrm{Re}\,t, 0)$ satisfies $0 \le x \le \|t\|$ and $\|t - x\| < \delta$. -/
lemma max_re_zero_spec_of_mem_nevanlinnaStrip {δ : ℝ} {t : ℂ} (ht : t ∈ nevanlinnaStrip δ) :
    0 ≤ max t.re 0 ∧ max t.re 0 ≤ ‖t‖ ∧ ‖t - ((max t.re 0 : ℝ) : ℂ)‖ < δ :=
  ⟨le_max_right _ _, max_le ((le_abs_self _).trans (Complex.abs_re_le_norm t)) (norm_nonneg t),
    mem_nevanlinnaStrip_iff_norm_sub_max_re_zero_lt.mp ht⟩

end NevanlinnaStrip

/-! ### Nevanlinna–Sokal Remainder Predicate `HasNevanlinnaRemainder` -/

section NevanlinnaRemainder

/-- Uniform Gevrey-$1$ remainder condition on the tangent disk `laplaceHalfPlane R⁻¹`:
$R > 0$, $A \ge 0$, $\sigma > 0$, $f$ is holomorphic on `laplaceHalfPlane R⁻¹`, and
$\|f(z) - \sum_{k=0}^{N-1} a_k z^k\| \le A \sigma^N N! \|z\|^N$ for all $N \in \mathbb{N}$ and
$z \in \mathrm{laplaceHalfPlane}\,R^{-1}$. -/
def HasNevanlinnaRemainder (f : ℂ → ℂ) (a : ℕ → ℂ) (R A σ : ℝ) : Prop :=
  0 < R ∧ 0 ≤ A ∧ 0 < σ ∧ DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹) ∧
    ∀ (N : ℕ) (z : ℂ), z ∈ laplaceHalfPlane R⁻¹ →
      ‖f z - ∑ k ∈ Finset.range N, a k * z ^ k‖ ≤
        A * σ ^ N * (N.factorial : ℝ) * ‖z‖ ^ N

/-- Definitional unfolding of `HasNevanlinnaRemainder`. -/
lemma hasNevanlinnaRemainder_def :
    HasNevanlinnaRemainder = fun f a R A σ ↦
      0 < R ∧ 0 ≤ A ∧ 0 < σ ∧ DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹) ∧
        ∀ (N : ℕ) (z : ℂ), z ∈ laplaceHalfPlane R⁻¹ →
          ‖f z - ∑ k ∈ Finset.range N, a k * z ^ k‖ ≤
            A * σ ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by
  rfl

/-- Characterization of `HasNevanlinnaRemainder f a R A σ`. -/
@[simp, grind =]
lemma hasNevanlinnaRemainder_iff {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ} :
    HasNevanlinnaRemainder f a R A σ ↔
      0 < R ∧ 0 ≤ A ∧ 0 < σ ∧ DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹) ∧
        ∀ (N : ℕ) (z : ℂ), z ∈ laplaceHalfPlane R⁻¹ →
          ‖f z - ∑ k ∈ Finset.range N, a k * z ^ k‖ ≤
            A * σ ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by
  rfl

private lemma mem_laplaceHalfPlane_inv_of_mem_Ioo {R x : ℝ} (hx : x ∈ Ioo 0 R) :
    (x : ℂ) ∈ laplaceHalfPlane R⁻¹ := by
  refine ⟨Complex.ofReal_ne_zero.mpr hx.1.ne', ?_⟩
  rw [← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_strictAnti₀ hx.1 hx.2

/-- Sharp Gevrey-$1$ coefficient bound $\|a_N\| \le A \sigma^N N!$ implied by
`HasNevanlinnaRemainder f a R A σ`. -/
theorem HasNevanlinnaRemainder.norm_coeff_le {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (N : ℕ) :
    ‖a N‖ ≤ A * σ ^ N * (N.factorial : ℝ) := by
  rcases hf with ⟨hR, hA, hσ, _, hrem⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M : ℝ := A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  set x : ℝ := min (R / 2) (ε / M)
  have hx0 : 0 < x := lt_min (half_pos hR) (div_pos hε hM)
  have hxR : x < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hx_mem : (x : ℂ) ∈ laplaceHalfPlane R⁻¹ := mem_laplaceHalfPlane_inv_of_mem_Ioo ⟨hx0, hxR⟩
  have h1 := hrem N (x : ℂ) hx_mem
  have h2 := hrem (N + 1) (x : ℂ) hx_mem
  have hid : a N * (x : ℂ) ^ N =
      (f (x : ℂ) - ∑ k ∈ Finset.range N, a k * (x : ℂ) ^ k) -
        (f (x : ℂ) - ∑ k ∈ Finset.range (N + 1), a k * (x : ℂ) ^ k) := by
    rw [Finset.sum_range_succ]
    ring
  have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hprod : ‖a N‖ * x ^ N ≤
      (A * σ ^ N * (N.factorial : ℝ) + A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) * x) * x ^ N := by
    calc ‖a N‖ * x ^ N = ‖a N * (x : ℂ) ^ N‖ := by rw [norm_mul, norm_pow, hnorm_x]
      _ ≤ ‖f (x : ℂ) - ∑ k ∈ Finset.range N, a k * (x : ℂ) ^ k‖ +
            ‖f (x : ℂ) - ∑ k ∈ Finset.range (N + 1), a k * (x : ℂ) ^ k‖ := by
          rw [hid]; exact norm_sub_le _ _
      _ ≤ A * σ ^ N * (N.factorial : ℝ) * x ^ N +
            A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) * x ^ (N + 1) := by
          rw [hnorm_x] at h1 h2; exact add_le_add h1 h2
      _ = (A * σ ^ N * (N.factorial : ℝ) +
            A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) * x) * x ^ N := by ring
  have hle : ‖a N‖ ≤
      A * σ ^ N * (N.factorial : ℝ) + A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) * x :=
    le_of_mul_le_mul_right hprod (pow_pos hx0 N)
  have hxM : x * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  have hcoeff_nn : 0 ≤ A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) := by positivity
  nlinarith [show A * σ ^ (N + 1) * ((N + 1).factorial : ℝ) ≤ M - 1 by dsimp [M]; linarith]

/-- Under `HasNevanlinnaRemainder f a R A σ`, the formal Borel series converges to
`borelTransformℂ a t` at every point of the open disk $B(0, \sigma^{-1})$. -/
theorem HasNevanlinnaRemainder.hasSum_borelTransformℂ {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) σ⁻¹) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * a n) (borelTransformℂ a t) := by
  have hσ : 0 < σ := hf.2.2.1
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hq : σ * ‖t‖ < 1 := (mul_lt_mul_of_pos_left ht hσ).trans_eq (mul_inv_cancel₀ hσ.ne')
  have hsum : Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * a n) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hq).mul_left A)
      fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc (‖t‖ ^ n / (n.factorial : ℝ)) * ‖a n‖
        ≤ (‖t‖ ^ n / (n.factorial : ℝ)) * (A * σ ^ n * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.norm_coeff_le n) (by positivity)
      _ = A * (σ * ‖t‖) ^ n := by rw [mul_pow]; field_simp [hfac]
  exact hsum.hasSum

end NevanlinnaRemainder

/-! ### Euler Alternating Factorial Series and Boundary Sharpness -/

section EulerBoundarySharpness

private lemma one_add_ne_zero_of_mem_borelStrip_half {u : ℂ} (hu : u ∈ borelStrip (1 / 2 : ℝ)) :
    (1 : ℂ) + u ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [(mem_borelStrip_iff.mp hu).1]

private lemma borelLaplaceSumℂ_inv_one_add_pow (m : ℕ) {z : ℂ} (hz : z ∈ laplaceHalfPlane 0) :
    borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (m + 1)) z =
      1 - ((m + 1 : ℕ) : ℂ) * z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (m + 2)) z := by
  let P : ℂ → ℂ := fun w ↦ (1 + w)⁻¹ ^ (m + 1)
  let g : ℂ → ℂ := fun w ↦ P w - 1
  have hP_diff : DifferentiableOn ℂ P (borelStrip (1 / 2)) := fun u hu ↦
    (((differentiableAt_id.const_add (1 : ℂ)).inv
      (one_add_ne_zero_of_mem_borelStrip_half hu)).pow (m + 1)).differentiableWithinAt
  have hg_deriv : ∀ u ∈ borelStrip (1 / 2),
      deriv g u = -((m + 1 : ℕ) : ℂ) * (1 + u)⁻¹ ^ (m + 2) := fun u hu ↦ by
    have hd1 : HasDerivAt (fun w : ℂ ↦ (1 + w)⁻¹) (-(1 + u)⁻¹ ^ 2) u :=
      (((hasDerivAt_id u).const_add (1 : ℂ)).inv
        (one_add_ne_zero_of_mem_borelStrip_half hu)).congr_deriv (by dsimp; rw [inv_pow]; ring)
    have hdg : HasDerivAt g
        (((m + 1 : ℕ) : ℂ) * (1 + u)⁻¹ ^ m * (-(1 + u)⁻¹ ^ 2)) u :=
      (hd1.pow (m + 1)).sub_const 1
    rw [hdg.deriv]; ring
  have hP_le : ∀ ξ ≥ (0 : ℝ), ‖P (ξ : ℂ)‖ ≤ 1 * Real.exp (0 * ξ) := fun ξ hξ ↦ by
    have h1ξ : 1 ≤ ‖(1 : ℂ) + (ξ : ℂ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    rw [zero_mul, Real.exp_zero, mul_one]
    dsimp [P]
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1ξ)
  have hibp := integral_cexp_neg_mul_deriv_of_zero (g := g) (w := z⁻¹) (δ := 1 / 2)
    (M_g := 2) (M_g' := ((m + 1 : ℕ) : ℝ)) (σ := 0) (by norm_num) (hP_diff.sub_const 1)
    (by simp [g, P])
    (fun ξ hξ ↦ by
      calc ‖g (ξ : ℂ)‖ ≤ ‖P (ξ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 * Real.exp (0 * ξ) + 1 := add_le_add (hP_le ξ hξ) (by simp)
        _ = 2 * Real.exp (0 * ξ) := by simp [zero_mul]; norm_num)
    (fun ξ hξ ↦ by
      have h1ξ : 1 ≤ ‖(1 : ℂ) + (ξ : ℂ)‖ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      rw [hg_deriv (ξ : ℂ) (ofReal_mem_borelStrip (by norm_num) hξ), norm_mul, norm_neg,
        Complex.norm_natCast, norm_pow, norm_inv, zero_mul, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1ξ)))
    hz.2
  have hP_cont : ContinuousOn (fun ξ : ℝ ↦ P (ξ : ℂ)) (Ioi 0) :=
    hP_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun ξ hξ ↦
      ofReal_mem_borelStrip (by norm_num) hξ.le
  have hsub := borelLaplaceSumℂ_sub (B₁ := P) (B₂ := fun _ ↦ (1 : ℂ)) (M₁ := 1) (M₂ := 1) (σ := 0)
    (hP_cont.aestronglyMeasurable measurableSet_Ioi) (fun ξ hξ ↦ hP_le ξ hξ.le)
    continuous_const.aestronglyMeasurable (fun _ _ ↦ by simp) hz
  rw [borelLaplaceSumℂ_const 1 hz] at hsub
  have hRHS : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * g (ξ : ℂ)) =
      z * (borelLaplaceSumℂ P z - 1) := by
    have heq : (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * g (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * (P - fun _ : ℂ ↦ (1 : ℂ)) (ξ : ℂ) := by
      ext ξ; simp [g, div_eq_mul_inv, mul_comm]
    rw [heq, ← hsub, borelLaplaceSumℂ_apply]; field_simp [hz.1]
  have hLHS : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * deriv g (ξ : ℂ)) =
      -((m + 1 : ℕ) : ℂ) * z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (m + 2)) z := by
    have hset : EqOn (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * deriv g (ξ : ℂ))
        (fun ξ : ℝ ↦ -((m + 1 : ℕ) : ℂ) *
          (Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (m + 2))) (Ioi 0) := by
      intro ξ hξ; dsimp only
      rw [hg_deriv (ξ : ℂ) (ofReal_mem_borelStrip (by norm_num) hξ.le), div_eq_mul_inv]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hset, integral_const_mul, borelLaplaceSumℂ_apply]
    field_simp [hz.1]
  rw [hLHS, hRHS] at hibp
  have hcancel : borelLaplaceSumℂ P z - 1 =
      -((m + 1 : ℕ) : ℂ) * z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (m + 2)) z := by
    calc borelLaplaceSumℂ P z - 1 = z⁻¹ * (z * (borelLaplaceSumℂ P z - 1)) := by
          field_simp [hz.1]
      _ = -((m + 1 : ℕ) : ℂ) * z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (m + 2)) z :=
          hibp.symm
  dsimp only [P] at hcancel
  linear_combination hcancel

private lemma borelLaplaceSumℂ_euler_remainder_eq (N : ℕ) {z : ℂ} (hz : z ∈ laplaceHalfPlane 0) :
    borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹) z -
        ∑ k ∈ Finset.range N, ((-1 : ℂ) ^ k * (k.factorial : ℂ)) * z ^ k =
      (-1 : ℂ) ^ N * (N.factorial : ℂ) * z ^ N *
        borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (N + 1)) z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, borelLaplaceSumℂ_inv_one_add_pow N hz,
      Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ), pow_succ z]
    ring

/-- Euler's alternating factorial series $a_n = (-1)^n n!$ satisfies `HasNevanlinnaRemainder`
for `borelLaplaceSumℂ (fun w ↦ (1 + w)⁻¹)` on `laplaceHalfPlane R⁻¹` with $A = 2$ and $\sigma = 1$
for every $R > 0$. -/
theorem hasNevanlinnaRemainder_eulerSeries {R : ℝ} (hR : 0 < R) :
    HasNevanlinnaRemainder (borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹))
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ)) R 2 1 := by
  have hdiff0 : DifferentiableOn ℂ (borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹))
      (laplaceHalfPlane 0) :=
    isStripBorelRep_eulerSeries.differentiableOn_borelLaplaceSumℂ
  refine ⟨hR, by norm_num, zero_lt_one,
    hdiff0.mono (laplaceHalfPlane_mono (inv_pos.mpr hR).le), fun N z hz ↦ ?_⟩
  have hz0 : z ∈ laplaceHalfPlane 0 := laplaceHalfPlane_mono (inv_pos.mpr hR).le hz
  have hrem := borelLaplaceSumℂ_euler_remainder_eq N hz0
  rw [borelLaplaceSumℂ_inv_one_add_pow N hz0] at hrem
  have hz_int : z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (N + 2)) z =
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2) := by
    rw [borelLaplaceSumℂ_apply]; field_simp [hz.1]
  have hrem' : borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹) z -
        ∑ k ∈ Finset.range N, ((-1 : ℂ) ^ k * (k.factorial : ℂ)) * z ^ k =
      (-1 : ℂ) ^ N * z ^ N * ((N.factorial : ℂ) - (((N + 1).factorial : ℂ) *
        ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2))) := by
    rw [hrem]
    calc (-1 : ℂ) ^ N * (N.factorial : ℂ) * z ^ N *
            (1 - ((N + 1 : ℕ) : ℂ) * z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (N + 2)) z)
        = (-1 : ℂ) ^ N * z ^ N * ((N.factorial : ℂ) -
            ((N + 1 : ℕ) : ℂ) * (N.factorial : ℂ) *
              (z * borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹ ^ (N + 2)) z)) := by ring
      _ = (-1 : ℂ) ^ N * z ^ N * ((N.factorial : ℂ) - (((N + 1).factorial : ℂ) *
            ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2))) := by
          rw [hz_int, Nat.factorial_succ, Nat.cast_mul]
  rw [hrem', norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hint_le : ‖((N + 1).factorial : ℂ) *
        ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2)‖ ≤
      (N.factorial : ℝ) := by
    let g : ℝ → ℝ := fun ξ ↦ -(N.factorial : ℝ) * (1 + ξ)⁻¹ ^ (N + 1)
    let g' : ℝ → ℝ := fun ξ ↦ ((N + 1).factorial : ℝ) * (1 + ξ)⁻¹ ^ (N + 2)
    have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
      ((((continuousAt_const.add continuousAt_id).inv₀ (by simp)).pow (N + 1)).const_mul
        _).continuousWithinAt
    have hg_deriv : ∀ ξ ∈ Ioi (0 : ℝ), HasDerivAt g (g' ξ) ξ := by
      intro ξ (hξ : 0 < ξ)
      have h1ξ : 1 + ξ ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-(1 + ξ)⁻¹ ^ 2) ξ :=
        (((hasDerivAt_id ξ).const_add (1 : ℝ)).inv h1ξ).congr_deriv (by dsimp; rw [inv_pow]; ring)
      refine ((hd1.pow (N + 1)).const_mul (-(N.factorial : ℝ))).congr_deriv ?_
      dsimp [g']
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    have hg'_nn : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ g' ξ := fun ξ (hξ : 0 < ξ) ↦ by dsimp [g']; positivity
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      have hinv : Tendsto (fun ξ : ℝ ↦ (1 + ξ)⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      simpa [g] using (hinv.pow (N + 1)).const_mul (-(N.factorial : ℝ))
    have hg'_int : IntegrableOn g' (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg'_nn hg_tend
    have hg'_val : (∫ ξ in Ioi (0 : ℝ), g' ξ) = (N.factorial : ℝ) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg'_nn hg_tend]
      simp [g]
    rw [← integral_const_mul]
    calc ‖∫ ξ in Ioi (0 : ℝ),
            ((N + 1).factorial : ℂ) *
              (Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2))‖
        ≤ ∫ ξ in Ioi (0 : ℝ), g' ξ := by
          refine norm_integral_le_of_norm_le hg'_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
          have hre : (-((ξ : ℂ) / z)).re = -(z⁻¹).re * ξ := by
            rw [div_eq_mul_inv, neg_mul, Complex.neg_re, mul_comm (ξ : ℂ), Complex.re_mul_ofReal]
          have hexp_le : ‖Complex.exp (-((ξ : ℂ) / z))‖ ≤ 1 := by
            rw [Complex.norm_exp, hre]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hz0.2])
          rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow, norm_inv,
            ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (by positivity) hexp_le) (Nat.cast_nonneg _)).trans_eq
            (by dsimp [g'])
      _ = (N.factorial : ℝ) := hg'_val
  calc ‖z‖ ^ N *
        ‖(N.factorial : ℂ) - ((N + 1).factorial : ℂ) *
          ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * (1 + (ξ : ℂ))⁻¹ ^ (N + 2)‖
      ≤ ‖z‖ ^ N * ((N.factorial : ℝ) + (N.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_sub_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
    _ = 2 * 1 * (N.factorial : ℝ) * ‖z‖ ^ N := by ring

/-- **Boundary Sharpness Witness**: Euler's alternating factorial series $a_n = (-1)^n n!$ admits
a holomorphic Borel–Laplace sum satisfying `HasNevanlinnaRemainder` on `laplaceHalfPlane 1⁻¹` with
Gevrey parameter $\sigma = 1$, yet at the boundary point $t = 1$ ($\|t\| = \sigma^{-1} = 1$) its
formal Borel series $\sum_{n=0}^\infty \frac{1^n}{n!} a_n = \sum_{n=0}^\infty (-1)^n$ is not
summable. -/
theorem nevanlinnaSokal_euler_not_summable_boundary :
    HasNevanlinnaRemainder (borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹))
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ)) 1 2 1 ∧
    ¬ Summable (fun n : ℕ ↦
      ((1 : ℂ) ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
  refine ⟨hasNevanlinnaRemainder_eulerSeries one_pos, fun hsum ↦ ?_⟩
  have hterm : ∀ n : ℕ,
      ‖((1 : ℂ) ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))‖ = 1 := fun n ↦ by
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have heq : ((1 : ℂ) ^ n / (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ)) =
        (-1 : ℂ) ^ n := by
      rw [one_pow]; field_simp [hfac]
    rw [heq, norm_pow, norm_neg, norm_one, one_pow]
  have htend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hsum.tendsto_atTop_zero.norm).congr hterm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

end EulerBoundarySharpness

end Asymptotics
