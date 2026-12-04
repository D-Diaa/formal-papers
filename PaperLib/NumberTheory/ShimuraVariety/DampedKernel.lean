module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rapid-Decay Smooth Kernels, Damped Singular Monomials, and Arithmetic Progression Shifts

This module develops smooth rapidly decaying kernels on $(0, \infty)$, flat-damped singular
monomials and square-root damped singular kernels regularized at $x = \pm 1$, and affine arithmetic
progression shifts on $\mathbb{R}$, together with concrete positive and negative witnesses on
nontrivial real normed spaces.

## Main declarations

- `ProgressionPoisson.IsRapidDecaySmoothOnIoi`: predicate characterizing functions
  $H : \mathbb{R} \to E$ into a real normed space that are $C^\infty$ on $(0, \infty)$ and whose
  iterated derivatives $H^{(j)}$ decay faster than $y^{-N}$ on $[1, \infty)$, with
  `ProgressionPoisson.isRapidDecaySmoothOnIoi_iff`,
  `ProgressionPoisson.isRapidDecaySmoothOnIoi_zero`,
  `ProgressionPoisson.isRapidDecaySmoothOnIoi_exp_neg`,
  `ProgressionPoisson.not_isRapidDecaySmoothOnIoi_const_one`,
  `ProgressionPoisson.exists_isRapidDecaySmoothOnIoi`, and
  `ProgressionPoisson.exists_not_isRapidDecaySmoothOnIoi`.
- `ProgressionPoisson.dampedSingularMonomial`, `ProgressionPoisson.dampedSqrtKernel`: flat-damped
  singular monomial $D_{m, p, c, \alpha}(H)$ and square-root damped singular kernel $K_c(H)$
  vanishing at $|x| = 1$, with `ProgressionPoisson.dampedSqrtKernel_eq_dampedSingularMonomial` and
  evenness `ProgressionPoisson.dampedSqrtKernel_neg`.
- `ProgressionPoisson.progressionShift`: affine arithmetic progression shift
  $\Phi_{a, M}(t) = \Phi(a + M t)$, with `ProgressionPoisson.progressionShift_def`,
  `ProgressionPoisson.progressionShift_apply`, `ProgressionPoisson.progressionShift_zero_left`,
  `ProgressionPoisson.progressionShift_zero_right`, `ProgressionPoisson.progressionShift_one_right`,
  `ProgressionPoisson.progressionShift_zero_one`, and `ProgressionPoisson.progressionShift_comp`.
-/

@[expose] public section

namespace ProgressionPoisson

section RapidDecayAndDampedKernels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function $H : \mathbb{R} \to E$ into a real normed vector space $E$ is smooth and rapidly
decaying on $(0, \infty)$ if $H$ is $C^\infty$ at every $y > 0$ and every iterated derivative
$H^{(j)}$ ($j \in \mathbb{N}$) decays faster than $y^{-N}$ on $[1, \infty)$ for every
$N \in \mathbb{N}$. -/
def IsRapidDecaySmoothOnIoi (H : ℝ → E) : Prop :=
  (∀ y : ℝ, 0 < y → ContDiffAt ℝ (⊤ : ℕ∞) H y) ∧
    ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖iteratedDeriv j H y‖ ≤ C * y ^ (-(↑N : ℝ))

/-- Definitional characterization of `ProgressionPoisson.IsRapidDecaySmoothOnIoi`. -/
@[simp, grind =]
lemma isRapidDecaySmoothOnIoi_iff (H : ℝ → E) :
    IsRapidDecaySmoothOnIoi H ↔
      (∀ y : ℝ, 0 < y → ContDiffAt ℝ (⊤ : ℕ∞) H y) ∧
        ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
          ‖iteratedDeriv j H y‖ ≤ C * y ^ (-(↑N : ℝ)) :=
  Iff.rfl

/-- The identically zero function $0 : \mathbb{R} \to E$ satisfies
`ProgressionPoisson.IsRapidDecaySmoothOnIoi`. -/
lemma isRapidDecaySmoothOnIoi_zero :
    IsRapidDecaySmoothOnIoi (0 : ℝ → E) := by
  refine ⟨fun y _ ↦ contDiffAt_const, fun j N ↦ ⟨1, one_pos, fun y hy ↦ ?_⟩⟩
  rw [Pi.zero_def, iteratedDeriv_const]
  have hpos : 0 ≤ (1 : ℝ) * y ^ (-(↑N : ℝ)) := by
    positivity [zero_le_one.trans hy]
  split_ifs <;> simpa using hpos

/-- The negative exponential function $y \mapsto e^{-y}$ on $\mathbb{R}$ is smooth and rapidly
decaying on $(0, \infty)$. -/
theorem isRapidDecaySmoothOnIoi_exp_neg :
    IsRapidDecaySmoothOnIoi (fun y : ℝ ↦ Real.exp (-y)) := by
  refine ⟨fun y _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt, fun j N ↦ ?_⟩
  refine ⟨(N.factorial : ℝ), Nat.cast_pos.mpr (Nat.factorial_pos N), fun y hy ↦ ?_⟩
  have hiter : iteratedDeriv j (fun x : ℝ ↦ Real.exp (-x)) =
      fun x : ℝ ↦ (-1 : ℝ) ^ j * Real.exp (-x) := by
    induction j with
    | zero =>
      ext x
      simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      have hd : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-z))
          ((-1 : ℝ) ^ (k + 1) * Real.exp (-x)) x := by
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul ((-1 : ℝ) ^ k)
      exact hd.deriv
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [hiter, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg
    (Real.exp_pos (-y)).le, Real.rpow_neg hy0.le, Real.rpow_natCast, ← div_eq_mul_inv]
  have hpow := Real.pow_div_factorial_le_exp y hy0.le N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hpow
  rw [le_div_iff₀ (pow_pos hy0 N), Real.exp_neg]
  calc (Real.exp y)⁻¹ * y ^ N =
      y ^ N / Real.exp y := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ (N.factorial : ℝ) := (div_le_iff₀ (Real.exp_pos y)).mpr (by linarith)

/-- The constant function $1 : \mathbb{R} \to \mathbb{R}$ does not satisfy
`ProgressionPoisson.IsRapidDecaySmoothOnIoi`. -/
theorem not_isRapidDecaySmoothOnIoi_const_one :
    ¬ IsRapidDecaySmoothOnIoi (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  rcases h.2 0 1 with ⟨C, hC_pos, hC⟩
  let y : ℝ := max 1 (C + 1)
  have hy1 : 1 ≤ y := le_max_left 1 (C + 1)
  have hyC : C + 1 ≤ y := le_max_right 1 (C + 1)
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hbound := hC y hy1
  rw [iteratedDeriv_zero, norm_one, Nat.cast_one, Real.rpow_neg hy_pos.le, Real.rpow_one,
    ← div_eq_mul_inv, le_div_iff₀ hy_pos, one_mul] at hbound
  linarith

/-- Non-vacuity witness: on any nontrivial real normed space $E$, there exists a function
$H : \mathbb{R} \to E$ with $H(1) \ne 0$ satisfying
`ProgressionPoisson.IsRapidDecaySmoothOnIoi`. -/
theorem exists_isRapidDecaySmoothOnIoi [Nontrivial E] :
    ∃ H : ℝ → E, H 1 ≠ 0 ∧ IsRapidDecaySmoothOnIoi H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun y ↦ Real.exp (-y) • v, smul_ne_zero (Real.exp_pos (-1)).ne' hv, ?_⟩
  have hexp := isRapidDecaySmoothOnIoi_exp_neg
  refine ⟨fun y hy ↦ (hexp.1 y hy).smul contDiffAt_const, fun j N ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hexp.2 j N
  refine ⟨C * (‖v‖ + 1), mul_pos hC_pos (by positivity), fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hy0 : 0 ≤ y ^ (-(↑N : ℝ)) := Real.rpow_nonneg hy_pos.le _
  have hcd : ContDiffAt ℝ (j : ℕ∞) (fun x : ℝ ↦ Real.exp (-x)) y :=
    (hexp.1 y hy_pos).of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_smul_const hcd, norm_smul]
  calc ‖iteratedDeriv j (fun x : ℝ ↦ Real.exp (-x)) y‖ * ‖v‖
      ≤ (C * y ^ (-(↑N : ℝ))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg v)
    _ ≤ (C * y ^ (-(↑N : ℝ))) * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hC_pos.le hy0)
    _ = C * (‖v‖ + 1) * y ^ (-(↑N : ℝ)) := by ring

/-- Non-tautology witness: on any nontrivial real normed space $E$, there exists a constant nonzero
function $H : \mathbb{R} \to E$ violating `ProgressionPoisson.IsRapidDecaySmoothOnIoi`. -/
theorem exists_not_isRapidDecaySmoothOnIoi [Nontrivial E] :
    ∃ H : ℝ → E, ¬ IsRapidDecaySmoothOnIoi H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, fun h ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rcases h.2 0 1 with ⟨C, hC_pos, hC⟩
  let y : ℝ := max 1 (C / ‖v‖ + 1)
  have hy1 : 1 ≤ y := le_max_left 1 _
  have hyC : C / ‖v‖ + 1 ≤ y := le_max_right 1 _
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hbound := hC y hy1
  rw [iteratedDeriv_zero, Nat.cast_one, Real.rpow_neg hy_pos.le, Real.rpow_one,
    ← div_eq_mul_inv, le_div_iff₀ hy_pos] at hbound
  have hmul : C + ‖v‖ ≤ ‖v‖ * y := by
    have := mul_le_mul_of_nonneg_left hyC hv_pos.le
    rwa [mul_add, mul_div_cancel₀ _ hv_pos.ne', mul_one] at this
  linarith

/-- For $m \in \mathbb{N}$, $p, c, \alpha \in \mathbb{R}$, and $H : \mathbb{R} \to E$, the
flat-damped singular monomial $D_{m, p, c, \alpha}(H) : \mathbb{R} \to E$ equals
$(x^m |x^2 - 1|^p) \cdot H(c |x^2 - 1|^{-\alpha})$ when $|x| \ne 1$ and $0$ when $|x| = 1$. -/
noncomputable def dampedSingularMonomial (m : ℕ) (p c α : ℝ) (H : ℝ → E) (x : ℝ) : E :=
  if |x| = 1 then 0 else (x ^ m * |x ^ 2 - 1| ^ p) • H (c * |x ^ 2 - 1| ^ (-α))

/-- Definitional unfolding of `ProgressionPoisson.dampedSingularMonomial`. -/
lemma dampedSingularMonomial_def (m : ℕ) (p c α : ℝ) (H : ℝ → E) :
    dampedSingularMonomial m p c α H = fun x ↦
      if |x| = 1 then 0 else (x ^ m * |x ^ 2 - 1| ^ p) • H (c * |x ^ 2 - 1| ^ (-α)) :=
  rfl

/-- At any singular point $x \in \mathbb{R}$ with $|x| = 1$,
`ProgressionPoisson.dampedSingularMonomial` vanishes at $x$. -/
lemma dampedSingularMonomial_of_abs_eq_one (m : ℕ) (p c α : ℝ) (H : ℝ → E) {x : ℝ}
    (hx : |x| = 1) :
    dampedSingularMonomial m p c α H x = 0 := by
  simp [dampedSingularMonomial_def, hx]

/-- At $x = 1$, `ProgressionPoisson.dampedSingularMonomial` vanishes. -/
@[simp]
lemma dampedSingularMonomial_one (m : ℕ) (p c α : ℝ) (H : ℝ → E) :
    dampedSingularMonomial m p c α H 1 = 0 :=
  dampedSingularMonomial_of_abs_eq_one m p c α H abs_one

/-- At $x = -1$, `ProgressionPoisson.dampedSingularMonomial` vanishes. -/
@[simp]
lemma dampedSingularMonomial_neg_one (m : ℕ) (p c α : ℝ) (H : ℝ → E) :
    dampedSingularMonomial m p c α H (-1) = 0 :=
  dampedSingularMonomial_of_abs_eq_one m p c α H (by simp)

/-- Off $|x| = 1$, `ProgressionPoisson.dampedSingularMonomial` at $x$ evaluates to
$(x^m |x^2 - 1|^p) \cdot H(c |x^2 - 1|^{-\alpha})$. -/
@[simp]
lemma dampedSingularMonomial_of_abs_ne_one (m : ℕ) (p c α : ℝ) (H : ℝ → E) {x : ℝ}
    (hx : |x| ≠ 1) :
    dampedSingularMonomial m p c α H x =
      (x ^ m * |x ^ 2 - 1| ^ p) • H (c * |x ^ 2 - 1| ^ (-α)) := by
  simp [dampedSingularMonomial_def, hx]

/-- The square-root damped singular kernel $K_c(H)(x) = \sqrt{|x^2 - 1|} \cdot H(c / |x^2 - 1|)$
for $|x| \ne 1$ and $0$ for $|x| = 1$. -/
noncomputable def dampedSqrtKernel (c : ℝ) (H : ℝ → E) (x : ℝ) : E :=
  if |x| = 1 then 0 else Real.sqrt |x ^ 2 - 1| • H (c / |x ^ 2 - 1|)

/-- Definitional unfolding of `ProgressionPoisson.dampedSqrtKernel`. -/
lemma dampedSqrtKernel_def (c : ℝ) (H : ℝ → E) :
    dampedSqrtKernel c H = fun x ↦
      if |x| = 1 then 0 else Real.sqrt |x ^ 2 - 1| • H (c / |x ^ 2 - 1|) :=
  rfl

/-- At any point $x \in \mathbb{R}$ with $|x| = 1$, `ProgressionPoisson.dampedSqrtKernel` vanishes
at $x$. -/
lemma dampedSqrtKernel_of_abs_eq_one (c : ℝ) (H : ℝ → E) {x : ℝ} (hx : |x| = 1) :
    dampedSqrtKernel c H x = 0 := by
  simp [dampedSqrtKernel_def, hx]

/-- At $x = 1$, `ProgressionPoisson.dampedSqrtKernel` vanishes. -/
@[simp]
lemma dampedSqrtKernel_one (c : ℝ) (H : ℝ → E) :
    dampedSqrtKernel c H 1 = 0 :=
  dampedSqrtKernel_of_abs_eq_one c H abs_one

/-- At $x = -1$, `ProgressionPoisson.dampedSqrtKernel` vanishes. -/
@[simp]
lemma dampedSqrtKernel_neg_one (c : ℝ) (H : ℝ → E) :
    dampedSqrtKernel c H (-1) = 0 :=
  dampedSqrtKernel_of_abs_eq_one c H (by simp)

/-- Off $|x| = 1$, `ProgressionPoisson.dampedSqrtKernel` at $x$ evaluates to
$\sqrt{|x^2 - 1|} \cdot H(c / |x^2 - 1|)$. -/
@[simp]
lemma dampedSqrtKernel_of_abs_ne_one (c : ℝ) (H : ℝ → E) {x : ℝ} (hx : |x| ≠ 1) :
    dampedSqrtKernel c H x = Real.sqrt |x ^ 2 - 1| • H (c / |x ^ 2 - 1|) := by
  simp [dampedSqrtKernel_def, hx]

/-- For every $c \in \mathbb{R}$, $H : \mathbb{R} \to E$, and $x \in \mathbb{R}$, the square-root
damped kernel `ProgressionPoisson.dampedSqrtKernel` at $(c, H, x)$ equals
`ProgressionPoisson.dampedSingularMonomial` at $(0, 1/2, c, 1, H, x)$. -/
theorem dampedSqrtKernel_eq_dampedSingularMonomial (c : ℝ) (H : ℝ → E) (x : ℝ) :
    dampedSqrtKernel c H x = dampedSingularMonomial 0 (1 / 2) c 1 H x := by
  by_cases hx : |x| = 1
  · rw [dampedSqrtKernel_of_abs_eq_one c H hx,
      dampedSingularMonomial_of_abs_eq_one 0 (1 / 2) c 1 H hx]
  · simp [hx, Real.sqrt_eq_rpow, Real.rpow_neg_one, div_eq_mul_inv]

/-- Evenness of `ProgressionPoisson.dampedSqrtKernel`: $K_c(H)(-x) = K_c(H)(x)$ for every
$x \in \mathbb{R}$. -/
lemma dampedSqrtKernel_neg (c : ℝ) (H : ℝ → E) (x : ℝ) :
    dampedSqrtKernel c H (-x) = dampedSqrtKernel c H x := by
  simp [dampedSqrtKernel_def]

end RapidDecayAndDampedKernels

section ProgressionShift

variable {α : Type*}

/-- Given a function $\Phi : \mathbb{R} \to \alpha$, a residue shift $a \in \mathbb{R}$, and a
progression modulus $M \in \mathbb{R}$, the progression-shifted function is
$\Phi_{a, M}(t) = \Phi(a + M t)$. -/
def progressionShift (Φ : ℝ → α) (a M t : ℝ) : α :=
  Φ (a + M * t)

/-- Definitional unfolding of `ProgressionPoisson.progressionShift`. -/
lemma progressionShift_def (Φ : ℝ → α) (a M : ℝ) :
    progressionShift Φ a M = fun t ↦ Φ (a + M * t) :=
  rfl

/-- Pointwise evaluation of `ProgressionPoisson.progressionShift` as $\Phi(a + M t)$. -/
@[simp, grind =]
lemma progressionShift_apply (Φ : ℝ → α) (a M t : ℝ) :
    progressionShift Φ a M t = Φ (a + M * t) :=
  rfl

/-- With zero residue shift $a = 0$, `ProgressionPoisson.progressionShift` scales the argument by
$M$. -/
lemma progressionShift_zero_left (Φ : ℝ → α) (M t : ℝ) :
    progressionShift Φ 0 M t = Φ (M * t) := by
  simp

/-- For any function $\Phi : \mathbb{R} \to \alpha$ and residue shift $a \in \mathbb{R}$, setting
the progression modulus to $M = 0$ in `ProgressionPoisson.progressionShift` yields the constant
value $\Phi(a)$ at every $t \in \mathbb{R}$. -/
lemma progressionShift_zero_right (Φ : ℝ → α) (a t : ℝ) :
    progressionShift Φ a 0 t = Φ a := by
  simp

/-- With unit progression modulus $M = 1$, `ProgressionPoisson.progressionShift` translates the
argument by $a$. -/
lemma progressionShift_one_right (Φ : ℝ → α) (a t : ℝ) :
    progressionShift Φ a 1 t = Φ (a + t) := by
  simp

/-- For any function $\Phi : \mathbb{R} \to \alpha$, setting the residue shift to $a = 0$ and the
progression modulus to $M = 1$ in `ProgressionPoisson.progressionShift` recovers $\Phi(t)$ at every
$t \in \mathbb{R}$. -/
lemma progressionShift_zero_one (Φ : ℝ → α) (t : ℝ) :
    progressionShift Φ 0 1 t = Φ t := by
  simp

/-- Iterating `ProgressionPoisson.progressionShift` composes the affine progression parameters as
$(a + M b, M N)$. -/
lemma progressionShift_comp (Φ : ℝ → α) (a M b N : ℝ) :
    progressionShift (progressionShift Φ a M) b N =
      progressionShift Φ (a + M * b) (M * N) := by
  ext t
  simp [add_assoc, mul_add, mul_assoc]

end ProgressionShift

end ProgressionPoisson
