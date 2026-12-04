module

public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit $C_c^2$ Radial Bump and Uniform Ball Survival Lower Bound

Constructs an explicit $C_c^2$ radial quintic Hermite cutoff `unitQuinticBump` using purely
one-dimensional calculus (`HasDerivAt` and the 1D mean value theorem), bounds its nonlocal
generator uniformly across all balls $B(x_0, r)$ with $0 < r \le 1$, and deduces the uniform
small-time ball survival lower bound `exists_uniform_ball_survival_lower` directly from the
variational identity `timeAvgKilled_variational_eq` and Green's identity
`half_dirichletForm_eq_neg_integral_nonlocalGenerator` (with zero reliance on whole-space upper
bounds).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. One-Dimensional $C^2$ Quintic Hermite Cutoff -/

section QuinticHermite

/-- Glue a piecewise-defined function $f : \mathbb{R} \to \mathbb{R}$ that is constant outside
$[a, b]$ and agrees with a smooth function $g$ on $[a, b]$ whose derivative vanishes at $a$ and $b$,
yielding `HasDerivAt f (f' x) x` everywhere on $\mathbb{R}$. -/
private lemma hasDerivAt_piecewise_Icc {a b cL cR : ℝ} (hab : a < b)
    {f f' g g' : ℝ → ℝ}
    (hf_left : ∀ x ≤ a, f x = cL) (hf'_left : ∀ x ≤ a, f' x = 0)
    (hf_right : ∀ x ≥ b, f x = cR) (hf'_right : ∀ x ≥ b, f' x = 0)
    (hf_mid : ∀ x ∈ Icc a b, f x = g x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, f' x = g' x)
    (hg'_a : g' a = 0) (hg'_b : g' b = 0) :
    ∀ x : ℝ, HasDerivAt f (f' x) x := by
  intro x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · rw [hf'_left x hlt.le]
    refine (hasDerivAt_const x cL).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ hf_left y (le_of_lt hy)
  · rw [hf'_left x le_rfl]
    have hL : HasDerivWithinAt f 0 (Iic x) x :=
      (hasDerivWithinAt_const x (Iic x) cL).congr (fun y hy ↦ hf_left y hy) (hf_left x le_rfl)
    have hR : HasDerivWithinAt f 0 (Icc x b) x := by
      have h1 : HasDerivWithinAt g 0 (Icc x b) x := by
        rw [← hg'_a]; exact (hg x ⟨le_rfl, hab.le⟩).hasDerivWithinAt
      exact h1.congr (fun y hy ↦ hf_mid y hy) (hf_mid x ⟨le_rfl, hab.le⟩)
    have hunion : HasDerivWithinAt f 0 (Iic x ∪ Icc x b) x := hL.union hR
    have heq : Iic x ∪ Icc x b = Iic b := by
      ext y; simp only [mem_union, mem_Iic, mem_Icc]
      constructor
      · rintro (hy | ⟨_, hy⟩)
        · exact hy.trans hab.le
        · exact hy
      · intro hy; rcases le_or_gt y x with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hy⟩
    rw [heq] at hunion
    exact hunion.hasDerivAt (Iic_mem_nhds hab)
  · rcases lt_trichotomy x b with hltb | rfl | hgtb
    · rw [hg' x ⟨hgt, hltb⟩]
      refine (hg x ⟨hgt.le, hltb.le⟩).congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (Ioo_mem_nhds hgt hltb) fun y hy ↦
        hf_mid y ⟨hy.1.le, hy.2.le⟩
    · rw [hf'_right x le_rfl]
      have hL : HasDerivWithinAt f 0 (Icc a x) x := by
        have h1 : HasDerivWithinAt g 0 (Icc a x) x := by
          rw [← hg'_b]; exact (hg x ⟨hab.le, le_rfl⟩).hasDerivWithinAt
        exact h1.congr (fun y hy ↦ hf_mid y hy) (hf_mid x ⟨hab.le, le_rfl⟩)
      have hR : HasDerivWithinAt f 0 (Ici x) x :=
        (hasDerivWithinAt_const x (Ici x) cR).congr (fun y hy ↦ hf_right y hy) (hf_right x le_rfl)
      have hunion : HasDerivWithinAt f 0 (Icc a x ∪ Ici x) x := hL.union hR
      have heq : Icc a x ∪ Ici x = Ici a := by
        ext y; simp only [mem_union, mem_Icc, mem_Ici]
        constructor
        · rintro (⟨hy, _⟩ | hy)
          · exact hy
          · exact hab.le.trans hy
        · intro hy; rcases le_or_gt y x with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr h.le
      rw [heq] at hunion
      exact hunion.hasDerivAt (Ici_mem_nhds hab)
    · rw [hf'_right x hgtb.le]
      refine (hasDerivAt_const x cR).congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (Ioi_mem_nhds hgtb) fun y hy ↦ hf_right y (le_of_lt hy)

/-- $C^2$ quintic Hermite step function equal to $1$ on $(-\infty, 0]$, $0$ on $[1, \infty)$, and
$1 - 10 s^3 + 15 s^4 - 6 s^5$ on $(0, 1)$. -/
noncomputable def hermiteQuintic (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s < 1 then 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 else 0

/-- First derivative of `hermiteQuintic`: $-30 s^2 (1 - s)^2$ on $(0, 1)$ and $0$ outside. -/
noncomputable def hermiteQuintic' (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then -30 * s ^ 2 * (1 - s) ^ 2 else 0

/-- Second derivative of `hermiteQuintic`: $-60 s (1 - s) (1 - 2s)$ on $(0, 1)$ and $0$ outside. -/
noncomputable def hermiteQuintic'' (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then -60 * s * (1 - s) * (1 - 2 * s) else 0

lemma hermiteQuintic_of_nonpos {s : ℝ} (hs : s ≤ 0) : hermiteQuintic s = 1 := by
  simp only [hermiteQuintic, hs, ↓reduceIte]

@[simp] lemma hermiteQuintic_zero : hermiteQuintic 0 = 1 :=
  hermiteQuintic_of_nonpos le_rfl

lemma hermiteQuintic_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteQuintic s = 0 := by
  dsimp only [hermiteQuintic]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

@[simp] lemma hermiteQuintic_one : hermiteQuintic 1 = 0 :=
  hermiteQuintic_of_one_le le_rfl

lemma hermiteQuintic_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hermiteQuintic s = 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
  dsimp only [hermiteQuintic]
  split_ifs with h0 h1
  · have hs0 : s = 0 := le_antisymm h0 hs.1
    subst hs0; norm_num
  · rfl
  · have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp h1)
    subst hs1; norm_num

lemma hermiteQuintic_nonneg (s : ℝ) : 0 ≤ hermiteQuintic s := by
  by_cases h0 : s ≤ 0
  · rw [hermiteQuintic_of_nonpos h0]; norm_num
  · by_cases h1 : s < 1
    · rw [hermiteQuintic_of_mem_Icc ⟨(not_le.mp h0).le, h1.le⟩]
      have hfac : 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 =
          (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by ring
      rw [hfac]
      exact mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith)
    · rw [hermiteQuintic_of_one_le (not_lt.mp h1)]

lemma hermiteQuintic_le_one (s : ℝ) : hermiteQuintic s ≤ 1 := by
  by_cases h0 : s ≤ 0
  · rw [hermiteQuintic_of_nonpos h0]
  · by_cases h1 : s < 1
    · rw [hermiteQuintic_of_mem_Icc ⟨(not_le.mp h0).le, h1.le⟩]
      have hfac : 1 - (1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5) =
          s ^ 3 * (6 * (s - 5 / 4) ^ 2 + 5 / 8) := by ring
      have hnn : 0 ≤ s ^ 3 * (6 * (s - 5 / 4) ^ 2 + 5 / 8) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
      linarith
    · rw [hermiteQuintic_of_one_le (not_lt.mp h1)]; norm_num

lemma hermiteQuintic'_eq_zero_of_notMem {s : ℝ} (hs : ¬ (0 < s ∧ s < 1)) :
    hermiteQuintic' s = 0 := by
  simp only [hermiteQuintic', hs, ↓reduceIte]

lemma hermiteQuintic''_eq_zero_of_notMem {s : ℝ} (hs : ¬ (0 < s ∧ s < 1)) :
    hermiteQuintic'' s = 0 := by
  simp only [hermiteQuintic'', hs, ↓reduceIte]

lemma hasDerivAt_hermiteQuintic (s : ℝ) : HasDerivAt hermiteQuintic (hermiteQuintic' s) s := by
  refine hasDerivAt_piecewise_Icc (a := 0) (b := 1) (cL := 1) (cR := 0) zero_lt_one
    (f := hermiteQuintic) (f' := hermiteQuintic')
    (g := fun t ↦ 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5)
    (g' := fun t ↦ -30 * t ^ 2 * (1 - t) ^ 2)
    (fun t ht ↦ hermiteQuintic_of_nonpos ht)
    (fun t ht ↦ hermiteQuintic'_eq_zero_of_notMem fun h ↦ by linarith [h.1])
    (fun t ht ↦ hermiteQuintic_of_one_le ht)
    (fun t ht ↦ hermiteQuintic'_eq_zero_of_notMem fun h ↦ by linarith [h.2])
    (fun t ht ↦ hermiteQuintic_of_mem_Icc ht)
    (fun t _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5)
          (0 - 10 * (3 * t ^ 2) + 15 * (4 * t ^ 3) - 6 * (5 * t ^ 4)) t := by
        refine ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 3 t).const_mul 10)).add
          ((hasDerivAt_pow 4 t).const_mul 15)).sub
          ((hasDerivAt_pow 5 t).const_mul 6)).congr_deriv ?_
        ring
      exact hd.congr_deriv (by ring))
    (fun t ht ↦ by simp only [hermiteQuintic', ht.1, ht.2, and_self, ↓reduceIte])
    (by ring) (by ring) s

lemma hasDerivAt_hermiteQuintic' (s : ℝ) : HasDerivAt hermiteQuintic' (hermiteQuintic'' s) s := by
  refine hasDerivAt_piecewise_Icc (a := 0) (b := 1) (cL := 0) (cR := 0) zero_lt_one
    (f := hermiteQuintic') (f' := hermiteQuintic'')
    (g := fun t ↦ -30 * t ^ 2 * (1 - t) ^ 2)
    (g' := fun t ↦ -60 * t * (1 - t) * (1 - 2 * t))
    (fun t ht ↦ hermiteQuintic'_eq_zero_of_notMem fun h ↦ by linarith [h.1])
    (fun t ht ↦ hermiteQuintic''_eq_zero_of_notMem fun h ↦ by linarith [h.1])
    (fun t ht ↦ hermiteQuintic'_eq_zero_of_notMem fun h ↦ by linarith [h.2])
    (fun t ht ↦ hermiteQuintic''_eq_zero_of_notMem fun h ↦ by linarith [h.2])
    (fun t ht ↦ by
      dsimp only [hermiteQuintic']
      split_ifs with h
      · rfl
      · by_cases h0 : t = 0
        · subst h0; ring
        · have h1 : t = 1 := by
            by_contra hne
            exact h ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hne⟩
          subst h1; ring)
    (fun t _ ↦ by
      have heq : (fun x : ℝ ↦ -30 * x ^ 2 * (1 - x) ^ 2) =
          fun x ↦ -30 * x ^ 2 + 60 * x ^ 3 - 30 * x ^ 4 := by ext x; ring
      rw [heq]
      have hd : HasDerivAt (fun x : ℝ ↦ -30 * x ^ 2 + 60 * x ^ 3 - 30 * x ^ 4)
          (-30 * (2 * t) + 60 * (3 * t ^ 2) - 30 * (4 * t ^ 3)) t := by
        refine ((((hasDerivAt_pow 2 t).const_mul (-30 : ℝ)).add
          ((hasDerivAt_pow 3 t).const_mul (60 : ℝ))).sub
          ((hasDerivAt_pow 4 t).const_mul (30 : ℝ))).congr_deriv ?_
        ring
      exact hd.congr_deriv (by ring))
    (fun t ht ↦ by simp only [hermiteQuintic'', ht.1, ht.2, and_self, ↓reduceIte])
    (by ring) (by ring) s

lemma abs_hermiteQuintic'_le (s : ℝ) : |hermiteQuintic' s| ≤ 2 := by
  dsimp only [hermiteQuintic']
  split_ifs with h
  · have hq : 0 ≤ s * (1 - s) := mul_nonneg h.1.le (by linarith [h.2])
    have hq_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s * (1 - s))]
  · norm_num

lemma abs_hermiteQuintic''_le (s : ℝ) : |hermiteQuintic'' s| ≤ 15 := by
  dsimp only [hermiteQuintic'']
  split_ifs with h
  · have hq : 0 ≤ s * (1 - s) := mul_nonneg h.1.le (by linarith [h.2])
    have hq_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hlin : |1 - 2 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
    have hfac : |-60 * s * (1 - s) * (1 - 2 * s)| = 60 * (s * (1 - s)) * |1 - 2 * s| := by
      have : -60 * s * (1 - s) * (1 - 2 * s) = -(60 * (s * (1 - s))) * (1 - 2 * s) := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    rw [hfac]
    nlinarith [abs_nonneg (1 - 2 * s)]
  · norm_num

end QuinticHermite

/-! ### 2. Explicit $C_c^2$ Radial Bump `unitQuinticBump` -/

section RadialBump

variable {d : ℕ}

/-- Explicit $C_c^2$ radial bump on `EuclideanSpace ℝ (Fin d)` equal to $1$ on $\overline{B}(x_0,
r/2)$ and supported inside $\overline{B}(x_0, \frac{3}{4} r) \subset B(x_0, r)$. -/
noncomputable def unitQuinticBump (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hermiteQuintic (4 * (‖x - x₀‖ ^ 2 / r ^ 2) - 1)

lemma unitQuinticBump_def (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unitQuinticBump x₀ r x = hermiteQuintic (4 * (‖x - x₀‖ ^ 2 / r ^ 2) - 1) := rfl

lemma unitQuinticBump_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitQuinticBump x₀ r x :=
  hermiteQuintic_nonneg _

lemma unitQuinticBump_le_one (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : unitQuinticBump x₀ r x ≤ 1 :=
  hermiteQuintic_le_one _

lemma abs_unitQuinticBump_le_one (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : |unitQuinticBump x₀ r x| ≤ 1 := by
  rw [abs_of_nonneg (unitQuinticBump_nonneg x₀ r x)]
  exact unitQuinticBump_le_one x₀ r x

lemma unitQuinticBump_eq_one_of_norm_le {x₀ x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : ‖x - x₀‖ ≤ r / 2) : unitQuinticBump x₀ r x = 1 := by
  refine hermiteQuintic_of_nonpos ?_
  have hsq : ‖x - x₀‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg (x - x₀)]
  have hdiv : ‖x - x₀‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]; linarith
  linarith

@[simp] lemma unitQuinticBump_self (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    unitQuinticBump x₀ r x₀ = 1 := by
  rw [unitQuinticBump_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, zero_sub]
  exact hermiteQuintic_of_nonpos (by norm_num)

lemma unitQuinticBump_eq_zero_of_le_norm {x₀ x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : (3 / 4 : ℝ) * r ≤ ‖x - x₀‖) : unitQuinticBump x₀ r x = 0 := by
  refine hermiteQuintic_of_one_le ?_
  have hsq : (9 / 16 : ℝ) * r ^ 2 ≤ ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
  have hdiv : 1 / 2 ≤ ‖x - x₀‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [sq_pos_of_pos hr]
  linarith

lemma hasCompactSupport_unitQuinticBump (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (unitQuinticBump x₀ r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ((3 / 4 : ℝ) * r))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  push Not at hlt
  exact hx (unitQuinticBump_eq_zero_of_le_norm hr hlt.le)

lemma tsupport_unitQuinticBump_subset_ball (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    tsupport (unitQuinticBump x₀ r) ⊆ Metric.ball x₀ r := by
  have hsub : Function.support (unitQuinticBump x₀ r) ⊆ Metric.closedBall x₀ ((3 / 4 : ℝ) * r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    push Not at hlt
    exact hx (unitQuinticBump_eq_zero_of_le_norm hr hlt.le)
  exact (closure_minimal hsub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))

/-- First- and second-order directional difference bounds for `unitQuinticBump x₀ r`, proved using
only one-dimensional calculus along the ray $t \mapsto x + t h$. -/
theorem unitQuinticBump_diff_bounds (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (x h : EuclideanSpace ℝ (Fin d)) :
    |unitQuinticBump x₀ r (x + h) - unitQuinticBump x₀ r x| ≤ (16 / r) * ‖h‖ ∧
      |unitQuinticBump x₀ r (x + h) + unitQuinticBump x₀ r (x - h) -
          2 * unitQuinticBump x₀ r x| ≤ (1952 / r ^ 2) * ‖h‖ ^ 2 := by
  let q : ℝ → ℝ := fun t ↦ 4 * (‖(x + t • h) - x₀‖ ^ 2 / r ^ 2) - 1
  let q' : ℝ → ℝ := fun t ↦ (8 / r ^ 2) * (⟪x - x₀, h⟫_ℝ + t * ‖h‖ ^ 2)
  let q'' : ℝ := (8 / r ^ 2) * ‖h‖ ^ 2
  have hq_poly : ∀ t : ℝ, q t =
      4 / r ^ 2 * (‖x - x₀‖ ^ 2 + 2 * t * ⟪x - x₀, h⟫_ℝ + t ^ 2 * ‖h‖ ^ 2) - 1 := fun t ↦ by
    dsimp only [q]
    have hnorm : ‖(x + t • h) - x₀‖ ^ 2 =
        ‖x - x₀‖ ^ 2 + 2 * t * ⟪x - x₀, h⟫_ℝ + t ^ 2 * ‖h‖ ^ 2 := by
      rw [show (x + t • h) - x₀ = (x - x₀) + t • h by abel,
        @norm_add_sq_real (EuclideanSpace ℝ (Fin d)), real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hnorm]; ring
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
    have hfn : q = fun s : ℝ ↦
        4 / r ^ 2 * (‖x - x₀‖ ^ 2 + 2 * s * ⟪x - x₀, h⟫_ℝ + s ^ 2 * ‖h‖ ^ 2) - 1 :=
      funext hq_poly
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦
        4 / r ^ 2 * (‖x - x₀‖ ^ 2 + 2 * s * ⟪x - x₀, h⟫_ℝ + s ^ 2 * ‖h‖ ^ 2) - 1)
        (4 / r ^ 2 * (0 + 2 * 1 * ⟪x - x₀, h⟫_ℝ + (2 * t) * ‖h‖ ^ 2) - 0) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪x - x₀, h⟫_ℝ) (2 * 1 * ⟪x - x₀, h⟫_ℝ) t :=
        ((hasDerivAt_id t).const_mul 2).mul_const ⟪x - x₀, h⟫_ℝ
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h‖ ^ 2) ((2 * t) * ‖h‖ ^ 2) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const (‖h‖ ^ 2)
      exact ((((hasDerivAt_const t (‖x - x₀‖ ^ 2)).add h1).add h2).const_mul (4 / r ^ 2)).sub
        (hasDerivAt_const t 1)
    exact hd.congr_deriv (by dsimp only [q']; ring)
  have hq'_deriv : ∀ t : ℝ, HasDerivAt q' q'' t := fun t ↦ by
    dsimp only [q', q'']
    have hd : HasDerivAt (fun s : ℝ ↦ (8 / r ^ 2) * (⟪x - x₀, h⟫_ℝ + s * ‖h‖ ^ 2))
        ((8 / r ^ 2) * (0 + 1 * ‖h‖ ^ 2)) t :=
      ((hasDerivAt_const t ⟪x - x₀, h⟫_ℝ).add ((hasDerivAt_id t).mul_const (‖h‖ ^ 2))).const_mul _
    exact hd.congr_deriv (by ring)
  have hq'_inner : ∀ t : ℝ, q' t = (8 / r ^ 2) * ⟪(x + t • h) - x₀, h⟫_ℝ := fun t ↦ by
    dsimp only [q']
    rw [show (x + t • h) - x₀ = (x - x₀) + t • h by abel, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  let φ : ℝ → ℝ := fun t ↦ unitQuinticBump x₀ r (x + t • h)
  let φ' : ℝ → ℝ := fun t ↦ hermiteQuintic' (q t) * q' t
  let φ'' : ℝ → ℝ := fun t ↦ hermiteQuintic'' (q t) * (q' t) ^ 2 + hermiteQuintic' (q t) * q''
  have hφ_eq : φ = fun t ↦ hermiteQuintic (q t) := rfl
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    rw [hφ_eq]
    exact (hasDerivAt_hermiteQuintic (q t)).comp t (hq_deriv t)
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hd := ((hasDerivAt_hermiteQuintic' (q t)).comp t (hq_deriv t)).mul (hq'_deriv t)
    exact hd.congr_deriv (by dsimp only [φ'', Function.comp_apply]; ring)
  -- Uniform bounds on `|φ' t|` and `|φ'' t|` for all `t : ℝ`.
  have hφ'_bound : ∀ t : ℝ, |φ' t| ≤ (16 / r) * ‖h‖ := fun t ↦ by
    dsimp only [φ']
    by_cases hmem : 0 < q t ∧ q t < 1
    · have hnorm_le : ‖(x + t • h) - x₀‖ ≤ r := by
        have hlt : 4 * (‖(x + t • h) - x₀‖ ^ 2 / r ^ 2) < 2 := by dsimp only [q] at hmem; linarith
        have hsq : ‖(x + t • h) - x₀‖ ^ 2 < r ^ 2 / 2 := by
          have := (div_lt_iff₀ (sq_pos_of_pos hr)).mp (show ‖(x + t • h) - x₀‖ ^ 2 / r ^ 2 < 1 / 2
            by linarith)
          linarith
        nlinarith [norm_nonneg ((x + t • h) - x₀), sq_pos_of_pos hr]
      have hq'_le : |q' t| ≤ (8 / r) * ‖h‖ := by
        rw [hq'_inner t, abs_mul, abs_of_nonneg (by positivity)]
        calc (8 / r ^ 2) * |⟪(x + t • h) - x₀, h⟫_ℝ|
            ≤ (8 / r ^ 2) * (‖(x + t • h) - x₀‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
          _ ≤ (8 / r ^ 2) * (r * ‖h‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg h))
                (by positivity)
          _ = (8 / r) * ‖h‖ := by field_simp [hr.ne']
      rw [abs_mul]
      calc |hermiteQuintic' (q t)| * |q' t|
          ≤ 2 * ((8 / r) * ‖h‖) :=
            mul_le_mul (abs_hermiteQuintic'_le (q t)) hq'_le (abs_nonneg _) (by norm_num)
        _ = (16 / r) * ‖h‖ := by ring
    · rw [hermiteQuintic'_eq_zero_of_notMem hmem, zero_mul, abs_zero]
      positivity
  have hφ''_bound : ∀ t : ℝ, |φ'' t| ≤ (976 / r ^ 2) * ‖h‖ ^ 2 := fun t ↦ by
    dsimp only [φ'']
    by_cases hmem : 0 < q t ∧ q t < 1
    · have hnorm_le : ‖(x + t • h) - x₀‖ ≤ r := by
        have hlt : 4 * (‖(x + t • h) - x₀‖ ^ 2 / r ^ 2) < 2 := by dsimp only [q] at hmem; linarith
        have hsq : ‖(x + t • h) - x₀‖ ^ 2 < r ^ 2 / 2 := by
          have := (div_lt_iff₀ (sq_pos_of_pos hr)).mp (show ‖(x + t • h) - x₀‖ ^ 2 / r ^ 2 < 1 / 2
            by linarith)
          linarith
        nlinarith [norm_nonneg ((x + t • h) - x₀), sq_pos_of_pos hr]
      have hq'_le : |q' t| ≤ (8 / r) * ‖h‖ := by
        rw [hq'_inner t, abs_mul, abs_of_nonneg (by positivity)]
        calc (8 / r ^ 2) * |⟪(x + t • h) - x₀, h⟫_ℝ|
            ≤ (8 / r ^ 2) * (‖(x + t • h) - x₀‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
          _ ≤ (8 / r ^ 2) * (r * ‖h‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg h))
                (by positivity)
          _ = (8 / r) * ‖h‖ := by field_simp [hr.ne']
      have hq'_sq : (q' t) ^ 2 ≤ (64 / r ^ 2) * ‖h‖ ^ 2 := by
        have h1 : |q' t| ^ 2 ≤ ((8 / r) * ‖h‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hq'_le 2
        rw [sq_abs] at h1
        exact h1.trans_eq (by ring)
      have ht1 : |hermiteQuintic'' (q t) * (q' t) ^ 2| ≤ (960 / r ^ 2) * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (q' t))]
        calc |hermiteQuintic'' (q t)| * (q' t) ^ 2
            ≤ 15 * ((64 / r ^ 2) * ‖h‖ ^ 2) :=
              mul_le_mul (abs_hermiteQuintic''_le (q t)) hq'_sq (sq_nonneg _) (by norm_num)
          _ = (960 / r ^ 2) * ‖h‖ ^ 2 := by ring
      have ht2 : |hermiteQuintic' (q t) * q''| ≤ (16 / r ^ 2) * ‖h‖ ^ 2 := by
        have hq''_nn : 0 ≤ q'' := by dsimp only [q'']; positivity
        rw [abs_mul, abs_of_nonneg hq''_nn]
        calc |hermiteQuintic' (q t)| * q''
            ≤ 2 * q'' := mul_le_mul_of_nonneg_right (abs_hermiteQuintic'_le (q t)) hq''_nn
          _ = (16 / r ^ 2) * ‖h‖ ^ 2 := by dsimp only [q'']; ring
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    · rw [hermiteQuintic''_eq_zero_of_notMem hmem, hermiteQuintic'_eq_zero_of_notMem hmem,
        zero_mul, zero_mul, add_zero, abs_zero]
      positivity
  -- Apply 1D MVT for the first difference and iterated 1D MVT for the second difference.
  constructor
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hφ'_bound t)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    have hφ1 : φ 1 = unitQuinticBump x₀ r (x + h) := by dsimp only [φ]; rw [one_smul]
    have hφ0 : φ 0 = unitQuinticBump x₀ r x := by dsimp only [φ]; rw [zero_smul, add_zero]
    rw [hφ1, hφ0, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  · let ψ : ℝ → ℝ := fun t ↦ φ t + φ (-t)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ' t - φ' (-t)) t := fun t ↦ by
      have hneg : HasDerivAt (fun s : ℝ ↦ φ (-s)) (φ' (-t) * (-1)) t :=
        (hφ_deriv (-t)).comp t (hasDerivAt_neg t)
      exact ((hφ_deriv t).add hneg).congr_deriv (by ring)
    have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t - φ' (-t)‖ ≤ (1952 / r ^ 2) * ‖h‖ ^ 2 := by
      intro t ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hφ'_deriv s).hasDerivWithinAt)
        (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hφ''_bound s)
        convex_univ (mem_univ (-t)) (mem_univ t)
      have hdist : ‖t - (-t)‖ ≤ 2 := by
        rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      calc ‖φ' t - φ' (-t)‖
          ≤ ((976 / r ^ 2) * ‖h‖ ^ 2) * ‖t - (-t)‖ := hmvt
        _ ≤ ((976 / r ^ 2) * ‖h‖ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = (1952 / r ^ 2) * ‖h‖ ^ 2 := by ring
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt)
      hψ'_bound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hψ1 : ψ 1 = unitQuinticBump x₀ r (x + h) + unitQuinticBump x₀ r (x - h) := by
      dsimp only [ψ, φ]; rw [one_smul, neg_one_smul, sub_eq_add_neg]
    have hψ0 : ψ 0 = 2 * unitQuinticBump x₀ r x := by
      dsimp only [ψ, φ]; rw [neg_zero, zero_smul, add_zero]; ring
    rw [hψ1, hψ0, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt2
    exact hmvt2

lemma lipschitzWith_unitQuinticBump (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (16 / r).toNNReal (unitQuinticBump x₀ r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hb := (unitQuinticBump_diff_bounds x₀ hr y (x - y)).1
  rwa [add_sub_cancel] at hb

end RadialBump

/-! ### 3. Uniform Nonlocal Generator Bound and Ball Survival Lower Bound -/

section UniformBallSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform generator bound on `unitQuinticBump x₀ r` for all $x_0 \in \mathbb{R}^d$ and
$r \in (0, 1]$: $|\mathcal{L} (\mathrm{unitQuinticBump}\, x_0\, r)(x)| \le C_0 r^{-\alpha}$
everywhere on $\mathbb{R}^d$, with $C_0$ independent of $x_0, r, x$. -/
theorem exists_unitQuinticBump_generator_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C₀ ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x| ≤ C₀ * r ^ (-α) := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, hC₂, Cρ, hCρ, Ctail, hCtail, hgen⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  set C₀ : ℝ := (1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) + (16 * L₄ * Cρ + 4 * L₃ * Ctail)
  have hC₀_nn : 0 ≤ C₀ := by
    have := hκ.L₃_pos.le
    have := hκ.L₄_pos.le
    positivity
  refine ⟨C₀, hC₀_nn, fun x₀ {r} hr hr1 x ↦ ?_⟩
  have hu_meas : Measurable (unitQuinticBump x₀ r) :=
    (lipschitzWith_unitQuinticBump x₀ hr).continuous.measurable
  have hbd := (hgen hu_meas zero_le_one (by positivity : 0 ≤ 16 / r)
    (by positivity : 0 ≤ 1952 / r ^ 2) hr hr1 (x := x)
    (fun y ↦ abs_unitQuinticBump_le_one x₀ r y)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).1)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).2)).2.2
  have hpow2 : (1952 / r ^ 2) * C₂ * r ^ (2 - α) = 1952 * C₂ * r ^ (-α) := by
    have hr2 : r ^ (2 : ℕ) = r ^ (2 : ℝ) := (Real.rpow_two r).symm
    have hsplit : r ^ (2 - α) = r ^ (2 : ℝ) * r ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hr]
    rw [hr2, hsplit]
    field_simp [(Real.rpow_pos_of_pos hr (2 : ℝ)).ne']
  have hpow1 : (16 / r) * L₄ * Cρ * r ^ (1 + ρ - α) ≤ 16 * L₄ * Cρ * r ^ (-α) := by
    have hsplit : r ^ (1 + ρ - α) = r * r ^ ρ * r ^ (-α) := by
      rw [show (1 : ℝ) + ρ - α = (1 + ρ) + (-α) by ring, Real.rpow_add hr, Real.rpow_add hr,
        Real.rpow_one]
    have hρ_pos : 0 < ρ := by linarith [hadm.alpha_pos, hκ.half_lt_rho]
    have hrρ_le : r ^ ρ ≤ 1 := Real.rpow_le_one hr.le hr1 hρ_pos.le
    rw [hsplit]
    have hsim : (16 / r) * L₄ * Cρ * (r * r ^ ρ * r ^ (-α)) =
        (16 * L₄ * Cρ * r ^ (-α)) * r ^ ρ := by field_simp [hr.ne']
    rw [hsim]
    have hnn : 0 ≤ 16 * L₄ * Cρ * r ^ (-α) := by
      have := hκ.L₄_pos.le
      have := (Real.rpow_pos_of_pos hr (-α)).le
      positivity
    exact (mul_le_mul_of_nonneg_left hrρ_le hnn).trans_eq (mul_one _)
  calc |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x|
      ≤ (1 / 2 : ℝ) * L₃ * ((1952 / r ^ 2) * C₂ * r ^ (2 - α) + 4 * 1 * Ctail * r ^ (-α)) +
          ((16 / r) * L₄ * Cρ * r ^ (1 + ρ - α) + 4 * 1 * L₃ * Ctail * r ^ (-α)) := hbd
    _ ≤ (1 / 2 : ℝ) * L₃ * (1952 * C₂ * r ^ (-α) + 4 * Ctail * r ^ (-α)) +
          (16 * L₄ * Cρ * r ^ (-α) + 4 * L₃ * Ctail * r ^ (-α)) := by
        rw [hpow2]
        linarith [hpow1]
    _ = C₀ * r ^ (-α) := by dsimp only [C₀]; ring

/-- Quantitative small-time ball survival lower bound for radii $r \in (0, 1]$: there exists
$C_0 \ge 0$ depending only on the jump kernel such that for every ball $B(x_0, r)$ with
$0 < r \le 1$, every $t > 0$, and every $x \in B(x_0, r)$,
$$\mathrm{unitQuinticBump}\,x_0\,r\,x - C_0 r^{-\alpha} t \le P_t^{B(x_0, r)} 1(x).$$ -/
theorem exists_ball_survivalProb_ge_unitQuinticBump_sub
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C₀ ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {t : ℝ}, 0 < t → ∀ x ∈ Metric.ball x₀ r,
        unitQuinticBump x₀ r x - C₀ * r ^ (-α) * t ≤
          survivalProb (pD (Metric.ball x₀ r)) (Metric.ball x₀ r) t x volume := by
  obtain ⟨C₀, hC₀_nn, hgen_bd⟩ := exists_unitQuinticBump_generator_bound hsys.admissible
  refine ⟨C₀, hC₀_nn, fun x₀ {r} hr hr1 {t} ht ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r
  let u : EuclideanSpace ℝ (Fin d) → ℝ := unitQuinticBump x₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_inward : HasLocalInwardTranslation B := hasLocalInwardTranslation_ball x₀ hr
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hB_open
  have hu_lip := lipschitzWith_unitQuinticBump x₀ hr
  have hu_supp := hasCompactSupport_unitQuinticBump x₀ hr
  have hu_B : tsupport u ⊆ B := tsupport_unitQuinticBump_subset_ball x₀ hr
  have hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
    hsys.admissible Set.univ hu_supp hu_lip
  have hu_Lp_mem := memLp_two_of_continuous_hasCompactSupport (D := B) hu_lip.continuous hu_supp
  let uLp : Lp ℝ 2 (volume.restrict B) := hu_Lp_mem.toLp u
  let S := killedSemigroup hsys hB_open
  let S₀ := S.toStronglyContinuousSemigroup
  let Pu : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y in B, pD B t x y * u y
  -- Step 1: Test `w = timeAvgKilled pD B 0 t φ` against `u` for nonnegative `φ ∈ C_c^{Lip}(B)`.
  have htest : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ B → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      ∫ x in B, (u x - C₀ * r ^ (-α) * t - Pu x) * φ x ≤ 0 := by
    intro K φ hφ_supp hφ_B hφ_lip hφ_nn
    have hφ_Lp_mem := memLp_two_of_continuous_hasCompactSupport (D := B) hφ_lip.continuous hφ_supp
    let φLp : Lp ℝ 2 (volume.restrict B) := hφ_Lp_mem.toLp φ
    let w : EuclideanSpace ℝ (Fin d) → ℝ := timeAvgKilled pD B 0 t φ
    have hφ_ae : φ =ᵐ[volume.restrict B] (φLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
      hφ_Lp_mem.coeFn_toLp.symm
    obtain ⟨hw_dom, hw_var⟩ := timeAvgKilled_variational_eq hsys hB_inward le_rfl ht.le
      φLp hφ_lip.continuous.measurable hφ_ae
    obtain ⟨hw_meas, hw_ae_boch⟩ := timeAvgKilled_ae_eq_bochner hsys hB_open le_rfl ht.le
      φLp hφ_lip.continuous.measurable hφ_ae
    -- Upper bound `φ ≤ M_φ` from compactness of `tsupport φ`, hence `w ∈ L¹(ℝᵈ)`.
    obtain ⟨Mφ, hMφ⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn
      hφ_lip.continuous.continuousOn
    set M : ℝ := max Mφ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hφ_le_M : ∀ z, φ z ≤ M := fun z ↦ by
      by_cases hz : z ∈ tsupport φ
      · exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMφ z hz)).trans
          (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz]; exact hM_nn
    have hw_nn : ∀ z, 0 ≤ w z := fun z ↦
      timeAvgKilled_nonneg hsys hB_open le_rfl (fun y _ ↦ hφ_nn y) z
    have hw_le_tM : ∀ z, w z ≤ t * M := fun z ↦ by
      simpa only [sub_zero] using
        timeAvgKilled_le_const hsys hB_open le_rfl ht.le hM_nn (fun y _ ↦ hφ_le_M y) z
    have hw_int : Integrable w volume := by
      have hdom : Integrable (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ t * M)) volume :=
        (integrable_indicator_iff hB_open.measurableSet).mpr (integrableOn_const hB_fin)
      refine hdom.mono' hw_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hw_nn z)]
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]; exact hw_le_tM z
      · rw [Set.indicator_of_notMem hz]; dsimp only [w]; rw [timeAvgKilled_of_notMem pD hz]
    -- Bound `∫ w ≤ t * ∫_B φ` via Bochner integral inner product against `1_B ∈ L²(B)`.
    have h1_Lp_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict B) := by
      rw [memLp_two_iff_integrable_sq aestronglyMeasurable_const]
      change IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) ^ 2) B volume
      exact integrableOn_const hB_fin
    let oneLp : Lp ℝ 2 (volume.restrict B) := h1_Lp_mem.toLp (fun _ ↦ (1 : ℝ))
    have hφ_int_B : IntegrableOn φ B volume :=
      (hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp).integrableOn
    have hw_int_le : ∫ z, w z ≤ t * ∫ z in B, φ z := by
      have hw_eq_B : ∫ z, w z = ∫ z in B, w z := by
        rw [← setIntegral_univ]
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          MeasurableSet.univ.nullMeasurableSet (subset_univ B)
          (ae_of_all _ fun z hz ↦ timeAvgKilled_of_notMem pD hz.2)
      rw [hw_eq_B]
      have hboch_int : IntegrableOn (fun s ↦ S₀.realOperator s φLp) (Ioc 0 t) volume :=
        (S₀.continuous_realOperator_apply φLp).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      let bLp : Lp ℝ 2 (volume.restrict B) := ∫ s in Ioc 0 t, S₀.realOperator s φLp
      have hint_eq_inner : ∫ z in B, w z = ⟪bLp, oneLp⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw_ae_boch, h1_Lp_mem.coeFn_toLp] with z hz1 hz2
        dsimp only [w] at *
        rw [hz1, hz2, RCLike.inner_apply, conj_trivial, one_mul]
      have hinner_boch : ⟪bLp, oneLp⟫_ℝ = ∫ s in Ioc 0 t, ⟪S₀.realOperator s φLp, oneLp⟫_ℝ := by
        have hcomm := (innerSL ℝ oneLp).integral_comp_comm hboch_int
        rw [real_inner_comm, ← innerSL_apply_apply ℝ oneLp bLp, ← hcomm]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only; rw [innerSL_apply_apply, real_inner_comm])
      have hinner_le : ∀ s ∈ Ioc (0 : ℝ) t, ⟪S₀.realOperator s φLp, oneLp⟫_ℝ ≤ ∫ z in B, φ z := by
        intro s hs
        have hs_nn : 0 < (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs.1.le]; exact hs.1
        rw [killedSemigroup_inner_comm hsys hB_open s φLp oneLp, real_inner_comm,
          killedSemigroup_realOperator,
          inner_kernelCLM_eq_integral hp hs_nn oneLp φLp,
          Real.coe_toNNReal s hs.1.le]
        have heq_s : (∫ x in B, (∫ y in B, pD B s x y * (oneLp : EuclideanSpace ℝ (Fin d) → ℝ) y) *
            (φLp : EuclideanSpace ℝ (Fin d) → ℝ) x) =
            ∫ x in B, survivalProb (pD B) B s x volume * φ x := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_ae] with x hx
          rw [← hx, survivalProb_apply]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [h1_Lp_mem.coeFn_toLp] with y hy
          rw [hy, mul_one]
        rw [heq_s]
        have hmeas_surv : Measurable (fun x ↦ survivalProb (pD B) B s x volume) := by
          have hdef : (fun x ↦ survivalProb (pD B) B s x volume) = fun x ↦ ∫ y in B, pD B s x y :=
            funext fun x ↦ survivalProb_apply _ _ _ _ _
          rw [hdef]
          have hj : Measurable (Function.uncurry (fun x y ↦ pD B s x y)) :=
            hp.measurable.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
          exact hj.stronglyMeasurable.integral_prod_right.measurable
        have hprod_int :
            IntegrableOn (fun x ↦ survivalProb (pD B) B s x volume * φ x) B volume := by
          refine hφ_int_B.mono' (hmeas_surv.mul hφ_lip.continuous.measurable).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          have hnn : 0 ≤ survivalProb (pD B) B s x volume := by
            rw [survivalProb_apply]
            exact setIntegral_nonneg hB_open.measurableSet fun y _ ↦ hp.nonneg hs.1 x y
          rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_nn x))]
          exact (mul_le_mul_of_nonneg_right (hp.survivalProb_le_one hs.1 x) (hφ_nn x)).trans_eq
            (one_mul _)
        exact setIntegral_mono_on hprod_int hφ_int_B hB_open.measurableSet fun x _ ↦
          (mul_le_mul_of_nonneg_right (hp.survivalProb_le_one hs.1 x) (hφ_nn x)).trans_eq
            (one_mul _)
      have hcont_inner : Continuous (fun s ↦ ⟪S₀.realOperator s φLp, oneLp⟫_ℝ) :=
        (S₀.continuous_realOperator_apply φLp).inner continuous_const
      rw [hint_eq_inner, hinner_boch]
      calc ∫ s in Ioc 0 t, ⟪S₀.realOperator s φLp, oneLp⟫_ℝ
          ≤ ∫ _s in Ioc (0 : ℝ) t, ∫ z in B, φ z :=
            setIntegral_mono_on (hcont_inner.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hinner_le
        _ = t * ∫ z in B, φ z := by
            rw [setIntegral_const, smul_eq_mul]
            simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ht.le]
    -- Apply variational identity and Green's identity.
    have hvar := hw_var hu_supp hu_B hu_lip
    have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hsys.admissible
      hu_dom hw_dom hw_int (S := Set.univ) (fun _ h ↦ absurd (mem_univ _) h)
      zero_le_one (by positivity : 0 ≤ 16 / r) (by positivity : 0 ≤ 1952 / r ^ 2) hr
      (fun y ↦ abs_unitQuinticBump_le_one x₀ r y)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).1)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).2)
    rw [nonlocalEuclideanDirichletForm_symm] at hvar
    have heq_forms : ⟪S₀.realOperator 0 φLp - S₀.realOperator t φLp, uLp⟫_ℝ =
        -∫ x : EuclideanSpace ℝ (Fin d), w x * nonlocalGenerator β α ψ κ u x :=
      hvar.symm.trans hgreen
    -- Evaluate the LHS inner product explicitly as `∫_B (u - P_t^B u) * φ`.
    have hLHS_eq : ⟪S₀.realOperator 0 φLp - S₀.realOperator t φLp, uLp⟫_ℝ =
        ∫ x in B, (u x - Pu x) * φ x := by
      have ht_nn : 0 < (t.toNNReal : ℝ) := by rw [Real.coe_toNNReal t ht.le]; exact ht
      have hterm2 : ⟪S₀.realOperator t φLp, uLp⟫_ℝ =
          ∫ x in B, (∫ y in B, pD B t x y * (uLp : EuclideanSpace ℝ (Fin d) → ℝ) y) *
            (φLp : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [killedSemigroup_inner_comm hsys hB_open t φLp uLp, real_inner_comm,
          killedSemigroup_realOperator,
          inner_kernelCLM_eq_integral hp ht_nn uLp φLp,
          Real.coe_toNNReal t ht.le]
      rw [S₀.realOperator_zero_apply, inner_sub_left, hterm2]
      have h1 : ⟪φLp, uLp⟫_ℝ = ∫ x in B, u x * φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae, hu_Lp_mem.coeFn_toLp] with x hxφ hxu
        rw [← hxφ, hxu, RCLike.inner_apply, conj_trivial]
      have h2 : (∫ x in B, (∫ y in B, pD B t x y * (uLp : EuclideanSpace ℝ (Fin d) → ℝ) y) *
          (φLp : EuclideanSpace ℝ (Fin d) → ℝ) x) = ∫ x in B, Pu x * φ x := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae] with x hxφ
        rw [← hxφ]
        dsimp only [Pu]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hu_Lp_mem.coeFn_toLp] with y hyu
        rw [hyu]
      rw [h1, h2]
      have hint_uφ : IntegrableOn (fun x ↦ u x * φ x) B volume := by
        refine hφ_int_B.mono' (hu_lip.continuous.measurable.mul
          hφ_lip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x)]
        exact (mul_le_mul_of_nonneg_right (abs_unitQuinticBump_le_one x₀ r x) (hφ_nn x)).trans_eq
          (one_mul _)
      have hint_Puφ : IntegrableOn (fun x ↦ Pu x * φ x) B volume := by
        have hmeas_Pu : Measurable Pu := by
          have hj : Measurable (Function.uncurry (fun x y ↦ pD B t x y * u y)) :=
            (hp.measurable.comp (measurable_const.prodMk
              (measurable_fst.prodMk measurable_snd))).mul
              (hu_lip.continuous.measurable.comp measurable_snd)
          exact hj.stronglyMeasurable.integral_prod_right.measurable
        refine hφ_int_B.mono' (hmeas_Pu.mul hφ_lip.continuous.measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        have hPu_nn : 0 ≤ Pu x :=
          setIntegral_nonneg hB_open.measurableSet fun y _ ↦
            mul_nonneg (hp.nonneg ht x y) (unitQuinticBump_nonneg x₀ r y)
        have hPu_le1 : Pu x ≤ 1 := by
          have hi : IntegrableOn (fun y ↦ pD B t x y * u y) B volume :=
            (hp.integrableOn ht x).mono'
              (((hp.integrableOn ht x).1).mul hu_lip.continuous.measurable.aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht x y)
                  (unitQuinticBump_nonneg x₀ r y))]
                exact (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
                  (hp.nonneg ht x y)).trans_eq (mul_one _))
          have hle : Pu x ≤ ∫ y in B, pD B t x y :=
            setIntegral_mono_on hi (hp.integrableOn ht x) hB_open.measurableSet fun y _ ↦
              (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
                (hp.nonneg ht x y)).trans_eq (mul_one _)
          exact hle.trans (by simpa [survivalProb_apply] using hp.survivalProb_le_one ht x)
        rw [Real.norm_of_nonneg (mul_nonneg hPu_nn (hφ_nn x))]
        exact (mul_le_mul_of_nonneg_right hPu_le1 (hφ_nn x)).trans_eq (one_mul _)
      rw [← integral_sub hint_uφ hint_Puφ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    -- Bound the RHS `-∫ w * ℒ u ≤ (C₀ * r ^ (-α)) * ∫ w ≤ C₀ * r ^ (-α) * t * ∫_B φ`.
    have hgen_meas : Measurable (nonlocalGenerator β α ψ κ u) := by
      have hψ := hsys.admissible.hasTemperingProfile
      obtain ⟨_, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp
        hsys.admissible.hasEllipticHolderJumpCoeff
      have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
          stableLikeRadialProfile β d α ψ ‖h‖) :=
        (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
      have hκ_diag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
        hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
      have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ h : EuclideanSpace ℝ (Fin d),
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) := by
        have hj : Measurable (Function.uncurry (fun x h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖)) :=
          (((hu_lip.continuous.measurable.comp (measurable_fst.add measurable_snd)).add
            (hu_lip.continuous.measurable.comp (measurable_fst.sub measurable_snd))).sub
            (measurable_const.mul (hu_lip.continuous.measurable.comp measurable_fst))).mul
            (hj_meas.comp measurable_snd)
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ h : EuclideanSpace ℝ (Fin d),
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖) := by
        have hκ_xh : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            κ q.1 (q.1 + q.2)) :=
          hκ.measurable_uncurry.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
        have hj : Measurable (Function.uncurry (fun x h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖)) :=
          (((hu_lip.continuous.measurable.comp (measurable_fst.add measurable_snd)).sub
            (hu_lip.continuous.measurable.comp measurable_fst)).mul
            (hκ_xh.sub (hκ_diag.comp measurable_fst))).mul (hj_meas.comp measurable_snd)
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      have hdef : nonlocalGenerator β α ψ κ u = fun x ↦
          (1 / 2 : ℝ) * κ x x * (∫ h, (u (x + h) + u (x - h) - 2 * u x) *
            stableLikeRadialProfile β d α ψ ‖h‖) +
          ∫ h, (u (x + h) - u x) * (κ x (x + h) - κ x x) *
            stableLikeRadialProfile β d α ψ ‖h‖ := funext fun x ↦ nonlocalGenerator_def _ _ _ _ _ x
      rw [hdef]
      exact ((measurable_const.mul hκ_diag).mul h1).add h2
    have hRHS_le : -∫ x : EuclideanSpace ℝ (Fin d), w x * nonlocalGenerator β α ψ κ u x ≤
        C₀ * r ^ (-α) * t * ∫ z in B, φ z := by
      have hwL_int : Integrable (fun x ↦ -(w x * nonlocalGenerator β α ψ κ u x)) volume := by
        refine (hw_int.const_mul (C₀ * r ^ (-α))).mono'
          (hw_meas.mul hgen_meas).neg.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hw_nn x)]
        exact (mul_le_mul_of_nonneg_left (hgen_bd x₀ hr hr1 x) (hw_nn x)).trans_eq (mul_comm _ _)
      rw [← integral_neg]
      calc ∫ x, -(w x * nonlocalGenerator β α ψ κ u x)
          ≤ ∫ x, (C₀ * r ^ (-α)) * w x :=
            integral_mono hwL_int (hw_int.const_mul (C₀ * r ^ (-α))) fun x ↦ by
              have h1 : -(w x * nonlocalGenerator β α ψ κ u x) ≤
                  w x * |nonlocalGenerator β α ψ κ u x| := by
                have hneg := neg_le_abs (nonlocalGenerator β α ψ κ u x)
                nlinarith [hw_nn x]
              exact h1.trans ((mul_le_mul_of_nonneg_left (hgen_bd x₀ hr hr1 x) (hw_nn x)).trans_eq
                (mul_comm _ _))
        _ = (C₀ * r ^ (-α)) * ∫ x, w x := integral_const_mul _ _
        _ ≤ (C₀ * r ^ (-α)) * (t * ∫ z in B, φ z) :=
            mul_le_mul_of_nonneg_left hw_int_le
              (mul_nonneg hC₀_nn (Real.rpow_pos_of_pos hr (-α)).le)
        _ = C₀ * r ^ (-α) * t * ∫ z in B, φ z := by ring
    have hmain : ∫ x in B, (u x - Pu x) * φ x ≤ C₀ * r ^ (-α) * t * ∫ z in B, φ z := by
      rw [← hLHS_eq, heq_forms]; exact hRHS_le
    have hint1 : IntegrableOn (fun x ↦ (u x - Pu x) * φ x) B volume := by
      have hmeas_Pu : Measurable Pu := by
        have hj : Measurable (Function.uncurry (fun x y ↦ pD B t x y * u y)) :=
          (hp.measurable.comp (measurable_const.prodMk
            (measurable_fst.prodMk measurable_snd))).mul
            (hu_lip.continuous.measurable.comp measurable_snd)
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      refine (hφ_int_B.const_mul 2).mono'
        ((hu_lip.continuous.measurable.sub hmeas_Pu).mul
          hφ_lip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      have hPu_nn : 0 ≤ Pu x :=
        setIntegral_nonneg hB_open.measurableSet fun y _ ↦
          mul_nonneg (hp.nonneg ht x y) (unitQuinticBump_nonneg x₀ r y)
      have hPu_le1 : Pu x ≤ 1 := by
        have hi : IntegrableOn (fun y ↦ pD B t x y * u y) B volume :=
          (hp.integrableOn ht x).mono'
            (((hp.integrableOn ht x).1).mul hu_lip.continuous.measurable.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht x y)
                (unitQuinticBump_nonneg x₀ r y))]
              exact (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
                (hp.nonneg ht x y)).trans_eq (mul_one _))
        exact (setIntegral_mono_on hi (hp.integrableOn ht x) hB_open.measurableSet fun y _ ↦
          (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
            (hp.nonneg ht x y)).trans_eq (mul_one _)).trans
          (by simpa [survivalProb_apply] using hp.survivalProb_le_one ht x)
      have hdiff : |u x - Pu x| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [unitQuinticBump_nonneg x₀ r x, unitQuinticBump_le_one x₀ r x]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x)]
      exact mul_le_mul_of_nonneg_right hdiff (hφ_nn x)
    have hsub : ∫ x in B, (u x - C₀ * r ^ (-α) * t - Pu x) * φ x =
        (∫ x in B, (u x - Pu x) * φ x) - C₀ * r ^ (-α) * t * ∫ z in B, φ z := by
      rw [← integral_const_mul, ← integral_sub hint1 (hφ_int_B.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    linarith
  -- Step 2: Upgrade from weak nonpositivity against `C_c^{Lip}(B)` to pointwise on `B` via
  -- continuity of `g(x) = u(x) - C₀ r^{-α} t - P_t^B u(x)`.
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - C₀ * r ^ (-α) * t - Pu x
  have hg_cont : ContinuousOn g B :=
    (hu_lip.continuous.continuousOn.sub continuousOn_const).sub
      (continuousOn_killed_integral_cc hsys hB_open ht hu_lip.continuous hu_supp hu_B)
  have hg_le : ∀ x ∈ B, g x ≤ 0 := by
    intro x hx
    by_contra hpos
    push Not at hpos
    have hcont_at : ContinuousAt g x := hg_cont.continuousAt (hB_open.mem_nhds hx)
    have hnhds : {z | g x / 2 < g z} ∩ B ∈ nhds x :=
      inter_mem (hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos))) (hB_open.mem_nhds hx)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := unitQuinticBump x ε
    have hφ_supp := hasCompactSupport_unitQuinticBump x hε_pos
    have hφ_lip := lipschitzWith_unitQuinticBump x hε_pos
    have hφ_B : tsupport φ ⊆ B :=
      (tsupport_unitQuinticBump_subset_ball x hε_pos).trans (hε_sub.trans inter_subset_right)
    have hφ_nn : ∀ z, 0 ≤ φ z := unitQuinticBump_nonneg x ε
    have hle0 := htest hφ_supp hφ_B hφ_lip hφ_nn
    have hgφ_nn : ∀ z ∈ B, 0 ≤ g z * φ z := fun z _ ↦ by
      by_cases hz : z ∈ Metric.ball x ε
      · have hgz : g x / 2 < g z := (hε_sub hz).1
        exact mul_nonneg (by linarith) (hφ_nn z)
      · have hz_not : z ∉ tsupport φ :=
          fun hm ↦ hz (tsupport_unitQuinticBump_subset_ball x hε_pos hm)
        rw [image_eq_zero_of_notMem_tsupport hz_not, mul_zero]
    have hgφ_int : IntegrableOn (fun z ↦ g z * φ z) B volume := by
      have hK_cont : ContinuousOn (fun z ↦ g z * φ z) (tsupport φ) :=
        (hg_cont.mono hφ_B).mul hφ_lip.continuous.continuousOn
      obtain ⟨Mg, hMg⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hK_cont
      have hdom : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ max Mg 0) B volume :=
        integrableOn_const hB_fin
      have hmeas_g : Measurable g := by
        have hj : Measurable (Function.uncurry (fun a b ↦ pD B t a b * u b)) :=
          (hp.measurable.comp (measurable_const.prodMk
            (measurable_fst.prodMk measurable_snd))).mul
            (hu_lip.continuous.measurable.comp measurable_snd)
        exact (hu_lip.continuous.measurable.sub measurable_const).sub
          hj.stronglyMeasurable.integral_prod_right.measurable
      refine hdom.mono' (hmeas_g.mul hφ_lip.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ tsupport φ
      · exact (hMg z hz).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]; exact le_max_right _ _
    have hball_sub : Metric.ball x (ε / 2) ⊆ B :=
      (Metric.ball_subset_ball (half_lt_self hε_pos).le).trans (hε_sub.trans inter_subset_right)
    have hpos_int : 0 < ∫ z in B, g z * φ z := by
      have hvol_pos : 0 < (volume (Metric.ball x (ε / 2))).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x (half_pos hε_pos)).ne'
          measure_ball_lt_top.ne
      have hlow : (g x / 2) * (volume (Metric.ball x (ε / 2))).toReal ≤
          ∫ z in Metric.ball x (ε / 2), g z * φ z := by
        have h1 : (g x / 2) * (volume (Metric.ball x (ε / 2))).toReal =
            ∫ _z in Metric.ball x (ε / 2), g x / 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        rw [h1]
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hgφ_int.mono_set hball_sub) Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
        have hze : z ∈ Metric.ball x ε := Metric.ball_subset_ball (half_lt_self hε_pos).le hz
        have hφ1 : φ z = 1 := unitQuinticBump_eq_one_of_norm_le hε_pos
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz.le)
        rw [hφ1, mul_one]
        exact (hε_sub hze).1.le
      have hmono : ∫ z in Metric.ball x (ε / 2), g z * φ z ≤ ∫ z in B, g z * φ z :=
        setIntegral_mono_set hgφ_int
          ((ae_restrict_iff' hB_open.measurableSet).mpr (ae_of_all _ hgφ_nn))
          (Eventually.of_forall hball_sub)
      exact (mul_pos (half_pos hpos) hvol_pos).trans_le (hlow.trans hmono)
    linarith
  -- Step 3: `Pu x ≤ survivalProb (pD B) B t x volume` since `u ≤ 1`.
  intro x hx
  have h1 : u x - C₀ * r ^ (-α) * t ≤ Pu x := sub_nonpos.mp (hg_le x hx)
  have hPu_le : Pu x ≤ survivalProb (pD B) B t x volume := by
    rw [survivalProb_apply]
    have hi : IntegrableOn (fun y ↦ pD B t x y * u y) B volume :=
      (hp.integrableOn ht x).mono'
        (((hp.integrableOn ht x).1).mul hu_lip.continuous.measurable.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht x y) (unitQuinticBump_nonneg x₀ r y))]
          exact (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
            (hp.nonneg ht x y)).trans_eq (mul_one _))
    exact setIntegral_mono_on hi (hp.integrableOn ht x) hB_open.measurableSet fun y _ ↦
      (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y) (hp.nonneg ht x y)).trans_eq
        (mul_one _)
  exact h1.trans hPu_le

/-- **Uniform small-time ball survival lower bound**: there exists $c_0 > 0$ depending only on the
admissible jump kernel such that for EVERY center $x_0 \in \mathbb{R}^d$, EVERY radius $r > 0$,
every $t \in (0, c_0 (\min(r, 1))^\alpha]$, and every $x \in B(x_0, r / 2)$,
$$\frac{1}{2} \le P_t^{B(x_0, r)} 1(x).$$ -/
theorem exists_uniform_ball_survival_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c₀ > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {t : ℝ}, t ∈ Ioc 0 (c₀ * (min r 1) ^ α) →
        ∀ x ∈ Metric.ball x₀ (r / 2),
          (1 / 2 : ℝ) ≤ survivalProb (pD (Metric.ball x₀ r)) (Metric.ball x₀ r) t x volume := by
  obtain ⟨C₀, hC₀_nn, hsurv⟩ := exists_ball_survivalProb_ge_unitQuinticBump_sub hsys
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  set c₁ : ℝ := (2 * max C₀ 1)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
  set c₀ : ℝ := c₁ * (1 / 2 : ℝ) ^ α
  have hc₀_pos : 0 < c₀ := mul_pos hc₁_pos (Real.rpow_pos_of_pos (by norm_num) α)
  refine ⟨c₀, hc₀_pos, fun x₀ {r} hr {t} ht x hx ↦ ?_⟩
  set r' : ℝ := min (r / 2) 1
  have hr'_pos : 0 < r' := lt_min (half_pos hr) zero_lt_one
  have hr'_le1 : r' ≤ 1 := min_le_right _ _
  have hhalf_le : (1 / 2 : ℝ) * min r 1 ≤ r' := by
    refine le_min ?_ ?_
    · linarith [min_le_left r 1]
    · linarith [min_le_right r 1]
  have hball_sub : Metric.ball x r' ⊆ Metric.ball x₀ r := by
    intro y hy
    rw [Metric.mem_ball] at hy hx ⊢
    have hr'_le : r' ≤ r / 2 := min_le_left _ _
    exact (dist_triangle y x x₀).trans_lt (by linarith)
  have ht_le : t ≤ c₁ * r' ^ α := by
    have hpow : (1 / 2 : ℝ) ^ α * (min r 1) ^ α ≤ r' ^ α := by
      rw [← Real.mul_rpow (by norm_num) (lt_min hr zero_lt_one).le]
      exact Real.rpow_le_rpow (by positivity) hhalf_le hα_pos.le
    calc t ≤ c₀ * (min r 1) ^ α := ht.2
      _ = c₁ * ((1 / 2 : ℝ) ^ α * (min r 1) ^ α) := by dsimp only [c₀]; ring
      _ ≤ c₁ * r' ^ α := mul_le_mul_of_nonneg_left hpow hc₁_pos.le
  have h1 := hsurv x hr'_pos hr'_le1 ht.1 x (Metric.mem_ball_self hr'_pos)
  have hu1 : unitQuinticBump x r' x = 1 :=
    unitQuinticBump_eq_one_of_norm_le hr'_pos (by rw [sub_self, norm_zero]; positivity)
  rw [hu1] at h1
  have herr : C₀ * r' ^ (-α) * t ≤ 1 / 2 := by
    have hcancel : r' ^ (-α) * r' ^ α = 1 := by
      rw [← Real.rpow_add hr'_pos, neg_add_cancel, Real.rpow_zero]
    calc C₀ * r' ^ (-α) * t
        ≤ C₀ * r' ^ (-α) * (c₁ * r' ^ α) :=
          mul_le_mul_of_nonneg_left ht_le (mul_nonneg hC₀_nn (Real.rpow_pos_of_pos hr'_pos _).le)
      _ = C₀ * c₁ * (r' ^ (-α) * r' ^ α) := by ring
      _ = C₀ * c₁ := by rw [hcancel, mul_one]
      _ ≤ max C₀ 1 * (2 * max C₀ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hc₁_pos.le
      _ = 1 / 2 := by
          have hpos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
          field_simp [hpos.ne']
  have hmono : survivalProb (pD (Metric.ball x r')) (Metric.ball x r') t x volume ≤
      survivalProb (pD (Metric.ball x₀ r)) (Metric.ball x₀ r) t x volume :=
    hsys.killedFamily.isKilledSubMarkovFamily.survivalProb_mono_domain
      (Set.mem_ofPred.mpr Metric.isOpen_ball) (Set.mem_ofPred.mpr Metric.isOpen_ball)
      hball_sub ht.1 x
  linarith

end UniformBallSurvival

end ProbabilityTheory
