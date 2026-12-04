module

public import PaperLib.Analysis.ConservationLaw.NonlocalScalar

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Clamped and Smoothly Cut-Off Velocities for Scalar Conservation Laws

This module provides two interval-preserving velocity modification constructions on $\mathbb{R}$
used to localize monotonicity and $W^{3,\infty}_{\mathrm{loc}}$ regularity of velocity functions
$V : \mathbb{R} \to \mathbb{R}$ from a compact interval $[a, b]$ to all of $\mathbb{R}$:

1. **Clamped velocity** `ConservationLaw.clampVelocity`: $\xi \mapsto V(\max(a, \min(b, \xi)))$,
   which agrees with $V$ on $[a, b]$, takes values in $V([a, b])$, and extends monotonicity,
   uniform bounds, and Lipschitz estimates globally while preserving continuity.
2. **Smooth compactly supported cutoff** `ConservationLaw.smoothVelocityCutoff`: multiplying $V$
   by a smooth bump function equal to $1$ on a neighborhood of $[a, b]$, which agrees with $V$
   together with all derivatives on $[a, b]$ and maps $W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$
   into the global space $W^{3,\infty}(\mathbb{R})$ (`ConservationLaw.MemW3InftyGlobal`).

All proofs rely solely on standard Lean axioms.

## Main declarations

* `ConservationLaw.clampVelocity`: clamped velocity $\xi \mapsto V(\max(a, \min(b, \xi)))$.
* `ConservationLaw.clampVelocity_eq_of_mem`, `ConservationLaw.clampVelocity_mem_image`,
  `ConservationLaw.antitone_clampVelocity`, `ConservationLaw.abs_clampVelocity_sub_le`,
  `ConservationLaw.continuous_clampVelocity`, `ConservationLaw.abs_clampVelocity_le`:
  agreement, range, monotonicity, Lipschitz, continuity, and uniform bound properties of
  `clampVelocity`.
* `ConservationLaw.MemW3InftyGlobal`: global $W^{3,\infty}(\mathbb{R})$ regularity predicate
  (twice continuously differentiable with globally bounded $V, V', V''$ and globally Lipschitz
  $V''$).
* `ConservationLaw.smoothVelocityCutoff`: smooth compactly supported velocity cutoff equal to $V$
  in a neighborhood of $[a, b]$.
* `ConservationLaw.smoothVelocityCutoff_eq_on`,
  `ConservationLaw.deriv_smoothVelocityCutoff_eq_on`,
  `ConservationLaw.deriv2_smoothVelocityCutoff_eq_on`,
  `ConservationLaw.smoothVelocityCutoff_memW3InftyGlobal`: local agreement up to second
  derivatives on $[a, b]$ and global $W^{3,\infty}(\mathbb{R})$ regularity.
-/

public section

noncomputable section

namespace ConservationLaw

open Set Filter Topology

/-! ### Clamped velocity -/

/-- Clamping a velocity function $V : \mathbb{R} \to \mathbb{R}$ to the interval $[a, b]$ via
$\xi \mapsto V(\max(a, \min(b, \xi)))$. -/
def clampVelocity (V : ℝ → ℝ) (a b ξ : ℝ) : ℝ :=
  V (max a (min b ξ))

/-- Unfolding formula for `clampVelocity` as a function. -/
theorem clampVelocity_def (V : ℝ → ℝ) (a b : ℝ) :
    clampVelocity V a b = fun ξ ↦ V (max a (min b ξ)) := by rfl

/-- Evaluation formula for `clampVelocity`. -/
@[simp, grind =]
theorem clampVelocity_apply (V : ℝ → ℝ) (a b ξ : ℝ) :
    clampVelocity V a b ξ = V (max a (min b ξ)) := by rfl

/-- The clamping projection $\xi \mapsto \max(a, \min(b, \xi))$ is $1$-Lipschitz. -/
private theorem abs_clamp_sub_le (a b ξ₁ ξ₂ : ℝ) :
    |max a (min b ξ₁) - max a (min b ξ₂)| ≤ |ξ₁ - ξ₂| := by
  have hmin : |min b ξ₁ - min b ξ₂| ≤ |ξ₁ - ξ₂| := by
    rw [abs_le]
    rcases le_total b ξ₁ with h1 | h1 <;> rcases le_total b ξ₂ with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (ξ₁ - ξ₂), neg_abs_le (ξ₁ - ξ₂)]
  have hmax : |max a (min b ξ₁) - max a (min b ξ₂)| ≤ |min b ξ₁ - min b ξ₂| := by
    rw [abs_le]
    rcases le_total a (min b ξ₁) with h1 | h1 <;> rcases le_total a (min b ξ₂) with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;>
      constructor <;>
      linarith [le_abs_self (min b ξ₁ - min b ξ₂), neg_abs_le (min b ξ₁ - min b ξ₂)]
  exact hmax.trans hmin

/-- `clampVelocity V a b` agrees with `V` on $[a, b]$. -/
theorem clampVelocity_eq_of_mem {V : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    clampVelocity V a b ξ = V ξ := by
  rw [clampVelocity_apply, min_eq_right hξ.2, max_eq_right hξ.1]

/-- For $a \le b$, every value of `clampVelocity V a b` lies in $V([a, b])$. -/
theorem clampVelocity_mem_image {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    clampVelocity V a b ξ ∈ V '' Icc a b :=
  ⟨max a (min b ξ), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, rfl⟩

/-- If $V$ is differentiable on $\mathbb{R}$ and $V' \le 0$ on $[a, b]$, then
`clampVelocity V a b` is globally antitone. -/
theorem antitone_clampVelocity {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : Differentiable ℝ V) (hV' : ∀ ξ ∈ Icc a b, deriv V ξ ≤ 0) :
    Antitone (clampVelocity V a b) := by
  have hanti : AntitoneOn V (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hV.continuous.continuousOn hV.differentiableOn
      fun x hx ↦ hV' x (interior_subset hx)
  intro ξ₁ ξ₂ hξ
  exact hanti ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    (max_le_max_left a (min_le_min_left b hξ))

/-- If $V$ is differentiable on $\mathbb{R}$ and $|V'| \le B_1$ on $[a, b]$ with $B_1 \ge 0$,
then `clampVelocity V a b` is globally $B_1$-Lipschitz. -/
theorem abs_clampVelocity_sub_le {V : ℝ → ℝ} {a b B₁ : ℝ} (hab : a ≤ b)
    (hV : Differentiable ℝ V) (hB₁ : 0 ≤ B₁) (hV' : ∀ ξ ∈ Icc a b, |deriv V ξ| ≤ B₁)
    (ξ₁ ξ₂ : ℝ) :
    |clampVelocity V a b ξ₁ - clampVelocity V a b ξ₂| ≤ B₁ * |ξ₁ - ξ₂| := by
  let y₁ : ℝ := max a (min b ξ₁)
  let y₂ : ℝ := max a (min b ξ₂)
  have hy₁ : y₁ ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hy₂ : y₂ ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hmvt : |V y₁ - V y₂| ≤ B₁ * |y₁ - y₂| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := V) (f' := deriv V)
        (fun z _ ↦ hV.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hV' z hz)
        (convex_Icc a b) hy₂ hy₁
  exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le a b ξ₁ ξ₂) hB₁)

/-- Continuity of `clampVelocity V a b` when $V$ is continuous. -/
theorem continuous_clampVelocity {V : ℝ → ℝ} (hV : Continuous V) (a b : ℝ) :
    Continuous (clampVelocity V a b) := by
  rw [clampVelocity_def]
  exact hV.comp (continuous_const.max (continuous_const.min continuous_id))

/-- If $|V| \le B_0$ on $[a, b]$ and $a \le b$, then $|`clampVelocity V a b`| \le B_0$ globally. -/
theorem abs_clampVelocity_le {V : ℝ → ℝ} {a b B₀ : ℝ} (hab : a ≤ b)
    (hV : ∀ ξ ∈ Icc a b, |V ξ| ≤ B₀) (ξ : ℝ) :
    |clampVelocity V a b ξ| ≤ B₀ :=
  hV (max a (min b ξ)) ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-! ### Global $W^{3,\infty}(\mathbb{R})$ regularity and smooth compactly supported cutoff -/

/-- Membership in $W^{3,\infty}(\mathbb{R})$ (classical $C^{2,1}_b(\mathbb{R})$): $V$ is twice
continuously differentiable on $\mathbb{R}$ with globally bounded $V$, $V'$, $V''$ and globally
Lipschitz $V''$. -/
structure MemW3InftyGlobal (V : ℝ → ℝ) : Prop where
  /-- $C^2$ regularity on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 2 V
  /-- Global uniform bounds on $|V|$, $|V'|$, $|V''|$, and the Lipschitz constant of $V''$. -/
  hasBounds : ∃ B₀ B₁ B₂ B₃ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
    (∀ ξ : ℝ, |V ξ| ≤ B₀) ∧
    (∀ ξ : ℝ, |deriv V ξ| ≤ B₁) ∧
    (∀ ξ : ℝ, |deriv (deriv V) ξ| ≤ B₂) ∧
    (∀ ξ ξ' : ℝ, |deriv (deriv V) ξ - deriv (deriv V) ξ'| ≤ B₃ * |ξ - ξ'|)

/-- Global differentiability of $V \in W^{3,\infty}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.differentiable {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    Differentiable ℝ V :=
  hV.contDiff.differentiable (by norm_num)

/-- Global differentiability of $V'$ for $V \in W^{3,\infty}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.differentiable_deriv {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    Differentiable ℝ (deriv V) :=
  (hV.contDiff.deriv' (n := 1)).differentiable one_ne_zero

/-- Global continuity of $V \in W^{3,\infty}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.continuous {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    Continuous V :=
  hV.differentiable.continuous

/-- Global continuity of $V'$ for $V \in W^{3,\infty}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.continuous_deriv {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    Continuous (deriv V) :=
  hV.differentiable_deriv.continuous

/-- Global continuity of $V''$ for $V \in W^{3,\infty}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.continuous_deriv2 {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    Continuous (deriv (deriv V)) :=
  (hV.contDiff.deriv' (n := 1)).continuous_deriv le_rfl

/-- Every function in $W^{3,\infty}(\mathbb{R})$ belongs to
$W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem MemW3InftyGlobal.memW3InftyLocReal {V : ℝ → ℝ} (hV : MemW3InftyGlobal V) :
    MemW3InftyLocReal V where
  contDiff := hV.contDiff
  locallyLipschitz_deriv2 := fun _ _ ↦ by
    obtain ⟨_, _, _, B₃, _, _, _, hB₃_nn, _, _, _, hB₃⟩ := hV.hasBounds
    exact ⟨B₃, hB₃_nn, fun ξ _ ξ' _ ↦ hB₃ ξ ξ'⟩

/-- Smooth bump function equal to $1$ on a neighborhood of $[a, b]$ and supported in the closed
ball of radius $|b - a| / 2 + 2$ around $(a + b) / 2$. -/
private def cutoffBump (a b : ℝ) : ContDiffBump ((a + b) / 2) where
  rIn := |b - a| / 2 + 1
  rOut := |b - a| / 2 + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Smooth compactly supported velocity cutoff multiplying $V$ by a $C^\infty$ bump function
equal to $1$ on an open neighborhood of $[a, b]$. -/
def smoothVelocityCutoff (V : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  fun ξ ↦ cutoffBump a b ξ * V ξ

/-- Every point of $[a, b]$ lies in the inner open ball of `cutoffBump a b`. -/
private theorem mem_ball_cutoffBump {a b ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    ξ ∈ Metric.ball ((a + b) / 2) (cutoffBump a b).rIn := by
  rw [Metric.mem_ball, Real.dist_eq]
  have hba : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr (hξ.1.trans hξ.2))
  have hdist : |ξ - (a + b) / 2| ≤ (b - a) / 2 := by
    rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  change |ξ - (a + b) / 2| < |b - a| / 2 + 1
  linarith

/-- On the inner open ball of `cutoffBump a b`, `smoothVelocityCutoff V a b` agrees locally with
$V$. -/
private theorem smoothVelocityCutoff_eventuallyEq_of_mem_ball {V : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Metric.ball ((a + b) / 2) (cutoffBump a b).rIn) :
    smoothVelocityCutoff V a b =ᶠ[𝓝 x] V := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  have h1 : cutoffBump a b y = 1 :=
    (cutoffBump a b).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  simp [smoothVelocityCutoff, h1]

/-- `smoothVelocityCutoff V a b` agrees with $V$ on $[a, b]$. -/
theorem smoothVelocityCutoff_eq_on {V : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    smoothVelocityCutoff V a b ξ = V ξ :=
  (smoothVelocityCutoff_eventuallyEq_of_mem_ball (mem_ball_cutoffBump hξ)).eq_of_nhds

/-- The first derivative of `smoothVelocityCutoff V a b` agrees with $V'$ on $[a, b]$. -/
theorem deriv_smoothVelocityCutoff_eq_on {V : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    deriv (smoothVelocityCutoff V a b) ξ = deriv V ξ :=
  (smoothVelocityCutoff_eventuallyEq_of_mem_ball (mem_ball_cutoffBump hξ)).deriv_eq

/-- The second derivative of `smoothVelocityCutoff V a b` agrees with $V''$ on $[a, b]$. -/
theorem deriv2_smoothVelocityCutoff_eq_on {V : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    deriv (deriv (smoothVelocityCutoff V a b)) ξ = deriv (deriv V) ξ := by
  have heq : deriv (smoothVelocityCutoff V a b) =ᶠ[𝓝 ξ] deriv V := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_cutoffBump hξ)] with x hx
    exact (smoothVelocityCutoff_eventuallyEq_of_mem_ball hx).deriv_eq
  exact heq.deriv_eq

/-- A continuous function vanishing outside $[L, U]$ (with $L \le U$) is globally bounded. -/
private theorem exists_global_bound_of_vanish_outside {f : ℝ → ℝ} {L U : ℝ} (hLU : L ≤ U)
    (hf : Continuous f) (hzero : ∀ ξ, ξ ∉ Icc L U → f ξ = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : ℝ, |f ξ| ≤ B := by
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨L, left_mem_Icc.mpr hLU⟩
    (continuous_abs.comp hf).continuousOn
  refine ⟨|f ξ₀|, abs_nonneg _, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ Icc L U
  · exact hmax hξ
  · rw [hzero ξ hξ, abs_zero]; exact abs_nonneg _

/-- A function that is $K$-Lipschitz on $[L, U]$ and vanishes on $(-\infty, L] \cup [U, \infty)$
is globally $K$-Lipschitz on $\mathbb{R}$. -/
private theorem global_lipschitz_of_vanish_outside {g : ℝ → ℝ} {L U K : ℝ} (hLU : L ≤ U)
    (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U, |g x - g y| ≤ K * |x - y|)
    (hzero : ∀ x, x ≤ L ∨ U ≤ x → g x = 0) :
    ∀ x y : ℝ, |g x - g y| ≤ K * |x - y| := by
  have hclamp_eq : ∀ x : ℝ, g x = g (max L (min U x)) := by
    intro x
    rcases le_total x L with hxL | hLx
    · rw [min_eq_right (hxL.trans hLU), max_eq_left hxL,
        hzero x (Or.inl hxL), hzero L (Or.inl le_rfl)]
    · rcases le_total x U with hxU | hUx
      · rw [min_eq_right hxU, max_eq_right hLx]
      · rw [min_eq_left hUx, max_eq_right hLU, hzero x (Or.inr hUx), hzero U (Or.inr le_rfl)]
  intro x y
  rw [hclamp_eq x, hclamp_eq y]
  exact (hlip _ ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩
      _ ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_le L U x y) hK)

/-- Product of two bounded Lipschitz functions on $[L, U]$ is Lipschitz on $[L, U]$. -/
private theorem lipschitzOn_mul_of_bounds {p q : ℝ → ℝ} {L U Mp Mq Lp Lq : ℝ}
    (hMp : 0 ≤ Mp)
    (hp_bdd : ∀ x ∈ Icc L U, |p x| ≤ Mp) (hq_bdd : ∀ x ∈ Icc L U, |q x| ≤ Mq)
    (hp_lip : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U, |p x - p y| ≤ Lp * |x - y|)
    (hq_lip : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U, |q x - q y| ≤ Lq * |x - y|) :
    ∀ x ∈ Icc L U, ∀ y ∈ Icc L U,
      |p x * q x - p y * q y| ≤ (Lp * Mq + Mp * Lq) * |x - y| := by
  intro x hx y hy
  have h1 : |(p x - p y) * q x| ≤ (Lp * Mq) * |x - y| := by
    rw [abs_mul]
    calc |p x - p y| * |q x|
        ≤ (Lp * |x - y|) * Mq :=
          mul_le_mul (hp_lip x hx y hy) (hq_bdd x hx) (abs_nonneg _)
            ((abs_nonneg _).trans (hp_lip x hx y hy))
      _ = (Lp * Mq) * |x - y| := by ring
  have h2 : |p y * (q x - q y)| ≤ (Mp * Lq) * |x - y| := by
    rw [abs_mul]
    calc |p y| * |q x - q y|
        ≤ Mp * (Lq * |x - y|) := mul_le_mul (hp_bdd y hy) (hq_lip x hx y hy) (abs_nonneg _) hMp
      _ = (Mp * Lq) * |x - y| := by ring
  calc |p x * q x - p y * q y|
      = |(p x - p y) * q x + p y * (q x - q y)| := by ring_nf
    _ ≤ |(p x - p y) * q x| + |p y * (q x - q y)| := abs_add_le _ _
    _ ≤ (Lp * Mq) * |x - y| + (Mp * Lq) * |x - y| := add_le_add h1 h2
    _ = (Lp * Mq + Mp * Lq) * |x - y| := by ring

/-- Every $C^1$ function is bounded and Lipschitz on any closed interval $[L, U]$. -/
private theorem exists_bound_and_lip_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {L U : ℝ} (hLU : L ≤ U) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      (∀ x ∈ Icc L U, |f x| ≤ M) ∧
      (∀ x ∈ Icc L U, ∀ y ∈ Icc L U, |f x - f y| ≤ K * |x - y|) := by
  have hne : (Icc L U).Nonempty := ⟨L, left_mem_Icc.mpr hLU⟩
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨x₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp hf_diff.continuous).continuousOn
  obtain ⟨x₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp (hf.continuous_deriv le_rfl)).continuousOn
  refine ⟨|f x₀|, |deriv f x₁|, abs_nonneg _, abs_nonneg _, fun x hx ↦ hmax₀ hx, fun x hx y hy ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f)
      (fun z _ ↦ hf_diff.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hmax₁ hz)
      (convex_Icc L U) hy hx

/-- If $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$, then for any $a, b \in \mathbb{R}$,
the smooth compactly supported cutoff `smoothVelocityCutoff V a b` belongs to
$W^{3,\infty}(\mathbb{R})$. -/
theorem smoothVelocityCutoff_memW3InftyGlobal {V : ℝ → ℝ} (hV : MemW3InftyLocReal V)
    (a b : ℝ) : MemW3InftyGlobal (smoothVelocityCutoff V a b) := by
  let φ : ℝ → ℝ := cutoffBump a b
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (cutoffBump a b).contDiff
  have hφ_cd3 : ContDiff ℝ 3 φ := hφ_cd.of_le (by simp)
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hφ'_cd2 : ContDiff ℝ 2 (deriv φ) := hφ_cd3.deriv' (n := 2)
  have hφ'_cd1 : ContDiff ℝ 1 (deriv φ) := hφ'_cd2.of_le (by norm_num)
  have hφ''_cd1 : ContDiff ℝ 1 (deriv (deriv φ)) := hφ'_cd2.deriv' (n := 1)
  have hVc_cd : ContDiff ℝ 2 (smoothVelocityCutoff V a b) := hφ_cd2.mul hV.contDiff
  have hVc'_cd : ContDiff ℝ 1 (deriv (smoothVelocityCutoff V a b)) := hVc_cd.deriv' (n := 1)
  let c : ℝ := (a + b) / 2
  let R : ℝ := (cutoffBump a b).rOut
  have hR_pos : 0 < R := (cutoffBump a b).rOut_pos
  let L : ℝ := c - (R + 1)
  let U : ℝ := c + (R + 1)
  have hLU : L ≤ U := by dsimp [L, U]; linarith
  have hnot_ball : ∀ ξ, ξ ≤ L ∨ U ≤ ξ → ξ ∉ Metric.closedBall c R := by
    intro ξ hξ
    rw [Metric.mem_closedBall, Real.dist_eq, not_le]
    rcases hξ with hL | hU
    · rw [abs_sub_comm]; linarith [le_abs_self (c - ξ)]
    · linarith [le_abs_self (ξ - c)]
  have hvanish_outside_ball : ∀ y, y ∉ Metric.closedBall c R →
      smoothVelocityCutoff V a b =ᶠ[𝓝 y] fun _ ↦ 0 := by
    intro y hy
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    have hφ0 : φ z = 0 := by
      by_contra hne
      have hsupp : z ∈ Function.support (cutoffBump a b) := hne
      rw [(cutoffBump a b).support_eq] at hsupp
      exact hz (Metric.ball_subset_closedBall hsupp)
    simp [smoothVelocityCutoff, φ, hφ0]
  have hnot_Icc : ∀ ξ, ξ ∉ Icc L U → ξ ≤ L ∨ U ≤ ξ := fun ξ hξ ↦ by
    by_contra h; push Not at h; exact hξ ⟨h.1.le, h.2.le⟩
  have hvanish2_end : ∀ ξ, ξ ≤ L ∨ U ≤ ξ →
      deriv (deriv (smoothVelocityCutoff V a b)) ξ = 0 := by
    intro ξ hξ
    have hderiv_ev : deriv (smoothVelocityCutoff V a b) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds (hnot_ball ξ hξ)] with y hy
      rw [(hvanish_outside_ball y hy).deriv_eq, deriv_const]
    rw [hderiv_ev.deriv_eq, deriv_const]
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_global_bound_of_vanish_outside hLU
    (hVc_cd.differentiable (by norm_num)).continuous
    fun ξ hξ ↦ (hvanish_outside_ball ξ (hnot_ball ξ (hnot_Icc ξ hξ))).eq_of_nhds
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_global_bound_of_vanish_outside hLU
    (hVc'_cd.differentiable one_ne_zero).continuous fun ξ hξ ↦ by
      rw [(hvanish_outside_ball ξ (hnot_ball ξ (hnot_Icc ξ hξ))).deriv_eq, deriv_const]
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_global_bound_of_vanish_outside hLU
    (hVc'_cd.continuous_deriv le_rfl) fun ξ hξ ↦ hvanish2_end ξ (hnot_Icc ξ hξ)
  have hφ_diff : Differentiable ℝ φ := hφ_cd1.differentiable one_ne_zero
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ'_cd1.differentiable one_ne_zero
  have hderiv1_eq : deriv (smoothVelocityCutoff V a b) =
      fun ξ ↦ deriv φ ξ * V ξ + φ ξ * deriv V ξ := by
    ext ξ
    exact (hφ_diff.differentiableAt.hasDerivAt.mul
      hV.differentiable.differentiableAt.hasDerivAt).deriv
  have hderiv2_eq : deriv (deriv (smoothVelocityCutoff V a b)) =
      fun ξ ↦ deriv (deriv φ) ξ * V ξ + 2 * (deriv φ ξ * deriv V ξ) +
        φ ξ * deriv (deriv V) ξ := by
    ext ξ
    have htot : HasDerivAt (fun x ↦ deriv φ x * V x + φ x * deriv V x)
        ((deriv (deriv φ) ξ * V ξ + deriv φ ξ * deriv V ξ) +
          (deriv φ ξ * deriv V ξ + φ ξ * deriv (deriv V) ξ)) ξ :=
      ((hφ'_diff.differentiableAt.hasDerivAt (x := ξ)).mul
          (hV.differentiable.differentiableAt.hasDerivAt (x := ξ))).add
        ((hφ_diff.differentiableAt.hasDerivAt (x := ξ)).mul
          (hV.differentiable_deriv.differentiableAt.hasDerivAt (x := ξ)))
    rw [hderiv1_eq, htot.deriv]
    ring
  obtain ⟨Mφ, Lφ, hMφ_nn, hLφ_nn, hMφ, hLφ⟩ :=
    exists_bound_and_lip_of_contDiff_one hφ_cd1 hLU
  obtain ⟨Mφ', Lφ', hMφ'_nn, hLφ'_nn, hMφ', hLφ'⟩ :=
    exists_bound_and_lip_of_contDiff_one hφ'_cd1 hLU
  obtain ⟨Mφ'', Lφ'', hMφ''_nn, hLφ''_nn, hMφ'', hLφ''⟩ :=
    exists_bound_and_lip_of_contDiff_one hφ''_cd1 hLU
  obtain ⟨MV, LV, hMV_nn, hLV_nn, hMV, hLV⟩ :=
    exists_bound_and_lip_of_contDiff_one (hV.contDiff.of_le (by norm_num)) hLU
  obtain ⟨MV', LV', hMV'_nn, hLV'_nn, hMV', hLV'⟩ :=
    exists_bound_and_lip_of_contDiff_one (hV.contDiff.deriv' (n := 1)) hLU
  obtain ⟨_, _, MV'', LV'', _, _, hMV''_nn, hLV''_nn, _, _, hMV'', hLV''⟩ :=
    hV.exists_bounds_on L U
  let K : ℝ := (Lφ'' * MV + Mφ'' * LV) + 2 * (Lφ' * MV' + Mφ' * LV') +
    (Lφ * MV'' + Mφ * LV'')
  have hK_nn : 0 ≤ K := by positivity
  have hlip_Icc : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U,
      |deriv (deriv (smoothVelocityCutoff V a b)) x -
        deriv (deriv (smoothVelocityCutoff V a b)) y| ≤ K * |x - y| := by
    intro x hx y hy
    rw [hderiv2_eq]
    let t₁ : ℝ := deriv (deriv φ) x * V x - deriv (deriv φ) y * V y
    let t₂ : ℝ := deriv φ x * deriv V x - deriv φ y * deriv V y
    let t₃ : ℝ := φ x * deriv (deriv V) x - φ y * deriv (deriv V) y
    have ht₁ : |t₁| ≤ (Lφ'' * MV + Mφ'' * LV) * |x - y| :=
      lipschitzOn_mul_of_bounds hMφ''_nn hMφ'' hMV hLφ'' hLV x hx y hy
    have ht₂ : |t₂| ≤ (Lφ' * MV' + Mφ' * LV') * |x - y| :=
      lipschitzOn_mul_of_bounds hMφ'_nn hMφ' hMV' hLφ' hLV' x hx y hy
    have ht₃ : |t₃| ≤ (Lφ * MV'' + Mφ * LV'') * |x - y| :=
      lipschitzOn_mul_of_bounds hMφ_nn hMφ hMV'' hLφ hLV'' x hx y hy
    have hsplit : (deriv (deriv φ) x * V x + 2 * (deriv φ x * deriv V x) +
        φ x * deriv (deriv V) x) -
        (deriv (deriv φ) y * V y + 2 * (deriv φ y * deriv V y) +
        φ y * deriv (deriv V) y) = (t₁ + 2 * t₂) + t₃ := by dsimp [t₁, t₂, t₃]; ring
    rw [hsplit]
    have h2 : |2 * t₂| = 2 * |t₂| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |(t₁ + 2 * t₂) + t₃| ≤ |t₁| + |2 * t₂| + |t₃| :=
      (abs_add_le (t₁ + 2 * t₂) t₃).trans (add_le_add (abs_add_le t₁ (2 * t₂)) le_rfl)
    dsimp [K]
    linarith
  exact
    { contDiff := hVc_cd
      hasBounds := ⟨B₀, B₁, B₂, K, hB₀_nn, hB₁_nn, hB₂_nn, hK_nn, hB₀, hB₁, hB₂,
        global_lipschitz_of_vanish_outside hLU hK_nn hlip_Icc hvanish2_end⟩ }

end ConservationLaw

end

