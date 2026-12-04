module

public import PaperLib.Topology.Semicontinuity.SignEnvelope
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Basic

import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Parametric Compact Suprema and Penalized Obstacle Semicontinuity

This module establishes two complementary semicontinuity principles for variational suprema and
obstacle comparison functionals:

1. **Parametric suprema over compact product factors**: dualizing
   `TauCeti.Topology.Semicontinuity.CompactInfimum` into any conditionally complete linear order,
   an upper semicontinuous function on a nonempty compact space attains its supremum and satisfies
   the strict upper-bound characterization `⨆ x, f x < b ↔ ∀ x, f x < b`, while the partial
   supremum `y ↦ ⨆ x, f (x, y)` over a compact first factor preserves joint upper semicontinuity
   and (in an order topology) joint continuity.
2. **Penalized obstacle functionals and jump-discontinuity attainment**: nonnegative scalar
   multiples preserve lower and upper semicontinuity on subsets of `ℝ`-valued functions, truncated
   affine-scaled obstacle terms `x ↦ max (-B) (μ * (g x + φ x))` are lower semicontinuous, and
   penalized couplings `x ↦ f x - max (-B) (μ * (g x + φ x)) - ψ x` are upper semicontinuous and
   attain their maxima on nonempty compact sets. Concrete instantiations on `Set.Icc (-1 : ℝ) 1`
   with `indUpperPos` attain their unique global maximum `2` at the jump discontinuity `0`.

## Main declarations

- `UpperSemicontinuous.exists_iSup_eq`: on a nonempty compact space, an upper semicontinuous
  function into a conditionally complete linear order attains its supremum.
- `UpperSemicontinuous.ciSup_lt_iff`: on a nonempty compact space, a strict upper bound holds for
  the supremum of an upper semicontinuous function if and only if it holds pointwise.
- `UpperSemicontinuous.iSup_of_compactSpace`: the partial supremum `y ↦ ⨆ x, f (x, y)` of a jointly
  upper semicontinuous function over a compact first factor is upper semicontinuous.
- `Continuous.iSup_of_compactSpace`: the partial supremum `y ↦ ⨆ x, f (x, y)` of a jointly
  continuous function into an order topology over a compact first factor is continuous.
- `lowerSemicontinuousOn_const_mul_of_nonneg`, `upperSemicontinuousOn_const_mul_of_nonneg`:
  nonnegative scalar multiplication preserves lower and upper semicontinuity on subsets.
- `lowerSemicontinuousOn_max_const_mul`: lower semicontinuity of the truncated affine-scaled
  obstacle functional `x ↦ max (-B) (μ * (g x + φ x))`.
- `upperSemicontinuousOn_sub_max_const_mul_of_continuousOn`,
  `upperSemicontinuousOn_sub_max_const_mul`, `exists_isMaxOn_sub_max_const_mul`: upper
  semicontinuity and compact maximum attainment for `x ↦ f x - max (-B) (μ * (g x + φ x)) - ψ x`.
- `upperSemicontinuousOn_indUpperPos_sub_max_neg_indUpperPos`,
  `exists_isMaxOn_indUpperPos_sub_max_neg_indUpperPos`,
  `indUpperPos_sub_max_neg_indUpperPos_zero`,
  `indUpperPos_sub_max_neg_indUpperPos_lt_two_of_ne_zero`,
  `indUpperPos_sub_max_neg_indUpperPos_lt_of_ne_zero`,
  `isMaxOn_indUpperPos_sub_max_neg_indUpperPos_zero`,
  `isGreatest_image_indUpperPos_sub_max_neg_indUpperPos`,
  `isMaxOn_indUpperPos_sub_max_neg_indUpperPos_iff`,
  `existsUnique_isMaxOn_indUpperPos_sub_max_neg_indUpperPos`: concrete discontinuous step-function
  instantiation on `Set.Icc (-1 : ℝ) 1` attaining its unique maximum `2` at `0`.
-/

@[expose] public section

open Set

section CompactSupremum

variable {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ConditionallyCompleteLinearOrder β]

namespace UpperSemicontinuous

/-- An upper semicontinuous function on a nonempty compact space attains its supremum. -/
theorem exists_iSup_eq [CompactSpace X] [Nonempty X] {f : X → β}
    (hf : UpperSemicontinuous f) : ∃ x₀, ⨆ x, f x = f x₀ :=
  LowerSemicontinuous.exists_iInf_eq (β := βᵒᵈ) hf

/-- On a nonempty compact space, a strict upper bound holds for the supremum of an upper
semicontinuous function if and only if it holds at every point. -/
theorem ciSup_lt_iff [CompactSpace X] [Nonempty X] {f : X → β}
    (hf : UpperSemicontinuous f) {b : β} :
    ⨆ x, f x < b ↔ ∀ x, f x < b :=
  LowerSemicontinuous.lt_ciInf_iff (β := βᵒᵈ) hf

/-- The supremum of a jointly upper semicontinuous function over a compact first factor is an upper
semicontinuous function of the second variable. -/
theorem iSup_of_compactSpace [CompactSpace X] {f : X × Y → β}
    (hf : UpperSemicontinuous f) : UpperSemicontinuous fun y ↦ ⨆ x, f (x, y) :=
  LowerSemicontinuous.iInf_of_compactSpace (β := βᵒᵈ) hf

end UpperSemicontinuous

/-- The supremum of a jointly continuous function over a compact first factor into a conditionally
complete linear order equipped with its order topology is a continuous function of the second
variable. -/
theorem Continuous.iSup_of_compactSpace [CompactSpace X] [TopologicalSpace β] [OrderTopology β]
    {f : X × Y → β} (hf : Continuous f) :
    Continuous fun y ↦ ⨆ x, f (x, y) := by
  simpa only [image_univ, sSup_range] using
    isCompact_univ.continuous_sSup (f := fun y x ↦ f (x, y)) (hf.comp continuous_swap)

end CompactSupremum

section PenalizedObstacleCoupling

/-- If $h : X \to \mathbb{R}$ is lower semicontinuous on $K \subseteq X$ and $\mu \ge 0$, then
$x \mapsto \mu h(x)$ is lower semicontinuous on $K$. -/
theorem lowerSemicontinuousOn_const_mul_of_nonneg
    {X : Type*} [TopologicalSpace X] {K : Set X} {h : X → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hh : LowerSemicontinuousOn h K) :
    LowerSemicontinuousOn (fun x ↦ μ * h x) K :=
  (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hh fun _ _ hle ↦
    mul_le_mul_of_nonneg_left hle hμ

/-- If $h : X \to \mathbb{R}$ is upper semicontinuous on $K \subseteq X$ and $\mu \ge 0$, then
$x \mapsto \mu h(x)$ is upper semicontinuous on $K$. -/
theorem upperSemicontinuousOn_const_mul_of_nonneg
    {X : Type*} [TopologicalSpace X] {K : Set X} {h : X → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hh : UpperSemicontinuousOn h K) :
    UpperSemicontinuousOn (fun x ↦ μ * h x) K :=
  (continuous_const.mul continuous_id).comp_upperSemicontinuousOn hh fun _ _ hle ↦
    mul_le_mul_of_nonneg_left hle hμ

/-- If $g$ is lower semicontinuous on $K$, $\varphi$ is continuous on $K$, and $\mu \ge 0$, then
the truncated affine-scaled obstacle functional $x \mapsto \max(-B, \mu (g(x) + \varphi(x)))$ is
lower semicontinuous on $K$. -/
theorem lowerSemicontinuousOn_max_const_mul
    {X : Type*} [TopologicalSpace X] {K : Set X} {g φ : X → ℝ} {B μ : ℝ}
    (hμ : 0 ≤ μ) (hg : LowerSemicontinuousOn g K) (hφ : ContinuousOn φ K) :
    LowerSemicontinuousOn (fun x ↦ max (-B) (μ * (g x + φ x))) K :=
  lowerSemicontinuousOn_const.sup
    (lowerSemicontinuousOn_const_mul_of_nonneg hμ (hg.add hφ.lowerSemicontinuousOn))

/-- If $f$ is upper semicontinuous on $K$, $g$ is lower semicontinuous on $K$, $\varphi, \psi$ are
continuous on $K$, and $\mu \ge 0$, then
$x \mapsto f(x) - \max(-B, \mu (g(x) + \varphi(x))) - \psi(x)$ is upper semicontinuous on $K$. -/
theorem upperSemicontinuousOn_sub_max_const_mul_of_continuousOn
    {X : Type*} [TopologicalSpace X] {K : Set X} {f g φ ψ : X → ℝ} {B μ : ℝ}
    (hμ : 0 ≤ μ) (hf : UpperSemicontinuousOn f K) (hg : LowerSemicontinuousOn g K)
    (hφ : ContinuousOn φ K) (hψ : ContinuousOn ψ K) :
    UpperSemicontinuousOn (fun x ↦ f x - max (-B) (μ * (g x + φ x)) - ψ x) K := by
  have h12 : UpperSemicontinuousOn (fun x ↦ f x - max (-B) (μ * (g x + φ x))) K := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using
      hf.add (upperSemicontinuousOn_neg_iff.mpr (lowerSemicontinuousOn_max_const_mul hμ hg hφ))
  simpa only [sub_eq_add_neg, Pi.neg_apply] using h12.add hψ.neg.upperSemicontinuousOn

/-- If $f$ is upper semicontinuous on $K$, $g$ is lower semicontinuous on $K$, $\varphi, \psi$ are
continuous on $X$, and $\mu > 0$, then
$x \mapsto f(x) - \max(-B, \mu (g(x) + \varphi(x))) - \psi(x)$ is upper semicontinuous on $K$. -/
theorem upperSemicontinuousOn_sub_max_const_mul
    {X : Type*} [TopologicalSpace X] {K : Set X} {f g φ ψ : X → ℝ} {B μ : ℝ}
    (hμ : 0 < μ) (hf : UpperSemicontinuousOn f K) (hg : LowerSemicontinuousOn g K)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    UpperSemicontinuousOn (fun x ↦ f x - max (-B) (μ * (g x + φ x)) - ψ x) K :=
  upperSemicontinuousOn_sub_max_const_mul_of_continuousOn hμ.le hf hg
    hφ.continuousOn hψ.continuousOn

/-- On a nonempty compact set $K$, the penalized obstacle functional
$x \mapsto f(x) - \max(-B, \mu (g(x) + \varphi(x))) - \psi(x)$ attains its maximum on $K$ whenever
$f$ is upper semicontinuous on $K$, $g$ is lower semicontinuous on $K$, $\varphi, \psi$ are
continuous on $K$, and $\mu \ge 0$. -/
theorem exists_isMaxOn_sub_max_const_mul
    {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {f g φ ψ : X → ℝ} {B μ : ℝ} (hμ : 0 ≤ μ)
    (hf : UpperSemicontinuousOn f K) (hg : LowerSemicontinuousOn g K)
    (hφ : ContinuousOn φ K) (hψ : ContinuousOn ψ K) :
    ∃ x₀ ∈ K, IsMaxOn (fun x ↦ f x - max (-B) (μ * (g x + φ x)) - ψ x) K x₀ :=
  (upperSemicontinuousOn_sub_max_const_mul_of_continuousOn hμ hf hg hφ hψ).exists_isMaxOn
    hK_ne hK_comp

end PenalizedObstacleCoupling

section ConcreteInstantiations

/-- On $[-1, 1] \subseteq \mathbb{R}$, the discontinuous penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ is upper
semicontinuous. -/
theorem upperSemicontinuousOn_indUpperPos_sub_max_neg_indUpperPos :
    UpperSemicontinuousOn
      (fun x : ℝ ↦ indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2)
      (Set.Icc (-1 : ℝ) 1) := by
  simpa only [one_mul, id_eq, Pi.neg_apply] using
    upperSemicontinuousOn_sub_max_const_mul (B := 1) zero_lt_one
      (upperSemicontinuous_indUpperPos.upperSemicontinuousOn (Icc (-1 : ℝ) 1))
      (lowerSemicontinuous_neg_indUpperPos.lowerSemicontinuousOn (Icc (-1 : ℝ) 1))
      continuous_id (continuous_pow 2)

/-- On $[-1, 1] \subseteq \mathbb{R}$, the discontinuous penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ attains
its maximum on $[-1, 1]$. -/
theorem exists_isMaxOn_indUpperPos_sub_max_neg_indUpperPos :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (fun x ↦ indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2)
        (Set.Icc (-1 : ℝ) 1) x₀ := by
  simpa only [one_mul, id_eq, Pi.neg_apply] using
    exists_isMaxOn_sub_max_const_mul (B := 1) isCompact_Icc (nonempty_Icc.mpr (by norm_num))
      zero_le_one
      (upperSemicontinuous_indUpperPos.upperSemicontinuousOn (Icc (-1 : ℝ) 1))
      (lowerSemicontinuous_neg_indUpperPos.lowerSemicontinuousOn (Icc (-1 : ℝ) 1))
      continuousOn_id (continuous_pow 2).continuousOn

/-- At $0$, the penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ takes
the value $2$. -/
theorem indUpperPos_sub_max_neg_indUpperPos_zero :
    indUpperPos (0 : ℝ) - max (-1) (-indUpperPos 0 + 0) - (0 : ℝ) ^ 2 = 2 := by
  rw [indUpperPos_of_nonneg le_rfl]
  norm_num

/-- For every $x \in \mathbb{R}$ with $x \ne 0$, the penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ takes a
value strictly less than $2$. -/
theorem indUpperPos_sub_max_neg_indUpperPos_lt_two_of_ne_zero {x : ℝ} (hne : x ≠ 0) :
    indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2 < 2 := by
  rcases lt_or_gt_of_ne hne with hx | hx
  · rw [indUpperPos_of_neg hx]
    linarith [le_max_left (-1) (-0 + x), sq_nonneg x]
  · rw [indUpperPos_of_nonneg hx.le]
    linarith [le_max_right (-1) (-1 + x), sq_nonneg x]

/-- For every $x \in \mathbb{R}$ with $x \ne 0$, the penalized obstacle functional
$y \mapsto \mathbf{1}_{[0, \infty)}(y) - \max(-1, -\mathbf{1}_{[0, \infty)}(y) + y) - y^2$ takes a
strictly smaller value at $x$ than at $0$. -/
theorem indUpperPos_sub_max_neg_indUpperPos_lt_of_ne_zero {x : ℝ} (hne : x ≠ 0) :
    indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2 <
      indUpperPos 0 - max (-1) (-indUpperPos 0 + 0) - (0 : ℝ) ^ 2 := by
  rw [indUpperPos_sub_max_neg_indUpperPos_zero]
  exact indUpperPos_sub_max_neg_indUpperPos_lt_two_of_ne_zero hne

/-- The point $0$ is a maximizer on $[-1, 1] \subseteq \mathbb{R}$ of the penalized obstacle
functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$. -/
theorem isMaxOn_indUpperPos_sub_max_neg_indUpperPos_zero :
    IsMaxOn (fun x : ℝ ↦ indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2)
      (Set.Icc (-1 : ℝ) 1) 0 := by
  refine (isMaxOn_univ_iff.mpr fun x ↦ ?_).of_subset (subset_univ _)
  rw [indUpperPos_sub_max_neg_indUpperPos_zero]
  linarith [indUpperPos_le_one x, le_max_left (-1) (-indUpperPos x + x), sq_nonneg x]

/-- On $[-1, 1] \subseteq \mathbb{R}$, the greatest value of the penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ is $2$.
-/
theorem isGreatest_image_indUpperPos_sub_max_neg_indUpperPos :
    IsGreatest
      ((fun x : ℝ ↦ indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2) ''
        Set.Icc (-1 : ℝ) 1)
      2 := by
  refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, indUpperPos_sub_max_neg_indUpperPos_zero⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle := isMaxOn_iff.mp isMaxOn_indUpperPos_sub_max_neg_indUpperPos_zero x hx
  rwa [indUpperPos_sub_max_neg_indUpperPos_zero] at hle

/-- A point $x \in \mathbb{R}$ is a maximizer on $[-1, 1]$ of the penalized obstacle functional
$y \mapsto \mathbf{1}_{[0, \infty)}(y) - \max(-1, -\mathbf{1}_{[0, \infty)}(y) + y) - y^2$ if and
only if $x = 0$. -/
theorem isMaxOn_indUpperPos_sub_max_neg_indUpperPos_iff {x : ℝ} :
    IsMaxOn (fun y : ℝ ↦ indUpperPos y - max (-1) (-indUpperPos y + y) - y ^ 2)
      (Set.Icc (-1 : ℝ) 1) x ↔ x = 0 := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := isMaxOn_iff.mp hmax 0 h0
    rw [indUpperPos_sub_max_neg_indUpperPos_zero] at hle
    linarith [indUpperPos_sub_max_neg_indUpperPos_lt_two_of_ne_zero hne]
  · rintro rfl
    exact isMaxOn_indUpperPos_sub_max_neg_indUpperPos_zero

/-- On $[-1, 1] \subseteq \mathbb{R}$, there exists a unique point in $[-1, 1]$ that maximizes the
penalized obstacle functional
$x \mapsto \mathbf{1}_{[0, \infty)}(x) - \max(-1, -\mathbf{1}_{[0, \infty)}(x) + x) - x^2$ on
$[-1, 1]$. -/
theorem existsUnique_isMaxOn_indUpperPos_sub_max_neg_indUpperPos :
    ∃! x₀, x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMaxOn (fun x : ℝ ↦ indUpperPos x - max (-1) (-indUpperPos x + x) - x ^ 2)
        (Set.Icc (-1 : ℝ) 1) x₀ :=
  ⟨0, ⟨⟨by norm_num, by norm_num⟩, isMaxOn_indUpperPos_sub_max_neg_indUpperPos_zero⟩,
    fun _ ⟨_, hmax⟩ ↦ isMaxOn_indUpperPos_sub_max_neg_indUpperPos_iff.mp hmax⟩

end ConcreteInstantiations
