module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Circle.MapLift

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Denjoy Blow-Up Lifts, Semiconjugacies, Minimal Sets, and Homeomorphisms

Explicit Denjoy blow-up construction on `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$):
- Renormalized gap-insertion lifts `Dynamics.denjoyGapLift` and `Dynamics.denjoyGapLiftLeft` with
  period-$1$ equivariance, strict monotonicity, jump formula $\varphi_+(n\alpha + m) -
  \varphi_-(n\alpha + m) = \ell_n$, one-sided limits, and arc-increment formula.
- Inverse semiconjugacy lift `Dynamics.denjoySemiConjLift`, induced circle factor
  `Dynamics.denjoySemiConj`, wandering open gap arcs `Dynamics.denjoyGap`, and minimal set
  `Dynamics.denjoyMinimalSet`.
- Explicit piecewise-affine Denjoy lift `Dynamics.denjoyHomeoLift` and orientation-preserving
  circle homeomorphism `Dynamics.denjoyHomeo` semiconjugate to `circleRotation α`.

## Main declarations
- `Dynamics.denjoyGapLift`, `Dynamics.denjoyGapLiftLeft`: right-continuous and left-limit
  renormalized gap-insertion lifts on $\mathbb{R}$.
- `Dynamics.denjoySemiConjLift`, `Dynamics.denjoySemiConj`, `Dynamics.denjoyGap`,
  `Dynamics.denjoyMinimalSet`: inverse semiconjugacy lift, circle factor map, wandering open arcs,
  and minimal Cantor set.
- `Dynamics.denjoyHomeoLift`, `Dynamics.denjoyHomeo`,
  `Dynamics.isOrientationPreservingCircleHomeo_denjoyHomeo`,
  `Dynamics.semiconj_denjoySemiConj_denjoyHomeo`, `Dynamics.image_denjoyHomeo_denjoyGap`:
  explicit degree-$1$ blow-up lift, Denjoy circle homeomorphism, semiconjugacy, and gap shifts.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set
open scoped Topology

section DenjoyBlowupLift

/-- Renormalized right-continuous Denjoy gap-insertion lift
$\varphi_+(x) = \sum_{n \in \mathbb{Z}} \ell_n
  (\lfloor x - n \alpha \rfloor - \lfloor -n \alpha \rfloor)$.
Subtracting $\lfloor -n \alpha \rfloor$ ensures absolute convergence for every summable $\ell$
without requiring a finite first moment. -/
noncomputable def denjoyGapLift (α : ℝ) (ℓ : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, ℓ n * ((⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ))

/-- Definitional unfolding of `Dynamics.denjoyGapLift`. -/
lemma denjoyGapLift_def (α : ℝ) (ℓ : ℤ → ℝ) (x : ℝ) :
    denjoyGapLift α ℓ x =
      ∑' n : ℤ, ℓ n * ((⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) := rfl

/-- Renormalized left-limit Denjoy gap-insertion lift
$\varphi_-(x) = \sum_{n \in \mathbb{Z}} \ell_n
  (\lceil x - n \alpha \rceil - 1 - \lfloor -n \alpha \rfloor)$. -/
noncomputable def denjoyGapLiftLeft (α : ℝ) (ℓ : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, ℓ n * ((⌈x - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ))

/-- Definitional unfolding of `Dynamics.denjoyGapLiftLeft`. -/
lemma denjoyGapLiftLeft_def (α : ℝ) (ℓ : ℤ → ℝ) (x : ℝ) :
    denjoyGapLiftLeft α ℓ x =
      ∑' n : ℤ, ℓ n * ((⌈x - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ)) := rfl

/-- Evaluation of `denjoyGapLift` at `0`: $\varphi_+(0) = 0$. -/
@[simp] theorem denjoyGapLift_zero (α : ℝ) (ℓ : ℤ → ℝ) : denjoyGapLift α ℓ 0 = 0 := by
  simp [denjoyGapLift_def]

private lemma abs_floor_sub_floor_le (x t : ℝ) :
    |(⌊x - t⌋ : ℝ) - (⌊-t⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 : x - t - 1 < (⌊x - t⌋ : ℝ) := Int.sub_one_lt_floor (x - t)
  have h2 : (⌊x - t⌋ : ℝ) ≤ x - t := Int.floor_le (x - t)
  have h3 : -t - 1 < (⌊-t⌋ : ℝ) := Int.sub_one_lt_floor (-t)
  have h4 : (⌊-t⌋ : ℝ) ≤ -t := Int.floor_le (-t)
  exact abs_le.mpr ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

private lemma abs_ceil_sub_one_sub_floor_le (x t : ℝ) :
    |(⌈x - t⌉ : ℝ) - 1 - (⌊-t⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 : x - t - 1 ≤ (⌈x - t⌉ : ℝ) - 1 := by linarith [Int.le_ceil (x - t)]
  have h2 : (⌈x - t⌉ : ℝ) - 1 < x - t := by linarith [Int.ceil_lt_add_one (x - t)]
  have h3 : -t - 1 < (⌊-t⌋ : ℝ) := Int.sub_one_lt_floor (-t)
  have h4 : (⌊-t⌋ : ℝ) ≤ -t := Int.floor_le (-t)
  exact abs_le.mpr ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Summability of the defining series for `denjoyGapLift α ℓ x`. -/
theorem summable_denjoyGapLift (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (x : ℝ) :
    Summable (fun n : ℤ ↦ ℓ n * ((⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ))) := by
  refine (hℓ_sum.mul_left (|x| + 1)).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hℓ_nonneg n), mul_comm]
  simpa [neg_mul] using mul_le_mul_of_nonneg_right (abs_floor_sub_floor_le x ((n : ℝ) * α))
    (hℓ_nonneg n)

/-- Summability of the defining series for `denjoyGapLiftLeft α ℓ x`. -/
theorem summable_denjoyGapLiftLeft (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (x : ℝ) :
    Summable (fun n : ℤ ↦ ℓ n * ((⌈x - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ))) := by
  refine (hℓ_sum.mul_left (|x| + 1)).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hℓ_nonneg n), mul_comm]
  simpa [neg_mul] using mul_le_mul_of_nonneg_right
    (abs_ceil_sub_one_sub_floor_le x ((n : ℝ) * α)) (hℓ_nonneg n)

/-- Period-$1$ translation equivariance of `denjoyGapLift`:
$\varphi_+(x + 1) = \varphi_+(x) + 1$. -/
theorem denjoyGapLift_add_one (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) :
    denjoyGapLift α ℓ (x + 1) = denjoyGapLift α ℓ x + 1 := by
  have hrew : ∀ n : ℤ,
      ℓ n * ((⌊x + 1 - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) =
        ℓ n * ((⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) + ℓ n := fun n ↦ by
    have : x + 1 - (n : ℝ) * α = (x - (n : ℝ) * α) + 1 := by ring
    rw [this, Int.floor_add_one]; push_cast; ring
  simp only [denjoyGapLift_def, hrew]
  rw [(summable_denjoyGapLift α hℓ_nonneg hℓ_sum x).tsum_add hℓ_sum, hℓ_one]

/-- Period-$1$ translation equivariance of `denjoyGapLiftLeft`:
$\varphi_-(x + 1) = \varphi_-(x) + 1$. -/
theorem denjoyGapLiftLeft_add_one (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) :
    denjoyGapLiftLeft α ℓ (x + 1) = denjoyGapLiftLeft α ℓ x + 1 := by
  have hrew : ∀ n : ℤ,
      ℓ n * ((⌈x + 1 - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ)) =
        ℓ n * ((⌈x - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ)) + ℓ n := fun n ↦ by
    have : x + 1 - (n : ℝ) * α = (x - (n : ℝ) * α) + 1 := by ring
    rw [this, Int.ceil_add_one]; push_cast; ring
  simp only [denjoyGapLiftLeft_def, hrew]
  rw [(summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum x).tsum_add hℓ_sum, hℓ_one]

private lemma lift_add_int_of_add_one {f : ℝ → ℝ} (hper : ∀ y : ℝ, f (y + 1) = f y + 1)
    (x : ℝ) (k : ℤ) : f (x + k) = f x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]; ring
  | pred i ih =>
    have hsub := hper (x + (-(i : ℤ) - 1 : ℤ))
    have heq1 : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(i : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [heq1, ih] at hsub
    have hcast : ((-(i : ℤ) - 1 : ℤ) : ℝ) = ((-(i : ℤ) : ℤ) : ℝ) - 1 := by push_cast; ring
    rw [hcast] at hsub ⊢
    linarith

/-- Integer equivariance of `denjoyGapLift`. -/
theorem denjoyGapLift_add_int (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) (k : ℤ) :
    denjoyGapLift α ℓ (x + k) = denjoyGapLift α ℓ x + k :=
  lift_add_int_of_add_one (denjoyGapLift_add_one α hℓ_nonneg hℓ_sum hℓ_one) x k

/-- Integer equivariance of `denjoyGapLiftLeft`. -/
theorem denjoyGapLiftLeft_add_int (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) (k : ℤ) :
    denjoyGapLiftLeft α ℓ (x + k) = denjoyGapLiftLeft α ℓ x + k :=
  lift_add_int_of_add_one (denjoyGapLiftLeft_add_one α hℓ_nonneg hℓ_sum hℓ_one) x k

/-- Linear lower bound $x - 1 \le \varphi_+(x)$ for `denjoyGapLift`. -/
theorem sub_one_le_denjoyGapLift (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) :
    x - 1 ≤ denjoyGapLift α ℓ x := by
  have h1 : ∑' n : ℤ, (x - 1) * ℓ n ≤ denjoyGapLift α ℓ x := by
    refine (hℓ_sum.mul_left (x - 1)).tsum_le_tsum (fun n ↦ ?_)
      (summable_denjoyGapLift α hℓ_nonneg hℓ_sum x)
    have hlow : x - 1 ≤ (⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ) := by
      linarith [Int.sub_one_lt_floor (x - (n : ℝ) * α), Int.floor_le (-(n : ℝ) * α)]
    rw [mul_comm (x - 1) (ℓ n)]
    exact mul_le_mul_of_nonneg_left hlow (hℓ_nonneg n)
  rwa [tsum_mul_left, hℓ_one, mul_one] at h1

/-- Linear upper bound $\varphi_+(x) \le x + 1$ for `denjoyGapLift`. -/
theorem denjoyGapLift_le_add_one (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) :
    denjoyGapLift α ℓ x ≤ x + 1 := by
  have h1 : denjoyGapLift α ℓ x ≤ ∑' n : ℤ, (x + 1) * ℓ n := by
    refine (summable_denjoyGapLift α hℓ_nonneg hℓ_sum x).tsum_le_tsum (fun n ↦ ?_)
      (hℓ_sum.mul_left (x + 1))
    have hhi : (⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ) ≤ x + 1 := by
      linarith [Int.floor_le (x - (n : ℝ) * α), Int.sub_one_lt_floor (-(n : ℝ) * α)]
    rw [mul_comm (x + 1) (ℓ n)]
    exact mul_le_mul_of_nonneg_left hhi (hℓ_nonneg n)
  rwa [tsum_mul_left, hℓ_one, mul_one] at h1

/-- Monotonicity of `denjoyGapLift α ℓ` on $\mathbb{R}$. -/
theorem monotone_denjoyGapLift (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) : Monotone (denjoyGapLift α ℓ) := fun _ _ hxy ↦
  (summable_denjoyGapLift α hℓ_nonneg hℓ_sum _).tsum_le_tsum (fun n ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Int.cast_le.mpr (Int.floor_mono (sub_le_sub_right hxy _))) _) (hℓ_nonneg n))
    (summable_denjoyGapLift α hℓ_nonneg hℓ_sum _)

/-- Monotonicity of `denjoyGapLiftLeft α ℓ` on $\mathbb{R}$. -/
theorem monotone_denjoyGapLiftLeft (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) : Monotone (denjoyGapLiftLeft α ℓ) := fun _ _ hxy ↦
  (summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum _).tsum_le_tsum (fun n ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right
      (Int.cast_le.mpr (Int.ceil_mono (sub_le_sub_right hxy _))) 1) _) (hℓ_nonneg n))
    (summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum _)

/-- Left limit is at most right limit: $\varphi_-(x) \le \varphi_+(x)$ for all
$x \in \mathbb{R}$. -/
theorem denjoyGapLiftLeft_le_denjoyGapLift (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (x : ℝ) : denjoyGapLiftLeft α ℓ x ≤ denjoyGapLift α ℓ x :=
  (summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum x).tsum_le_tsum (fun n ↦ by
    have hlt_real : (⌈x - (n : ℝ) * α⌉ : ℝ) - 1 < (⌊x - (n : ℝ) * α⌋ : ℝ) + 1 := by
      linarith [Int.ceil_lt_add_one (x - (n : ℝ) * α), Int.sub_one_lt_floor (x - (n : ℝ) * α)]
    have hlt : ⌈x - (n : ℝ) * α⌉ - 1 < ⌊x - (n : ℝ) * α⌋ + 1 := by exact_mod_cast hlt_real
    have hle : (⌈x - (n : ℝ) * α⌉ : ℝ) - 1 ≤ (⌊x - (n : ℝ) * α⌋ : ℝ) := by
      exact_mod_cast (by omega : ⌈x - (n : ℝ) * α⌉ - 1 ≤ ⌊x - (n : ℝ) * α⌋)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (hℓ_nonneg n))
    (summable_denjoyGapLift α hℓ_nonneg hℓ_sum x)

/-- Density of $\mathbb{Z} + \mathbb{Z}\alpha$ in $\mathbb{R}$ when $\alpha$ is irrational. -/
theorem exists_int_add_int_mul_mem_Ioo {α : ℝ} (hα : Irrational α) {a b : ℝ} (hab : a < b) :
    ∃ n m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioo a b := by
  let c : ℝ := (a + b) / 2
  let ε : ℝ := min ((b - a) / 2) (1 / 4)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hdense : DenseRange (fun n : ℤ ↦ n • (α : UnitAddCircle)) :=
    UnitAddCircle.denseRange_zsmul_coe_iff.mpr hα
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdense (c : UnitAddCircle) ε hε
  have hcoe : n • (α : UnitAddCircle) = (((n : ℝ) * α : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [hcoe, dist_comm] at hn
  obtain ⟨k, hk⟩ := UnitAddCircle.exists_int_dist_coe_eq_abs_sub ((n : ℝ) * α) c
  rw [hk] at hn
  have habs : |(n : ℝ) * α - c - k| < (b - a) / 2 := lt_of_lt_of_le hn (min_le_left _ _)
  refine ⟨n, -k, ?_⟩
  rw [Int.cast_neg, mem_Ioo]
  have := abs_lt.mp habs
  constructor <;> dsimp [c] at * <;> linarith

private lemma eq_of_int_mul_add_int_eq {α : ℝ} (hα : Irrational α) {n₁ m₁ n₂ m₂ : ℤ}
    (heq : (n₁ : ℝ) * α + m₁ = (n₂ : ℝ) * α + m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  have hdiff : ((n₁ - n₂ : ℤ) : ℝ) * α = (m₂ - m₁ : ℤ) := by push_cast; linarith
  by_cases hn : n₁ = n₂
  · subst hn; simp only [sub_self, Int.cast_zero, zero_mul] at hdiff
    exact ⟨rfl, (Int.cast_injective (α := ℝ) (by linarith)).symm⟩
  · exfalso
    have hne : ((n₁ - n₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn)
    rw [mul_comm] at hdiff
    have hrat : α = ((((m₂ - m₁ : ℤ) : ℚ) / ((n₁ - n₂ : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (eq_div_iff hne).mpr hdiff
    exact hα.ne_rat _ hrat

/-- Strict gap jump across any pair $x < y$: $\varphi_+(x) < \varphi_-(y)$ when $\alpha$ is
irrational and $\ell > 0$. -/
theorem denjoyGapLift_lt_denjoyGapLiftLeft_of_lt {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) {x y : ℝ} (hxy : x < y) :
    denjoyGapLift α ℓ x < denjoyGapLiftLeft α ℓ y := by
  have hℓ_nonneg : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  obtain ⟨n₀, m₀, hm0⟩ := exists_int_add_int_mul_mem_Ioo hα hxy
  have hle : ∀ n : ℤ,
      ℓ n * ((⌊x - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) ≤
        ℓ n * ((⌈y - (n : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n : ℝ) * α⌋ : ℝ)) := fun n ↦ by
    have hlt : ⌊x - (n : ℝ) * α⌋ < ⌈y - (n : ℝ) * α⌉ := by
      exact_mod_cast (Int.floor_le (x - (n : ℝ) * α)).trans_lt
        ((sub_lt_sub_right hxy _).trans_le (Int.le_ceil (y - (n : ℝ) * α)))
    have hle_int : (⌊x - (n : ℝ) * α⌋ : ℝ) ≤ (⌈y - (n : ℝ) * α⌉ : ℝ) - 1 := by
      exact_mod_cast Int.le_sub_one_of_lt hlt
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle_int _) (hℓ_nonneg n)
  have hlt_n0 :
      ℓ n₀ * ((⌊x - (n₀ : ℝ) * α⌋ : ℝ) - (⌊-(n₀ : ℝ) * α⌋ : ℝ)) <
        ℓ n₀ * ((⌈y - (n₀ : ℝ) * α⌉ : ℝ) - 1 - (⌊-(n₀ : ℝ) * α⌋ : ℝ)) := by
    have hf : (⌊x - (n₀ : ℝ) * α⌋ : ℝ) ≤ (m₀ : ℝ) - 1 := by
      exact_mod_cast Int.le_sub_one_of_lt
        (Int.floor_lt.mpr (by exact_mod_cast (by linarith [hm0.1] :
        x - (n₀ : ℝ) * α < (m₀ : ℝ))))
    have hc : (m₀ : ℝ) + 1 ≤ (⌈y - (n₀ : ℝ) * α⌉ : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr (Int.lt_ceil.mpr (by linarith [hm0.2]))
    exact mul_lt_mul_of_pos_left (by linarith) (hℓ_pos n₀)
  exact (summable_denjoyGapLift α hℓ_nonneg hℓ_sum x).tsum_lt_tsum hle hlt_n0
    (summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum y)

/-- Strict monotonicity of `denjoyGapLift` when $\alpha$ is irrational and $\ell > 0$. -/
theorem strictMono_denjoyGapLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) : StrictMono (denjoyGapLift α ℓ) :=
  fun _ _ hxy ↦ (denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hxy).trans_le
    (denjoyGapLiftLeft_le_denjoyGapLift α (fun n ↦ (hℓ_pos n).le) hℓ_sum _)

/-- Strict monotonicity of `denjoyGapLiftLeft` when $\alpha$ is irrational and $\ell > 0$. -/
theorem strictMono_denjoyGapLiftLeft {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) : StrictMono (denjoyGapLiftLeft α ℓ) :=
  fun _ _ hxy ↦ (denjoyGapLiftLeft_le_denjoyGapLift α (fun n ↦ (hℓ_pos n).le) hℓ_sum _).trans_lt
    (denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hxy)

/-- Jump size at orbit lifts: $\varphi_+(n\alpha + m) - \varphi_-(n\alpha + m) = \ell_n$. -/
theorem denjoyGapLift_sub_denjoyGapLiftLeft_eq_self {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n) (hℓ_sum : Summable ℓ) (n m : ℤ) :
    denjoyGapLift α ℓ ((n : ℝ) * α + m) - denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) = ℓ n := by
  have hs1 := summable_denjoyGapLift α hℓ_nonneg hℓ_sum ((n : ℝ) * α + m)
  have hs2 := summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum ((n : ℝ) * α + m)
  rw [denjoyGapLift_def, denjoyGapLiftLeft_def, ← hs1.tsum_sub hs2]
  have hterm : ∀ k : ℤ,
      ℓ k * ((⌊(n : ℝ) * α + m - (k : ℝ) * α⌋ : ℝ) - (⌊-(k : ℝ) * α⌋ : ℝ)) -
        ℓ k * ((⌈(n : ℝ) * α + m - (k : ℝ) * α⌉ : ℝ) - 1 - (⌊-(k : ℝ) * α⌋ : ℝ)) =
        if k = n then ℓ n else 0 := fun k ↦ by
    split_ifs with hkn
    · subst k
      rw [show (n : ℝ) * α + m - (n : ℝ) * α = (m : ℝ) by ring,
        Int.floor_intCast, Int.ceil_intCast]; ring
    · have hnot : ∀ z : ℤ, (n : ℝ) * α + m - (k : ℝ) * α ≠ z := fun z hz ↦
        hkn (eq_of_int_mul_add_int_eq hα (by linarith : (n : ℝ) * α + m = (k : ℝ) * α + z)).1.symm
      have hlt : (⌊(n : ℝ) * α + m - (k : ℝ) * α⌋ : ℝ) < (n : ℝ) * α + m - (k : ℝ) * α :=
        lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hnot _))
      have hle_ceil : ((n : ℝ) * α + m - (k : ℝ) * α) ≤
          ((⌊(n : ℝ) * α + m - (k : ℝ) * α⌋ + 1 : ℤ) : ℝ) := by
        push_cast; exact (Int.lt_floor_add_one _).le
      have hceil : ⌈(n : ℝ) * α + m - (k : ℝ) * α⌉ = ⌊(n : ℝ) * α + m - (k : ℝ) * α⌋ + 1 :=
        le_antisymm (Int.ceil_le.mpr hle_ceil) (Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hlt))
      rw [hceil]; push_cast; ring
  simp_rw [hterm, tsum_ite_eq]

/-- Continuity off orbit lifts: $\varphi_-(x) = \varphi_+(x)$ whenever
$x \notin \mathbb{Z}\alpha + \mathbb{Z}$. -/
theorem denjoyGapLiftLeft_eq_denjoyGapLift_of_notMem (α : ℝ) {ℓ : ℤ → ℝ}
    (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n) (hℓ_sum : Summable ℓ) {x : ℝ}
    (hx : ∀ n m : ℤ, x ≠ (n : ℝ) * α + m) :
    denjoyGapLiftLeft α ℓ x = denjoyGapLift α ℓ x := by
  have hs1 := summable_denjoyGapLift α hℓ_nonneg hℓ_sum x
  have hs2 := summable_denjoyGapLiftLeft α hℓ_nonneg hℓ_sum x
  suffices denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x = 0 by linarith
  rw [denjoyGapLift_def, denjoyGapLiftLeft_def, ← hs1.tsum_sub hs2]
  have hzero : ∀ k : ℤ,
      ℓ k * ((⌊x - (k : ℝ) * α⌋ : ℝ) - (⌊-(k : ℝ) * α⌋ : ℝ)) -
        ℓ k * ((⌈x - (k : ℝ) * α⌉ : ℝ) - 1 - (⌊-(k : ℝ) * α⌋ : ℝ)) = 0 := fun k ↦ by
    have hlt : (⌊x - (k : ℝ) * α⌋ : ℝ) < x - (k : ℝ) * α :=
      lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hx k ⌊x - (k : ℝ) * α⌋ (by linarith)
    have hle_ceil : x - (k : ℝ) * α ≤ ((⌊x - (k : ℝ) * α⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact (Int.lt_floor_add_one _).le
    have hceil : ⌈x - (k : ℝ) * α⌉ = ⌊x - (k : ℝ) * α⌋ + 1 :=
      le_antisymm (Int.ceil_le.mpr hle_ceil) (Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hlt))
    rw [hceil]; push_cast; ring
  simp_rw [hzero, tsum_zero]

/-- Right-continuity of `denjoyGapLift`: $\lim_{y \to x^+} \varphi_+(y) = \varphi_+(x)$. -/
theorem tendsto_denjoyGapLift_nhdsGT (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (x : ℝ) :
    Tendsto (denjoyGapLift α ℓ) (𝓝[>] x) (𝓝 (denjoyGapLift α ℓ x)) := by
  refine tendsto_tsum_of_dominated_convergence (hℓ_sum.mul_left (|x| + 2)) (fun k ↦ ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x (sub_pos.mpr
      (Int.lt_floor_add_one (x - (k : ℝ) * α))))] with y hy
    have hfl : ⌊y - (k : ℝ) * α⌋ = ⌊x - (k : ℝ) * α⌋ := Int.floor_eq_iff.mpr
      ⟨(Int.floor_le _).trans (sub_le_sub_right hy.1.le _), by linarith [hy.2]⟩
    rw [hfl]
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_one x)] with y hy k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hℓ_nonneg k), mul_comm (|x| + 2) (ℓ k)]
    have hy_abs : |y| + 1 ≤ |x| + 2 := by
      have : |y| ≤ |x| + 1 := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le x],
        by linarith [hy.2, le_abs_self x]⟩
      linarith
    simpa [neg_mul] using mul_le_mul_of_nonneg_left
      ((abs_floor_sub_floor_le y ((k : ℝ) * α)).trans hy_abs) (hℓ_nonneg k)

/-- Left limit of `denjoyGapLift`: $\lim_{y \to x^-} \varphi_+(y) = \varphi_-(x)$. -/
theorem tendsto_denjoyGapLift_nhdsLT (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (x : ℝ) :
    Tendsto (denjoyGapLift α ℓ) (𝓝[<] x) (𝓝 (denjoyGapLiftLeft α ℓ x)) := by
  refine tendsto_tsum_of_dominated_convergence (hℓ_sum.mul_left (|x| + 2)) (fun k ↦ ?_) ?_
  · have hδ : 0 < (x - (k : ℝ) * α) - ((⌈x - (k : ℝ) * α⌉ : ℝ) - 1) :=
      sub_pos.mpr (by linarith [Int.ceil_lt_add_one (x - (k : ℝ) * α)])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x hδ)] with y hy
    have hfl : ⌊y - (k : ℝ) * α⌋ = ⌈x - (k : ℝ) * α⌉ - 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2, Int.le_ceil (x - (k : ℝ) * α)]⟩
    rw [hfl]; push_cast; rfl
  · filter_upwards [Ioo_mem_nhdsLT (sub_one_lt x)] with y hy k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hℓ_nonneg k), mul_comm (|x| + 2) (ℓ k)]
    have hy_abs : |y| + 1 ≤ |x| + 2 := by
      have : |y| ≤ |x| + 1 := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le x],
        by linarith [hy.2, le_abs_self x]⟩
      linarith
    simpa [neg_mul] using mul_le_mul_of_nonneg_left
      ((abs_floor_sub_floor_le y ((k : ℝ) * α)).trans hy_abs) (hℓ_nonneg k)

/-- Increment of `denjoyGapLift` over $[a, b]$ with $0 \le b - a < 1$:
$\varphi_+(b) - \varphi_+(a) = \sum_{n : \exists m,\, m + n\alpha \in (a, b]} \ell_n$. -/
theorem abs_denjoyGapLift_sub_eq_tsum (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) {a b : ℝ} (hab₀ : a ≤ b) (hab₁ : b - a < 1) :
    denjoyGapLift α ℓ b - denjoyGapLift α ℓ a =
      ∑' n : ℤ, @ite _ (∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc a b) (Classical.propDecidable _)
        (ℓ n) 0 := by
  have hsb := summable_denjoyGapLift α hℓ_nonneg hℓ_sum b
  have hsa := summable_denjoyGapLift α hℓ_nonneg hℓ_sum a
  rw [denjoyGapLift_def, denjoyGapLift_def, ← hsb.tsum_sub hsa]
  refine tsum_congr fun n ↦ ?_
  classical
  have h1 : (⌊b - (n : ℝ) * α⌋ : ℝ) - (⌊a - (n : ℝ) * α⌋ : ℝ) =
      if ∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc a b then 1 else 0 := by
    split_ifs with hex
    · rcases hex with ⟨m, ham, hmb⟩
      have hlt : ⌊a - (n : ℝ) * α⌋ < m := Int.floor_lt.mpr (by linarith)
      have hle : m ≤ ⌊b - (n : ℝ) * α⌋ := Int.le_floor.mpr (by linarith)
      have hlt2 : ⌊b - (n : ℝ) * α⌋ < ⌊a - (n : ℝ) * α⌋ + 2 := Int.floor_lt.mpr (by
        push_cast; linarith [Int.sub_one_lt_floor (a - (n : ℝ) * α)])
      rw [show ⌊b - (n : ℝ) * α⌋ = ⌊a - (n : ℝ) * α⌋ + 1 by omega]; push_cast; ring
    · push Not at hex
      have hnot : ((⌊a - (n : ℝ) * α⌋ + 1 : ℤ) : ℝ) > b - (n : ℝ) * α := by
        by_contra! hle
        have ha1 : a < ((⌊a - (n : ℝ) * α⌋ + 1 : ℤ) : ℝ) + (n : ℝ) * α := by
          push_cast; linarith [Int.lt_floor_add_one (a - (n : ℝ) * α)]
        have hb1 : ((⌊a - (n : ℝ) * α⌋ + 1 : ℤ) : ℝ) + (n : ℝ) * α ≤ b := by linarith
        exact hex (⌊a - (n : ℝ) * α⌋ + 1) ⟨ha1, hb1⟩
      have hle1 : ⌊b - (n : ℝ) * α⌋ ≤ ⌊a - (n : ℝ) * α⌋ := by
        have := Int.floor_lt.mpr hnot
        omega
      rw [le_antisymm hle1 (Int.floor_mono (sub_le_sub_right hab₀ _))]; ring
  rw [← mul_sub, show ((⌊b - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) -
      ((⌊a - (n : ℝ) * α⌋ : ℝ) - (⌊-(n : ℝ) * α⌋ : ℝ)) =
      (⌊b - (n : ℝ) * α⌋ : ℝ) - (⌊a - (n : ℝ) * α⌋ : ℝ) by ring, h1]
  split_ifs <;> simp

end DenjoyBlowupLift

section DenjoySemiConjAndHomeo

/-- `{x : ℝ | denjoyGapLift α ℓ x ≤ u}` is nonempty whenever $\ell \ge 0$, $\sum \ell = 1$. -/
lemma denjoyGapLift_sSup_nonempty (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    {x : ℝ | denjoyGapLift α ℓ x ≤ u}.Nonempty :=
  ⟨u - 1, (denjoyGapLift_le_add_one α hℓ_nonneg hℓ_sum hℓ_one (u - 1)).trans (by linarith)⟩

/-- `{x : ℝ | denjoyGapLift α ℓ x ≤ u}` is bounded above whenever $\ell \ge 0$, $\sum \ell = 1$. -/
lemma denjoyGapLift_sSup_bddAbove (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    BddAbove {x : ℝ | denjoyGapLift α ℓ x ≤ u} :=
  ⟨u + 1, fun x hx ↦ by
    have hx' : denjoyGapLift α ℓ x ≤ u := hx
    linarith [sub_one_le_denjoyGapLift α hℓ_nonneg hℓ_sum hℓ_one x]⟩

/-- Inverse semiconjugacy lift $H(u) = \sup\{x \in \mathbb{R} \mid \varphi_+(x) \le u\}$
bundled as a `CircleDeg1Lift` (falling back to `1` outside valid weights). -/
noncomputable def denjoySemiConjLift (α : ℝ) (ℓ : ℤ → ℝ) : CircleDeg1Lift :=
  @dite _ ((∀ n : ℤ, 0 ≤ ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1) (Classical.propDecidable _)
    (fun h ↦
      { toFun := fun u ↦ sSup {x : ℝ | denjoyGapLift α ℓ x ≤ u}
        monotone' := fun u v huv ↦ csSup_le_csSup (denjoyGapLift_sSup_bddAbove α h.1 h.2.1 h.2.2 v)
          (denjoyGapLift_sSup_nonempty α h.1 h.2.1 h.2.2 u)
          (fun _ hx ↦ (hx : denjoyGapLift α ℓ _ ≤ u).trans huv)
        map_add_one' := fun u ↦ by
          have hset : {x : ℝ | denjoyGapLift α ℓ x ≤ u + 1} =
              (fun y ↦ y + 1) '' {x : ℝ | denjoyGapLift α ℓ x ≤ u} := by
            ext x; simp only [mem_ofPred_eq, mem_image]
            refine ⟨fun hx ↦ ⟨x - 1, ?_, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
            · have := denjoyGapLift_add_one α h.1 h.2.1 h.2.2 (x - 1)
              rw [sub_add_cancel] at this; linarith
            · rw [← hyx, denjoyGapLift_add_one α h.1 h.2.1 h.2.2]; linarith
          rw [hset]
          have hne := denjoyGapLift_sSup_nonempty α h.1 h.2.1 h.2.2 u
          have hbdd := denjoyGapLift_sSup_bddAbove α h.1 h.2.1 h.2.2 u
          refine le_antisymm (csSup_le (hne.image _) ?_) ?_
          · rintro _ ⟨y, hy, rfl⟩
            have hle := le_csSup hbdd hy
            linarith
          · suffices sSup {x : ℝ | denjoyGapLift α ℓ x ≤ u} ≤
                sSup ((fun y ↦ y + 1) '' {x : ℝ | denjoyGapLift α ℓ x ≤ u}) - 1 by linarith
            have hbdd' : BddAbove ((fun y ↦ y + 1) '' {x : ℝ | denjoyGapLift α ℓ x ≤ u}) := by
              rw [← hset]; exact denjoyGapLift_sSup_bddAbove α h.1 h.2.1 h.2.2 (u + 1)
            refine csSup_le hne fun y hy ↦ ?_
            have hmem : y + 1 ≤ sSup ((fun y ↦ y + 1) '' {x : ℝ | denjoyGapLift α ℓ x ≤ u}) :=
              le_csSup hbdd' ⟨y, hy, rfl⟩
            linarith })
    (fun _ ↦ 1)

/-- Definitional evaluation of `denjoySemiConjLift` under valid weights. -/
theorem denjoySemiConjLift_apply (α : ℝ) {ℓ : ℤ → ℝ} (hℓ_nonneg : ∀ n : ℤ, 0 ≤ ℓ n)
    (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    denjoySemiConjLift α ℓ u = sSup {x : ℝ | denjoyGapLift α ℓ x ≤ u} := by
  classical
  have h : (∀ n : ℤ, 0 ≤ ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1 := ⟨hℓ_nonneg, hℓ_sum, hℓ_one⟩
  rw [denjoySemiConjLift, dite_eq_left h]; rfl

/-- Period-$1$ translation equivariance of `denjoySemiConjLift`. -/
theorem denjoySemiConjLift_map_add_one (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) :
    denjoySemiConjLift α ℓ (u + 1) = denjoySemiConjLift α ℓ u + 1 :=
  (denjoySemiConjLift α ℓ).map_add_one u

/-- Exact characterization of `denjoySemiConjLift α ℓ u = x`:
$H(u) = x$ iff $\varphi_-(x) \le u \le \varphi_+(x)$. -/
theorem denjoySemiConjLift_eq_iff {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (u x : ℝ) :
    denjoySemiConjLift α ℓ u = x ↔ denjoyGapLiftLeft α ℓ x ≤ u ∧ u ≤ denjoyGapLift α ℓ x := by
  have hℓ_nn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  rw [denjoySemiConjLift_apply α hℓ_nn hℓ_sum hℓ_one u]
  set S : Set ℝ := {y : ℝ | denjoyGapLift α ℓ y ≤ u}
  have hne : S.Nonempty := denjoyGapLift_sSup_nonempty α hℓ_nn hℓ_sum hℓ_one u
  have hbdd : BddAbove S := denjoyGapLift_sSup_bddAbove α hℓ_nn hℓ_sum hℓ_one u
  constructor
  · intro hsup
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        ((tendsto_denjoyGapLift_nhdsLT α hℓ_nn hℓ_sum x) (Ioi_mem_nhds hlt))
      have ha_lt : a < x := ha
      have hy_mem : (a + x) / 2 ∈ Ioo a x := ⟨by linarith, by linarith⟩
      have hgt_u : u < denjoyGapLift α ℓ ((a + x) / 2) := hsub hy_mem
      have hle_y : sSup S ≤ (a + x) / 2 := csSup_le hne fun z hz ↦ by
        by_contra! hyz
        have hfz : denjoyGapLift α ℓ ((a + x) / 2) < denjoyGapLift α ℓ z :=
          strictMono_denjoyGapLift hα hℓ_pos hℓ_sum hyz
        have hz_le : denjoyGapLift α ℓ z ≤ u := hz
        linarith
      linarith
    · by_contra! hlt
      obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((tendsto_denjoyGapLift_nhdsGT α hℓ_nn hℓ_sum x) (Iio_mem_nhds hlt))
      have hb_gt : x < b := hb
      have hy_S : (x + b) / 2 ∈ S := (hsub ⟨by linarith, by linarith⟩).le
      have hle_sup := le_csSup hbdd hy_S
      linarith
  · rintro ⟨hL, hR⟩
    refine le_antisymm (csSup_le hne fun y hy ↦ ?_) ?_
    · by_contra! hxy
      have hgt := strictMono_denjoyGapLift hα hℓ_pos hℓ_sum hxy
      have hy_le : denjoyGapLift α ℓ y ≤ u := hy
      linarith
    · by_contra! hlt
      have hy_S : (sSup S + x) / 2 ∈ S := (denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum
        (by linarith)).le.trans hL
      have hle_sup := le_csSup hbdd hy_S
      linarith

/-- Lower bracketing: $\varphi_-(H(u)) \le u$. -/
theorem denjoyGapLiftLeft_denjoySemiConjLift_le {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    denjoyGapLiftLeft α ℓ (denjoySemiConjLift α ℓ u) ≤ u :=
  ((denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u _).mp rfl).1

/-- Upper bracketing: $u \le \varphi_+(H(u))$. -/
theorem le_denjoyGapLift_denjoySemiConjLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    u ≤ denjoyGapLift α ℓ (denjoySemiConjLift α ℓ u) :=
  ((denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u _).mp rfl).2

/-- Continuity of `denjoySemiConjLift α ℓ` on $\mathbb{R}$. -/
theorem continuous_denjoySemiConjLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Continuous (denjoySemiConjLift α ℓ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let x₀ : ℝ := denjoySemiConjLift α ℓ u₀
  have h1 := denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum (by linarith : x₀ - ε < x₀)
  have h2 := denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum (by linarith : x₀ < x₀ + ε)
  have hL0 := denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one u₀
  have hR0 := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u₀
  let δ : ℝ := min (u₀ - denjoyGapLift α ℓ (x₀ - ε)) (denjoyGapLiftLeft α ℓ (x₀ + ε) - u₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu_lo : denjoyGapLift α ℓ (x₀ - ε) < u := by
    have hml := min_le_left (u₀ - denjoyGapLift α ℓ (x₀ - ε))
      (denjoyGapLiftLeft α ℓ (x₀ + ε) - u₀)
    linarith [(abs_lt.mp hu).1]
  have hu_hi : u < denjoyGapLiftLeft α ℓ (x₀ + ε) := by
    have hmr := min_le_right (u₀ - denjoyGapLift α ℓ (x₀ - ε))
      (denjoyGapLiftLeft α ℓ (x₀ + ε) - u₀)
    linarith [(abs_lt.mp hu).2]
  have h_lo_x : x₀ - ε < denjoySemiConjLift α ℓ u := by
    by_contra! hle
    have hmon := monotone_denjoyGapLift α (fun n ↦ (hℓ_pos n).le) hℓ_sum hle
    linarith [le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u]
  have h_hi_x : denjoySemiConjLift α ℓ u < x₀ + ε := by
    by_contra! hle
    have hmon := monotone_denjoyGapLiftLeft α (fun n ↦ (hℓ_pos n).le) hℓ_sum hle
    linarith [denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one u]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Left inverse property: $H(\varphi_+(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp] theorem denjoySemiConjLift_denjoyGapLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (x : ℝ) :
    denjoySemiConjLift α ℓ (denjoyGapLift α ℓ x) = x :=
  (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one _ _).mpr
    ⟨denjoyGapLiftLeft_le_denjoyGapLift α (fun n ↦ (hℓ_pos n).le) hℓ_sum x, le_rfl⟩

/-- Surjectivity of `denjoySemiConjLift α ℓ` onto $\mathbb{R}$. -/
theorem surjective_denjoySemiConjLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Surjective (denjoySemiConjLift α ℓ) :=
  fun x ↦ ⟨denjoyGapLift α ℓ x, denjoySemiConjLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one x⟩

/-- Denjoy semiconjugacy circle map $h : \mathbb{S} \to \mathbb{S}$ induced by
`denjoySemiConjLift α ℓ`. -/
noncomputable def denjoySemiConj (α : ℝ) (ℓ : ℤ → ℝ) : UnitAddCircle → UnitAddCircle :=
  (denjoySemiConjLift α ℓ).toCircle

/-- Definitional unfolding of `Dynamics.denjoySemiConj`. -/
lemma denjoySemiConj_def (α : ℝ) (ℓ : ℤ → ℝ) :
    denjoySemiConj α ℓ = (denjoySemiConjLift α ℓ).toCircle := rfl

/-- Evaluation of `denjoySemiConj α ℓ` on quotient representatives. -/
@[simp, grind =] lemma denjoySemiConj_coe (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) :
    denjoySemiConj α ℓ (u : UnitAddCircle) = (denjoySemiConjLift α ℓ u : UnitAddCircle) := rfl

/-- Continuity of `denjoySemiConj α ℓ`. -/
theorem continuous_denjoySemiConj {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Continuous (denjoySemiConj α ℓ) :=
  (denjoySemiConjLift α ℓ).continuous_toCircle
    (continuous_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one)

/-- Surjectivity of `denjoySemiConj α ℓ`. -/
theorem surjective_denjoySemiConj {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Surjective (denjoySemiConj α ℓ) :=
  (denjoySemiConjLift α ℓ).surjective_toCircle_of_continuous
    (continuous_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one)

private lemma preservesCyclicOrder_toCircle (F : CircleDeg1Lift) :
    Order.Circular.PreservesCyclicOrder F.toCircle := by
  rw [Order.Circular.preservesCyclicOrder_iff]
  intro a b c habc
  rcases (Order.Circular.btw_iff_eq_or_sbtw a b c).mp habc with rfl | rfl | rfl | hs
  · exact btw_refl_left _ _
  · exact btw_refl_right _ _
  · exact btw_refl_left_right _ _
  · rcases (isPositivelyOrientedTriple_iff_sbtw a b c).mpr hs with
      ⟨x, y, z, rfl, rfl, rfl, hxy, hyz, hzx⟩
    have h1 : F x ≤ F y := F.monotone hxy.le
    have h2 : F y ≤ F z := F.monotone hyz.le
    have h3 : F z ≤ F x + 1 := F.map_add_one x ▸ F.monotone hzx.le
    rcases eq_or_lt_of_le h1 with hxy' | hxy'
    · rw [F.toCircle_coe, F.toCircle_coe, hxy']; exact btw_refl_left _ _
    rcases eq_or_lt_of_le h2 with hyz' | hyz'
    · rw [F.toCircle_coe, F.toCircle_coe, hyz']; exact btw_refl_right _ _
    rcases eq_or_lt_of_le h3 with hzx' | hzx'
    · rw [F.toCircle_coe x, F.toCircle_coe z, hzx',
        show ((F x + 1 : ℝ) : UnitAddCircle) = (F x : UnitAddCircle) by simp]
      exact btw_refl_left_right _ _
    exact ((isPositivelyOrientedTriple_iff_sbtw _ _ _).mp
      ⟨F x, F y, F z, rfl, rfl, rfl, hxy', hyz', hzx'⟩).btw

/-- `denjoySemiConj α ℓ` preserves the canonical circular order on `UnitAddCircle`. -/
theorem preservesCyclicOrder_denjoySemiConj (α : ℝ) (ℓ : ℤ → ℝ) :
    Order.Circular.PreservesCyclicOrder (denjoySemiConj α ℓ) :=
  preservesCyclicOrder_toCircle (denjoySemiConjLift α ℓ)

/-- Wandering open gap arc $J_n = e((\varphi_-(n\alpha), \varphi_+(n\alpha)))$ on
`UnitAddCircle`. -/
noncomputable def denjoyGap (α : ℝ) (ℓ : ℤ → ℝ) (n : ℤ) : Set UnitAddCircle :=
  circleIoo (denjoyGapLiftLeft α ℓ ((n : ℝ) * α)) (denjoyGapLift α ℓ ((n : ℝ) * α))

/-- Definitional unfolding of `Dynamics.denjoyGap`. -/
lemma denjoyGap_def (α : ℝ) (ℓ : ℤ → ℝ) (n : ℤ) :
    denjoyGap α ℓ n =
      circleIoo (denjoyGapLiftLeft α ℓ ((n : ℝ) * α)) (denjoyGapLift α ℓ ((n : ℝ) * α)) := rfl

/-- Denjoy minimal set
$\Omega_{\alpha,\ell} = \mathbb{S} \setminus \bigcup_{n \in \mathbb{Z}} J_n$. -/
noncomputable def denjoyMinimalSet (α : ℝ) (ℓ : ℤ → ℝ) : Set UnitAddCircle :=
  (⋃ n : ℤ, denjoyGap α ℓ n)ᶜ

/-- Definitional unfolding of `Dynamics.denjoyMinimalSet`. -/
lemma denjoyMinimalSet_def (α : ℝ) (ℓ : ℤ → ℝ) :
    denjoyMinimalSet α ℓ = (⋃ n : ℤ, denjoyGap α ℓ n)ᶜ := rfl

/-- Membership characterization for `Dynamics.denjoyMinimalSet`. -/
@[simp, grind =] lemma mem_denjoyMinimalSet_iff (α : ℝ) (ℓ : ℤ → ℝ) (z : UnitAddCircle) :
    z ∈ denjoyMinimalSet α ℓ ↔ ∀ n : ℤ, z ∉ denjoyGap α ℓ n := by
  simp [denjoyMinimalSet_def]

/-- Fiber of `denjoySemiConj α ℓ` over $e(n\alpha)$ equals the closed gap arc
`circleIcc (φ₋(nα)) (φ₊(nα))`. -/
theorem denjoySemiConj_preimage_orbit {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (n : ℤ) :
    denjoySemiConj α ℓ ⁻¹' {((n : ℝ) * α : UnitAddCircle)} =
      circleIcc (denjoyGapLiftLeft α ℓ ((n : ℝ) * α)) (denjoyGapLift α ℓ ((n : ℝ) * α)) := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H u =>
  rw [mem_preimage, mem_singleton_iff, denjoySemiConj_coe,
    UnitAddCircle.coe_eq_coe_iff_exists_int_sub, mem_circleIcc_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hbr := (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u ((n : ℝ) * α + k)).mp
      (by linarith)
    rw [denjoyGapLiftLeft_add_int α (fun j ↦ (hℓ_pos j).le) hℓ_sum hℓ_one,
      denjoyGapLift_add_int α (fun j ↦ (hℓ_pos j).le) hℓ_sum hℓ_one] at hbr
    exact ⟨u - k, ⟨by linarith [hbr.1], by linarith [hbr.2]⟩, UnitAddCircle.coe_sub_int u k⟩
  · rintro ⟨v, ⟨hv1, hv2⟩, hvz⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u v).mp hvz.symm
    have hbr : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + k) ≤ u ∧
        u ≤ denjoyGapLift α ℓ ((n : ℝ) * α + k) := by
      rw [denjoyGapLiftLeft_add_int α (fun j ↦ (hℓ_pos j).le) hℓ_sum hℓ_one,
        denjoyGapLift_add_int α (fun j ↦ (hℓ_pos j).le) hℓ_sum hℓ_one]
      exact ⟨by linarith, by linarith⟩
    exact ⟨k, by rw [(denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u _).mpr hbr]; ring⟩

/-- Away from the orbit of $0$, every fiber of `denjoySemiConj α ℓ` is a singleton. -/
theorem denjoySemiConj_preimage_not_mem_orbit {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {z : UnitAddCircle} (hz : z ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle))) :
    (denjoySemiConj α ℓ ⁻¹' {z}).Subsingleton := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  have hx : ∀ n m : ℤ, x ≠ (n : ℝ) * α + m := fun n m heq ↦
    hz ⟨n, (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((n : ℝ) * α) x).mpr
      ⟨-m, by push_cast; linarith⟩⟩
  intro u₁ hu₁ u₂ hu₂
  induction u₁ using QuotientAddGroup.induction_on with | H v₁ =>
  induction u₂ using QuotientAddGroup.induction_on with | H v₂ =>
  rw [mem_preimage, mem_singleton_iff, denjoySemiConj_coe,
    UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at hu₁ hu₂
  rcases hu₁ with ⟨k₁, hk₁⟩
  rcases hu₂ with ⟨k₂, hk₂⟩
  have h1 := (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one v₁ (x + k₁)).mp (by linarith)
  have h2 := (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one v₂ (x + k₂)).mp (by linarith)
  have heq_lr := denjoyGapLiftLeft_eq_denjoyGapLift_of_notMem α (fun n ↦ (hℓ_pos n).le) hℓ_sum hx
  rw [denjoyGapLiftLeft_add_int α (fun n ↦ (hℓ_pos n).le) hℓ_sum hℓ_one,
    denjoyGapLift_add_int α (fun n ↦ (hℓ_pos n).le) hℓ_sum hℓ_one, heq_lr] at h1 h2
  have hv1 : v₁ = denjoyGapLift α ℓ x + k₁ := le_antisymm h1.2 h1.1
  have hv2 : v₂ = denjoyGapLift α ℓ x + k₂ := le_antisymm h2.2 h2.1
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub v₁ v₂).mpr
    ⟨k₁ - k₂, by rw [hv1, hv2]; push_cast; ring⟩

/-- The wandering open gaps `denjoyGap α ℓ n` ($n \in \mathbb{Z}$) are pairwise disjoint. -/
theorem denjoyGap_pairwiseDisjoint {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Pairwise (Disjoint on denjoyGap α ℓ) := by
  intro m n hmn
  have hsub (k : ℤ) : denjoyGap α ℓ k ⊆ denjoySemiConj α ℓ ⁻¹' {((k : ℝ) * α : UnitAddCircle)} := by
    rw [denjoyGap_def, denjoySemiConj_preimage_orbit hα hℓ_pos hℓ_sum hℓ_one]
    exact circleIoo_subset_circleIcc _ _
  have hne : ((m : ℝ) * α : UnitAddCircle) ≠ ((n : ℝ) * α : UnitAddCircle) := by
    intro heq
    obtain ⟨k, hk⟩ :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((m : ℝ) * α) ((n : ℝ) * α)).mp heq
    have hlin : (m : ℝ) * α + ((0 : ℤ) : ℝ) = (n : ℝ) * α + (k : ℝ) := by
      rw [Int.cast_zero, add_zero]; linarith
    exact hmn (eq_of_int_mul_add_int_eq hα hlin).1
  exact Set.disjoint_left.mpr fun z hzm hzn ↦
    hne ((Set.mem_singleton_iff.mp (hsub m hzm)).symm.trans (Set.mem_singleton_iff.mp (hsub n hzn)))

/-- Explicit piecewise-affine degree-1 lift of the Denjoy homeomorphism on $\mathbb{R}$
(falling back to `1` outside valid weights). -/
noncomputable def denjoyHomeoLift (α : ℝ) (ℓ : ℤ → ℝ) : CircleDeg1Lift :=
  @dite _ (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1)
    (Classical.propDecidable _)
    (fun h ↦
      let hα := h.1; let hpos := h.2.1; let hsum := h.2.2.1; let hone := h.2.2.2
      let hnn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hpos n).le
      let F : ℝ → ℝ := fun u ↦
        let x := denjoySemiConjLift α ℓ u
        let L := denjoyGapLiftLeft α ℓ x
        let R := denjoyGapLift α ℓ x
        if L = R then denjoyGapLift α ℓ (x + α)
        else
          let t := (u - L) / (R - L)
          (1 - t) * denjoyGapLiftLeft α ℓ (x + α) + t * denjoyGapLift α ℓ (x + α)
      have hbounds (u : ℝ) :
          denjoyGapLiftLeft α ℓ (denjoySemiConjLift α ℓ u + α) ≤ F u ∧
            F u ≤ denjoyGapLift α ℓ (denjoySemiConjLift α ℓ u + α) := by
        dsimp [F]
        set x := denjoySemiConjLift α ℓ u
        set L := denjoyGapLiftLeft α ℓ x
        set R := denjoyGapLift α ℓ x
        have hLR : L ≤ R := denjoyGapLiftLeft_le_denjoyGapLift α hnn hsum x
        have hLR' := denjoyGapLiftLeft_le_denjoyGapLift α hnn hsum (x + α)
        split_ifs with heq
        · exact ⟨hLR', le_rfl⟩
        · have hlt : L < R := lt_of_le_of_ne hLR heq
          have huL := denjoyGapLiftLeft_denjoySemiConjLift_le hα hpos hsum hone u
          have huR := le_denjoyGapLift_denjoySemiConjLift hα hpos hsum hone u
          have ht0 : 0 ≤ (u - L) / (R - L) := div_nonneg (sub_nonneg.mpr huL) (sub_pos.mpr hlt).le
          have ht1 : (u - L) / (R - L) ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
          exact ⟨by nlinarith, by nlinarith⟩
      { toFun := F
        monotone' := fun u₁ u₂ hu ↦ by
          rcases eq_or_lt_of_le hu with rfl | _
          · exact le_rfl
          have hx_le := (denjoySemiConjLift α ℓ).monotone hu
          rcases eq_or_lt_of_le hx_le with hxeq | hxlt
          · dsimp [F]
            set x := denjoySemiConjLift α ℓ u₁
            have hx2 : denjoySemiConjLift α ℓ u₂ = x := hxeq.symm
            rw [hx2]
            set L := denjoyGapLiftLeft α ℓ x
            set R := denjoyGapLift α ℓ x
            have hL1 := denjoyGapLiftLeft_denjoySemiConjLift_le hα hpos hsum hone u₁
            have hR2 := le_denjoyGapLift_denjoySemiConjLift hα hpos hsum hone u₂
            change L ≤ u₁ at hL1; rw [hx2] at hR2
            have hLR : L < R := by linarith
            rw [ite_eq_right hLR.ne, ite_eq_right hLR.ne]
            have ht_le : (u₁ - L) / (R - L) ≤ (u₂ - L) / (R - L) :=
              div_le_div_of_nonneg_right (sub_le_sub_right hu L) (sub_pos.mpr hLR).le
            have hLR' := denjoyGapLiftLeft_le_denjoyGapLift α hnn hsum (x + α)
            nlinarith
          · exact (hbounds u₁).2.trans
              ((denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hpos hsum (by linarith)).le.trans
                (hbounds u₂).1)
        map_add_one' := fun u ↦ by
          dsimp [F]
          rw [denjoySemiConjLift_map_add_one,
            denjoyGapLiftLeft_add_one α hnn hsum hone,
            denjoyGapLift_add_one α hnn hsum hone,
            show denjoySemiConjLift α ℓ u + 1 + α = (denjoySemiConjLift α ℓ u + α) + 1 by ring,
            denjoyGapLiftLeft_add_one α hnn hsum hone,
            denjoyGapLift_add_one α hnn hsum hone]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; exact h2 (by linarith)
          · exfalso; exact h1 (by linarith)
          · set x := denjoySemiConjLift α ℓ u
            have ht : (u + 1 - (denjoyGapLiftLeft α ℓ x + 1)) /
                (denjoyGapLift α ℓ x + 1 - (denjoyGapLiftLeft α ℓ x + 1)) =
                (u - denjoyGapLiftLeft α ℓ x) /
                  (denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x) := by
              ring_nf
            rw [ht]; ring })
    (fun _ ↦ 1)

/-- Pointwise evaluation of `denjoyHomeoLift α ℓ` under valid Denjoy weights. -/
theorem denjoyHomeoLift_apply {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    denjoyHomeoLift α ℓ u =
      let x := denjoySemiConjLift α ℓ u
      let L := denjoyGapLiftLeft α ℓ x
      let R := denjoyGapLift α ℓ x
      if L = R then denjoyGapLift α ℓ (x + α)
      else
        let t := (u - L) / (R - L)
        (1 - t) * denjoyGapLiftLeft α ℓ (x + α) + t * denjoyGapLift α ℓ (x + α) := by
  classical
  have h : Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1 :=
    ⟨hα, hℓ_pos, hℓ_sum, hℓ_one⟩
  rw [denjoyHomeoLift, dite_eq_left h]; rfl

private lemma denjoyHomeoLift_between {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    denjoyGapLiftLeft α ℓ (denjoySemiConjLift α ℓ u + α) ≤ denjoyHomeoLift α ℓ u ∧
      denjoyHomeoLift α ℓ u ≤ denjoyGapLift α ℓ (denjoySemiConjLift α ℓ u + α) := by
  have hnn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
  dsimp only
  set x := denjoySemiConjLift α ℓ u
  set L := denjoyGapLiftLeft α ℓ x
  set R := denjoyGapLift α ℓ x
  have hLR' := denjoyGapLiftLeft_le_denjoyGapLift α hnn hℓ_sum (x + α)
  split_ifs with heq
  · exact ⟨hLR', le_rfl⟩
  · have hlt := lt_of_le_of_ne (denjoyGapLiftLeft_le_denjoyGapLift α hnn hℓ_sum x) heq
    have huL := denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one u
    have huR := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u
    have ht0 : 0 ≤ (u - L) / (R - L) := div_nonneg (sub_nonneg.mpr huL) (sub_pos.mpr hlt).le
    have ht1 : (u - L) / (R - L) ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_int_add_int_mul_iff_add_alpha {α : ℝ} (x : ℝ) :
    (∃ n m : ℤ, x = (n : ℝ) * α + m) ↔ (∃ n m : ℤ, x + α = (n : ℝ) * α + m) :=
  ⟨fun ⟨n, m, h⟩ ↦ ⟨n + 1, m, by push_cast; linarith⟩,
   fun ⟨n, m, h⟩ ↦ ⟨n - 1, m, by push_cast; linarith⟩⟩

/-- Strict monotonicity of `denjoyHomeoLift α ℓ`. -/
theorem strictMono_denjoyHomeoLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    StrictMono (denjoyHomeoLift α ℓ) := by
  have hnn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  intro u₁ u₂ hu
  have hx_le := (denjoySemiConjLift α ℓ).monotone hu.le
  rcases eq_or_lt_of_le hx_le with hxeq | hxlt
  · rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one,
      denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
    set x := denjoySemiConjLift α ℓ u₁
    have hx2 : denjoySemiConjLift α ℓ u₂ = x := hxeq.symm
    rw [hx2]
    set L := denjoyGapLiftLeft α ℓ x
    set R := denjoyGapLift α ℓ x
    have hL1 := denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one u₁
    have hR2 := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u₂
    change L ≤ u₁ at hL1; rw [hx2] at hR2
    have hLR : L < R := by linarith
    dsimp only
    rw [ite_eq_right hLR.ne, ite_eq_right hLR.ne]
    have hx_mem : ∃ n m : ℤ, x = (n : ℝ) * α + m := by
      by_contra! hnot
      exact hLR.ne (denjoyGapLiftLeft_eq_denjoyGapLift_of_notMem α hnn hℓ_sum hnot)
    obtain ⟨n, m, hnm⟩ := (exists_int_add_int_mul_iff_add_alpha x).mp hx_mem
    have hjump : denjoyGapLift α ℓ (x + α) - denjoyGapLiftLeft α ℓ (x + α) = ℓ n := by
      rw [hnm]; exact denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n m
    have hLR' : denjoyGapLiftLeft α ℓ (x + α) < denjoyGapLift α ℓ (x + α) := by
      linarith [hℓ_pos n]
    have ht_lt : (u₁ - L) / (R - L) < (u₂ - L) / (R - L) :=
      div_lt_div_of_pos_right (sub_lt_sub_right hu L) (sub_pos.mpr hLR)
    nlinarith
  · exact (denjoyHomeoLift_between hα hℓ_pos hℓ_sum hℓ_one u₁).2.trans_lt
      ((denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum (by linarith)).trans_le
        (denjoyHomeoLift_between hα hℓ_pos hℓ_sum hℓ_one u₂).1)

/-- Surjectivity of `denjoyHomeoLift α ℓ` onto $\mathbb{R}$. -/
theorem surjective_denjoyHomeoLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Surjective (denjoyHomeoLift α ℓ) := by
  have hnn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  intro v
  let y : ℝ := denjoySemiConjLift α ℓ v
  let x : ℝ := y - α
  have hy_eq : x + α = y := sub_add_cancel y α
  have hL := denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one v
  have hR := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one v
  by_cases heq : denjoyGapLiftLeft α ℓ y = denjoyGapLift α ℓ y
  · have hv : v = denjoyGapLift α ℓ y := le_antisymm hR (heq ▸ hL)
    have hx_not : ∀ n m : ℤ, x ≠ (n : ℝ) * α + m := fun n m hx ↦ by
      obtain ⟨n', m', hy⟩ := (exists_int_add_int_mul_iff_add_alpha x).mp ⟨n, m, hx⟩
      rw [hy_eq] at hy
      have hj := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n' m'
      rw [← hy, heq, sub_self] at hj
      exact (hℓ_pos n').ne' hj.symm
    have hLR_x := denjoyGapLiftLeft_eq_denjoyGapLift_of_notMem α hnn hℓ_sum hx_not
    refine ⟨denjoyGapLift α ℓ x, ?_⟩
    rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
    dsimp only
    rw [denjoySemiConjLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one x, ite_eq_left hLR_x, hy_eq, ← hv]
  · have hy_lt := lt_of_le_of_ne (denjoyGapLiftLeft_le_denjoyGapLift α hnn hℓ_sum y) heq
    have hy_mem : ∃ n m : ℤ, y = (n : ℝ) * α + m := by
      by_contra! hnot
      exact heq (denjoyGapLiftLeft_eq_denjoyGapLift_of_notMem α hnn hℓ_sum hnot)
    obtain ⟨n, m, hnm⟩ := (exists_int_add_int_mul_iff_add_alpha x).mpr (hy_eq.symm ▸ hy_mem)
    have hjump_x : denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x = ℓ n := by
      rw [hnm]; exact denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n m
    have hLR_x : denjoyGapLiftLeft α ℓ x < denjoyGapLift α ℓ x := by linarith [hℓ_pos n]
    let s : ℝ := (v - denjoyGapLiftLeft α ℓ y) / (denjoyGapLift α ℓ y - denjoyGapLiftLeft α ℓ y)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hL) (sub_pos.mpr hy_lt).le
    have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hy_lt)).mpr (by linarith)
    let u : ℝ := (1 - s) * denjoyGapLiftLeft α ℓ x + s * denjoyGapLift α ℓ x
    have hu_eq : denjoySemiConjLift α ℓ u = x :=
      (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u x).mpr
        ⟨by dsimp [u]; nlinarith, by dsimp [u]; nlinarith⟩
    refine ⟨u, ?_⟩
    rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
    dsimp only
    rw [hu_eq, ite_eq_right hLR_x.ne, hy_eq]
    have ht_eq : (u - denjoyGapLiftLeft α ℓ x) /
        (denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x) = s := by
      dsimp [u]
      have hne : denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x ≠ 0 := (sub_pos.mpr hLR_x).ne'
      field_simp [hne]; ring
    rw [ht_eq]
    dsimp [s]
    have hne' : denjoyGapLift α ℓ y - denjoyGapLiftLeft α ℓ y ≠ 0 := (sub_pos.mpr hy_lt).ne'
    field_simp [hne']; ring

/-- Bijectivity of `denjoyHomeoLift α ℓ`. -/
theorem bijective_denjoyHomeoLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Bijective (denjoyHomeoLift α ℓ) :=
  ⟨(strictMono_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one).injective,
    surjective_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one⟩

/-- Continuity of `denjoyHomeoLift α ℓ`. -/
theorem continuous_denjoyHomeoLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Continuous (denjoyHomeoLift α ℓ) :=
  (denjoyHomeoLift α ℓ).continuous_iff_surjective.mpr
    (surjective_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one)

/-- Lifted semiconjugacy: $H(F(u)) = H(u) + \alpha$ for all $u \in \mathbb{R}$. -/
theorem denjoySemiConjLift_denjoyHomeoLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (u : ℝ) :
    denjoySemiConjLift α ℓ (denjoyHomeoLift α ℓ u) = denjoySemiConjLift α ℓ u + α :=
  (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one _ _).mpr
    (denjoyHomeoLift_between hα hℓ_pos hℓ_sum hℓ_one u)

/-- Explicit Denjoy circle homeomorphism $f_{\alpha,\ell} : \mathbb{S} \simeq_t \mathbb{S}$
constructed from `denjoyHomeoLift α ℓ` (falling back to `Homeomorph.refl` outside valid weights). -/
noncomputable def denjoyHomeo (α : ℝ) (ℓ : ℤ → ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  @dite _ (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1)
    (Classical.propDecidable _)
    (fun h ↦ (denjoyHomeoLift α ℓ).toHomeomorphOfBijective
      (bijective_denjoyHomeoLift h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ Homeomorph.refl UnitAddCircle)

/-- Definitional unfolding of `Dynamics.denjoyHomeo`. -/
lemma denjoyHomeo_def (α : ℝ) (ℓ : ℤ → ℝ) :
    denjoyHomeo α ℓ =
      @dite _ (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1)
        (Classical.propDecidable _)
        (fun h ↦ (denjoyHomeoLift α ℓ).toHomeomorphOfBijective
          (bijective_denjoyHomeoLift h.1 h.2.1 h.2.2.1 h.2.2.2))
        (fun _ ↦ Homeomorph.refl UnitAddCircle) := rfl

/-- Coercion of `denjoyHomeo α ℓ` to a circle map agrees with `(denjoyHomeoLift α ℓ).toCircle`. -/
@[simp, grind =] theorem denjoyHomeo_coe {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    ⇑(denjoyHomeo α ℓ) = (denjoyHomeoLift α ℓ).toCircle := by
  classical
  have h : Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1 :=
    ⟨hα, hℓ_pos, hℓ_sum, hℓ_one⟩
  rw [denjoyHomeo_def, dite_eq_left h, CircleDeg1Lift.coe_toHomeomorphOfBijective]

/-- `denjoyHomeo α ℓ` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_denjoyHomeo {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    IsOrientationPreservingCircleHomeo (denjoyHomeo α ℓ) := by
  rw [denjoyHomeo_coe hα hℓ_pos hℓ_sum hℓ_one]
  exact (denjoyHomeoLift α ℓ).isOrientationPreservingCircleHomeo_toCircle
    (bijective_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one)

/-- Semiconjugacy $h \circ f_{\alpha,\ell} = R_\alpha \circ h$. -/
theorem semiconj_denjoySemiConj_denjoyHomeo {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Semiconj (denjoySemiConj α ℓ) (denjoyHomeo α ℓ) (circleRotation α) := by
  intro z
  induction z using QuotientAddGroup.induction_on with | H u =>
  rw [denjoyHomeo_coe hα hℓ_pos hℓ_sum hℓ_one, CircleDeg1Lift.toCircle_coe,
    denjoySemiConj_coe, denjoySemiConj_coe,
    denjoySemiConjLift_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one u,
    circleRotation_coe, add_comm]

/-- `denjoyHomeo α ℓ` maps the $n$-th wandering open gap onto the $(n+1)$-th gap. -/
theorem image_denjoyHomeo_denjoyGap {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (n : ℤ) :
    denjoyHomeo α ℓ '' denjoyGap α ℓ n = denjoyGap α ℓ (n + 1) := by
  rw [denjoyHomeo_coe hα hℓ_pos hℓ_sum hℓ_one, denjoyGap_def, denjoyGap_def]
  let L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α)
  let R := denjoyGapLift α ℓ ((n : ℝ) * α)
  let L' := denjoyGapLiftLeft α ℓ (((n + 1 : ℤ) : ℝ) * α)
  let R' := denjoyGapLift α ℓ (((n + 1 : ℤ) : ℝ) * α)
  have hLR : L < R := by
    have := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα (fun k ↦ (hℓ_pos k).le) hℓ_sum n 0
    simp only [Int.cast_zero, add_zero] at this
    linarith [hℓ_pos n]
  have hL_eq : denjoyHomeoLift α ℓ L = L' := by
    rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
    dsimp only
    rw [(denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one L ((n : ℝ) * α)).mpr ⟨le_rfl, hLR.le⟩,
      ite_eq_right hLR.ne]
    have hL' : L' = denjoyGapLiftLeft α ℓ ((n : ℝ) * α + α) := by
      dsimp [L']; congr 2; push_cast; ring
    rw [← hL']; ring
  have hR_eq : denjoyHomeoLift α ℓ R = R' := by
    rw [denjoyHomeoLift_apply hα hℓ_pos hℓ_sum hℓ_one]
    dsimp only
    rw [(denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one R ((n : ℝ) * α)).mpr ⟨hLR.le, le_rfl⟩,
      ite_eq_right hLR.ne]
    have hx : (n : ℝ) * α + α = ((n + 1 : ℤ) : ℝ) * α := by push_cast; ring
    rw [div_self (sub_pos.mpr hLR).ne']; simp [hx, R']
  have himg_Ioo : denjoyHomeoLift α ℓ '' Ioo L R = Ioo L' R' := by
    rw [← hL_eq, ← hR_eq]
    have hsm := strictMono_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one
    have hsurj := surjective_denjoyHomeoLift hα hℓ_pos hℓ_sum hℓ_one
    let H := Equiv.ofBijective (denjoyHomeoLift α ℓ) ⟨hsm.injective, hsurj⟩
    ext v
    have hHv : denjoyHomeoLift α ℓ (H.symm v) = v := H.apply_symm_apply v
    refine ⟨by rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hsm hu1, hsm hu2⟩, fun ⟨hv1, hv2⟩ ↦ ?_⟩
    exact ⟨H.symm v, ⟨hsm.lt_iff_lt.mp (hHv.symm ▸ hv1), hsm.lt_iff_lt.mp (hHv.symm ▸ hv2)⟩, hHv⟩
  ext z
  simp only [mem_image, mem_circleIoo_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [CircleDeg1Lift.toCircle_coe]
    exact ⟨denjoyHomeoLift α ℓ u, himg_Ioo ▸ ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := himg_Ioo.symm ▸ hv
    exact ⟨(u : UnitAddCircle), ⟨u, hu, rfl⟩, CircleDeg1Lift.toCircle_coe _ u⟩

end DenjoySemiConjAndHomeo

end Dynamics
