module

public import PaperLib.Analysis.Calculus.MultiIndexRemainder
public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Analysis.Holder.IntervalHolder

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multivariate Hölder Spaces, Closed $\ell_q$ Balls, and Multi-Index Taylor Remainder Bounds

This module develops closed $\ell_q$ balls on `EuclideanSpace ℝ (Fin d)`, multivariate
$\beta$-Hölder spaces $\Sigma(\beta, L)$ with respect to $\ell_q$ norms, and sharp multi-index
Taylor remainder and increment bounds:

1. **Closed $\ell_q$ balls (`Convex.closedLpBall`)**: order, convexity (`1 ≤ q`), closedness,
   compactness, and measurability (`0 < q`).
2. **Multivariate $\beta$-Hölder spaces (`Real.IsMvHolderOn`, `Real.mvHolderSeminorm`)**:
   regularity, algebraic closure on open sets, $\ell_q$ monotonicity, and order lowering.
3. **Multi-index Taylor remainder (`MultiIndex.taylorRemainder`)**: unified Taylor decomposition,
   sharp remainder and increment bounds, and order-lowered variants.
4. **Concrete 2D witnesses**: quadratic witness, remainder check, and `x ↦ ‖x‖` non-example.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal

/-! ### 1. Closed $\ell_q$ Balls -/

namespace Convex

variable {d : ℕ}

/-- The closed $\ell_q$ ball of radius `r` centered at `x` in `EuclideanSpace ℝ (Fin d)`. -/
def closedLpBall (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | lpNorm q (y - x) ≤ r}

/-- Definitional unfolding of `Convex.closedLpBall`. -/
theorem closedLpBall_def (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    closedLpBall q x r = {y | lpNorm q (y - x) ≤ r} := by rfl

/-- Membership characterization for `Convex.closedLpBall`. -/
@[simp, grind =]
theorem mem_closedLpBall_iff {q : ℝ≥0∞} {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    y ∈ closedLpBall q x r ↔ lpNorm q (y - x) ≤ r := by rfl

/-- The center belongs to `Convex.closedLpBall q x r` whenever `0 ≤ r`. -/
theorem mem_closedLpBall_self (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedLpBall q x r := by simpa using hr

/-- Monotonicity of `Convex.closedLpBall` in the radius. -/
theorem closedLpBall_mono (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : closedLpBall q x r₁ ⊆ closedLpBall q x r₂ :=
  fun _ hy ↦ (mem_closedLpBall_iff.mp hy).trans hr

/-- Any point in `Convex.closedLpBall q x r` witnesses `0 ≤ r`. -/
theorem closedLpBall_nonneg {q : ℝ≥0∞} {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hy : y ∈ closedLpBall q x r) : 0 ≤ r :=
  (lpNorm_nonneg q (y - x)).trans (mem_closedLpBall_iff.mp hy)

/-- A closed $\ell_q$ ball of radius `0` is the singleton `{x}`. -/
@[simp, grind =]
theorem closedLpBall_zero (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    closedLpBall q x 0 = {x} := by
  ext y; rw [mem_closedLpBall_iff, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ sub_eq_zero.mp ((lpNorm_eq_zero_iff q (y - x)).mp
    (le_antisymm hy (lpNorm_nonneg q (y - x)))), fun hy ↦ by subst hy; simp⟩

/-- Radial segments from `x` to any point of `Convex.closedLpBall q x r` stay in the ball for
`1 ≤ q`. -/
theorem segment_mem_closedLpBall {q : ℝ≥0∞} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hy : y ∈ closedLpBall q x r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ closedLpBall q x r := by
  rw [mem_closedLpBall_iff, add_sub_cancel_left, lpNorm_smul hq, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (lpNorm_nonneg q _)).trans
    (by simpa using mem_closedLpBall_iff.mp hy)

/-- Closed $\ell_q$ balls are convex for `1 ≤ q`. -/
theorem convex_closedLpBall {q : ℝ≥0∞} (hq : 1 ≤ q) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Convex ℝ (closedLpBall q x r) := by
  intro y hy z hz a b ha hb hab; rw [mem_closedLpBall_iff] at hy hz ⊢
  rw [show a • y + b • z - x = a • (y - x) + b • (z - x) from by
    calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by module]
  refine (lpNorm_add_le hq _ _).trans ?_
  rw [lpNorm_smul hq, lpNorm_smul hq, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
    (mul_le_mul_of_nonneg_left hz hb)).trans_eq (by rw [← add_mul, hab, one_mul])

private lemma continuous_lpNorm_of_pos {q : ℝ≥0∞} (hq : 0 < q) :
    Continuous (lpNorm q : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · have : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
    exact (funext (lpNorm_def ⊤) : (lpNorm ⊤ : EuclideanSpace ℝ (Fin d) → ℝ) = _) ▸
      continuous_norm.comp ((PiLp.continuous_toLp ⊤ _).comp (PiLp.continuous_ofLp 2 _))
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    rw [show (lpNorm q : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ (∑ i : Fin d, |x i| ^ q.toReal) ^ (1 / q.toReal) from funext fun x ↦ by
      rw [← lpNorm_rpow_eq_sum hq hqt x, ← Real.rpow_mul (lpNorm_nonneg q x),
        mul_one_div_cancel hqr.ne', Real.rpow_one]]
    exact Continuous.rpow_const (continuous_finsetSum univ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).abs.rpow_const (fun _ ↦ .inr hqr.le))
      (fun _ ↦ .inr (one_div_nonneg.mpr hqr.le))

/-- Closed $\ell_q$ balls are closed sets for every `0 < q`. -/
theorem isClosed_closedLpBall {q : ℝ≥0∞} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (closedLpBall q x r) :=
  isClosed_Iic.preimage ((continuous_lpNorm_of_pos hq).comp (continuous_id.sub continuous_const))

private lemma norm_le_sqrt_card_mul_lpNorm {q : ℝ≥0∞} (hq : 0 < q)
    (u : EuclideanSpace ℝ (Fin d)) : ‖u‖ ≤ √(d : ℝ) * lpNorm q u := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (lpNorm_nonneg q u),
    ← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ show ‖u.ofLp i‖ ^ 2 ≤ lpNorm q u ^ 2 by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lpNorm hq u i) 2).trans_eq
    (by simp))

/-- Closed $\ell_q$ balls are compact in `EuclideanSpace ℝ (Fin d)` for every `0 < q`. -/
theorem isCompact_closedLpBall {q : ℝ≥0∞} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (closedLpBall q x r) :=
  (isCompact_closedBall x (√(d : ℝ) * r)).of_isClosed_subset (isClosed_closedLpBall hq x r)
    fun y hy ↦ Metric.mem_closedBall.mpr <| by
      rw [dist_eq_norm]; exact (norm_le_sqrt_card_mul_lpNorm hq (y - x)).trans
        (mul_le_mul_of_nonneg_left (mem_closedLpBall_iff.mp hy) (Real.sqrt_nonneg _))

/-- Closed $\ell_q$ balls are Borel measurable for every `0 < q`. -/
theorem measurableSet_closedLpBall {q : ℝ≥0∞} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : MeasurableSet (closedLpBall q x r) :=
  (isClosed_closedLpBall hq x r).measurableSet

end Convex

/-! ### 2. Multivariate $\beta$-Hölder Spaces -/

namespace Real

variable {d : ℕ}

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is $\beta$-Hölder with constant `L` and
$\ell_q$ metric on `X` if `f` is `C^(holderOrder β)` on `X`, all partial derivatives of order
`≤ holderOrder β` are bounded by `L` on `X`, and top-order derivatives of order `holderOrder β`
are `(β - holderOrder β)`-Hölder with constant `L` in `Convex.lpNorm q`. -/
def IsMvHolderOn (β L : ℝ) (q : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ (holderOrder β) f X ∧
    (∀ α : MultiIndex d, α.degree ≤ holderOrder β →
      ∀ x ∈ X, |MultiIndex.partialDerivAlpha α f x| ≤ L) ∧
    (∀ α : MultiIndex d, α.degree = holderOrder β → ∀ x ∈ X, ∀ y ∈ X,
      |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
        L * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)))

/-- Definitional unfolding of `Real.IsMvHolderOn`. -/
theorem isMvHolderOn_def (β L : ℝ) (q : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMvHolderOn β L q X f = (ContDiffOn ℝ (holderOrder β) f X ∧
      (∀ α : MultiIndex d, α.degree ≤ holderOrder β →
        ∀ x ∈ X, |MultiIndex.partialDerivAlpha α f x| ≤ L) ∧
      (∀ α : MultiIndex d, α.degree = holderOrder β → ∀ x ∈ X, ∀ y ∈ X,
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
          L * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)))) := by rfl

/-- Characterization of `Real.IsMvHolderOn`. -/
@[simp, grind =]
theorem isMvHolderOn_iff {β L : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMvHolderOn β L q X f ↔ ContDiffOn ℝ (holderOrder β) f X ∧
      (∀ α : MultiIndex d, α.degree ≤ holderOrder β →
        ∀ x ∈ X, |MultiIndex.partialDerivAlpha α f x| ≤ L) ∧
      (∀ α : MultiIndex d, α.degree = holderOrder β → ∀ x ∈ X, ∀ y ∈ X,
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
          L * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ))) := by rfl

/-- Extracting `ContDiffOn ℝ (holderOrder β)` from `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.contDiffOn {β L : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L q X f) :
    ContDiffOn ℝ (holderOrder β) f X := hf.1

/-- Extracting `ContDiffAt ℝ (holderOrder β)` on an open set from `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.contDiffAt {β L : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L q X f)
    (hX : IsOpen X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ContDiffAt ℝ (holderOrder β) f x := hf.1.contDiffAt (hX.mem_nhds hx)

/-- Extracting the uniform derivative bound from `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.abs_partialDerivAlpha_le {β L : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q X f) (α : MultiIndex d) (hα : α.degree ≤ holderOrder β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    |MultiIndex.partialDerivAlpha α f x| ≤ L := hf.2.1 α hα x hx

/-- Extracting the top-order Hölder bound from `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.holder_partialDerivAlpha {β L : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q X f) (α : MultiIndex d) (hα : α.degree = holderOrder β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
      L * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)) := hf.2.2 α hα x hx y hy

/-- Quotient characterization of `Real.IsMvHolderOn` for `β > 0`. -/
theorem isMvHolderOn_iff_div {β L : ℝ} (hβ : 0 < β) {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMvHolderOn β L q X f ↔ ContDiffOn ℝ (holderOrder β) f X ∧
      (∀ α : MultiIndex d, α.degree ≤ holderOrder β →
        ∀ x ∈ X, |MultiIndex.partialDerivAlpha α f x| ≤ L) ∧
      (∀ α : MultiIndex d, α.degree = holderOrder β → ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| /
          (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)) ≤ L) := by
  have he := sub_holderOrder_pos hβ; rw [isMvHolderOn_iff]
  have hp {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
      0 < (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)) :=
    Real.rpow_pos_of_pos ((Convex.lpNorm_pos_iff q (x - y)).mpr (sub_ne_zero.mpr hxy)) _
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun α _ x _ ↦ forall₂_congr fun y _ ↦ ⟨fun h hxy ↦ (div_le_iff₀ (hp hxy)).mpr h,
      fun h ↦ by
        by_cases hxy : x = y
        · subst hxy; simp [Real.zero_rpow he.ne']
        · exact (div_le_iff₀ (hp hxy)).mp (h hxy)⟩

/-- Monotonicity of `Real.IsMvHolderOn` in the constant `L`. -/
theorem IsMvHolderOn.mono_const {β L L' : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q X f) (hL : L ≤ L') : IsMvHolderOn β L' q X f :=
  ⟨hf.1, fun α hα x hx ↦ (hf.2.1 α hα x hx).trans hL, fun α hα x hx y hy ↦
    (hf.2.2 α hα x hx y hy).trans
      (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (Convex.lpNorm_nonneg q _) _))⟩

/-- Restriction of `Real.IsMvHolderOn` to a subset. -/
theorem IsMvHolderOn.mono_set {β L : ℝ} {q : ℝ≥0∞}
    {X Y : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q X f) (hY : Y ⊆ X) : IsMvHolderOn β L q Y f :=
  ⟨hf.1.mono hY, fun α hα x hx ↦ hf.2.1 α hα x (hY hx),
    fun α hα x hx y hy ↦ hf.2.2 α hα x (hY hx) y (hY hy)⟩

/-- Congruence of `Real.IsMvHolderOn` on an open set. -/
theorem IsMvHolderOn.congr_of_isOpen {β L : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q X f) (hX : IsOpen X) (hfg : Set.EqOn f g X) :
    IsMvHolderOn β L q X g := by
  have heq (α : MultiIndex d) {x} (hx : x ∈ X) :
      MultiIndex.partialDerivAlpha α g x = MultiIndex.partialDerivAlpha α f x :=
    MultiIndex.partialDerivAlpha_congr_nhds α
      (Filter.eventually_of_mem (hX.mem_nhds hx) fun y hy ↦ (hfg hy).symm)
  exact ⟨hf.1.congr hfg.symm, fun α hα x hx ↦ (heq α hx).symm ▸ hf.2.1 α hα x hx,
    fun α hα x hx y hy ↦ (heq α hx).symm ▸ (heq α hy).symm ▸ hf.2.2 α hα x hx y hy⟩

private lemma partialDerivAlpha_const_of_ne_zero (α : MultiIndex d) (hα : α ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MultiIndex.partialDerivAlpha α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra h; push Not at h; exact hα (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
  have hadd : (α - Pi.single i 1) + Pi.single i 1 = α := by
    ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]; omega
  have hconst : PaperLib.Analysis.PDE.partialDeriv i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =
    0 := by
    ext y; simp [PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [← hadd, MultiIndex.partialDerivAlpha_add_single_inner _ i contDiff_const.contDiffAt,
    hconst, MultiIndex.partialDerivAlpha_zero_fun]

/-- Constant functions satisfy `Real.IsMvHolderOn` whenever `|c| ≤ L`. -/
theorem isMvHolderOn_const {β L : ℝ} {q : ℝ≥0∞} (X : Set (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} (hc : |c| ≤ L) : IsMvHolderOn β L q X (fun _ ↦ c) := by
  have hL : 0 ≤ L := (abs_nonneg c).trans hc
  refine ⟨contDiffOn_const, fun α _ x _ ↦ ?_, fun α _ x _ y _ ↦ ?_⟩
  · by_cases hα : α = 0
    · subst hα; simpa [MultiIndex.partialDerivAlpha_zero] using hc
    · rw [partialDerivAlpha_const_of_ne_zero α hα c x, abs_zero]; exact hL
  · suffices MultiIndex.partialDerivAlpha α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x -
        MultiIndex.partialDerivAlpha α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) y = 0 by
      rw [this, abs_zero]; exact mul_nonneg hL (Real.rpow_nonneg (Convex.lpNorm_nonneg q _) _)
    by_cases hα : α = 0 <;> simp [*, MultiIndex.partialDerivAlpha_zero,
      partialDerivAlpha_const_of_ne_zero]

/-- The zero function satisfies `Real.IsMvHolderOn` for every `0 ≤ L`. -/
theorem isMvHolderOn_zero {β L : ℝ} (hL : 0 ≤ L) (q : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) : IsMvHolderOn β L q X 0 :=
  isMvHolderOn_const X (c := (0 : ℝ)) (by simpa using hL)

/-- Negation preserves `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.neg {β L : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L q X f) :
    IsMvHolderOn β L q X (-f) :=
  ⟨hf.1.neg, fun α hα x hx ↦ by
    rw [Pi.neg_def, MultiIndex.partialDerivAlpha_neg, abs_neg]; exact hf.2.1 α hα x hx,
  fun α hα x hx y hy ↦ by
    rw [Pi.neg_def, MultiIndex.partialDerivAlpha_neg, MultiIndex.partialDerivAlpha_neg,
      neg_sub_neg, abs_sub_comm]; exact hf.2.2 α hα x hx y hy⟩

/-- Scalar multiplication scales the Hölder constant on an open set by `|c|`. -/
theorem IsMvHolderOn.smul {β L : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L q X f) (hX : IsOpen X) (c : ℝ) :
    IsMvHolderOn β (|c| * L) q X (c • f) := by
  have hpd (α : MultiIndex d) {z} (hz : z ∈ X) (hd : α.degree ≤ holderOrder β) :
      MultiIndex.partialDerivAlpha α (c • f) z = c * MultiIndex.partialDerivAlpha α f z :=
    MultiIndex.partialDerivAlpha_const_smul α c
      ((hf.contDiffAt hX hz).of_le (by exact_mod_cast hd))
  refine ⟨hf.1.const_smul c, fun α hα x hx ↦ ?_, fun α hα x hx y hy ↦ ?_⟩
  · rw [hpd α hx hα, abs_mul]; exact mul_le_mul_of_nonneg_left (hf.2.1 α hα x hx) (abs_nonneg c)
  · rw [hpd α hx hα.le, hpd α hy hα.le, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2.2 α hα x hx y hy) (abs_nonneg c)

/-- Addition on an open set adds the Hölder constants in `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.add {β L₁ L₂ : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L₁ q X f)
    (hg : IsMvHolderOn β L₂ q X g) (hX : IsOpen X) :
    IsMvHolderOn β (L₁ + L₂) q X (f + g) := by
  have hpd (α : MultiIndex d) {z} (hz : z ∈ X) (hd : α.degree ≤ holderOrder β) :
      MultiIndex.partialDerivAlpha α (f + g) z =
        MultiIndex.partialDerivAlpha α f z + MultiIndex.partialDerivAlpha α g z :=
    MultiIndex.partialDerivAlpha_add α ((hf.contDiffAt hX hz).of_le (by exact_mod_cast hd))
      ((hg.contDiffAt hX hz).of_le (by exact_mod_cast hd))
  refine ⟨hf.1.add hg.1, fun α hα x hx ↦ ?_, fun α hα x hx y hy ↦ ?_⟩
  · rw [hpd α hx hα]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.1 α hα x hx) (hg.2.1 α hα x hx))
  · rw [hpd α hx hα.le, hpd α hy hα.le, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.2 α hα x hx y hy) (hg.2.2 α hα x hx y hy))

/-- Subtraction on an open set adds the Hölder constants in `Real.IsMvHolderOn`. -/
theorem IsMvHolderOn.sub {β L₁ L₂ : ℝ} {q : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMvHolderOn β L₁ q X f)
    (hg : IsMvHolderOn β L₂ q X g) (hX : IsOpen X) :
    IsMvHolderOn β (L₁ + L₂) q X (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg hX

/-- Monotonicity in the $\ell_q$ exponent: for `1 ≤ q₁ ≤ q₂`, `IsMvHolderOn β L q₂ X f` implies
`IsMvHolderOn β L q₁ X f` with the same constant `L`. -/
theorem IsMvHolderOn.mono_lpNorm {β L : ℝ} {q₁ q₂ : ℝ≥0∞} (hβ : 0 < β) (hq₁ : 1 ≤ q₁)
    (hq₁₂ : q₁ ≤ q₂) {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMvHolderOn β L q₂ X f) : IsMvHolderOn β L q₁ X f := by
  have he := sub_holderOrder_pos hβ
  refine ⟨hf.1, hf.2.1, fun α hα x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow he.ne']
  · have hpos := Real.rpow_pos_of_pos
      ((Convex.lpNorm_pos_iff q₂ (x - y)).mpr (sub_ne_zero.mpr hxy)) (β - holderOrder β)
    have hL := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf.2.2 α hα x hx y hy)) hpos
    exact (hf.2.2 α hα x hx y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Convex.lpNorm_nonneg q₂ _) (Convex.lpNorm_le_of_le hq₁ hq₁₂ (x - y)) he.le) hL)

/-- The $\beta$-Hölder seminorm of `K : EuclideanSpace ℝ (Fin d) → ℝ` with respect to
`Convex.lpNorm q`. -/
noncomputable def mvHolderSeminorm (β : ℝ) (q : ℝ≥0∞)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (α : MultiIndex d) (_ : α.degree = holderOrder β)
    (x y : EuclideanSpace ℝ (Fin d)), x ≠ y ∧
      r = |MultiIndex.partialDerivAlpha α K x - MultiIndex.partialDerivAlpha α K y| /
        (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ))}

/-- Definitional unfolding of `Real.mvHolderSeminorm`. -/
theorem mvHolderSeminorm_def (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvHolderSeminorm β q K =
      sSup {r : ℝ | ∃ (α : MultiIndex d) (_ : α.degree = holderOrder β)
        (x y : EuclideanSpace ℝ (Fin d)), x ≠ y ∧
          r = |MultiIndex.partialDerivAlpha α K x - MultiIndex.partialDerivAlpha α K y| /
            (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ))} := by rfl

/-- `Real.mvHolderSeminorm` is everywhere nonnegative. -/
theorem mvHolderSeminorm_nonneg (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mvHolderSeminorm β q K := by
  rw [mvHolderSeminorm_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Convex.lpNorm_nonneg q _) _)

/-- Top-order increment bound via `Real.mvHolderSeminorm` assuming `BddAbove`. -/
theorem abs_partialDerivAlpha_sub_le_mvHolderSeminorm_of_bddAbove {β : ℝ} (hβ : 0 < β)
    (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hBdd : BddAbove {r : ℝ | ∃ (α : MultiIndex d) (_ : α.degree = holderOrder β)
      (x y : EuclideanSpace ℝ (Fin d)), x ≠ y ∧
        r = |MultiIndex.partialDerivAlpha α K x - MultiIndex.partialDerivAlpha α K y| /
          (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ))})
    (α : MultiIndex d) (hα : α.degree = holderOrder β) (x y : EuclideanSpace ℝ (Fin d)) :
    |MultiIndex.partialDerivAlpha α K x - MultiIndex.partialDerivAlpha α K y| ≤
      mvHolderSeminorm β q K * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)) := by
  have he := sub_holderOrder_pos hβ
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow he.ne']
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos ((Convex.lpNorm_pos_iff q (x - y)).mpr
      (sub_ne_zero.mpr hxy)) _)).mp (le_csSup hBdd ⟨α, hα, x, y, hxy, rfl⟩)

/-- Top-order increment bound via `Real.mvHolderSeminorm` when `IsMvHolderOn β L q Set.univ K`. -/
theorem abs_partialDerivAlpha_sub_le_mvHolderSeminorm {β L : ℝ} (hβ : 0 < β) {q : ℝ≥0∞}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvHolderOn β L q Set.univ K)
    (α : MultiIndex d) (hα : α.degree = holderOrder β) (x y : EuclideanSpace ℝ (Fin d)) :
    |MultiIndex.partialDerivAlpha α K x - MultiIndex.partialDerivAlpha α K y| ≤
      mvHolderSeminorm β q K * (Convex.lpNorm q (x - y)) ^ (β - (holderOrder β : ℝ)) :=
  abs_partialDerivAlpha_sub_le_mvHolderSeminorm_of_bddAbove hβ q K ⟨L, by
    rintro _ ⟨α', hα', x', y', hx'y', rfl⟩
    exact ((isMvHolderOn_iff_div hβ).mp hK).2.2 α' hα' x' (mem_univ _) y' (mem_univ _) hx'y'⟩
    α hα x y

/-- Upper bound on `Real.mvHolderSeminorm` from global `Real.IsMvHolderOn`. -/
theorem mvHolderSeminorm_le_of_isMvHolderOn {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) {q : ℝ≥0∞}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvHolderOn β L q Set.univ K) :
    mvHolderSeminorm β q K ≤ L := by
  rw [mvHolderSeminorm_def]; refine Real.sSup_le ?_ hL
  rintro _ ⟨α, hα, x, y, hxy, rfl⟩
  exact ((isMvHolderOn_iff_div hβ).mp hK).2.2 α hα x (mem_univ _) y (mem_univ _) hxy

private lemma min_mul_rpow_le_max_rpow {A M r e' e : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (he' : 0 < e') (hee : e' ≤ e) : min A (M * r ^ e) ≤ max A M * r ^ e' := by
  rcases le_total r 1 with hr1 | hr1
  · have hr_le : r ^ e ≤ r ^ e' := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp [Real.zero_rpow (he'.trans_le hee).ne', Real.zero_rpow he'.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hrpos hr1 hee
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hr_le hM).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr e')))
  · have h1_le : 1 ≤ r ^ e' := Real.one_le_rpow hr1 he'.le
    exact (min_le_left _ _).trans ((by nlinarith : A ≤ A * r ^ e').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr e')))

private lemma lipschitz_partialDerivAlpha_of_lt {β L : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_conv : Convex ℝ X) (hX_open : IsOpen X) (hq : 1 ≤ q) (hf : IsMvHolderOn β L q X f)
    {α : MultiIndex d} (hα : α.degree < holderOrder β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
      (d : ℝ) * L * Convex.lpNorm q (x - y) := by
  let g := MultiIndex.partialDerivAlpha α f
  have hg_cd : ContDiffOn ℝ 1 g X := MultiIndex.ContDiffOn.partialDerivAlpha hf.1 hX_open α
    (by simpa [Nat.cast_add, Nat.cast_one] using (Nat.cast_le.mpr (by omega) :
      ((1 + α.degree : ℕ) : WithTop ℕ∞) ≤ (holderOrder β : ℕ)))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (x - y) ∈ X := fun t ht ↦ by
    rw [show y + t • (x - y) = (1 - t) • y + t • x by module]
    exact hX_conv hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦ g (y + t • (x - y))
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ g (y + t • (x - y)) (x - y)) t :=
    fun t ht ↦ ((hg_cd.contDiffAt (hX_open.mem_nhds (hseg t ht))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y)
  have hdb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ (d : ℝ) * L * Convex.lpNorm q (x - y) :=
    fun t ht ↦ by
      have hz := hseg t ht; rw [(hφ_d t ht).deriv, Real.norm_eq_abs]
      let p : Fin d → ℝ := fun i ↦
        MultiIndex.partialDerivAlpha (α + Pi.single i 1) f (y + t • (x - y))
      have hv : x - y = ∑ i : Fin d, (x - y) i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      have hfd : fderiv ℝ g (y + t • (x - y)) (x - y) = ∑ i : Fin d, (x - y) i * p i := by
        conv_lhs => arg 2; rw [hv]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← PaperLib.Analysis.PDE.partialDeriv_apply]; dsimp only [g, p]
        rw [MultiIndex.partialDerivAlpha_add_single α i
          ((hf.contDiffAt hX_open hz).of_le (Nat.cast_le.mpr (by omega)))]
      rw [hfd]
      calc |∑ i : Fin d, (x - y) i * p i|
          ≤ ∑ i : Fin d, |(x - y) i * p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Convex.lpNorm q (x - y) * L := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (Convex.abs_apply_le_lpNorm (zero_lt_one.trans_le hq) (x - y) i)
              (hf.abs_partialDerivAlpha_le _ (by
                rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) hz)
              (abs_nonneg _) (Convex.lpNorm_nonneg q _)
        _ = (d : ℝ) * L * Convex.lpNorm q (x - y) := by simp; ring
  simpa [φ, g, Real.norm_eq_abs, add_sub_cancel] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hφ_d t ht).differentiableAt) hdb
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-- Global order-lowering for `Real.IsMvHolderOn` on any convex open set `X`: for `1 ≤ q` and
`0 < β' ≤ β`, `IsMvHolderOn β L q X f` implies
`IsMvHolderOn β' (max (2 * L) ((d : ℝ) * L)) q X f`. -/
theorem IsMvHolderOn.mono_order {β β' L : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_conv : Convex ℝ X) (hX_open : IsOpen X) (hq : 1 ≤ q)
    (hβ' : 0 < β') (hβ : β' ≤ β) (hf : IsMvHolderOn β L q X f) :
    IsMvHolderOn β' (max (2 * L) ((d : ℝ) * L)) q X f := by
  have hk_le := holderOrder_mono hβ; have he' := sub_holderOrder_pos hβ'
  refine ⟨hf.1.of_le (by exact_mod_cast hk_le), fun α hα x hx ↦ ?_, fun α hα x hx y hy ↦ ?_⟩
  · have hb := hf.abs_partialDerivAlpha_le α (hα.trans hk_le) hx
    have hL : 0 ≤ L := (abs_nonneg _).trans hb
    exact hb.trans ((by linarith : L ≤ 2 * L).trans (le_max_left _ _))
  · have hL : 0 ≤ L := (abs_nonneg _).trans (hf.abs_partialDerivAlpha_le 0 (by simp) hx)
    have h2L : |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f y| ≤
        2 * L := by
      linarith [abs_sub (MultiIndex.partialDerivAlpha α f x) (MultiIndex.partialDerivAlpha α f y),
        hf.abs_partialDerivAlpha_le α (hα.le.trans hk_le) hx,
        hf.abs_partialDerivAlpha_le α (hα.le.trans hk_le) hy]
    rcases hk_le.lt_or_eq with hk_lt | hk_eq
    · have hlip := lipschitz_partialDerivAlpha_of_lt hX_conv hX_open hq hf (hα ▸ hk_lt) hx hy
      rw [← Real.rpow_one (Convex.lpNorm q (x - y))] at hlip
      exact (le_min h2L hlip).trans (min_mul_rpow_le_max_rpow (by linarith) (by positivity)
        (Convex.lpNorm_nonneg q _) he' (sub_holderOrder_le_one hβ'))
    · have hhold := hf.holder_partialDerivAlpha α (by rw [← hk_eq, hα]) hx hy
      rw [← hk_eq] at hhold
      exact (le_min h2L hhold).trans ((min_mul_rpow_le_max_rpow (by linarith) hL
        (Convex.lpNorm_nonneg q _) he' (sub_le_sub_right hβ _)).trans
        (mul_le_mul_of_nonneg_right
          (max_le (le_max_left _ _) ((by linarith : L ≤ 2 * L).trans (le_max_left _ _)))
          (Real.rpow_nonneg (Convex.lpNorm_nonneg q _) _)))

end Real

/-! ### 3. Multi-Index Taylor Remainder and Hölder Remainder Bounds -/

namespace MultiIndex

variable {d : ℕ}

/-- The degree-`k` multi-index Taylor remainder for `f : EuclideanSpace ℝ (Fin d) → ℝ` around
`x₀` evaluated at `x`: `f x - f x₀` when `k = 0`, and the degree-`(n + 1)` multi-index integral
remainder when `k = n + 1`. -/
noncomputable def taylorRemainder (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match k with
  | 0 => f x - f x₀
  | n + 1 => ∑ α ∈ degreeEqFinset d (n + 1),
      (((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
          (partialDerivAlpha α f (x₀ + t • (x - x₀)) - partialDerivAlpha α f x₀)

/-- Definitional formula for `MultiIndex.taylorRemainder`. -/
theorem taylorRemainder_def (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder k f x₀ x = match k with
      | 0 => f x - f x₀
      | n + 1 => ∑ α ∈ degreeEqFinset d (n + 1),
          (((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
              (partialDerivAlpha α f (x₀ + t • (x - x₀)) - partialDerivAlpha α f x₀) := by rfl

/-- At degree `0`, `MultiIndex.taylorRemainder 0 f x₀ x = f x - f x₀`. -/
@[simp, grind =]
theorem taylorRemainder_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : taylorRemainder 0 f x₀ x = f x - f x₀ := by rfl

/-- At degree `n + 1`, `MultiIndex.taylorRemainder (n + 1) f x₀ x` equals the integral
remainder sum over `MultiIndex.degreeEqFinset d (n + 1)`. -/
@[simp, grind =]
theorem taylorRemainder_succ (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) f x₀ x = ∑ α ∈ degreeEqFinset d (n + 1),
      (((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
          (partialDerivAlpha α f (x₀ + t • (x - x₀)) - partialDerivAlpha α f x₀) := by rfl

/-- **Unified multivariate Taylor decomposition** for all orders `k : ℕ` (including `k = 0`, where
no smoothness is required). -/
theorem sub_eq_taylorPoly_add_taylorRemainder (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hf : 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) f (x₀ + t • (x - x₀))) :
    f x - f x₀ =
      (∑ α ∈ (degreeLeFinset d k).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α * partialDerivAlpha α f x₀) +
        taylorRemainder k f x₀ x := by
  cases k with
  | zero =>
    rw [Finset.filter_eq_empty_iff.mpr (fun α hα _ ↦ by
      have := mem_degreeLeFinset_iff.mp hα; omega), Finset.sum_empty, zero_add,
      taylorRemainder_zero]
  | succ n =>
    have htay := taylor_integral_multiIndex_real (x := x₀) (v := x - x₀)
      (Nat.succ_pos n) (hf (Nat.succ_pos n))
    rw [add_sub_cancel] at htay; rw [taylorRemainder_succ]; simpa using htay

private lemma abs_monomial_le_pow_of_mem_closedLpBall {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : EuclideanSpace ℝ (Fin d)} {h : ℝ} (hu : Convex.lpNorm q u ≤ h) (α : MultiIndex d) :
    |monomial u.ofLp α| ≤ h ^ α.degree := by
  rw [monomial_def, Finset.abs_prod, degree_def, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
    ((Convex.abs_apply_le_lpNorm (zero_lt_one.trans_le hq) u i).trans hu) (α i)

private lemma intervalIntegral_one_sub_pow_real (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) 1 (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
    convert (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp)
    ((continuous_pow n).intervalIntegrable 0 1)]
  norm_num

private lemma taylorRemainder_term_le {β L h : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hβ : 0 < β) (hL : 0 ≤ L) (hq : 1 ≤ q) (hh : 0 ≤ h) (hk : Real.holderOrder β = n + 1)
    (hball : Convex.closedLpBall q x₀ h ⊆ X) (hx : x ∈ Convex.closedLpBall q x₀ h)
    (hf : Real.IsMvHolderOn β L q X f) {α : MultiIndex d}
    (hα : α ∈ degreeEqFinset d (n + 1)) :
    |(((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
          (partialDerivAlpha α f (x₀ + t • (x - x₀)) - partialDerivAlpha α f x₀)| ≤
      (α.factorial : ℝ)⁻¹ * (L * h ^ β) := by
  have hx₀ := Convex.mem_closedLpBall_self q x₀ hh
  have he := Real.sub_holderOrder_pos hβ
  have hk_real : (Real.holderOrder β : ℝ) = (n + 1 : ℕ) := by exact_mod_cast hk
  let g : ℝ → ℝ := fun t ↦
    (1 - t) ^ n * (partialDerivAlpha α f (x₀ + t • (x - x₀)) - partialDerivAlpha α f x₀)
  have hg_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖g t‖ ≤ L * h ^ (β - (Real.holderOrder β : ℝ)) * (1 - t) ^ n := fun t ht ↦ by
    have ht' := Set.Ioc_subset_Icc_self ht
    have hhold := hf.holder_partialDerivAlpha α (hk ▸ mem_degreeEqFinset_iff.mp hα)
      (hball (Convex.segment_mem_closedLpBall hq hx ht')) (hball hx₀)
    rw [add_sub_cancel_left, Convex.lpNorm_smul hq, abs_of_nonneg ht'.1] at hhold
    have hdiff := hhold.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg ht'.1 (Convex.lpNorm_nonneg q _))
      ((mul_le_mul_of_nonneg_right ht'.2 (Convex.lpNorm_nonneg q _)).trans
        (by simpa using Convex.mem_closedLpBall_iff.mp hx)) he.le) hL)
    have h1t : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht'.2) n
    rw [Real.norm_eq_abs]; simp only [g, abs_mul, abs_of_nonneg h1t]
    exact (mul_le_mul_of_nonneg_left hdiff h1t).trans_eq (by ring)
  have hint_abs := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Filter.Eventually.of_forall hg_bound)
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).intervalIntegrable 0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub_pow_real n] at hint_abs
  have hmon : |monomial (x - x₀).ofLp α| ≤ h ^ (n + 1) := by
    rw [← mem_degreeEqFinset_iff.mp hα]
    exact abs_monomial_le_pow_of_mem_closedLpBall hq (Convex.mem_closedLpBall_iff.mp hx) α
  have hcnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : h ^ (n + 1) * h ^ (β - (Real.holderOrder β : ℝ)) = h ^ β := by
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp [Real.zero_rpow hβ.ne']
    · rw [← Real.rpow_natCast h (n + 1), ← Real.rpow_add hh_pos, hk_real]; congr 1; ring
  rw [abs_mul, abs_mul, abs_of_nonneg hcnn]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hmon hcnn) hint_abs (abs_nonneg _)
    (by positivity)).trans_eq (by rw [← hpow]; field_simp)

/-- **Sharp Taylor remainder bound** for multivariate $\beta$-Hölder functions on closed $\ell_q$
balls (`1 ≤ q`). -/
theorem abs_taylorRemainder_le_of_isMvHolderOn {β L h : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hβ : 0 < β) (hL : 0 ≤ L) (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hball : Convex.closedLpBall q x₀ h ⊆ X)
    (hx : x ∈ Convex.closedLpBall q x₀ h) (hf : Real.IsMvHolderOn β L q X f) :
    |taylorRemainder (Real.holderOrder β) f x₀ x| ≤
      (L * (d : ℝ) ^ (Real.holderOrder β) / ((Real.holderOrder β).factorial : ℝ)) * h ^ β := by
  have hx₀ := Convex.mem_closedLpBall_self q x₀ hh
  cases hk : Real.holderOrder β with
  | zero =>
    rw [taylorRemainder_zero]
    have hhold := hf.holder_partialDerivAlpha 0 (by simp [hk]) (hball hx) (hball hx₀)
    rw [partialDerivAlpha_zero, partialDerivAlpha_zero, hk] at hhold
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one] at hhold ⊢
    exact hhold.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) (Convex.mem_closedLpBall_iff.mp hx) hβ.le) hL)
  | succ n =>
    rw [taylorRemainder_succ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α hα ↦
      taylorRemainder_term_le hβ hL hq hh hk hball hx hf hα).trans_eq ?_)
    rw [← Finset.sum_mul, sum_inv_factorial_degreeEq]; ring

/-- **Sharp increment bound** `|f x - f x₀| ≤ L * (exp (h * d) - 1) + ...` for multivariate
$\beta$-Hölder functions on closed $\ell_q$ balls (`1 ≤ q`). -/
theorem abs_sub_le_exp_add_taylorRemainder_of_isMvHolderOn {β L h : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hβ : 0 < β) (hL : 0 ≤ L) (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hX_open : IsOpen X) (hball : Convex.closedLpBall q x₀ h ⊆ X)
    (hx : x ∈ Convex.closedLpBall q x₀ h) (hf : Real.IsMvHolderOn β L q X f) :
    |f x - f x₀| ≤ L * (Real.exp (h * d) - 1) +
      (L * (d : ℝ) ^ (Real.holderOrder β) / ((Real.holderOrder β).factorial : ℝ)) * h ^ β := by
  have hx₀ := Convex.mem_closedLpBall_self q x₀ hh
  have hdecomp := sub_eq_taylorPoly_add_taylorRemainder (Real.holderOrder β) (f := f) (x₀ := x₀)
    (x := x) fun _ t ht ↦ hf.contDiffAt hX_open (hball (Convex.segment_mem_closedLpBall hq hx ht))
  set s := (degreeLeFinset d (Real.holderOrder β)).filter fun α : MultiIndex d ↦ 1 ≤ α.degree
  have hs_eq : s = (degreeLeFinset d (Real.holderOrder β)).erase 0 := by
    ext α; simp only [s, Finset.mem_filter, Finset.mem_erase, mem_degreeLeFinset_iff]
    exact ⟨fun ⟨hd, h1⟩ ↦ ⟨fun h0 ↦ by subst h0; simp at h1, hd⟩,
      fun ⟨hne, hd⟩ ↦ ⟨hd, Nat.pos_of_ne_zero fun hz ↦ hne (degree_eq_zero_iff.mp hz)⟩⟩
  have hsum_exp : (∑ α ∈ s, h ^ α.degree / (α.factorial : ℝ)) ≤ Real.exp (h * d) - 1 := by
    have hsplit : (∑ α ∈ degreeLeFinset d (Real.holderOrder β),
          monomial (fun _ : Fin d ↦ h) α / (α.factorial : ℝ)) =
        1 + ∑ α ∈ s, h ^ α.degree / (α.factorial : ℝ) := by
      rw [hs_eq, ← Finset.add_sum_erase _ _ (zero_mem_degreeLeFinset d (Real.holderOrder β))]
      simp [monomial_def, degree_def, Finset.prod_pow_eq_pow_sum]
    have hexp := sum_monomial_div_factorial_degreeLe_le_exp (Real.holderOrder β)
      (x := fun _ : Fin d ↦ h) (fun _ ↦ hh)
    rw [show (∑ _i : Fin d, h) = h * d by simp [mul_comm]] at hexp; linarith
  have hpoly_le : |∑ α ∈ s, (α.factorial : ℝ)⁻¹ * monomial (x - x₀).ofLp α *
      partialDerivAlpha α f x₀| ≤ L * (Real.exp (h * d) - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α hα ↦ ?_).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_exp hL))
    have hdeg := mem_degreeLeFinset_iff.mp (Finset.mem_filter.mp hα).1
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (α.factorial : ℝ)⁻¹), div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_monomial_le_pow_of_mem_closedLpBall hq
      (Convex.mem_closedLpBall_iff.mp hx) α) (by positivity))
      (hf.abs_partialDerivAlpha_le α hdeg (hball hx₀)) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hpoly_le
    (abs_taylorRemainder_le_of_isMvHolderOn hβ hL hq hh hball hx hf))

/-- Order-lowered Taylor remainder bound for `0 < β' ≤ β` on a convex open set `X`. -/
theorem abs_taylorRemainder_le_of_isMvHolderOn_of_le {β β' L h : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hβ' : 0 < β') (hβ : β' ≤ β) (hL : 0 ≤ L) (hq : 1 ≤ q)
    (hh : 0 ≤ h) (hX_conv : Convex ℝ X) (hX_open : IsOpen X)
    (hball : Convex.closedLpBall q x₀ h ⊆ X) (hx : x ∈ Convex.closedLpBall q x₀ h)
    (hf : Real.IsMvHolderOn β L q X f) :
    |taylorRemainder (Real.holderOrder β') f x₀ x| ≤
      (max (2 * L) ((d : ℝ) * L) * (d : ℝ) ^ (Real.holderOrder β') /
        ((Real.holderOrder β').factorial : ℝ)) * h ^ β' :=
  abs_taylorRemainder_le_of_isMvHolderOn hβ' (le_trans (by linarith) (le_max_left _ _)) hq hh
    hball hx (hf.mono_order hX_conv hX_open hq hβ' hβ)

/-- Order-lowered increment bound for `0 < β' ≤ β` on a convex open set `X`. -/
theorem abs_sub_le_exp_add_taylorRemainder_of_isMvHolderOn_of_le {β β' L h : ℝ} {q : ℝ≥0∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hβ' : 0 < β') (hβ : β' ≤ β) (hL : 0 ≤ L) (hq : 1 ≤ q)
    (hh : 0 ≤ h) (hX_conv : Convex ℝ X) (hX_open : IsOpen X)
    (hball : Convex.closedLpBall q x₀ h ⊆ X) (hx : x ∈ Convex.closedLpBall q x₀ h)
    (hf : Real.IsMvHolderOn β L q X f) :
    |f x - f x₀| ≤ max (2 * L) ((d : ℝ) * L) * (Real.exp (h * d) - 1) +
      (max (2 * L) ((d : ℝ) * L) * (d : ℝ) ^ (Real.holderOrder β') /
        ((Real.holderOrder β').factorial : ℝ)) * h ^ β' :=
  abs_sub_le_exp_add_taylorRemainder_of_isMvHolderOn hβ'
    (le_trans (by linarith) (le_max_left _ _)) hq hh hX_open hball hx
    (hf.mono_order hX_conv hX_open hq hβ' hβ)

end MultiIndex

/-! ### 4. Concrete Two-Dimensional Witnesses -/

namespace Real

private noncomputable def quadWitnessFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + x 0 * x 1

private lemma hasFDerivAt_quadWitnessFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadWitnessFun
      ((2 * x 0 + x 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        (x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) ((2 * x 0) • p0) x := by
    simpa [Nat.cast_ofNat, pow_one, mul_comm] using h0.pow 2
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + y 0 * y 1) _ x
  convert hsq.add (h0.mul h1) using 1; ext v; simp [p0, p1]; ring

private lemma partialDerivAlpha_quadWitnessFun_one_zero (x : EuclideanSpace ℝ (Fin 2)) :
    MultiIndex.partialDerivAlpha ![1, 0] quadWitnessFun x = 2 * x 0 + x 1 := by
  have hpd : PaperLib.Analysis.PDE.partialDeriv 0 quadWitnessFun = fun y ↦ 2 * y 0 + y 1 := by
    ext y; simp [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_quadWitnessFun y).fderiv,
      EuclideanSpace.single]
  simp [MultiIndex.partialDerivAlpha_def, List.finRange_succ, Matrix.cons_val_zero, hpd]

private lemma partialDerivAlpha_quadWitnessFun_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    MultiIndex.partialDerivAlpha ![0, 1] quadWitnessFun x = x 0 := by
  have hpd : PaperLib.Analysis.PDE.partialDeriv 1 quadWitnessFun = fun y ↦ y 0 := by
    ext y; simp [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_quadWitnessFun y).fderiv,
      EuclideanSpace.single]
  simp [MultiIndex.partialDerivAlpha_def, List.finRange_succ, Matrix.cons_val_zero,
    Matrix.cons_val_one, hpd]

private lemma fin2_multiIndex_eq_zero_or_basis {α : MultiIndex 2} (hα : α.degree ≤ 1) :
    α = ![0, 0] ∨ α = ![1, 0] ∨ α = ![0, 1] := by
  rw [MultiIndex.degree_def, Fin.sum_univ_two] at hα
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 0 ≤ 1) with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 1 ≤ 1) with h1 | h1
  · exact .inl (by ext i; fin_cases i <;> assumption)
  · exact .inr (.inr (by ext i; fin_cases i <;> assumption))
  · exact .inr (.inl (by ext i; fin_cases i <;> assumption))
  · omega

private lemma fin2_multiIndex_eq_basis {α : MultiIndex 2} (hα : α.degree = 1) :
    α = ![1, 0] ∨ α = ![0, 1] := by
  rcases fin2_multiIndex_eq_zero_or_basis hα.le with rfl | h
  · simp [MultiIndex.degree_def] at hα
  · exact h

private lemma quadWitnessFun_contDiff : ContDiff ℝ ∞ quadWitnessFun :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.pow 2).add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.mul
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff)

private lemma holderOrder_two_eq_one : holderOrder 2 = 1 :=
  (holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

/-- Positive 2D witness: `f x = (x 0) ^ 2 + x 0 * x 1` satisfies `Real.IsMvHolderOn 2 3 2` on
both `Metric.ball 0 1` and `Convex.closedLpBall 2 0 1`. -/
theorem isMvHolderOn_quadratic_two_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 0 * x 1
    IsMvHolderOn 2 3 2 (Metric.ball 0 1) f ∧
      IsMvHolderOn 2 3 2 (Convex.closedLpBall 2 0 1) f := by
  intro f; have hord := holderOrder_two_eq_one
  have hball : IsMvHolderOn 2 3 2 (Convex.closedLpBall 2 0 1) f := by
    refine ⟨quadWitnessFun_contDiff.contDiffOn.of_le (by simp), fun α hα x hx ↦ ?_,
      fun α hα x _ y _ ↦ ?_⟩
    · rw [hord] at hα
      have hx_le (i : Fin 2) : |x i| ≤ 1 :=
        (Convex.abs_apply_le_lpNorm (by norm_num : (0 : ℝ≥0∞) < 2) x i).trans
          (by simpa [Convex.mem_closedLpBall_iff] using hx)
      have hx0 := hx_le 0; have hx1 := hx_le 1
      rcases fin2_multiIndex_eq_zero_or_basis hα with rfl | rfl | rfl
      · rw [show (![0, 0] : MultiIndex 2) = 0 from by ext i; fin_cases i <;> rfl,
          MultiIndex.partialDerivAlpha_zero]
        have := abs_add_le ((x 0) ^ 2) (x 0 * x 1)
        rw [abs_pow, abs_mul] at this; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
      · change |MultiIndex.partialDerivAlpha ![1, 0] quadWitnessFun x| ≤ 3
        rw [partialDerivAlpha_quadWitnessFun_one_zero]
        linarith [abs_add_le (2 * x 0) (x 1), show |2 * x 0| = 2 * |x 0| by norm_num [abs_mul]]
      · change |MultiIndex.partialDerivAlpha ![0, 1] quadWitnessFun x| ≤ 3
        rw [partialDerivAlpha_quadWitnessFun_zero_one]; linarith
    · rw [hord] at hα
      have hxy0 : |x 0 - y 0| ≤ Convex.lpNorm 2 (x - y) :=
        Convex.abs_apply_le_lpNorm (by norm_num : (0 : ℝ≥0∞) < 2) (x - y) 0
      have hxy1 : |x 1 - y 1| ≤ Convex.lpNorm 2 (x - y) :=
        Convex.abs_apply_le_lpNorm (by norm_num : (0 : ℝ≥0∞) < 2) (x - y) 1
      rw [hord, show (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      rcases fin2_multiIndex_eq_basis hα with rfl | rfl
      · change |MultiIndex.partialDerivAlpha ![1, 0] quadWitnessFun x -
          MultiIndex.partialDerivAlpha ![1, 0] quadWitnessFun y| ≤ _
        rw [partialDerivAlpha_quadWitnessFun_one_zero, partialDerivAlpha_quadWitnessFun_one_zero,
          show 2 * x 0 + x 1 - (2 * y 0 + y 1) = 2 * (x 0 - y 0) + (x 1 - y 1) by ring]
        linarith [abs_add_le (2 * (x 0 - y 0)) (x 1 - y 1),
          show |2 * (x 0 - y 0)| = 2 * |x 0 - y 0| by norm_num [abs_mul]]
      · change |MultiIndex.partialDerivAlpha ![0, 1] quadWitnessFun x -
          MultiIndex.partialDerivAlpha ![0, 1] quadWitnessFun y| ≤ _
        rw [partialDerivAlpha_quadWitnessFun_zero_one, partialDerivAlpha_quadWitnessFun_zero_one]
        linarith [Convex.lpNorm_nonneg 2 (x - y)]
  exact ⟨hball.mono_set fun y hy ↦ by
    rw [Convex.mem_closedLpBall_iff, Convex.lpNorm_two_eq, sub_zero]
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hy : ‖y‖ < 1).le, hball⟩

/-- Concrete Taylor remainder witness on `EuclideanSpace ℝ (Fin 2)` at
`x = WithLp.toLp 2 ![1 / 2, 1 / 2]`. -/
theorem abs_taylorRemainder_quadratic_two_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 0 * x 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    x ∈ Convex.closedLpBall 2 0 (3 / 4) ∧
      MultiIndex.taylorRemainder (holderOrder 2) f 0 x = 1 / 2 ∧
      |MultiIndex.taylorRemainder (holderOrder 2) f 0 x| ≤
        (3 * (2 : ℝ) ^ (holderOrder 2) / ((holderOrder 2).factorial : ℝ)) * (3 / 4 : ℝ) ^ 2 := by
  intro f x; have hord := holderOrder_two_eq_one
  have hx_mem : x ∈ Convex.closedLpBall 2 0 (3 / 4) := by
    rw [Convex.mem_closedLpBall_iff, sub_zero, Convex.lpNorm_two_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by simp [x]; norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hrem_eq : MultiIndex.taylorRemainder (holderOrder 2) f 0 x = 1 / 2 := by
    have hdecomp := MultiIndex.sub_eq_taylorPoly_add_taylorRemainder (holderOrder 2) (f := f)
      (x₀ := 0) (x := x) fun _ _ _ ↦ quadWitnessFun_contDiff.contDiffAt.of_le (by simp)
    have hpoly : (∑ α ∈ (MultiIndex.degreeLeFinset 2 (holderOrder 2)).filter
          (fun α : MultiIndex 2 ↦ 1 ≤ α.degree), (α.factorial : ℝ)⁻¹ *
          MultiIndex.monomial (x - 0).ofLp α * MultiIndex.partialDerivAlpha α f 0) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [Finset.mem_filter, MultiIndex.mem_degreeLeFinset_iff, hord] at hα
      rcases fin2_multiIndex_eq_basis (le_antisymm hα.1 hα.2) with rfl | rfl
      · change _ * MultiIndex.partialDerivAlpha ![1, 0] quadWitnessFun 0 = 0
        rw [partialDerivAlpha_quadWitnessFun_one_zero]; simp
      · change _ * MultiIndex.partialDerivAlpha ![0, 1] quadWitnessFun 0 = 0
        rw [partialDerivAlpha_quadWitnessFun_zero_one]; simp
    have hfx : f x - f 0 = 1 / 2 := by simp [f, x]; norm_num
    linarith
  exact ⟨hx_mem, hrem_eq, by
    simpa using (MultiIndex.abs_taylorRemainder_le_of_isMvHolderOn (β := 2) (L := 3)
      (h := 3 / 4) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Convex.closedLpBall_mono 2 0 (by norm_num)) hx_mem
      isMvHolderOn_quadratic_two_witness.2)⟩

/-- Negative 2D witness: `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` fails
`Real.IsMvHolderOn (3 / 2) L 2 Set.univ` for every `L : ℝ`. -/
theorem not_isMvHolderOn_norm_witness (L : ℝ) :
    ¬ IsMvHolderOn (3 / 2) L 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ ‖x‖) := by
  intro hf
  have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      Set.univ := by
    convert hf.contDiffOn
    exact ((holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩).symm
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ ‖line t‖) 0 :=
    (((contDiffOn_univ.mp hcd).differentiable one_ne_zero) (line 0)).comp 0 (by fun_prop)
  rw [show (fun t : ℝ ↦ ‖line t‖) = fun t : ℝ ↦ |t| by
    ext t; simp [line, norm_smul, PiLp.norm_single]] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end Real

end
