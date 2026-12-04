/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.MetricLattice.Ultravaluation
public import PaperLib.Order.Lattice.MetricLattice.Valuation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith

/-!
# Intervaluations, Operations, Lower-Set Reduction, and Pointwise Suprema

This module develops intervaluations (`PaperLib.Order.IsIntervaluation`) on lattices, admissible
operations (`PaperLib.Order.IsInterOp`), the induced pseudometrics and metrics
(`PaperLib.Order.intervaluationDist`), bridges from isotone difference valuations and
ultravaluations, canonical examples (`+`, `max`, `ℓᵖ`, `ℝ`, `ℝ≥0`), lower-set reduction for metric
irreducibility on distributive and completely distributive lattices, and pointwise supremum
intervaluations including bounded nonnegative `1`-Lipschitz functions:

1. **Admissible operations and intervaluations**: `PaperLib.Order.IsInterOp`,
   `PaperLib.Order.IsIntervaluation`, `PaperLib.Order.IsIntervaluation.IsPositive`,
   `PaperLib.Order.intervaluationDist`, monotonicity/antitonicity
   (`le_left`, `le_right`, `sup_left_eq`, `inf_right_eq`), the induced `PseudoMetricSpace` and
   `MetricSpace`, and metric irreducibility of `⊥` (`isDistIrredOn_bot`,
   `isCompleteDistIrredOn_bot`).
2. **Canonical operations and bridges**: `PaperLib.Order.isInterOp_add`,
   `PaperLib.Order.isInterOp_max`, `PaperLib.Order.lpInterOp`,
   `PaperLib.Order.isInterOp_lpInterOp` (via `PiLp`),
   `PaperLib.Order.IsDiffValuation.isIntervaluation`,
   `PaperLib.Order.IsUltravaluation.isIntervaluation_max`, `PaperLib.Order.realPosSub`, and
   `PaperLib.Order.isIntervaluation_realPosSub`.
3. **Lower-set reduction**: `PaperLib.Order.IsIntervaluation.isDistIrredOn_iff_forall_Iio` and
   `PaperLib.Order.IsIntervaluation.isCompleteDistIrredOn_iff_forall_Iio` (plus the equality lemmas
   on `Set.Iio p`).
4. **Pointwise supremum intervaluations**: `PaperLib.Order.supremumIntervaluation`,
   `PaperLib.Order.supremumDist`, `PaperLib.Order.IsIntervaluation.supremum`,
   `PaperLib.Order.boundedNonnegOneLipSublattice`, and
   `PaperLib.Order.isIntervaluation_supremum_boundedNonnegOneLip`.

## Main declarations

- `PaperLib.Order.IsInterOp`, `PaperLib.Order.IsIntervaluation`,
  `PaperLib.Order.IsIntervaluation.IsPositive`, `PaperLib.Order.intervaluationDist`,
  `PaperLib.Order.IsIntervaluation.pseudoMetricSpace`,
  `PaperLib.Order.IsIntervaluation.metricSpace`,
  `PaperLib.Order.IsIntervaluation.isCompleteDistIrredOn_bot`.
- `PaperLib.Order.isInterOp_add`, `PaperLib.Order.isInterOp_max`, `PaperLib.Order.lpInterOp`,
  `PaperLib.Order.isInterOp_lpInterOp`, `PaperLib.Order.IsDiffValuation.isIntervaluation`,
  `PaperLib.Order.IsUltravaluation.isIntervaluation_max`, `PaperLib.Order.realPosSub`,
  `PaperLib.Order.isIntervaluation_realPosSub`, `PaperLib.Order.isIntervaluation_nnrealPosSub`.
- `PaperLib.Order.IsIntervaluation.isDistIrredOn_iff_forall_Iio`,
  `PaperLib.Order.IsIntervaluation.isCompleteDistIrredOn_iff_forall_Iio_of_inf_sSup_eq`,
  `PaperLib.Order.IsIntervaluation.isCompleteDistIrredOn_iff_forall_Iio`.
- `PaperLib.Order.supremumIntervaluation`, `PaperLib.Order.supremumDist`,
  `PaperLib.Order.IsIntervaluation.supremum`, `PaperLib.Order.boundedNonnegOneLipSublattice`,
  `PaperLib.Order.isIntervaluation_supremum_boundedNonnegOneLip`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
-/

public section

open Set

namespace PaperLib

namespace Order

/-! ### Admissible operations for intervaluations -/

section InterOp

/-- An operation `op : ℝ → ℝ → ℝ` is an admissible *intervaluation operation* on `[0, ∞)` if it
preserves nonnegativity, is commutative and associative on `[0, ∞)`, has `0` as right (hence
two-sided) identity on `[0, ∞)`, and satisfies `op r t ≤ op (r + s) (t + u) ≤ op r t + op s u`
for all `r, s, t, u ≥ 0`. -/
@[expose]
def IsInterOp (op : ℝ → ℝ → ℝ) : Prop :=
  (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ op r s) ∧
    (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → op r s = op s r) ∧
    (∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → op (op r s) t = op r (op s t)) ∧
    (∀ r : ℝ, 0 ≤ r → op r 0 = r) ∧
    (∀ r s t u : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → 0 ≤ u →
      op r t ≤ op (r + s) (t + u) ∧ op (r + s) (t + u) ≤ op r t + op s u)

/-- Definitional unfolding of `PaperLib.Order.IsInterOp`. -/
lemma isInterOp_def (op : ℝ → ℝ → ℝ) :
    IsInterOp op =
      ((∀ r s : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ op r s) ∧
        (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → op r s = op s r) ∧
        (∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → op (op r s) t = op r (op s t)) ∧
        (∀ r : ℝ, 0 ≤ r → op r 0 = r) ∧
        (∀ r s t u : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → 0 ≤ u →
          op r t ≤ op (r + s) (t + u) ∧ op (r + s) (t + u) ≤ op r t + op s u)) := rfl

lemma IsInterOp.nonneg {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ op r s :=
  hop.1 r s hr hs

lemma IsInterOp.comm {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : op r s = op s r :=
  hop.2.1 r s hr hs

lemma IsInterOp.assoc {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) : op (op r s) t = op r (op s t) :=
  hop.2.2.1 r s t hr hs ht

lemma IsInterOp.zero_right {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r : ℝ} (hr : 0 ≤ r) :
    op r 0 = r :=
  hop.2.2.2.1 r hr

lemma IsInterOp.zero_left {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r : ℝ} (hr : 0 ≤ r) :
    op 0 r = r := by
  rw [hop.comm le_rfl hr, hop.zero_right hr]

lemma IsInterOp.le_add_left_right {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s t u : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    op r t ≤ op (r + s) (t + u) :=
  (hop.2.2.2.2 r s t u hr hs ht hu).1

lemma IsInterOp.add_le_add {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s t u : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    op (r + s) (t + u) ≤ op r t + op s u :=
  (hop.2.2.2.2 r s t u hr hs ht hu).2

/-- Left domination `r ≤ op r s` for an admissible operation on `[0, ∞)`. -/
theorem IsInterOp.le_op_left {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : r ≤ op r s := by
  have h := hop.le_add_left_right hr le_rfl le_rfl hs
  simpa only [add_zero, zero_add, hop.zero_right hr] using h

/-- Right domination `s ≤ op r s` for an admissible operation on `[0, ∞)`. -/
theorem IsInterOp.le_op_right {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : s ≤ op r s := by
  rw [hop.comm hr hs]
  exact hop.le_op_left hs hr

/-- Property `(I3)`: `max r s ≤ op r s` for all `r, s ≥ 0`. -/
theorem IsInterOp.max_le {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : max r s ≤ op r s :=
  _root_.max_le (hop.le_op_left hr hs) (hop.le_op_right hr hs)

/-- Joint monotonicity of an admissible operation on `[0, ∞)`. -/
theorem IsInterOp.mono {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hs₁ : 0 ≤ s₁) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    op r₁ s₁ ≤ op r₂ s₂ := by
  have h := hop.le_add_left_right hr₁ (sub_nonneg.mpr hr) hs₁ (sub_nonneg.mpr hs)
  simpa only [add_sub_cancel] using h

/-- Monotonicity in the first argument on `[0, ∞)`. -/
theorem IsInterOp.mono_left {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r₁ r₂ s : ℝ}
    (hr₁ : 0 ≤ r₁) (hs : 0 ≤ s) (hr : r₁ ≤ r₂) :
    op r₁ s ≤ op r₂ s :=
  hop.mono hr₁ hs hr le_rfl

/-- Monotonicity in the second argument on `[0, ∞)`. -/
theorem IsInterOp.mono_right {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s₁ s₂ : ℝ}
    (hr : 0 ≤ r) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    op r s₁ ≤ op r s₂ :=
  hop.mono hr hs₁ le_rfl hs

/-- `1`-Lipschitz inequality `op (r + s) t ≤ op r t + s` in the first argument. -/
theorem IsInterOp.op_add_le_add_right {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    op (r + s) t ≤ op r t + s := by
  have h := hop.add_le_add hr hs ht le_rfl
  simpa only [add_zero, hop.zero_right hs] using h

/-- Upper bound `op r s ≤ r + s` for all `r, s ≥ 0`. -/
theorem IsInterOp.op_le_add {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : op r s ≤ r + s := by
  have h := hop.add_le_add hr le_rfl le_rfl hs
  simpa only [add_zero, zero_add, hop.zero_right hr, hop.zero_left hs] using h

end InterOp

/-! ### Intervaluations and induced pseudometrics -/

section Intervaluation

variable {α : Type*}

/-- A pair `(op, w)` on a lattice `α` is an *intervaluation* if `op` is an admissible operation on
`[0, ∞)`, `w` is nonnegative, `w f g = 0` whenever `f ≤ g`, and `w` satisfies the left and right
cut inequalities `op (w f (g ⊔ h)) (w (f ⊓ h) g) ≤ w f g ≤ w f (g ⊔ h) + w (f ⊓ h) g`. -/
@[expose]
def IsIntervaluation [Lattice α] (op : ℝ → ℝ → ℝ) (w : α → α → ℝ) : Prop :=
  IsInterOp op ∧
    (∀ f g : α, 0 ≤ w f g) ∧
    (∀ f g : α, f ≤ g → w f g = 0) ∧
    (∀ f g h : α,
      op (w f (g ⊔ h)) (w (f ⊓ h) g) ≤ w f g ∧ w f g ≤ w f (g ⊔ h) + w (f ⊓ h) g)

/-- Definitional unfolding of `PaperLib.Order.IsIntervaluation`. -/
lemma isIntervaluation_def [Lattice α] (op : ℝ → ℝ → ℝ) (w : α → α → ℝ) :
    IsIntervaluation op w =
      (IsInterOp op ∧
        (∀ f g : α, 0 ≤ w f g) ∧
        (∀ f g : α, f ≤ g → w f g = 0) ∧
        (∀ f g h : α,
          op (w f (g ⊔ h)) (w (f ⊓ h) g) ≤ w f g ∧ w f g ≤ w f (g ⊔ h) + w (f ⊓ h) g)) := rfl

/-- An intervaluation `w` is *positive* if `w f g = 0 → f ≤ g`. -/
@[expose]
def IsIntervaluation.IsPositive [LE α] (w : α → α → ℝ) : Prop :=
  ∀ f g : α, w f g = 0 → f ≤ g

/-- Definitional unfolding of `PaperLib.Order.IsIntervaluation.IsPositive`. -/
lemma isIntervaluation_isPositive_def [LE α] (w : α → α → ℝ) :
    IsIntervaluation.IsPositive w = ∀ f g : α, w f g = 0 → f ≤ g := rfl

/-- The symmetric distance `op (w f g) (w g f)` induced by an intervaluation `(op, w)`. -/
@[expose]
def intervaluationDist (op : ℝ → ℝ → ℝ) (w : α → α → ℝ) (f g : α) : ℝ :=
  op (w f g) (w g f)

/-- Definitional unfolding of `PaperLib.Order.intervaluationDist`. -/
lemma intervaluationDist_def (op : ℝ → ℝ → ℝ) (w : α → α → ℝ) (f g : α) :
    intervaluationDist op w f g = op (w f g) (w g f) := rfl

section BasicProps

variable [Lattice α]

lemma IsIntervaluation.isInterOp {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) : IsInterOp op :=
  hw.1

lemma IsIntervaluation.nonneg {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) : 0 ≤ w f g :=
  hw.2.1 f g

lemma IsIntervaluation.le_eq_zero {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) {f g : α} (hfg : f ≤ g) : w f g = 0 :=
  hw.2.2.1 f g hfg

lemma IsIntervaluation.self {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f : α) : w f f = 0 :=
  hw.le_eq_zero le_rfl

lemma IsIntervaluation.cut_left {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g h : α) :
    op (w f (g ⊔ h)) (w (f ⊓ h) g) ≤ w f g :=
  (hw.2.2.2 f g h).1

lemma IsIntervaluation.cut_right {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g h : α) :
    w f g ≤ w f (g ⊔ h) + w (f ⊓ h) g :=
  (hw.2.2.2 f g h).2

/-- Monotonicity of an intervaluation in its first argument. -/
theorem IsIntervaluation.le_left {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) {f₁ f₂ : α} (h : f₁ ≤ f₂) (g : α) :
    w f₁ g ≤ w f₂ g := by
  have hcut := hw.cut_left f₂ g f₁
  rw [inf_eq_right.mpr h] at hcut
  exact (hw.isInterOp.le_op_right (hw.nonneg f₂ (g ⊔ f₁)) (hw.nonneg f₁ g)).trans hcut

/-- Antitonicity of an intervaluation in its second argument. -/
theorem IsIntervaluation.le_right {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f : α) {g₁ g₂ : α} (h : g₁ ≤ g₂) :
    w f g₂ ≤ w f g₁ := by
  have hcut := hw.cut_left f g₁ g₂
  rw [sup_eq_right.mpr h] at hcut
  exact (hw.isInterOp.le_op_left (hw.nonneg f g₂) (hw.nonneg (f ⊓ g₂) g₁)).trans hcut

/-- Cut-law simplification `w (f ⊔ g) g = w f g`. -/
theorem IsIntervaluation.sup_left_eq {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) :
    w (f ⊔ g) g = w f g := by
  have hl := hw.cut_left (f ⊔ g) g f
  have hr := hw.cut_right (f ⊔ g) g f
  have hgf : g ⊔ f = f ⊔ g := sup_comm g f
  have hfg : (f ⊔ g) ⊓ f = f := inf_eq_right.mpr le_sup_left
  rw [hgf, hw.self, hfg, hw.isInterOp.zero_left (hw.nonneg f g)] at hl
  rw [hgf, hw.self, hfg, zero_add] at hr
  exact le_antisymm hr hl

/-- Cut-law simplification `w f (f ⊓ g) = w f g`. -/
theorem IsIntervaluation.inf_right_eq {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) :
    w f (f ⊓ g) = w f g := by
  have hl := hw.cut_left f (f ⊓ g) g
  have hr := hw.cut_right f (f ⊓ g) g
  have hsup : (f ⊓ g) ⊔ g = g := sup_eq_right.mpr inf_le_right
  rw [hsup, hw.self, hw.isInterOp.zero_right (hw.nonneg f g)] at hl
  rw [hsup, hw.self, add_zero] at hr
  exact le_antisymm hr hl

/-- `intervaluationDist op w (f ⊔ g) g = w f g`. -/
theorem IsIntervaluation.dist_sup_right_eq {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) :
    intervaluationDist op w (f ⊔ g) g = w f g := by
  rw [intervaluationDist_def, hw.sup_left_eq, hw.le_eq_zero le_sup_right,
    hw.isInterOp.zero_right (hw.nonneg f g)]

/-- `intervaluationDist op w f g = w f g` whenever `g ≤ f`. -/
theorem IsIntervaluation.dist_eq_of_le {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) {f g : α} (h : g ≤ f) :
    intervaluationDist op w f g = w f g := by
  simpa only [sup_eq_left.mpr h] using hw.dist_sup_right_eq f g

theorem IsIntervaluation.dist_nonneg {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) :
    0 ≤ intervaluationDist op w f g :=
  hw.isInterOp.nonneg (hw.nonneg f g) (hw.nonneg g f)

theorem IsIntervaluation.dist_self {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f : α) :
    intervaluationDist op w f f = 0 := by
  rw [intervaluationDist_def, hw.self, hw.isInterOp.zero_right le_rfl]

theorem IsIntervaluation.dist_comm {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f g : α) :
    intervaluationDist op w f g = intervaluationDist op w g f :=
  hw.isInterOp.comm (hw.nonneg f g) (hw.nonneg g f)

/-- Triangle inequality for `PaperLib.Order.intervaluationDist`. -/
theorem IsIntervaluation.dist_triangle {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (f h g : α) :
    intervaluationDist op w f g ≤ intervaluationDist op w f h + intervaluationDist op w h g := by
  have hfg : w f g ≤ w f h + w h g := by
    have hr := hw.cut_right f g h
    have h1 : w f (g ⊔ h) ≤ w f h := hw.le_right f le_sup_right
    have h2 : w (f ⊓ h) g ≤ w h g := hw.le_left inf_le_right g
    linarith
  have hgf : w g f ≤ w h f + w g h := by
    have hr := hw.cut_right g f h
    have h1 : w g (f ⊔ h) ≤ w g h := hw.le_right g le_sup_right
    have h2 : w (g ⊓ h) f ≤ w h f := hw.le_left inf_le_right f
    linarith
  have hop := hw.isInterOp
  calc intervaluationDist op w f g
    _ = op (w f g) (w g f) := rfl
    _ ≤ op (w f h + w h g) (w h f + w g h) :=
      hop.mono (hw.nonneg f g) (hw.nonneg g f) hfg hgf
    _ ≤ op (w f h) (w h f) + op (w h g) (w g h) :=
      hop.add_le_add (hw.nonneg f h) (hw.nonneg h g) (hw.nonneg h f) (hw.nonneg g h)
    _ = intervaluationDist op w f h + intervaluationDist op w h g := rfl

/-- Any intervaluation `(op, w)` on a lattice induces a `PseudoMetricSpace` via
`PaperLib.Order.intervaluationDist op w`. -/
@[expose, instance_reducible]
noncomputable def IsIntervaluation.pseudoMetricSpace {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) : PseudoMetricSpace α where
  dist := intervaluationDist op w
  dist_self := hw.dist_self
  dist_comm := hw.dist_comm
  dist_triangle := hw.dist_triangle
  edist_dist x y := (ENNReal.coe_nnreal_eq _).symm

/-- `intervaluationDist op w` separates points if and only if `w` is positive. -/
theorem IsIntervaluation.intervaluationDist_eq_zero_iff_isPositive {op : ℝ → ℝ → ℝ}
    {w : α → α → ℝ} (hw : IsIntervaluation op w) :
    (∀ f g : α, intervaluationDist op w f g = 0 → f = g) ↔ IsIntervaluation.IsPositive w := by
  refine ⟨fun hsep f g hw0 ↦ ?_, fun hpos f g h0 ↦ ?_⟩
  · have hd : intervaluationDist op w f (f ⊓ g) = 0 := by
      rw [intervaluationDist_def, hw.inf_right_eq, hw0, hw.le_eq_zero inf_le_left,
        hw.isInterOp.zero_right le_rfl]
    exact (hsep f (f ⊓ g) hd).le.trans inf_le_right
  · have hmax : max (w f g) (w g f) ≤ 0 :=
      (hw.isInterOp.max_le (hw.nonneg f g) (hw.nonneg g f)).trans_eq h0
    have hfg : w f g = 0 := le_antisymm ((le_max_left _ _).trans hmax) (hw.nonneg f g)
    have hgf : w g f = 0 := le_antisymm ((le_max_right _ _).trans hmax) (hw.nonneg g f)
    exact le_antisymm (hpos f g hfg) (hpos g f hgf)

/-- Any positive intervaluation `(op, w)` on a lattice induces a `MetricSpace`. -/
@[expose, instance_reducible]
noncomputable def IsIntervaluation.metricSpace {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) (hpos : IsIntervaluation.IsPositive w) : MetricSpace α :=
  { hw.pseudoMetricSpace with
    eq_of_dist_eq_zero := fun {f g} h ↦ by
      change intervaluationDist op w f g = 0 at h
      exact hw.intervaluationDist_eq_zero_iff_isPositive.mpr hpos f g h }

/-- In a lattice with bottom, `⊥` is `d_w`-irreducible for any intervaluation `(op, w)`. -/
theorem IsIntervaluation.isDistIrredOn_bot [OrderBot α] {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) :
    Metric.IsDistIrredOn (intervaluationDist op w) (⊥ : α) := by
  intro f g
  rw [hw.dist_comm ⊥ f, hw.dist_comm ⊥ (f ⊔ g), hw.dist_eq_of_le bot_le,
    hw.dist_eq_of_le bot_le]
  exact (min_le_left _ _).trans (hw.le_left le_sup_left ⊥)

/-- In a complete lattice, `⊥` is completely `d_w`-irreducible for any intervaluation `(op, w)`. -/
theorem IsIntervaluation.isCompleteDistIrredOn_bot {γ : Type*} [CompleteLattice γ]
    {op : ℝ → ℝ → ℝ} {w : γ → γ → ℝ} (hw : IsIntervaluation op w) :
    Metric.IsCompleteDistIrredOn (intervaluationDist op w) (⊥ : γ) := by
  intro S ⟨f, hfS⟩
  have hbdd : BddBelow ((fun g ↦ intervaluationDist op w ⊥ g) '' S) :=
    ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hw.dist_nonneg ⊥ g⟩
  calc sInf ((fun g ↦ intervaluationDist op w ⊥ g) '' S)
    _ ≤ intervaluationDist op w ⊥ f := csInf_le hbdd ⟨f, hfS, rfl⟩
    _ = w f ⊥ := by rw [hw.dist_comm, hw.dist_eq_of_le bot_le]
    _ ≤ w (sSup S) ⊥ := hw.le_left (le_sSup hfS) ⊥
    _ = intervaluationDist op w ⊥ (sSup S) := by rw [hw.dist_comm, hw.dist_eq_of_le bot_le]

end BasicProps

end Intervaluation

/-! ### Canonical admissible operations, bridges, and scalar examples -/

section OpsAndBridges

/-- Addition is an admissible intervaluation operation on `[0, ∞)`. -/
theorem isInterOp_add : IsInterOp (· + ·) :=
  ⟨fun _ _ hr hs ↦ add_nonneg hr hs, fun _ _ _ _ ↦ add_comm _ _,
   fun _ _ _ _ _ _ ↦ add_assoc _ _ _, fun _ _ ↦ add_zero _,
   fun r s t u _ hs _ hu ↦ ⟨add_le_add (le_add_of_nonneg_right hs) (le_add_of_nonneg_right hu),
     by linarith⟩⟩

/-- Maximum is an admissible intervaluation operation on `[0, ∞)`. -/
theorem isInterOp_max : IsInterOp max :=
  ⟨fun _ _ hr _ ↦ le_max_of_le_left hr, fun _ _ _ _ ↦ max_comm _ _,
   fun _ _ _ _ _ _ ↦ max_assoc _ _ _, fun _ hr ↦ max_eq_left hr,
   fun r s t u _ hs _ hu ↦
     ⟨max_le_max (le_add_of_nonneg_right hs) (le_add_of_nonneg_right hu),
      max_le (add_le_add (le_max_left r t) (le_max_left s u))
        (add_le_add (le_max_right r t) (le_max_right s u))⟩⟩

/-- The `ℓᵖ` operation `r ∘_p s = (r^p + s^p)^(1/p)` on `[0, ∞)`. -/
@[expose]
noncomputable def lpInterOp (p : ℝ) (r s : ℝ) : ℝ :=
  (r ^ p + s ^ p) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.Order.lpInterOp`. -/
lemma lpInterOp_def (p r s : ℝ) :
    lpInterOp p r s = (r ^ p + s ^ p) ^ (1 / p) := rfl

/-- For `p ≥ 1`, `PaperLib.Order.lpInterOp p` is an admissible intervaluation operation on
`[0, ∞)`, with triangle bound deduced from `PiLp`. -/
theorem isInterOp_lpInterOp {p : ℝ} (hp : 1 ≤ p) : IsInterOp (lpInterOp p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : p ≠ 0 := hp0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s hr hs
    exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hr p) (Real.rpow_nonneg hs p)) _
  · intro r s _ _
    simp only [lpInterOp_def, add_comm]
  · intro r s t hr hs ht
    simp only [lpInterOp_def]
    have hrs : 0 ≤ r ^ p + s ^ p := add_nonneg (Real.rpow_nonneg hr p) (Real.rpow_nonneg hs p)
    have hst : 0 ≤ s ^ p + t ^ p := add_nonneg (Real.rpow_nonneg hs p) (Real.rpow_nonneg ht p)
    rw [← Real.rpow_mul hrs, one_div_mul_cancel hp_ne, Real.rpow_one,
      ← Real.rpow_mul hst, one_div_mul_cancel hp_ne, Real.rpow_one, add_assoc]
  · intro r hr
    simp only [lpInterOp_def, Real.zero_rpow hp_ne, add_zero, one_div]
    exact Real.rpow_rpow_inv hr hp_ne
  · intro r s t u hr hs ht hu
    refine ⟨?_, ?_⟩
    · simp only [lpInterOp_def]
      refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hr p) (Real.rpow_nonneg ht p)) ?_
        (one_div_nonneg.mpr hp0.le)
      exact add_le_add (Real.rpow_le_rpow hr (le_add_of_nonneg_right hs) hp0.le)
        (Real.rpow_le_rpow ht (le_add_of_nonneg_right hu) hp0.le)
    · let q : ENNReal := ENNReal.ofReal p
      let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
      have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
      have hq_pos : 0 < q.toReal := hq_toReal ▸ hp0
      let vec : ℝ → ℝ → PiLp q (fun _ : Fin 2 ↦ ℝ) := fun a b ↦ WithLp.toLp q ![a, b]
      have hvec_norm : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ‖vec a b‖ = lpInterOp p a b := by
        intro a b ha hb
        rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two, lpInterOp_def, hq_toReal]
        simp [vec, abs_of_nonneg ha, abs_of_nonneg hb]
      have hsum : vec (r + s) (t + u) = vec r t + vec s u := by
        ext i
        fin_cases i <;> rfl
      have htri := norm_add_le (vec r t) (vec s u)
      rw [← hsum, hvec_norm (add_nonneg hr hs) (add_nonneg ht hu),
        hvec_norm hr ht, hvec_norm hs hu] at htri
      exact htri

/-- Every isotone difference valuation is an intervaluation for every admissible operation `op`. -/
theorem IsDiffValuation.isIntervaluation {α : Type*} [Lattice α] {w : α → α → ℝ}
    (hw : IsDiffValuation w) (hiso : IsDiffValuation.IsIsotone w)
    {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) :
    IsIntervaluation op w := by
  refine ⟨hop, hiso, fun _ _ hfg ↦ hw.le_eq_zero hfg, fun f g h ↦ ?_⟩
  have hcut := hw f g h
  exact ⟨(hop.op_le_add (hiso f (g ⊔ h)) (hiso (f ⊓ h) g)).trans_eq hcut.symm, hcut.le⟩

/-- Every isotone difference valuation is an intervaluation with `op = (· + ·)`. -/
theorem IsDiffValuation.isIntervaluation_add {α : Type*} [Lattice α] {w : α → α → ℝ}
    (hw : IsDiffValuation w) (hiso : IsDiffValuation.IsIsotone w) :
    IsIntervaluation (· + ·) w :=
  hw.isIntervaluation hiso isInterOp_add

/-- An isotone difference valuation satisfies `IsDiffValuation.IsPositive` iff it satisfies
`IsIntervaluation.IsPositive`. -/
theorem IsDiffValuation.isPositive_iff_isIntervaluation {α : Type*} [LE α] {w : α → α → ℝ}
    (hiso : IsDiffValuation.IsIsotone w) :
    IsDiffValuation.IsPositive w ↔ IsIntervaluation.IsPositive w :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hiso, h⟩⟩

/-- Every ultravaluation is an intervaluation with `op = max`. -/
theorem IsUltravaluation.isIntervaluation_max {α : Type*} [Lattice α] {w : α → α → ℝ}
    (hw : IsUltravaluation w) :
    IsIntervaluation max w := by
  refine ⟨isInterOp_max, hw.nonneg, fun _ _ hfg ↦ hw.le_eq_zero hfg, fun f g h ↦ ?_⟩
  have hcut := hw.cut f g h
  exact ⟨max_le (hcut ▸ le_max_right _ _) (hcut ▸ le_max_left _ _),
    hcut ▸ max_le (le_add_of_nonneg_left (hw.nonneg f (g ⊔ h)))
      (le_add_of_nonneg_right (hw.nonneg (f ⊓ h) g))⟩

/-- Positive part `max 0 (r - s)` of a real difference. -/
@[expose]
def realPosSub (r s : ℝ) : ℝ :=
  max 0 (r - s)

/-- Definitional unfolding of `PaperLib.Order.realPosSub`. -/
lemma realPosSub_def (r s : ℝ) : realPosSub r s = max 0 (r - s) := rfl

lemma realPosSub_eq_diffOfValuation (r s : ℝ) :
    realPosSub r s = diffOfValuation (id : ℝ → ℝ) r s := by
  rw [realPosSub_def, diffOfValuation_def]
  rcases le_total r s with h | h
  · simp [h]
  · simp [h]

/-- `PaperLib.Order.realPosSub` is a positive difference valuation on `ℝ`. -/
theorem isDiffValuation_realPosSub : IsDiffValuation realPosSub := by
  have hval : IsValuation (id : ℝ → ℝ) := IsValuation.of_linearOrder id
  have hdiff := hval.diffOfValuation_isDiffValuation
  simpa only [← funext₂ realPosSub_eq_diffOfValuation] using hdiff

/-- Positivity of `PaperLib.Order.realPosSub`. -/
theorem isPositive_realPosSub : IsDiffValuation.IsPositive realPosSub := by
  have hpos := (diffOfValuation_isPositive_iff (id : ℝ → ℝ)).mpr strictMono_id
  simpa only [← funext₂ realPosSub_eq_diffOfValuation] using hpos

/-- `PaperLib.Order.realPosSub` is a positive intervaluation on `ℝ` for every admissible `op`,
inducing `|r - s|`. -/
theorem isIntervaluation_realPosSub {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) :
    IsIntervaluation op realPosSub :=
  isDiffValuation_realPosSub.isIntervaluation isPositive_realPosSub.1 hop

/-- Distance `intervaluationDist op realPosSub r s` equals `|r - s|` for every admissible `op`. -/
@[simp, grind =]
theorem intervaluationDist_realPosSub {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) (r s : ℝ) :
    intervaluationDist op realPosSub r s = |r - s| := by
  rw [intervaluationDist_def]
  rcases le_total r s with h | h
  · have h0 : realPosSub r s = 0 := max_eq_left (sub_nonpos.mpr h)
    have h1 : realPosSub s r = s - r := max_eq_right (sub_nonneg.mpr h)
    rw [h0, h1, hop.zero_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · have h0 : realPosSub s r = 0 := max_eq_left (sub_nonpos.mpr h)
    have h1 : realPosSub r s = r - s := max_eq_right (sub_nonneg.mpr h)
    rw [h0, h1, hop.zero_right (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]

/-- `fun r s : ℝ≥0 ↦ realPosSub (r : ℝ) s` is an intervaluation on `ℝ≥0` for any admissible `op`,
inducing `dist r s = |r - s|`. -/
theorem isIntervaluation_nnrealPosSub {op : ℝ → ℝ → ℝ} (hop : IsInterOp op) :
    IsIntervaluation op (fun r s : NNReal ↦ realPosSub (r : ℝ) s) := by
  refine ⟨hop, fun r s ↦ le_max_left _ _, fun r s h ↦ max_eq_left (sub_nonpos.mpr h),
    fun f g h ↦ ?_⟩
  exact (isIntervaluation_realPosSub hop).2.2.2 (f : ℝ) (g : ℝ) (h : ℝ)

end OpsAndBridges

/-! ### Lower-set reduction for intervaluations -/

section LowerSetReduction

variable {α : Type*}

/-- Lower-set reduction for intervaluation metrics on a distributive lattice (finite case):
`p` is `d_w`-irreducible iff `min (d_w p f) (d_w p g) ≤ d_w p (f ⊔ g)` holds for all `f, g < p`,
in which case equality holds on `Set.Iio p`. -/
theorem IsIntervaluation.isDistIrredOn_iff_forall_Iio [DistribLattice α]
    {op : ℝ → ℝ → ℝ} {w : α → α → ℝ} (hw : IsIntervaluation op w) (p : α) :
    Metric.IsDistIrredOn (intervaluationDist op w) p ↔
      ∀ f < p, ∀ g < p,
        min (intervaluationDist op w p f) (intervaluationDist op w p g) ≤
          intervaluationDist op w p (f ⊔ g) := by
  refine ⟨fun hp f _ g _ ↦ hp f g, fun h f g ↦ ?_⟩
  by_cases hpf : p ≤ f
  · have hle : intervaluationDist op w p f ≤ intervaluationDist op w p (f ⊔ g) := by
      rw [hw.dist_comm p f, hw.dist_comm p (f ⊔ g), hw.dist_eq_of_le hpf,
        hw.dist_eq_of_le (hpf.trans le_sup_left)]
      exact hw.le_left le_sup_left p
    exact (min_le_left _ _).trans hle
  · by_cases hpg : p ≤ g
    · have hle : intervaluationDist op w p g ≤ intervaluationDist op w p (f ⊔ g) := by
        rw [hw.dist_comm p g, hw.dist_comm p (f ⊔ g), hw.dist_eq_of_le hpg,
          hw.dist_eq_of_le (hpg.trans le_sup_right)]
        exact hw.le_left le_sup_right p
      exact (min_le_right _ _).trans hle
    · have hfp_lt : f ⊓ p < p :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hpf (heq.symm.trans_le inf_le_left)
      have hgp_lt : g ⊓ p < p :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hpg (heq.symm.trans_le inf_le_left)
      have hdown := h (f ⊓ p) hfp_lt (g ⊓ p) hgp_lt
      have hd_inf : ∀ x : α, intervaluationDist op w p (x ⊓ p) = w p x := fun x ↦ by
        rw [hw.dist_eq_of_le inf_le_right, inf_comm x p, hw.inf_right_eq]
      have hd_split : ∀ x : α,
          intervaluationDist op w p x = op (w p x) (w x p) := fun _ ↦ rfl
      rw [hd_inf f, hd_inf g, ← inf_sup_right, hd_inf (f ⊔ g)] at hdown
      have hcw : max (w f p) (w g p) ≤ w (f ⊔ g) p :=
        max_le (hw.le_left le_sup_left p) (hw.le_left le_sup_right p)
      have hop := hw.isInterOp
      rcases le_total (w p f) (w p g) with hle | hle
      · have hm : min (w p f) (w p g) = w p f := min_eq_left hle
        rw [hm] at hdown
        calc min (intervaluationDist op w p f) (intervaluationDist op w p g)
          _ ≤ intervaluationDist op w p f := min_le_left _ _
          _ = op (w p f) (w f p) := hd_split f
          _ ≤ op (w p (f ⊔ g)) (w (f ⊔ g) p) :=
            hop.mono (hw.nonneg p f) (hw.nonneg f p) hdown ((le_max_left _ _).trans hcw)
          _ = intervaluationDist op w p (f ⊔ g) := rfl
      · have hm : min (w p f) (w p g) = w p g := min_eq_right hle
        rw [hm] at hdown
        calc min (intervaluationDist op w p f) (intervaluationDist op w p g)
          _ ≤ intervaluationDist op w p g := min_le_right _ _
          _ = op (w p g) (w g p) := hd_split g
          _ ≤ op (w p (f ⊔ g)) (w (f ⊔ g) p) :=
            hop.mono (hw.nonneg p g) (hw.nonneg g p) hdown ((le_max_right _ _).trans hcw)
          _ = intervaluationDist op w p (f ⊔ g) := rfl

/-- On `Set.Iio p`, any `d_w`-irreducible element satisfies exact equality
`min (d_w p f) (d_w p g) = d_w p (f ⊔ g)` for an intervaluation `(op, w)`. -/
theorem min_intervaluationDist_eq_sup_of_lt [Lattice α] {op : ℝ → ℝ → ℝ} {w : α → α → ℝ}
    (hw : IsIntervaluation op w) {p f g : α}
    (hp : Metric.IsDistIrredOn (intervaluationDist op w) p) (hf : f < p) (hg : g < p) :
    min (intervaluationDist op w p f) (intervaluationDist op w p g) =
      intervaluationDist op w p (f ⊔ g) := by
  refine le_antisymm (hp f g) (le_min ?_ ?_)
  · rw [hw.dist_eq_of_le (sup_le hf.le hg.le), hw.dist_eq_of_le hf.le]
    exact hw.le_right p le_sup_left
  · rw [hw.dist_eq_of_le (sup_le hf.le hg.le), hw.dist_eq_of_le hg.le]
    exact hw.le_right p le_sup_right

/-- Infinite lower-set reduction for intervaluation metrics on a complete lattice satisfying
`p ⊓ sSup S = sSup ((fun f ↦ f ⊓ p) '' S)` for nonempty `S`. -/
theorem IsIntervaluation.isCompleteDistIrredOn_iff_forall_Iio_of_inf_sSup_eq
    [CompleteLattice α] {op : ℝ → ℝ → ℝ} {w : α → α → ℝ} (hw : IsIntervaluation op w) (p : α)
    (hinf_sSup : ∀ S : Set α, S.Nonempty → p ⊓ sSup S = sSup ((fun f ↦ f ⊓ p) '' S)) :
    Metric.IsCompleteDistIrredOn (intervaluationDist op w) p ↔
      ∀ S : Set α, S.Nonempty → (∀ f ∈ S, f < p) →
        sInf ((fun f ↦ intervaluationDist op w p f) '' S) ≤ intervaluationDist op w p (sSup S) := by
  refine ⟨fun hp S hS _ ↦ hp S hS, fun h S hS ↦ ?_⟩
  by_cases hle_ex : ∃ f ∈ S, p ≤ f
  · obtain ⟨f, hfS, hpf⟩ := hle_ex
    have hbdd : BddBelow ((fun g ↦ intervaluationDist op w p g) '' S) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hw.dist_nonneg p g⟩
    have hmono : intervaluationDist op w p f ≤ intervaluationDist op w p (sSup S) := by
      rw [hw.dist_comm p f, hw.dist_comm p (sSup S), hw.dist_eq_of_le hpf,
        hw.dist_eq_of_le (hpf.trans (le_sSup hfS))]
      exact hw.le_left (le_sSup hfS) p
    exact (csInf_le hbdd ⟨f, hfS, rfl⟩).trans hmono
  · push Not at hle_ex
    let T : Set α := (fun f ↦ f ⊓ p) '' S
    have hT_ne : T.Nonempty := hS.image _
    have hT_lt : ∀ t ∈ T, t < p := by
      rintro _ ⟨f, hfS, rfl⟩
      exact lt_of_le_of_ne inf_le_right fun heq ↦ hle_ex f hfS (heq.symm.trans_le inf_le_left)
    have hdown := h T hT_ne hT_lt
    have hd_inf : ∀ x : α, intervaluationDist op w p (x ⊓ p) = w p x := fun x ↦ by
      rw [hw.dist_eq_of_le inf_le_right, inf_comm x p, hw.inf_right_eq]
    have him_T : (fun t ↦ intervaluationDist op w p t) '' T = (fun f ↦ w p f) '' S := by
      ext r
      simp only [T, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨f, hfS, rfl⟩; exact ⟨f, hfS, (hd_inf f).symm⟩
      · rintro ⟨f, hfS, rfl⟩; exact ⟨f, hfS, hd_inf f⟩
    have hsup_T : intervaluationDist op w p (sSup T) = w p (sSup S) := by
      rw [← hinf_sSup S hS, inf_comm, hd_inf (sSup S)]
    rw [him_T, hsup_T] at hdown
    set m : ℝ := sInf ((fun f ↦ w p f) '' S)
    have hm_nonneg : 0 ≤ m := Real.sInf_nonneg fun r ⟨f, _, hr⟩ ↦ hr ▸ hw.nonneg p f
    have hbdd_S : BddBelow ((fun f ↦ intervaluationDist op w p f) '' S) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hw.dist_nonneg p g⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨k, hkS, rfl⟩, hk_lt⟩ :=
      (csInf_lt_iff ⟨0, by rintro _ ⟨f, _, rfl⟩; exact hw.nonneg p f⟩ (hS.image _)).mp
        (lt_add_of_pos_right m hε)
    have hop := hw.isInterOp
    have hc : 0 ≤ w (sSup S) p := hw.nonneg (sSup S) p
    have hle_c : w k p ≤ w (sSup S) p := hw.le_left (le_sSup hkS) p
    calc sInf ((fun f ↦ intervaluationDist op w p f) '' S)
      _ ≤ intervaluationDist op w p k := csInf_le hbdd_S ⟨k, hkS, rfl⟩
      _ = op (w p k) (w k p) := rfl
      _ ≤ op (m + ε) (w (sSup S) p) :=
        hop.mono (hw.nonneg p k) (hw.nonneg k p) hk_lt.le hle_c
      _ ≤ op m (w (sSup S) p) + ε := hop.op_add_le_add_right hm_nonneg hε.le hc
      _ ≤ op (w p (sSup S)) (w (sSup S) p) + ε := by
        gcongr
        exact hop.mono_left hm_nonneg hc hdown
      _ = intervaluationDist op w p (sSup S) + ε := rfl

/-- Infinite lower-set reduction for intervaluation metrics on a completely distributive
lattice. -/
theorem IsIntervaluation.isCompleteDistIrredOn_iff_forall_Iio [CompleteDistribLattice α]
    {op : ℝ → ℝ → ℝ} {w : α → α → ℝ} (hw : IsIntervaluation op w) (p : α) :
    Metric.IsCompleteDistIrredOn (intervaluationDist op w) p ↔
      ∀ S : Set α, S.Nonempty → (∀ f ∈ S, f < p) →
        sInf ((fun f ↦ intervaluationDist op w p f) '' S) ≤ intervaluationDist op w p (sSup S) :=
  hw.isCompleteDistIrredOn_iff_forall_Iio_of_inf_sSup_eq p fun S _ ↦ by
    rw [inf_sSup_eq]
    simp only [sSup_image, inf_comm p]

/-- On `Set.Iio p` in a complete lattice, any completely `d_w`-irreducible element satisfies
exact equality `sInf ((intervaluationDist op w p) '' S) = intervaluationDist op w p (sSup S)`. -/
theorem sInf_intervaluationDist_eq_sSup_of_lt [CompleteLattice α]
    {op : ℝ → ℝ → ℝ} {w : α → α → ℝ} (hw : IsIntervaluation op w) {p : α}
    (hp : Metric.IsCompleteDistIrredOn (intervaluationDist op w) p)
    {S : Set α} (hS : S.Nonempty) (hS_lt : ∀ f ∈ S, f < p) :
    sInf ((fun f ↦ intervaluationDist op w p f) '' S) = intervaluationDist op w p (sSup S) := by
  refine le_antisymm (hp S hS) (le_csInf (hS.image _) ?_)
  rintro _ ⟨f, hfS, rfl⟩
  dsimp only
  have hsup_le : sSup S ≤ p := sSup_le fun g hg ↦ (hS_lt g hg).le
  rw [hw.dist_eq_of_le hsup_le, hw.dist_eq_of_le (hS_lt f hfS).le]
  exact hw.le_right p (le_sSup hfS)

end LowerSetReduction

/-! ### Pointwise supremum intervaluations -/

section SupremumIntervaluation

/-- Pointwise supremum intervaluation `max 0 (sSup (Set.range fun x ↦ w (f x) (g x)))`. -/
@[expose]
noncomputable def supremumIntervaluation {X Z : Type*} (w : Z → Z → ℝ) (f g : X → Z) : ℝ :=
  max 0 (sSup (Set.range fun x : X ↦ w (f x) (g x)))

/-- Definitional unfolding of `PaperLib.Order.supremumIntervaluation`. -/
lemma supremumIntervaluation_def {X Z : Type*} (w : Z → Z → ℝ) (f g : X → Z) :
    supremumIntervaluation w f g = max 0 (sSup (Set.range fun x : X ↦ w (f x) (g x))) := rfl

/-- Pointwise supremum distance `max 0 (sSup (Set.range fun x ↦ d (f x) (g x)))`. -/
@[expose]
noncomputable def supremumDist {X Z : Type*} (d : Z → Z → ℝ) (f g : X → Z) : ℝ :=
  max 0 (sSup (Set.range fun x : X ↦ d (f x) (g x)))

/-- Definitional unfolding of `PaperLib.Order.supremumDist`. -/
lemma supremumDist_def {X Z : Type*} (d : Z → Z → ℝ) (f g : X → Z) :
    supremumDist d f g = max 0 (sSup (Set.range fun x : X ↦ d (f x) (g x))) := rfl

/-- On any sublattice `L : Sublattice (X → Z)` of functions into a lattice equipped with an
intervaluation `(max, w)` whose pointwise `w`-ranges are bounded above,
`PaperLib.Order.supremumIntervaluation w` is an intervaluation with `op = max`. -/
theorem IsIntervaluation.supremum {X Z : Type*} [Lattice Z]
    (L : Sublattice (X → Z)) {w : Z → Z → ℝ} (hw : IsIntervaluation max w)
    (hbdd : ∀ f g : L, BddAbove (Set.range fun x : X ↦ w (f.1 x) (g.1 x))) :
    IsIntervaluation max (fun f g : L ↦ supremumIntervaluation w f.1 g.1) := by
  refine ⟨isInterOp_max, fun _ _ ↦ le_max_left _ _, fun f g hfg ↦ ?_, fun f g h ↦ ?_⟩
  · dsimp only
    rw [supremumIntervaluation_def]
    refine max_eq_left ?_
    rcases isEmpty_or_nonempty X with hE | hNE
    · simp [Set.range_eq_empty]
    · exact csSup_le (Set.range_nonempty _) fun r ⟨x, hx⟩ ↦
        hx ▸ (hw.le_eq_zero (hfg x)).le
  · dsimp only
    refine ⟨max_le ?_ ?_, ?_⟩
    · rw [supremumIntervaluation_def, supremumIntervaluation_def]
      refine max_le (le_max_left _ _) ?_
      rcases isEmpty_or_nonempty X with hE | hNE
      · simp [Set.range_eq_empty]
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have hpt := hw.cut_left (f.1 x) (g.1 x) (h.1 x)
        have hle1 : w (f.1 x) ((g ⊔ h).1 x) ≤ w (f.1 x) (g.1 x) :=
          (le_max_left _ _).trans hpt
        have hle2 : w (f.1 x) (g.1 x) ≤ supremumIntervaluation w f.1 g.1 :=
          (le_csSup (hbdd f g) ⟨x, rfl⟩).trans (le_max_right _ _)
        exact hle1.trans hle2
    · rw [supremumIntervaluation_def, supremumIntervaluation_def]
      refine max_le (le_max_left _ _) ?_
      rcases isEmpty_or_nonempty X with hE | hNE
      · simp [Set.range_eq_empty]
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have hpt := hw.cut_left (f.1 x) (g.1 x) (h.1 x)
        have hle1 : w ((f ⊓ h).1 x) (g.1 x) ≤ w (f.1 x) (g.1 x) :=
          (le_max_right _ _).trans hpt
        have hle2 : w (f.1 x) (g.1 x) ≤ supremumIntervaluation w f.1 g.1 :=
          (le_csSup (hbdd f g) ⟨x, rfl⟩).trans (le_max_right _ _)
        exact hle1.trans hle2
    · rw [supremumIntervaluation_def]
      refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
      rcases isEmpty_or_nonempty X with hE | hNE
      · simp [Set.range_eq_empty, supremumIntervaluation_def]
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have hpt := hw.cut_right (f.1 x) (g.1 x) (h.1 x)
        have h1 : w (f.1 x) ((g ⊔ h).1 x) ≤ supremumIntervaluation w f.1 (g ⊔ h).1 :=
          (le_csSup (hbdd f (g ⊔ h)) ⟨x, rfl⟩).trans (le_max_right _ _)
        have h2 : w ((f ⊓ h).1 x) (g.1 x) ≤ supremumIntervaluation w (f ⊓ h).1 g.1 :=
          (le_csSup (hbdd (f ⊓ h) g) ⟨x, rfl⟩).trans (le_max_right _ _)
        exact hpt.trans (add_le_add h1 h2)

/-- Positivity of `PaperLib.Order.supremumIntervaluation` when `w` is a positive intervaluation. -/
theorem IsIntervaluation.isPositive_supremum {X Z : Type*} [Lattice Z]
    (L : Sublattice (X → Z)) {w : Z → Z → ℝ} (hw : IsIntervaluation max w)
    (hpos : IsIntervaluation.IsPositive w)
    (hbdd : ∀ f g : L, BddAbove (Set.range fun x : X ↦ w (f.1 x) (g.1 x))) :
    IsIntervaluation.IsPositive (fun f g : L ↦ supremumIntervaluation w f.1 g.1) := by
  intro f g h0 x
  dsimp only at h0
  have hle : w (f.1 x) (g.1 x) ≤ supremumIntervaluation w f.1 g.1 :=
    (le_csSup (hbdd f g) ⟨x, rfl⟩).trans (le_max_right _ _)
  rw [h0] at hle
  exact hpos (f.1 x) (g.1 x) (le_antisymm hle (hw.nonneg (f.1 x) (g.1 x)))

/-- The intervaluation distance induced by `PaperLib.Order.supremumIntervaluation w` equals the
pointwise supremum distance `PaperLib.Order.supremumDist (intervaluationDist max w)`. -/
theorem intervaluationDist_supremum {X Z : Type*} [Lattice Z] (L : Sublattice (X → Z))
    {w : Z → Z → ℝ} (hbdd : ∀ f g : L, BddAbove (Set.range fun x : X ↦ w (f.1 x) (g.1 x)))
    (f g : L) :
    intervaluationDist max (fun a b : L ↦ supremumIntervaluation w a.1 b.1) f g =
      supremumDist (intervaluationDist max w) f.1 g.1 := by
  rw [intervaluationDist_def, supremumDist_def]
  rcases isEmpty_or_nonempty X with hE | hNE
  · simp [supremumIntervaluation_def, Set.range_eq_empty]
  · obtain ⟨M₁, hM₁⟩ := hbdd f g
    obtain ⟨M₂, hM₂⟩ := hbdd g f
    have hbdd_d : BddAbove (Set.range fun x : X ↦ intervaluationDist max w (f.1 x) (g.1 x)) :=
      ⟨max M₁ M₂, by
        rintro _ ⟨x, rfl⟩
        exact max_le_max (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩)⟩
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · rw [supremumIntervaluation_def]
        refine max_le (le_max_left _ _) (csSup_le (Set.range_nonempty _) ?_)
        rintro _ ⟨x, rfl⟩
        have h1 : w (f.1 x) (g.1 x) ≤ intervaluationDist max w (f.1 x) (g.1 x) := le_max_left _ _
        exact h1.trans ((le_csSup hbdd_d ⟨x, rfl⟩).trans (le_max_right _ _))
      · rw [supremumIntervaluation_def]
        refine max_le (le_max_left _ _) (csSup_le (Set.range_nonempty _) ?_)
        rintro _ ⟨x, rfl⟩
        have h1 : w (g.1 x) (f.1 x) ≤ intervaluationDist max w (f.1 x) (g.1 x) := le_max_right _ _
        exact h1.trans ((le_csSup hbdd_d ⟨x, rfl⟩).trans (le_max_right _ _))
    · refine max_le (le_max_of_le_left (le_max_left _ _)) (csSup_le (Set.range_nonempty _) ?_)
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [intervaluationDist_def]
      refine max_le ?_ ?_
      · exact ((le_csSup (hbdd f g) ⟨x, rfl⟩).trans (le_max_right _ _)).trans (le_max_left _ _)
      · exact ((le_csSup (hbdd g f) ⟨x, rfl⟩).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Sublattice of bounded nonnegative `1`-Lipschitz functions `X → ℝ` under pointwise `min`
and `max`. -/
@[expose]
def boundedNonnegOneLipSublattice (X : Type*) [PseudoMetricSpace X] : Sublattice (X → ℝ) where
  carrier := {f : X → ℝ | (∀ x, 0 ≤ f x) ∧ BddAbove (Set.range f) ∧ LipschitzWith 1 f}
  supClosed' f hf g hg := by
    refine ⟨fun x ↦ le_max_of_le_left (hf.1 x), ?_, ?_⟩
    · obtain ⟨Mf, hMf⟩ := hf.2.1
      obtain ⟨Mg, hMg⟩ := hg.2.1
      exact ⟨max Mf Mg, by
        rintro _ ⟨x, rfl⟩
        exact max_le_max (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)⟩
    · change LipschitzWith 1 (fun x ↦ max (f x) (g x))
      simpa only [max_self] using hf.2.2.max hg.2.2
  infClosed' f hf g hg := by
    refine ⟨fun x ↦ le_min (hf.1 x) (hg.1 x), ?_, ?_⟩
    · obtain ⟨Mf, hMf⟩ := hf.2.1
      exact ⟨Mf, by
        rintro _ ⟨x, rfl⟩
        exact (min_le_left (f x) (g x)).trans (hMf ⟨x, rfl⟩)⟩
    · change LipschitzWith 1 (fun x ↦ min (f x) (g x))
      simpa only [max_self] using hf.2.2.min hg.2.2

/-- Membership characterization of `PaperLib.Order.boundedNonnegOneLipSublattice`. -/
@[grind =]
lemma mem_boundedNonnegOneLipSublattice_iff {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} :
    f ∈ boundedNonnegOneLipSublattice X ↔
      (∀ x, 0 ≤ f x) ∧ BddAbove (Set.range f) ∧ LipschitzWith 1 f := Iff.rfl

/-- Pointwise `realPosSub` ranges are bounded above on
`PaperLib.Order.boundedNonnegOneLipSublattice`. -/
theorem bddAbove_realPosSub_boundedNonnegOneLip {X : Type*} [PseudoMetricSpace X]
    (f g : boundedNonnegOneLipSublattice X) :
    BddAbove (Set.range fun x : X ↦ realPosSub (f.1 x) (g.1 x)) := by
  obtain ⟨Mf, hMf⟩ := f.2.2.1
  refine ⟨max 0 Mf, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [realPosSub_def]
  exact max_le_max le_rfl (sub_le_self _ (g.2.1 x) |>.trans (hMf ⟨x, rfl⟩))

/-- On the sublattice of bounded nonnegative `1`-Lipschitz functions on a pseudometric space `X`,
`PaperLib.Order.supremumIntervaluation realPosSub` is a positive intervaluation with `op = max`,
inducing the supremum metric `PaperLib.Order.supremumDist dist`. -/
theorem isIntervaluation_supremum_boundedNonnegOneLip (X : Type*) [PseudoMetricSpace X] :
    IsIntervaluation max
      (fun f g : boundedNonnegOneLipSublattice X ↦ supremumIntervaluation realPosSub f.1 g.1) ∧
    IsIntervaluation.IsPositive
      (fun f g : boundedNonnegOneLipSublattice X ↦ supremumIntervaluation realPosSub f.1 g.1) ∧
    ∀ f g : boundedNonnegOneLipSublattice X,
      intervaluationDist max
        (fun a b : boundedNonnegOneLipSublattice X ↦ supremumIntervaluation realPosSub a.1 b.1)
        f g = supremumDist dist f.1 g.1 := by
  have hw : IsIntervaluation max realPosSub := isIntervaluation_realPosSub isInterOp_max
  have hpos : IsIntervaluation.IsPositive realPosSub :=
    (IsDiffValuation.isPositive_iff_isIntervaluation isPositive_realPosSub.1).mp
      isPositive_realPosSub
  refine ⟨hw.supremum (boundedNonnegOneLipSublattice X) bddAbove_realPosSub_boundedNonnegOneLip,
    hw.isPositive_supremum (boundedNonnegOneLipSublattice X) hpos
      bddAbove_realPosSub_boundedNonnegOneLip, fun f g ↦ ?_⟩
  rw [intervaluationDist_supremum (boundedNonnegOneLipSublattice X)
    bddAbove_realPosSub_boundedNonnegOneLip f g]
  simp only [supremumDist_def, intervaluationDist_realPosSub isInterOp_max, Real.dist_eq]

end SupremumIntervaluation

end Order

end PaperLib

