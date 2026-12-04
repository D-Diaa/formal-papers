/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.W.Basic
public import PaperLib.Data.ZMod.CyclicMetric
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import PaperLib.Order.Filter.BoundedUltralimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.W.Cardinal
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Discounted Cyclic-Lee Tree Metrics and `ℝ≥0` Ultrafilter Limits on `WType`

This module constructs discounted extended pseudometrics (`PaperLib.wTreeEDistAt`) and `ℝ≥0`
pseudometrics (`PaperLib.wTreeNNDistAt`) on Martin-Löf well-founded trees `WType β` labeled by
`ZMod n` via `WType.head`, `WType.child`, and the cyclic Lee distance `ZMod.cyclicDist`, together
with depth-truncated approximations and completeness-free `ℝ≥0` ultrafilter limits, strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.wTreeERadiusAt`, `PaperLib.wTreeERadius`: discounted cyclic-Lee subtree extended radius
  on `WType β`.
- `PaperLib.wTreeEDistAt`, `PaperLib.wTreeEDist`, `PaperLib.wTreeNNDistAt`, `PaperLib.wTreeNNDist`:
  discounted cyclic-Lee extended and `ℝ≥0`-valued tree distances on `WType β`.
- `PaperLib.wTreePseudoEMetricSpace`, `PaperLib.wTreeEMetricSpace`,
  `PaperLib.wTreePseudoMetricSpace`, `PaperLib.wTreeMetricSpace`,
  `PaperLib.wTreePseudoMetricSpaceOfFinite`: explicit metric and pseudometric space constructors on
  `WType β`.
- `PaperLib.wTreeDepthTruncERadiusAt`, `PaperLib.wTreeDepthTruncEDistAt`,
  `PaperLib.wTreeDepthTruncNNDistAt`: depth-`k` truncated subtree radii and tree distances.
- `PaperLib.wTreeUltrafilterNNDistAt`, `PaperLib.wTreeUltrafilterPseudoMetricSpace`:
  ultrafilter-limit `ℝ≥0` tree distance and induced pseudometric on `ι → WType β`.

## Main results

- `PaperLib.wTreeEDistAt_triangle`, `PaperLib.wTreeEDistAt_eq_zero_iff`,
  `PaperLib.exists_ne_wTreeEDist_zero_eq_zero`: unconditional triangle inequality, definiteness for
  `0 < r` and injective coloring `ℓ`, and sharpness of `0 < r` at `r = 0`.
- `PaperLib.wTreeERadiusAt_le_geom`, `PaperLib.wTreeERadiusAt_le_depth_closedForm`,
  `PaperLib.tendsto_wTreeDepthTruncNNDistAt`: uniform geometric bounds for `r < 1`, finite-depth
  closed forms, and convergence of depth truncations.
- `PaperLib.tendsto_wTreeUltrafilterNNDistAt`, `PaperLib.wTreeUltrafilterNNDistAt_triangle`,
  `PaperLib.isFree_limUnder_wTreeDepthTruncNNDistAt`: ultrafilter convergence, triangle inequality,
  and agreement with depth truncations along free ultrafilters.
- `PaperLib.wTreeNNDistAt_ultrametric_zmodTwo_zero`, `PaperLib.wType_countable_of_countable_finite`:
  ultrametric inequality at `n = 2, r = 0` and countability of finitely branching `WType β`.

## References

- Per Martin-Löf (1984), *Intuitionistic Type Theory*, Studies in Proof Theory, Bibliopolis,
  ISBN `978-88-7088-105-9`.
- Chester Y. Lee (1958), *Some properties of nonbinary error-correcting codes*, IRE Transactions on
  Information Theory 4(2), pp. 77–82, `doi:10.1109/TIT.1958.1057446`.
- Dmitri Burago, Yuri Burago, and Sergei Ivanov (2001), *A Course in Metric Geometry*, Graduate
  Studies in Mathematics, Vol. 33, American Mathematical Society, `doi:10.1090/gsm/033`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides, Vol. 51, Oxford
  University Press, `doi:10.1093/acprof:oso/9780199230761.001.0001`.
-/

public section

namespace PaperLib

open scoped NNReal ENNReal Topology

universe u v w

/-! ### Discounted cyclic-Lee subtree radius and extended tree distance -/

section ExtendedDistance

variable {n : ℕ} {α : Type u} {β : α → Type v}

/-- Discounted cyclic-Lee subtree radius of `w : WType β` relative to basepoint `a₀ : ZMod n`,
root coloring `ℓ : α → ZMod n`, and branching discount `r : ℝ≥0∞`. -/
noncomputable def wTreeERadiusAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) : WType β → ℝ≥0∞
  | ⟨a, f⟩ => (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) + r * ⨆ i : β a, wTreeERadiusAt a₀ ℓ r (f i)

/-- Discounted cyclic-Lee subtree radius anchored at `0 : ZMod n`. -/
noncomputable def wTreeERadius (ℓ : α → ZMod n) (r : ℝ≥0∞) (w : WType β) : ℝ≥0∞ :=
  wTreeERadiusAt 0 ℓ r w

/-- Discounted cyclic-Lee extended tree distance on `WType β` relative to basepoint `a₀ : ZMod n`,
root coloring `ℓ : α → ZMod n`, and branching discount `r : ℝ≥0∞`. -/
noncomputable def wTreeEDistAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) :
    WType β → WType β → ℝ≥0∞
  | ⟨a, f⟩, ⟨b, g⟩ =>
    @dite _ (a = b) (Classical.propDecidable _)
      (fun h ↦ r * ⨆ i : β a, wTreeEDistAt a₀ ℓ r (f i) (g (h ▸ i)))
      (fun _ ↦ (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) +
        r * (⨆ i : β a, wTreeERadiusAt a₀ ℓ r (f i)) +
        r * (⨆ j : β b, wTreeERadiusAt a₀ ℓ r (g j)))

/-- Discounted cyclic-Lee extended tree distance anchored at `0 : ZMod n`. -/
noncomputable def wTreeEDist (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) : ℝ≥0∞ :=
  wTreeEDistAt 0 ℓ r x y

/-- Pointwise identity relating `wTreeERadius` to basepoint-zero `wTreeERadiusAt`. -/
@[simp] theorem wTreeERadius_apply (ℓ : α → ZMod n) (r : ℝ≥0∞) (w : WType β) :
    wTreeERadius ℓ r w = wTreeERadiusAt 0 ℓ r w := by simp only [wTreeERadius]

/-- Pointwise identity relating `wTreeEDist` to basepoint-zero `wTreeEDistAt`. -/
@[simp] theorem wTreeEDist_apply (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDist ℓ r x y = wTreeEDistAt 0 ℓ r x y := by simp only [wTreeEDist]

/-- Constructor recursion equation for `wTreeERadiusAt`. -/
@[simp] theorem wTreeERadiusAt_mk (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (a : α) (f : β a → WType β) :
    wTreeERadiusAt a₀ ℓ r ⟨a, f⟩ =
      (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) + r * ⨆ i : β a, wTreeERadiusAt a₀ ℓ r (f i) := by
  simp only [wTreeERadiusAt]

/-- Constructor recursion equation for `wTreeERadius`. -/
theorem wTreeERadius_mk (ℓ : α → ZMod n) (r : ℝ≥0∞) (a : α) (f : β a → WType β) :
    wTreeERadius ℓ r ⟨a, f⟩ =
      (ZMod.cyclicDist (ℓ a) 0 : ℝ≥0∞) + r * ⨆ i : β a, wTreeERadius ℓ r (f i) :=
  wTreeERadiusAt_mk 0 ℓ r a f

/-- Same-head constructor equation for `wTreeEDistAt`. -/
@[simp] theorem wTreeEDistAt_mk_same (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (a : α) (f g : β a → WType β) :
    wTreeEDistAt a₀ ℓ r ⟨a, f⟩ ⟨a, g⟩ = r * ⨆ i : β a, wTreeEDistAt a₀ ℓ r (f i) (g i) := by
  simp [wTreeEDistAt]

/-- Distinct-head constructor equation for `wTreeEDistAt`. -/
theorem wTreeEDistAt_mk_ne (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {a b : α} (hab : a ≠ b) (f : β a → WType β) (g : β b → WType β) :
    wTreeEDistAt a₀ ℓ r ⟨a, f⟩ ⟨b, g⟩ =
      (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) +
        r * (⨆ i : β a, wTreeERadiusAt a₀ ℓ r (f i)) +
        r * (⨆ j : β b, wTreeERadiusAt a₀ ℓ r (g j)) := by
  simp [wTreeEDistAt, hab]

/-- Head-child decomposition of `wTreeERadiusAt`. -/
theorem wTreeERadiusAt_eq_head_child (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (w : WType β) :
    wTreeERadiusAt a₀ ℓ r w =
      (ZMod.cyclicDist (ℓ w.head) a₀ : ℝ≥0∞) +
        r * ⨆ i : β w.head, wTreeERadiusAt a₀ ℓ r (w.child i) := by
  cases w with | mk a f => exact wTreeERadiusAt_mk a₀ ℓ r a f

/-- Same-head decomposition of `wTreeEDistAt` in terms of `WType.head` and `WType.child`. -/
theorem wTreeEDistAt_eq_head_child_of_eq (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {x y : WType β} (h : x.head = y.head) :
    wTreeEDistAt a₀ ℓ r x y =
      r * ⨆ i : β x.head, wTreeEDistAt a₀ ℓ r (x.child i) (y.child (h ▸ i)) := by
  cases x with | mk a f => cases y with | mk b g =>
    dsimp only [WType.head_mk] at h; subst h; exact wTreeEDistAt_mk_same a₀ ℓ r a f g

/-- Distinct-head decomposition of `wTreeEDistAt` in terms of `WType.head` and `WType.child`. -/
theorem wTreeEDistAt_eq_head_child_of_ne (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {x y : WType β} (h : x.head ≠ y.head) :
    wTreeEDistAt a₀ ℓ r x y =
      (ZMod.cyclicDist (ℓ x.head) (ℓ y.head) : ℝ≥0∞) +
        r * (⨆ i : β x.head, wTreeERadiusAt a₀ ℓ r (x.child i)) +
        r * (⨆ j : β y.head, wTreeERadiusAt a₀ ℓ r (y.child j)) := by
  cases x with | mk a f => cases y with | mk b g => exact wTreeEDistAt_mk_ne a₀ ℓ r h f g

private theorem mul_iSup_add_le {ι : Type*} (r : ℝ≥0∞) (u v : ι → ℝ≥0∞) :
    r * (⨆ i, (u i + v i)) ≤ r * (⨆ i, u i) + r * (⨆ i, v i) :=
  (mul_le_mul_right (iSup_le fun i ↦ add_le_add (le_iSup u i) (le_iSup v i)) r).trans_eq
    (mul_add _ _ _)

private theorem mul_iSup_add_const_le {ι : Type*} (r c : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    r * (⨆ i, (u i + c)) ≤ r * (⨆ i, u i) + r * c :=
  (mul_le_mul_right (iSup_le fun i ↦ add_le_add (le_iSup u i) le_rfl) r).trans_eq (mul_add _ _ _)

/-- Lower bound on `wTreeERadiusAt` in terms of an immediate `WType.IsChild` subtree. -/
theorem wTreeERadiusAt_child_bound (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {c w : WType β} (hc : WType.IsChild c w) :
    (ZMod.cyclicDist (ℓ w.head) a₀ : ℝ≥0∞) + r * wTreeERadiusAt a₀ ℓ r c ≤
      wTreeERadiusAt a₀ ℓ r w := by
  rw [WType.isChild_def] at hc; obtain ⟨i, rfl⟩ := hc; rw [wTreeERadiusAt_eq_head_child a₀ ℓ r w]
  gcongr; exact le_iSup (fun j ↦ wTreeERadiusAt a₀ ℓ r (w.child j)) i

/-- Discounted child tree-distance bound when two trees share the same root head. -/
theorem mul_wTreeEDistAt_child_le (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {x y : WType β} (h : x.head = y.head) (i : β x.head) :
    r * wTreeEDistAt a₀ ℓ r (x.child i) (y.child (h ▸ i)) ≤ wTreeEDistAt a₀ ℓ r x y := by
  rw [wTreeEDistAt_eq_head_child_of_eq a₀ ℓ r h]
  gcongr; exact le_iSup (fun j ↦ wTreeEDistAt a₀ ℓ r (x.child j) (y.child (h ▸ j))) i

/-- Reflexivity of `wTreeEDistAt`. -/
@[simp] theorem wTreeEDistAt_self (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x : WType β) :
    wTreeEDistAt a₀ ℓ r x x = 0 := by induction x with | mk a f ih => simp [ih]

/-- Symmetry of `wTreeEDistAt`. -/
theorem wTreeEDistAt_comm (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt a₀ ℓ r x y = wTreeEDistAt a₀ ℓ r y x := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same, wTreeEDistAt_mk_same]
        exact congrArg (r * ·) (iSup_congr fun i ↦ ih i (g i))
      · rw [wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeEDistAt_mk_ne a₀ ℓ r (Ne.symm hab),
          ZMod.cyclicDist_comm]; ac_rfl

/-- The discounted tree distance is bounded by the sum of the two discounted radii. -/
theorem wTreeEDistAt_le_add_radius (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt a₀ ℓ r x y ≤ wTreeERadiusAt a₀ ℓ r x + wTreeERadiusAt a₀ ℓ r y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same, wTreeERadiusAt_mk, wTreeERadiusAt_mk]
        exact le_trans (le_trans (by gcongr with i; exact ih i (g i)) (mul_iSup_add_le r _ _))
          (add_le_add le_add_self le_add_self)
      · rw [wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeERadiusAt_mk, wTreeERadiusAt_mk]
        have htri : (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) ≤
            (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) + (ZMod.cyclicDist (ℓ b) a₀ : ℝ≥0∞) := by
          exact_mod_cast (ZMod.cyclicDist_comm (ℓ b) a₀ ▸ ZMod.cyclicDist_triangle (ℓ a) a₀ (ℓ b))
        exact (add_le_add (add_le_add htri le_rfl) le_rfl).trans_eq (by ac_rfl)

/-- The discounted subtree radius is 1-Lipschitz with respect to `wTreeEDistAt`. -/
theorem wTreeERadiusAt_le_edist_add_radius (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (x y : WType β) :
    wTreeERadiusAt a₀ ℓ r x ≤ wTreeEDistAt a₀ ℓ r x y + wTreeERadiusAt a₀ ℓ r y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeERadiusAt_mk, wTreeEDistAt_mk_same, wTreeERadiusAt_mk]
        have hstep : r * (⨆ i, wTreeERadiusAt a₀ ℓ r (f i)) ≤
            r * (⨆ i, wTreeEDistAt a₀ ℓ r (f i) (g i)) + r * (⨆ i, wTreeERadiusAt a₀ ℓ r (g i)) :=
          le_trans (by gcongr with i; exact ih i (g i)) (mul_iSup_add_le r _ _)
        exact (add_le_add le_rfl hstep).trans_eq (by ac_rfl)
      · rw [wTreeERadiusAt_mk, wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeERadiusAt_mk]
        have htri : (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) ≤
            (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) + (ZMod.cyclicDist (ℓ b) a₀ : ℝ≥0∞) := by
          exact_mod_cast ZMod.cyclicDist_triangle (ℓ a) (ℓ b) a₀
        exact ((add_le_add htri le_rfl).trans_eq (add_right_comm _ _ _)).trans
          (add_le_add le_self_add le_self_add)

private theorem mul_iSup_radius_le_edist_add_radius (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    {γ : Type v} (u v : γ → WType β) :
    r * (⨆ i, wTreeERadiusAt a₀ ℓ r (u i)) ≤
      r * (⨆ i, wTreeEDistAt a₀ ℓ r (u i) (v i)) + r * (⨆ i, wTreeERadiusAt a₀ ℓ r (v i)) :=
  le_trans (by gcongr with i; exact wTreeERadiusAt_le_edist_add_radius a₀ ℓ r (u i) (v i))
    (mul_iSup_add_le r _ _)

/-- Unconditional triangle inequality for the discounted cyclic-Lee extended tree distance on
`WType β`. -/
theorem wTreeEDistAt_triangle (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (x y z : WType β) :
    wTreeEDistAt a₀ ℓ r x z ≤ wTreeEDistAt a₀ ℓ r x y + wTreeEDistAt a₀ ℓ r y z := by
  induction x generalizing y z with
  | mk a f ih =>
    cases y with | mk b g => cases z with | mk c h =>
      by_cases hab : a = b
      · subst hab; by_cases hac : a = c
        · subst hac; rw [wTreeEDistAt_mk_same, wTreeEDistAt_mk_same, wTreeEDistAt_mk_same]
          exact le_trans (by gcongr with i; exact ih i (g i) (h i)) (mul_iSup_add_le r _ _)
        · rw [wTreeEDistAt_mk_ne a₀ ℓ r hac, wTreeEDistAt_mk_same, wTreeEDistAt_mk_ne a₀ ℓ r hac]
          exact (add_le_add (add_le_add le_rfl
            (mul_iSup_radius_le_edist_add_radius a₀ ℓ r f g)) le_rfl).trans_eq (by ac_rfl)
      · by_cases hbc : b = c
        · subst hbc
          rw [wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeEDistAt_mk_same]
          have hstep : r * (⨆ j, wTreeERadiusAt a₀ ℓ r (h j)) ≤
              r * (⨆ j, wTreeERadiusAt a₀ ℓ r (g j)) +
                r * (⨆ j, wTreeEDistAt a₀ ℓ r (g j) (h j)) := by
            simpa only [wTreeEDistAt_comm, add_comm] using
              mul_iSup_radius_le_edist_add_radius a₀ ℓ r h g
          exact (add_le_add le_rfl hstep).trans_eq (by ac_rfl)
        · by_cases hac : a = c
          · subst hac
            rw [wTreeEDistAt_mk_same, wTreeEDistAt_mk_ne a₀ ℓ r hab, wTreeEDistAt_mk_ne a₀ ℓ r hbc]
            exact le_trans (le_trans (by gcongr with i; exact wTreeEDistAt_le_add_radius _ _ _ _ _)
              (mul_iSup_add_le r _ _)) (add_le_add (le_trans le_add_self le_self_add) le_add_self)
          · rw [wTreeEDistAt_mk_ne a₀ ℓ r hac, wTreeEDistAt_mk_ne a₀ ℓ r hab,
              wTreeEDistAt_mk_ne a₀ ℓ r hbc]
            have htri : (ZMod.cyclicDist (ℓ a) (ℓ c) : ℝ≥0∞) ≤
                (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) + (ZMod.cyclicDist (ℓ b) (ℓ c) : ℝ≥0∞) := by
              exact_mod_cast ZMod.cyclicDist_triangle (ℓ a) (ℓ b) (ℓ c)
            refine (add_le_add (add_le_add htri le_rfl) le_rfl).trans ?_
            refine (le_of_eq ?_).trans (add_le_add le_self_add (add_le_add le_self_add le_rfl))
            ac_rfl

/-- Monotonicity of `wTreeERadiusAt` in the branching discount factor `r`. -/
theorem wTreeERadiusAt_mono_discount (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) (w : WType β) :
    wTreeERadiusAt a₀ ℓ r₁ w ≤ wTreeERadiusAt a₀ ℓ r₂ w := by
  induction w with
  | mk a f ih => rw [wTreeERadiusAt_mk, wTreeERadiusAt_mk]; gcongr with i; exact ih i

/-- Monotonicity of `wTreeEDistAt` in the branching discount factor `r`. -/
theorem wTreeEDistAt_mono_discount (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) (x y : WType β) :
    wTreeEDistAt a₀ ℓ r₁ x y ≤ wTreeEDistAt a₀ ℓ r₂ x y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same, wTreeEDistAt_mk_same]; gcongr with i; exact ih i (g i)
      · rw [wTreeEDistAt_mk_ne a₀ ℓ r₁ hab, wTreeEDistAt_mk_ne a₀ ℓ r₂ hab]
        gcongr with i j
        · exact wTreeERadiusAt_mono_discount a₀ ℓ hr (f i)
        · exact wTreeERadiusAt_mono_discount a₀ ℓ hr (g j)

/-- Invariance of `wTreeERadiusAt` under any cyclic-Lee isometry `φ : ZMod n → ZMod n`. -/
theorem wTreeERadiusAt_comp_cyclicDist (φ : ZMod n → ZMod n)
    (hφ : ∀ i j : ZMod n, ZMod.cyclicDist (φ i) (φ j) = ZMod.cyclicDist i j)
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (w : WType β) :
    wTreeERadiusAt (φ a₀) (φ ∘ ℓ) r w = wTreeERadiusAt a₀ ℓ r w := by
  induction w with
  | mk a f ih => rw [wTreeERadiusAt_mk, wTreeERadiusAt_mk, Function.comp_apply, hφ]; simp only [ih]

/-- Invariance of `wTreeEDistAt` under any cyclic-Lee isometry `φ : ZMod n → ZMod n`. -/
theorem wTreeEDistAt_comp_cyclicDist (φ : ZMod n → ZMod n)
    (hφ : ∀ i j : ZMod n, ZMod.cyclicDist (φ i) (φ j) = ZMod.cyclicDist i j)
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt (φ a₀) (φ ∘ ℓ) r x y = wTreeEDistAt a₀ ℓ r x y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same, wTreeEDistAt_mk_same]
        exact congrArg (r * ·) (iSup_congr fun i ↦ ih i (g i))
      · rw [wTreeEDistAt_mk_ne _ _ _ hab, wTreeEDistAt_mk_ne _ _ _ hab,
          Function.comp_apply, Function.comp_apply, hφ]
        simp only [wTreeERadiusAt_comp_cyclicDist φ hφ]

/-- Translation invariance of `wTreeEDistAt` under `(a₀, ℓ) ↦ (a₀ + c, ℓ + c)`. -/
theorem wTreeEDistAt_add_right (a₀ c : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt (a₀ + c) (fun a ↦ ℓ a + c) r x y = wTreeEDistAt a₀ ℓ r x y :=
  wTreeEDistAt_comp_cyclicDist (· + c) (fun i j ↦ ZMod.cyclicDist_add_right i j c) a₀ ℓ r x y

/-- Negation invariance of `wTreeEDistAt` under `(a₀, ℓ) ↦ (-a₀, -ℓ)`. -/
theorem wTreeEDistAt_neg (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt (-a₀) (fun a ↦ -ℓ a) r x y = wTreeEDistAt a₀ ℓ r x y :=
  wTreeEDistAt_comp_cyclicDist (-·) ZMod.cyclicDist_neg_neg a₀ ℓ r x y

/-- Invariance of `wTreeERadiusAt` under polynomial signature equivalences `WType.mapEquiv`. -/
theorem wTreeERadiusAt_mapEquiv {α' : Type*} {β' : α' → Type*}
    (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (a₀ : ZMod n) (ℓ' : α' → ZMod n) (r : ℝ≥0∞) (w : WType β) :
    wTreeERadiusAt a₀ ℓ' r (WType.mapEquiv eα eβ w) = wTreeERadiusAt a₀ (ℓ' ∘ eα) r w := by
  induction w with
  | mk a f ih =>
    rw [WType.mapEquiv_mk, wTreeERadiusAt_mk, wTreeERadiusAt_mk]; congr 2
    exact (iSup_congr fun j ↦ ih ((eβ a).symm j)).trans
      (Equiv.iSup_comp (g := fun i ↦ wTreeERadiusAt a₀ (ℓ' ∘ eα) r (f i)) (eβ a).symm)

private theorem iSup_mapEquiv_radius {α' : Type*} {β' : α' → Type*}
    (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (a₀ : ZMod n) (ℓ' : α' → ZMod n) (r : ℝ≥0∞) (a : α) (f : β a → WType β) :
    (⨆ j : β' (eα a), wTreeERadiusAt a₀ ℓ' r (WType.mapEquiv eα eβ (f ((eβ a).symm j)))) =
      ⨆ i : β a, wTreeERadiusAt a₀ (ℓ' ∘ eα) r (f i) :=
  (iSup_congr fun j ↦ wTreeERadiusAt_mapEquiv eα eβ a₀ ℓ' r (f ((eβ a).symm j))).trans
    (Equiv.iSup_comp (g := fun i ↦ wTreeERadiusAt a₀ (ℓ' ∘ eα) r (f i)) (eβ a).symm)

/-- Isometry of `wTreeEDistAt` under polynomial signature equivalences `WType.mapEquiv`. -/
theorem wTreeEDistAt_mapEquiv {α' : Type*} {β' : α' → Type*}
    (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (a₀ : ZMod n) (ℓ' : α' → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    wTreeEDistAt a₀ ℓ' r (WType.mapEquiv eα eβ x) (WType.mapEquiv eα eβ y) =
      wTreeEDistAt a₀ (ℓ' ∘ eα) r x y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab
        rw [WType.mapEquiv_mk, WType.mapEquiv_mk, wTreeEDistAt_mk_same, wTreeEDistAt_mk_same]
        exact congrArg (r * ·) <|
          (iSup_congr fun j ↦ ih ((eβ a).symm j) (g ((eβ a).symm j))).trans
            (Equiv.iSup_comp (g := fun i ↦ wTreeEDistAt a₀ (ℓ' ∘ eα) r (f i) (g i)) (eβ a).symm)
      · rw [WType.mapEquiv_mk, WType.mapEquiv_mk,
          wTreeEDistAt_mk_ne a₀ ℓ' r (fun h ↦ hab (eα.injective h)),
          wTreeEDistAt_mk_ne a₀ (ℓ' ∘ eα) r hab,
          iSup_mapEquiv_radius eα eβ, iSup_mapEquiv_radius eα eβ]; rfl

/-- Definiteness of `wTreeEDistAt`: when `0 < r` and `ℓ` is injective, zero tree distance
characterizes equality of trees. -/
theorem wTreeEDistAt_eq_zero_iff (a₀ : ZMod n) {ℓ : α → ZMod n} (hℓ : Function.Injective ℓ)
    {r : ℝ≥0∞} (hr : 0 < r) (x y : WType β) :
    wTreeEDistAt a₀ ℓ r x y = 0 ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ wTreeEDistAt_self a₀ ℓ r x⟩
  induction x generalizing y with
  | mk a f ih =>
    cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same] at hxy
        have hsup : (⨆ i : β a, wTreeEDistAt a₀ ℓ r (f i) (g i)) = 0 :=
          (mul_eq_zero.mp hxy).resolve_left hr.ne'
        congr 1; funext i
        exact ih i (g i) (le_antisymm
          (hsup ▸ le_iSup (fun j ↦ wTreeEDistAt a₀ ℓ r (f j) (g j)) i) zero_le)
      · rw [wTreeEDistAt_mk_ne a₀ ℓ r hab] at hxy
        have hnat : ZMod.cyclicDist (ℓ a) (ℓ b) = 0 := by
          exact_mod_cast le_antisymm (hxy ▸ le_trans le_self_add le_self_add) zero_le
        exact (hab (hℓ ((ZMod.cyclicDist_eq_zero_iff (ℓ a) (ℓ b)).mp hnat))).elim

end ExtendedDistance

/-! ### Finiteness, `WType.depth` bounds, `ℝ≥0` distance, and depth truncation -/

section FiniteAndDepth

variable {n : ℕ} {α : Type u} {β : α → Type v}

private theorem cyclicDist_le_nnrealDivTwo [NeZero n] (i j : ZMod n) :
    (ZMod.cyclicDist i j : ℝ≥0) ≤ (n : ℝ≥0) / 2 :=
  le_trans (by exact_mod_cast ZMod.cyclicDist_le_half i j)
    (show ((n / 2 : ℕ) : ℝ≥0) ≤ (n : ℝ≥0) / 2 by
      rw [le_div_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2)

private theorem geom_fixed_point (C : ℝ≥0) {r : ℝ≥0} (hr : r < 1) :
    C + r * (C * (1 - r)⁻¹) = C * (1 - r)⁻¹ := by
  have h1r : (1 - r : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hr).ne'
  calc
    C + r * (C * (1 - r)⁻¹) = C * ((1 - r) * (1 - r)⁻¹) + C * (r * (1 - r)⁻¹) := by
      rw [mul_inv_cancel₀ h1r, mul_one]; ring
    _ = C * (((1 - r) + r) * (1 - r)⁻¹) := by ring
    _ = C * (1 - r)⁻¹ := by rw [tsub_add_cancel_of_le hr.le, one_mul]

/-- Uniform geometric radius bound for contractive discount `r < 1` and arbitrary branching `β`. -/
theorem wTreeERadiusAt_le_geom [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (w : WType β) :
    wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≤ (((n / 2 : ℝ≥0) * (1 - r)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  induction w with
  | mk a f ih =>
    rw [wTreeERadiusAt_mk]
    have hhead : (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) ≤ ((n / 2 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast cyclicDist_le_nnrealDivTwo (ℓ a) a₀
    have hsup : (⨆ i, wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (f i)) ≤
        (((n / 2 : ℝ≥0) * (1 - r)⁻¹ : ℝ≥0) : ℝ≥0∞) := iSup_le ih
    refine (add_le_add hhead (mul_le_mul_right hsup _)).trans_eq ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add, geom_fixed_point _ hr]

/-- Uniform geometric distance bound for contractive discount `r < 1` and arbitrary `β`. -/
theorem wTreeEDistAt_le_two_mul_geom [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≤ ((2 * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) :=
  (wTreeEDistAt_le_add_radius a₀ ℓ (r : ℝ≥0∞) x y).trans <| by
    rw [two_mul, ENNReal.coe_add]
    exact add_le_add (wTreeERadiusAt_le_geom a₀ ℓ hr x) (wTreeERadiusAt_le_geom a₀ ℓ hr y)

/-- Finiteness of `wTreeERadiusAt` for contractive discount `r < 1` and `[NeZero n]`. -/
theorem wTreeERadiusAt_ne_top_of_lt_one [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (w : WType β) : wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (wTreeERadiusAt_le_geom a₀ ℓ hr w)

/-- Finiteness of `wTreeEDistAt` for contractive discount `r < 1` and `[NeZero n]`. -/
theorem wTreeEDistAt_ne_top_of_lt_one [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) : wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (wTreeEDistAt_le_two_mul_geom a₀ ℓ hr x y)

/-- Finiteness of `wTreeERadiusAt` on finitely branching trees for arbitrary discount `r : ℝ≥0`. -/
theorem wTreeERadiusAt_ne_top_of_finite [∀ a, Finite (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (w : WType β) :
    wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≠ ⊤ := by
  induction w with
  | mk a f ih =>
    rw [wTreeERadiusAt_mk]
    have hsup : (⨆ i : β a, wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (f i)) ≠ ⊤ := by
      cases isEmpty_or_nonempty (β a) with
      | inl _ => simp
      | inr _ =>
        have : Fintype (β a) := Fintype.ofFinite (β a)
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
          (fun i : β a ↦ wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (f i)) Finset.univ_nonempty
        exact ne_top_of_le_ne_top (ih i₀) (iSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.natCast_ne_top _, ENNReal.mul_ne_top ENNReal.coe_ne_top hsup⟩

/-- Finiteness of `wTreeEDistAt` on finitely branching trees for arbitrary discount `r : ℝ≥0`. -/
theorem wTreeEDistAt_ne_top_of_finite [∀ a, Finite (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) :
    wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr
      ⟨wTreeERadiusAt_ne_top_of_finite a₀ ℓ r x, wTreeERadiusAt_ne_top_of_finite a₀ ℓ r y⟩)
    (wTreeEDistAt_le_add_radius a₀ ℓ (r : ℝ≥0∞) x y)

/-- Explicit `WType.depth` geometric partial-sum bound on `wTreeERadiusAt` under
`[∀ a, Fintype (β a)]`. -/
theorem wTreeERadiusAt_le_depth_geomSum [NeZero n] [∀ a, Fintype (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (w : WType β) :
    wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≤
      (((n / 2 : ℝ≥0) * ∑ k ∈ Finset.range w.depth, r ^ k : ℝ≥0) : ℝ≥0∞) := by
  induction w with
  | mk a f ih =>
    rw [wTreeERadiusAt_mk]
    let s : ℕ := Finset.sup Finset.univ (fun i : β a ↦ (f i).depth)
    have hhead : (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) ≤ ((n / 2 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast cyclicDist_le_nnrealDivTwo (ℓ a) a₀
    have hsup : (⨆ i : β a, wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (f i)) ≤
        (((n / 2 : ℝ≥0) * ∑ k ∈ Finset.range s, r ^ k : ℝ≥0) : ℝ≥0∞) := iSup_le fun i ↦
      le_trans (ih i) <| by exact_mod_cast mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset
        (Finset.range_mono (Finset.le_sup (f := fun j : β a ↦ (f j).depth)
          (Finset.mem_univ i)))) zero_le
    have halg : (n / 2 : ℝ≥0) + r * ((n / 2 : ℝ≥0) * ∑ k ∈ Finset.range s, r ^ k) =
        (n / 2 : ℝ≥0) * ∑ k ∈ Finset.range (s + 1), r ^ k := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm, ← mul_assoc,
        mul_comm r (n / 2 : ℝ≥0), mul_assoc, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' r k).symm
    refine (add_le_add hhead (mul_le_mul_right hsup _)).trans_eq ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add, halg]; rfl

/-- Closed-form `WType.depth` radius bound via `geom_sum_eq` when `r < 1`. -/
theorem wTreeERadiusAt_le_depth_closedForm [NeZero n] [∀ a, Fintype (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (w : WType β) :
    wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≤
      (((n / 2 : ℝ≥0) * ((1 - r ^ w.depth) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
  have hgeom : (∑ k ∈ Finset.range w.depth, r ^ k) = (1 - r ^ w.depth) * (1 - r)⁻¹ := by
    refine NNReal.coe_injective ?_
    push_cast [NNReal.coe_sub hr.le, NNReal.coe_sub (pow_le_one₀ zero_le hr.le)]
    rw [geom_sum_eq (ne_of_lt (by exact_mod_cast hr)), div_eq_mul_inv,
      show (r : ℝ) - 1 = -(1 - (r : ℝ)) by ring,
      show (r : ℝ) ^ w.depth - 1 = -(1 - (r : ℝ) ^ w.depth) by ring,
      inv_neg, mul_neg, neg_mul, neg_neg]
  simpa [hgeom] using wTreeERadiusAt_le_depth_geomSum a₀ ℓ r w

/-- The `ℝ≥0`-valued discounted cyclic-Lee tree distance anchored at `a₀ : ZMod n`. -/
noncomputable def wTreeNNDistAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    (x y : WType β) : ℝ≥0 := (wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y).toNNReal

/-- The `ℝ≥0`-valued discounted cyclic-Lee tree distance anchored at `0 : ZMod n`. -/
noncomputable def wTreeNNDist (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) : ℝ≥0 :=
  wTreeNNDistAt 0 ℓ r x y

/-- Pointwise identity relating `wTreeNNDist` to basepoint-zero `wTreeNNDistAt`. -/
@[simp] theorem wTreeNNDist_apply (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) :
    wTreeNNDist ℓ r x y = wTreeNNDistAt 0 ℓ r x y := by simp only [wTreeNNDist]

/-- Coercion of `wTreeNNDistAt` to `ℝ≥0∞` recovers `wTreeEDistAt` whenever finite. -/
theorem coe_wTreeNNDistAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    {x y : WType β} (hfin : wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≠ ⊤) :
    (wTreeNNDistAt a₀ ℓ r x y : ℝ≥0∞) = wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y :=
  ENNReal.coe_toNNReal hfin

/-- Coercion of `wTreeNNDistAt` to `ℝ≥0∞` equals `wTreeEDistAt` for `r < 1` and `[NeZero n]`. -/
theorem coe_wTreeNNDistAt_of_lt_one [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    (wTreeNNDistAt a₀ ℓ r x y : ℝ≥0∞) = wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y :=
  coe_wTreeNNDistAt a₀ ℓ r (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr x y)

/-- Coercion of `wTreeNNDistAt` to `ℝ≥0∞` equals `wTreeEDistAt` on finitely branching trees. -/
theorem coe_wTreeNNDistAt_of_finite [∀ a, Finite (β a)] (a₀ : ZMod n) (ℓ : α → ZMod n)
    (r : ℝ≥0) (x y : WType β) :
    (wTreeNNDistAt a₀ ℓ r x y : ℝ≥0∞) = wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y :=
  coe_wTreeNNDistAt a₀ ℓ r (wTreeEDistAt_ne_top_of_finite a₀ ℓ r x y)

/-- Reflexivity of `wTreeNNDistAt`. -/
@[simp] theorem wTreeNNDistAt_self (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (x : WType β) :
    wTreeNNDistAt a₀ ℓ r x x = 0 := by simp [wTreeNNDistAt]

/-- Symmetry of `wTreeNNDistAt`. -/
theorem wTreeNNDistAt_comm (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) :
    wTreeNNDistAt a₀ ℓ r x y = wTreeNNDistAt a₀ ℓ r y x := by
  simp [wTreeNNDistAt, wTreeEDistAt_comm]

/-- Triangle inequality for `wTreeNNDistAt` under explicit finiteness hypotheses. -/
theorem wTreeNNDistAt_triangle_of_ne_top (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    {x y z : WType β} (hxy : wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≠ ⊤)
    (hyz : wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) y z ≠ ⊤) :
    wTreeNNDistAt a₀ ℓ r x z ≤ wTreeNNDistAt a₀ ℓ r x y + wTreeNNDistAt a₀ ℓ r y z := by
  unfold wTreeNNDistAt; rw [← ENNReal.toNNReal_add hxy hyz]
  exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (wTreeEDistAt_triangle a₀ ℓ (r : ℝ≥0∞) x y z)

/-- Triangle inequality for `wTreeNNDistAt` under contractive discount `r < 1`. -/
theorem wTreeNNDistAt_triangle_of_lt_one [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y z : WType β) :
    wTreeNNDistAt a₀ ℓ r x z ≤ wTreeNNDistAt a₀ ℓ r x y + wTreeNNDistAt a₀ ℓ r y z :=
  wTreeNNDistAt_triangle_of_ne_top a₀ ℓ r
    (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr x y) (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr y z)

/-- Triangle inequality for `wTreeNNDistAt` on finitely branching trees. -/
theorem wTreeNNDistAt_triangle_of_finite [∀ a, Finite (β a)] (a₀ : ZMod n) (ℓ : α → ZMod n)
    (r : ℝ≥0) (x y z : WType β) :
    wTreeNNDistAt a₀ ℓ r x z ≤ wTreeNNDistAt a₀ ℓ r x y + wTreeNNDistAt a₀ ℓ r y z :=
  wTreeNNDistAt_triangle_of_ne_top a₀ ℓ r
    (wTreeEDistAt_ne_top_of_finite a₀ ℓ r x y) (wTreeEDistAt_ne_top_of_finite a₀ ℓ r y z)

/-- Uniform geometric diameter bound on `wTreeNNDistAt` for `r < 1` and `[NeZero n]`. -/
theorem wTreeNNDistAt_le_two_mul_geom [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    wTreeNNDistAt a₀ ℓ r x y ≤ 2 * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) := by
  rw [← ENNReal.coe_le_coe, coe_wTreeNNDistAt_of_lt_one a₀ ℓ hr]
  exact wTreeEDistAt_le_two_mul_geom a₀ ℓ hr x y

/-- Definiteness of `wTreeNNDistAt` when `0 < r`, `ℓ` is injective, and distance is finite. -/
theorem wTreeNNDistAt_eq_zero_iff (a₀ : ZMod n) {ℓ : α → ZMod n} (hℓ : Function.Injective ℓ)
    {r : ℝ≥0} (hr : 0 < r) {x y : WType β} (hfin : wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≠ ⊤) :
    wTreeNNDistAt a₀ ℓ r x y = 0 ↔ x = y := by
  rw [← ENNReal.coe_inj, ENNReal.coe_zero, coe_wTreeNNDistAt a₀ ℓ r hfin]
  exact wTreeEDistAt_eq_zero_iff a₀ hℓ (ENNReal.coe_pos.mpr hr) x y

/-- Isometry of `wTreeNNDistAt` under polynomial signature equivalences `WType.mapEquiv`. -/
theorem wTreeNNDistAt_mapEquiv {α' : Type*} {β' : α' → Type*}
    (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (a₀ : ZMod n) (ℓ' : α' → ZMod n) (r : ℝ≥0) (x y : WType β) :
    wTreeNNDistAt a₀ ℓ' r (WType.mapEquiv eα eβ x) (WType.mapEquiv eα eβ y) =
      wTreeNNDistAt a₀ (ℓ' ∘ eα) r x y := by
  rw [wTreeNNDistAt, wTreeNNDistAt, wTreeEDistAt_mapEquiv]

/-- Explicit (non-orphan) `PseudoEMetricSpace` structure on `WType β` induced by `wTreeEDistAt`. -/
@[instance_reducible] noncomputable def wTreePseudoEMetricSpace (a₀ : ZMod n) (ℓ : α → ZMod n)
    (r : ℝ≥0∞) : PseudoEMetricSpace (WType β) where
  edist := wTreeEDistAt a₀ ℓ r; edist_self := wTreeEDistAt_self a₀ ℓ r
  edist_comm := wTreeEDistAt_comm a₀ ℓ r
  edist_triangle := wTreeEDistAt_triangle a₀ ℓ r

/-- Explicit (non-orphan) `EMetricSpace` structure on `WType β` for `0 < r` and injective `ℓ`. -/
@[instance_reducible] noncomputable def wTreeEMetricSpace (a₀ : ZMod n) {ℓ : α → ZMod n}
    (hℓ : Function.Injective ℓ) {r : ℝ≥0∞} (hr : 0 < r) : EMetricSpace (WType β) :=
  { wTreePseudoEMetricSpace (β := β) a₀ ℓ r with
    eq_of_edist_eq_zero := fun {x y} h ↦ (wTreeEDistAt_eq_zero_iff a₀ hℓ hr x y).mp h }

/-- Explicit (non-orphan) `PseudoMetricSpace` structure on `WType β` for `r < 1`, `[NeZero n]`. -/
@[instance_reducible] noncomputable def wTreePseudoMetricSpace [NeZero n] (a₀ : ZMod n)
    (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) : PseudoMetricSpace (WType β) where
  dist x y := (wTreeNNDistAt a₀ ℓ r x y : ℝ); dist_self _ := by simp
  dist_comm _ _ := by simp [wTreeNNDistAt_comm]
  dist_triangle x y z := by exact_mod_cast wTreeNNDistAt_triangle_of_lt_one a₀ ℓ hr x y z
  edist := wTreeEDistAt a₀ ℓ (r : ℝ≥0∞)
  edist_dist x y := by rw [ENNReal.ofReal_coe_nnreal, coe_wTreeNNDistAt_of_lt_one a₀ ℓ hr]

/-- Explicit (non-orphan) `MetricSpace` structure on `WType β` for `0 < r < 1`, injective `ℓ`. -/
@[instance_reducible] noncomputable def wTreeMetricSpace [NeZero n] (a₀ : ZMod n) {ℓ : α → ZMod n}
    (hℓ : Function.Injective ℓ) {r : ℝ≥0} (hr₀ : 0 < r) (hr₁ : r < 1) : MetricSpace (WType β) :=
  { wTreePseudoMetricSpace (β := β) a₀ ℓ hr₁ with
    eq_of_dist_eq_zero := fun {x y} h ↦
      (wTreeNNDistAt_eq_zero_iff a₀ hℓ hr₀ (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr₁ x y)).mp
        (NNReal.coe_eq_zero.mp h) }

/-- Explicit (non-orphan) `PseudoMetricSpace` structure on finitely branching `WType β`. -/
@[instance_reducible] noncomputable def wTreePseudoMetricSpaceOfFinite [∀ a, Finite (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) : PseudoMetricSpace (WType β) where
  dist x y := (wTreeNNDistAt a₀ ℓ r x y : ℝ); dist_self _ := by simp
  dist_comm _ _ := by simp [wTreeNNDistAt_comm]
  dist_triangle x y z := by exact_mod_cast wTreeNNDistAt_triangle_of_finite a₀ ℓ r x y z
  edist := wTreeEDistAt a₀ ℓ (r : ℝ≥0∞)
  edist_dist x y := by rw [ENNReal.ofReal_coe_nnreal, coe_wTreeNNDistAt_of_finite a₀ ℓ r]

/-- Extended distance in `wTreePseudoEMetricSpace` equals `wTreeEDistAt`. -/
@[simp] theorem wTreePseudoEMetricSpace_edist (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (x y : WType β) : @edist (WType β) (wTreePseudoEMetricSpace a₀ ℓ r).toEDist x y =
      wTreeEDistAt a₀ ℓ r x y := by rfl

/-- Extended distance in `wTreeEMetricSpace` equals `wTreeEDistAt`. -/
theorem wTreeEMetricSpace_edist (a₀ : ZMod n) {ℓ : α → ZMod n}
    (hℓ : Function.Injective ℓ) {r : ℝ≥0∞} (hr : 0 < r) (x y : WType β) :
    @edist (WType β) (wTreeEMetricSpace a₀ hℓ hr).toEDist x y = wTreeEDistAt a₀ ℓ r x y := by rfl

/-- Distance in `wTreePseudoMetricSpace` equals `(wTreeNNDistAt a₀ ℓ r x y : ℝ)`. -/
@[simp] theorem wTreePseudoMetricSpace_dist [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    @dist (WType β) (wTreePseudoMetricSpace a₀ ℓ hr).toDist x y =
      (wTreeNNDistAt a₀ ℓ r x y : ℝ) := by rfl

/-- Extended distance in `wTreePseudoMetricSpace` equals `wTreeEDistAt`. -/
theorem wTreePseudoMetricSpace_edist [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    @edist (WType β) (wTreePseudoMetricSpace a₀ ℓ hr).toEDist x y =
      wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y := by rfl

/-- Distance in `wTreeMetricSpace` equals `(wTreeNNDistAt a₀ ℓ r x y : ℝ)`. -/
theorem wTreeMetricSpace_dist [NeZero n] (a₀ : ZMod n) {ℓ : α → ZMod n}
    (hℓ : Function.Injective ℓ) {r : ℝ≥0} (hr₀ : 0 < r) (hr₁ : r < 1) (x y : WType β) :
    @dist (WType β) (wTreeMetricSpace a₀ hℓ hr₀ hr₁).toDist x y =
      (wTreeNNDistAt a₀ ℓ r x y : ℝ) := by rfl

/-- Extended distance in `wTreeMetricSpace` equals `wTreeEDistAt`. -/
theorem wTreeMetricSpace_edist [NeZero n] (a₀ : ZMod n) {ℓ : α → ZMod n}
    (hℓ : Function.Injective ℓ) {r : ℝ≥0} (hr₀ : 0 < r) (hr₁ : r < 1) (x y : WType β) :
    @edist (WType β) (wTreeMetricSpace a₀ hℓ hr₀ hr₁).toEDist x y =
      wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y := by rfl

/-- Distance in `wTreePseudoMetricSpaceOfFinite` equals `(wTreeNNDistAt a₀ ℓ r x y : ℝ)`. -/
@[simp] theorem wTreePseudoMetricSpaceOfFinite_dist [∀ a, Finite (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) :
    @dist (WType β) (wTreePseudoMetricSpaceOfFinite a₀ ℓ r).toDist x y =
      (wTreeNNDistAt a₀ ℓ r x y : ℝ) := by rfl

/-- Extended distance in `wTreePseudoMetricSpaceOfFinite` equals `wTreeEDistAt`. -/
theorem wTreePseudoMetricSpaceOfFinite_edist [∀ a, Finite (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) (x y : WType β) :
    @edist (WType β) (wTreePseudoMetricSpaceOfFinite a₀ ℓ r).toEDist x y =
      wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y := by rfl

/-- Depth-`k` truncated discounted cyclic-Lee subtree radius on `WType β`. -/
noncomputable def wTreeDepthTruncERadiusAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) :
    ℕ → WType β → ℝ≥0∞
  | 0, _ => 0
  | k + 1, ⟨a, f⟩ =>
    (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) + r * ⨆ i : β a, wTreeDepthTruncERadiusAt a₀ ℓ r k (f i)

/-- Depth-`k` truncated discounted cyclic-Lee extended tree distance on `WType β`. -/
noncomputable def wTreeDepthTruncEDistAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) :
    ℕ → WType β → WType β → ℝ≥0∞
  | 0, _, _ => 0
  | k + 1, ⟨a, f⟩, ⟨b, g⟩ =>
    @dite _ (a = b) (Classical.propDecidable _)
      (fun h ↦ r * ⨆ i : β a, wTreeDepthTruncEDistAt a₀ ℓ r k (f i) (g (h ▸ i)))
      (fun _ ↦ (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) +
        r * (⨆ i : β a, wTreeDepthTruncERadiusAt a₀ ℓ r k (f i)) +
        r * (⨆ j : β b, wTreeDepthTruncERadiusAt a₀ ℓ r k (g j)))

/-- Depth-`k` truncated `ℝ≥0`-valued tree distance anchored at `a₀ : ZMod n`. -/
noncomputable def wTreeDepthTruncNNDistAt (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    (k : ℕ) (x y : WType β) : ℝ≥0 := (wTreeDepthTruncEDistAt a₀ ℓ (r : ℝ≥0∞) k x y).toNNReal

/-- Pointwise formula for `wTreeDepthTruncNNDistAt`. -/
theorem wTreeDepthTruncNNDistAt_apply (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    (k : ℕ) (x y : WType β) :
    wTreeDepthTruncNNDistAt a₀ ℓ r k x y =
      (wTreeDepthTruncEDistAt a₀ ℓ (r : ℝ≥0∞) k x y).toNNReal := by rfl

/-- Depth-`0` truncated extended subtree radius vanishes identically. -/
@[simp] theorem wTreeDepthTruncERadiusAt_zero (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (w : WType β) : wTreeDepthTruncERadiusAt a₀ ℓ r 0 w = 0 := by simp [wTreeDepthTruncERadiusAt]

/-- Successor-depth constructor equation for `wTreeDepthTruncERadiusAt`. -/
@[simp] theorem wTreeDepthTruncERadiusAt_succ_mk (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (k : ℕ) (a : α) (f : β a → WType β) :
    wTreeDepthTruncERadiusAt a₀ ℓ r (k + 1) ⟨a, f⟩ =
      (ZMod.cyclicDist (ℓ a) a₀ : ℝ≥0∞) +
        r * ⨆ i : β a, wTreeDepthTruncERadiusAt a₀ ℓ r k (f i) := by rfl

/-- Depth-`0` truncated extended tree distance vanishes identically. -/
@[simp] theorem wTreeDepthTruncEDistAt_zero (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (x y : WType β) : wTreeDepthTruncEDistAt a₀ ℓ r 0 x y = 0 := by simp [wTreeDepthTruncEDistAt]

/-- Depth-`0` truncated `ℝ≥0` tree distance vanishes identically. -/
@[simp] theorem wTreeDepthTruncNNDistAt_zero (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0)
    (x y : WType β) : wTreeDepthTruncNNDistAt a₀ ℓ r 0 x y = 0 := by
  simp [wTreeDepthTruncNNDistAt]

/-- Same-head successor-depth equation for `wTreeDepthTruncEDistAt`. -/
@[simp] theorem wTreeDepthTruncEDistAt_succ_mk_same (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (k : ℕ) (a : α) (f g : β a → WType β) :
    wTreeDepthTruncEDistAt a₀ ℓ r (k + 1) ⟨a, f⟩ ⟨a, g⟩ =
      r * ⨆ i : β a, wTreeDepthTruncEDistAt a₀ ℓ r k (f i) (g i) := by
  simp [wTreeDepthTruncEDistAt]

/-- Distinct-head successor-depth equation for `wTreeDepthTruncEDistAt`. -/
theorem wTreeDepthTruncEDistAt_succ_mk_ne (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (k : ℕ) {a b : α} (hab : a ≠ b) (f : β a → WType β) (g : β b → WType β) :
    wTreeDepthTruncEDistAt a₀ ℓ r (k + 1) ⟨a, f⟩ ⟨b, g⟩ =
      (ZMod.cyclicDist (ℓ a) (ℓ b) : ℝ≥0∞) +
        r * (⨆ i : β a, wTreeDepthTruncERadiusAt a₀ ℓ r k (f i)) +
        r * (⨆ j : β b, wTreeDepthTruncERadiusAt a₀ ℓ r k (g j)) := by
  simp [wTreeDepthTruncEDistAt, hab]

/-- Monotonicity of `wTreeDepthTruncERadiusAt` in the truncation depth `k`. -/
theorem wTreeDepthTruncERadiusAt_mono (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (w : WType β) :
    Monotone fun k ↦ wTreeDepthTruncERadiusAt a₀ ℓ r k w := by
  intro k m hkm; induction k generalizing m w with
  | zero => exact zero_le
  | succ k ih => cases m with
    | zero => exact (Nat.not_succ_le_zero k hkm).elim
    | succ m => cases w with | mk a f =>
      simp only [wTreeDepthTruncERadiusAt]; gcongr with i
      exact ih (f i) (Nat.le_of_succ_le_succ hkm)

/-- Monotonicity of `wTreeDepthTruncEDistAt` in the truncation depth `k`. -/
theorem wTreeDepthTruncEDistAt_mono (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) (x y : WType β) :
    Monotone fun k ↦ wTreeDepthTruncEDistAt a₀ ℓ r k x y := by
  intro k m hkm; dsimp only
  induction k generalizing m x y with
  | zero => exact zero_le
  | succ k ih => cases m with
    | zero => exact (Nat.not_succ_le_zero k hkm).elim
    | succ m =>
      cases x with | mk a f => cases y with | mk b g =>
        by_cases hab : a = b
        · subst hab; rw [wTreeDepthTruncEDistAt_succ_mk_same, wTreeDepthTruncEDistAt_succ_mk_same]
          gcongr with i; exact ih (f i) (g i) (Nat.le_of_succ_le_succ hkm)
        · rw [wTreeDepthTruncEDistAt_succ_mk_ne a₀ ℓ r k hab,
            wTreeDepthTruncEDistAt_succ_mk_ne a₀ ℓ r m hab]; gcongr with i j
          · exact wTreeDepthTruncERadiusAt_mono a₀ ℓ r (f i) (Nat.le_of_succ_le_succ hkm)
          · exact wTreeDepthTruncERadiusAt_mono a₀ ℓ r (g j) (Nat.le_of_succ_le_succ hkm)

/-- Upper domination of `wTreeDepthTruncERadiusAt` by `wTreeERadiusAt`. -/
theorem wTreeDepthTruncERadiusAt_le (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (k : ℕ) (w : WType β) : wTreeDepthTruncERadiusAt a₀ ℓ r k w ≤ wTreeERadiusAt a₀ ℓ r w := by
  induction k generalizing w with
  | zero => exact zero_le
  | succ k ih => cases w with | mk a f =>
    simp only [wTreeDepthTruncERadiusAt, wTreeERadiusAt_mk]; gcongr with i; exact ih (f i)

/-- Upper domination of `wTreeDepthTruncEDistAt` by `wTreeEDistAt`. -/
theorem wTreeDepthTruncEDistAt_le (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞)
    (k : ℕ) (x y : WType β) : wTreeDepthTruncEDistAt a₀ ℓ r k x y ≤ wTreeEDistAt a₀ ℓ r x y := by
  induction k generalizing x y with
  | zero => exact zero_le
  | succ k ih =>
    cases x with | mk a f => cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeDepthTruncEDistAt_succ_mk_same, wTreeEDistAt_mk_same]
        gcongr with i; exact ih (f i) (g i)
      · rw [wTreeDepthTruncEDistAt_succ_mk_ne a₀ ℓ r k hab, wTreeEDistAt_mk_ne a₀ ℓ r hab]
        gcongr with i j
        · exact wTreeDepthTruncERadiusAt_le a₀ ℓ r k (f i)
        · exact wTreeDepthTruncERadiusAt_le a₀ ℓ r k (g j)

/-- Depth-`k` truncation of the subtree radius stabilizes once `w.depth ≤ k`. -/
theorem wTreeDepthTruncERadiusAt_eq_of_depth_le [∀ a, Fintype (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) {k : ℕ} {w : WType β} (hk : w.depth ≤ k) :
    wTreeDepthTruncERadiusAt a₀ ℓ r k w = wTreeERadiusAt a₀ ℓ r w := by
  induction k generalizing w with
  | zero => exact (Nat.not_lt_zero _ (lt_of_lt_of_le (WType.depth_pos w) hk)).elim
  | succ k ih => cases w with | mk a f =>
    simp only [wTreeDepthTruncERadiusAt, wTreeERadiusAt_mk]; congr 2
    exact iSup_congr fun i ↦ ih
      (Nat.le_of_lt_succ (lt_of_lt_of_le (WType.depth_lt_depth_mk a f i) hk))

/-- Depth-`k` truncation of the tree distance stabilizes at `max x.depth y.depth ≤ k`. -/
theorem wTreeDepthTruncEDistAt_eq_of_max_depth_le [∀ a, Fintype (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0∞) {k : ℕ} {x y : WType β}
    (hk : max x.depth y.depth ≤ k) :
    wTreeDepthTruncEDistAt a₀ ℓ r k x y = wTreeEDistAt a₀ ℓ r x y := by
  induction k generalizing x y with
  | zero => exact (Nat.not_lt_zero _
      (lt_of_lt_of_le (WType.depth_pos x) (le_trans (le_max_left _ _) hk))).elim
  | succ k ih => cases x with | mk a f => cases y with | mk b g =>
    have hxk : (WType.mk a f).depth ≤ k + 1 := le_trans (le_max_left _ _) hk
    have hyk : (WType.mk b g).depth ≤ k + 1 := le_trans (le_max_right _ _) hk
    by_cases hab : a = b
    · subst hab; rw [wTreeDepthTruncEDistAt_succ_mk_same, wTreeEDistAt_mk_same]; congr 1
      exact iSup_congr fun i ↦ ih (max_le
        (Nat.le_of_lt_succ (lt_of_lt_of_le (WType.depth_lt_depth_mk a f i) hxk))
        (Nat.le_of_lt_succ (lt_of_lt_of_le (WType.depth_lt_depth_mk a g i) hyk)))
    · rw [wTreeDepthTruncEDistAt_succ_mk_ne a₀ ℓ r k hab, wTreeEDistAt_mk_ne a₀ ℓ r hab]; congr 1
      · congr 2; exact iSup_congr fun i ↦ wTreeDepthTruncERadiusAt_eq_of_depth_le a₀ ℓ r
          (Nat.le_of_lt_succ (lt_of_lt_of_le (WType.depth_lt_depth_mk a f i) hxk))
      · congr 1; exact iSup_congr fun j ↦ wTreeDepthTruncERadiusAt_eq_of_depth_le a₀ ℓ r
          (Nat.le_of_lt_succ (lt_of_lt_of_le (WType.depth_lt_depth_mk b g j) hyk))

/-- Depth-`k` truncated `ℝ≥0` distance stabilizes once `max x.depth y.depth ≤ k`. -/
theorem wTreeDepthTruncNNDistAt_eq_of_max_depth_le [∀ a, Fintype (β a)]
    (a₀ : ZMod n) (ℓ : α → ZMod n) (r : ℝ≥0) {k : ℕ} {x y : WType β}
    (hk : max x.depth y.depth ≤ k) :
    wTreeDepthTruncNNDistAt a₀ ℓ r k x y = wTreeNNDistAt a₀ ℓ r x y := by
  rw [wTreeDepthTruncNNDistAt_apply, wTreeDepthTruncEDistAt_eq_of_max_depth_le a₀ ℓ _ hk,
    wTreeNNDistAt]

/-- Geometric tail bound for the depth-`k` truncated subtree radius. -/
theorem wTreeERadiusAt_le_depthTrunc_add_tail [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (k : ℕ) (w : WType β) :
    wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w ≤ wTreeDepthTruncERadiusAt a₀ ℓ (r : ℝ≥0∞) k w +
      ((r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
  induction k generalizing w with
  | zero => simpa [pow_zero] using wTreeERadiusAt_le_geom a₀ ℓ hr w
  | succ k ih => cases w with | mk a f =>
    simp only [wTreeERadiusAt_mk, wTreeDepthTruncERadiusAt]
    have hmul : (r : ℝ≥0∞) * (⨆ i, wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (f i)) ≤
        (r : ℝ≥0∞) * (⨆ i, wTreeDepthTruncERadiusAt a₀ ℓ (r : ℝ≥0∞) k (f i)) +
          ((r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
      refine (le_trans (by gcongr with i; exact ih (f i)) (mul_iSup_add_const_le _ _ _)).trans_eq ?_
      rw [← ENNReal.coe_mul, ← mul_assoc, pow_succ']
    exact (add_le_add le_rfl hmul).trans_eq (by ac_rfl)

private theorem mul_iSup_radius_le_trunc_add_tail [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (k : ℕ) {γ : Type v} (u : γ → WType β) :
    (r : ℝ≥0∞) * (⨆ i, wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) (u i)) ≤
      (r : ℝ≥0∞) * (⨆ i, wTreeDepthTruncERadiusAt a₀ ℓ (r : ℝ≥0∞) k (u i)) +
        ((r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
  refine (le_trans (by gcongr with i; exact wTreeERadiusAt_le_depthTrunc_add_tail a₀ ℓ hr k (u i))
    (mul_iSup_add_const_le _ _ _)).trans_eq ?_
  rw [← ENNReal.coe_mul, ← mul_assoc, pow_succ']

/-- Geometric tail bound for the depth-`k` truncated tree extended distance. -/
theorem wTreeEDistAt_le_depthTrunc_add_tail [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (k : ℕ) (x y : WType β) :
    wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) x y ≤ wTreeDepthTruncEDistAt a₀ ℓ (r : ℝ≥0∞) k x y +
      ((2 * r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
  induction k generalizing x y with
  | zero => simpa [pow_zero] using wTreeEDistAt_le_two_mul_geom a₀ ℓ hr x y
  | succ k ih =>
    cases x with | mk a f => cases y with | mk b g =>
      by_cases hab : a = b
      · subst hab; rw [wTreeEDistAt_mk_same, wTreeDepthTruncEDistAt_succ_mk_same]
        refine (le_trans (by gcongr with i; exact ih (f i) (g i))
          (mul_iSup_add_const_le _ _ _)).trans_eq ?_
        rw [← ENNReal.coe_mul, show r * (2 * r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹)) =
          2 * r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) by ring]
      · rw [wTreeEDistAt_mk_ne a₀ ℓ (r : ℝ≥0∞) hab,
          wTreeDepthTruncEDistAt_succ_mk_ne a₀ ℓ (r : ℝ≥0∞) k hab]
        refine (add_le_add (add_le_add le_rfl (mul_iSup_radius_le_trunc_add_tail a₀ ℓ hr k f))
          (mul_iSup_radius_le_trunc_add_tail a₀ ℓ hr k g)).trans_eq ?_
        have h2 : ((r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) +
            ((r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) =
            ((2 * r ^ (k + 1) * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]; congr 1; ring
        rw [← h2]; ac_rfl

/-- Upper domination of `wTreeDepthTruncNNDistAt` by `wTreeNNDistAt` for `r < 1`. -/
theorem wTreeDepthTruncNNDistAt_le [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (k : ℕ) (x y : WType β) :
    wTreeDepthTruncNNDistAt a₀ ℓ r k x y ≤ wTreeNNDistAt a₀ ℓ r x y :=
  ENNReal.toNNReal_mono (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr x y)
    (wTreeDepthTruncEDistAt_le a₀ ℓ (r : ℝ≥0∞) k x y)

/-- Geometric tail bound for the depth-`k` truncated `ℝ≥0` tree distance when `r < 1`. -/
theorem wTreeNNDistAt_le_depthTrunc_add_tail [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (k : ℕ) (x y : WType β) :
    wTreeNNDistAt a₀ ℓ r x y ≤
      wTreeDepthTruncNNDistAt a₀ ℓ r k x y + 2 * r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) := by
  have hfin := ne_top_of_le_ne_top (wTreeEDistAt_ne_top_of_lt_one a₀ ℓ hr x y)
    (wTreeDepthTruncEDistAt_le a₀ ℓ (r : ℝ≥0∞) k x y)
  rw [← ENNReal.coe_le_coe, coe_wTreeNNDistAt_of_lt_one a₀ ℓ hr, ENNReal.coe_add,
    wTreeDepthTruncNNDistAt, ENNReal.coe_toNNReal hfin]
  exact wTreeEDistAt_le_depthTrunc_add_tail a₀ ℓ hr k x y

/-- Topological convergence of depth-truncated `ℝ≥0` distances to `wTreeNNDistAt` (`r < 1`). -/
theorem tendsto_wTreeDepthTruncNNDistAt [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    Filter.Tendsto (fun k ↦ wTreeDepthTruncNNDistAt a₀ ℓ r k x y)
      Filter.atTop (𝓝 (wTreeNNDistAt a₀ ℓ r x y)) := by
  have htail : Filter.Tendsto (fun k : ℕ ↦ 2 * r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹))
      Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ≥0))).mul
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)).mul tendsto_const_nhds
  have hlo : Filter.Tendsto (fun k : ℕ ↦
      wTreeNNDistAt a₀ ℓ r x y - 2 * r ^ k * ((n / 2 : ℝ≥0) * (1 - r)⁻¹))
      Filter.atTop (𝓝 (wTreeNNDistAt a₀ ℓ r x y)) := by
    simpa using (tendsto_const_nhds (x := wTreeNNDistAt a₀ ℓ r x y)).sub htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k ↦ tsub_le_iff_right.mpr (wTreeNNDistAt_le_depthTrunc_add_tail a₀ ℓ hr k x y))
    (fun k ↦ wTreeDepthTruncNNDistAt_le a₀ ℓ hr k x y)

end FiniteAndDepth

/-! ### `ℝ≥0` ultrafilter limits and triangle inequality -/

section UltrafilterMetric

variable {n : ℕ} {α : Type u} {β : α → Type v} {ι : Type w}

/-- Ultrafilter limit of the `ℝ≥0`-valued discounted cyclic-Lee tree distance along `U`. -/
noncomputable def wTreeUltrafilterNNDistAt (U : Ultrafilter ι) (a₀ : ZMod n)
    (ℓ : α → ZMod n) (r : ℝ≥0) (x y : ι → WType β) : ℝ≥0 :=
  (U : Filter ι).limUnder fun i ↦ wTreeNNDistAt a₀ ℓ r (x i) (y i)

private theorem nnreal_ultrafilter_tendsto_limUnder_of_le (U : Ultrafilter ι)
    {f : ι → ℝ≥0} {M : ℝ≥0} (hf : ∀ i, f i ≤ M) :
    Filter.Tendsto f (U : Filter ι) (𝓝 ((U : Filter ι).limUnder f)) := by
  have hmem : Set.Icc (0 : ℝ≥0) M ∈ Filter.map f (U : Filter ι) := by
    rw [Filter.mem_map]; exact Filter.Eventually.of_forall fun i ↦ ⟨zero_le, hf i⟩
  obtain ⟨L, _, hL⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).ultrafilter_le_nhds
    (U.map f) (Filter.le_principal_iff.mpr hmem)
  have htend : Filter.Tendsto f (U : Filter ι) (𝓝 L) := hL; rwa [htend.limUnder_eq]

/-- Completeness-free topological convergence of `wTreeNNDistAt` along any ultrafilter `U`. -/
theorem tendsto_wTreeUltrafilterNNDistAt [NeZero n] (U : Ultrafilter ι) (a₀ : ZMod n)
    (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    Filter.Tendsto (fun i ↦ wTreeNNDistAt a₀ ℓ r (x i) (y i)) (U : Filter ι)
      (𝓝 (wTreeUltrafilterNNDistAt U a₀ ℓ r x y)) :=
  nnreal_ultrafilter_tendsto_limUnder_of_le U fun i ↦
    wTreeNNDistAt_le_two_mul_geom a₀ ℓ hr (x i) (y i)

private theorem tendsto_wTreeUltrafilterEDistAt [NeZero n] (U : Ultrafilter ι) (a₀ : ZMod n)
    (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    Filter.Tendsto (fun i ↦ wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) (x i) (y i)) (U : Filter ι)
      (𝓝 (wTreeUltrafilterNNDistAt U a₀ ℓ r x y : ℝ≥0∞)) := by
  have htend := (ENNReal.continuous_coe.tendsto _).comp
    (tendsto_wTreeUltrafilterNNDistAt U a₀ ℓ hr x y)
  rwa [show (ENNReal.ofNNReal ∘ fun i ↦ wTreeNNDistAt a₀ ℓ r (x i) (y i)) =
    fun i ↦ wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) (x i) (y i) from
      funext fun i ↦ coe_wTreeNNDistAt_of_lt_one a₀ ℓ hr (x i) (y i)] at htend

/-- Compatibility between the `ℝ≥0`-valued ultrafilter tree distance and the `ℝ≥0∞` ultralimit
of `wTreeEDistAt`. -/
theorem coe_wTreeUltrafilterNNDistAt_eq_limUnder_edist [NeZero n] (U : Ultrafilter ι)
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    (wTreeUltrafilterNNDistAt U a₀ ℓ r x y : ℝ≥0∞) =
      (U : Filter ι).limUnder fun i ↦ wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) (x i) (y i) :=
  (tendsto_wTreeUltrafilterEDistAt U a₀ ℓ hr x y).limUnder_eq.symm

/-- Uniform geometric diameter bound for the ultrafilter `ℝ≥0` tree distance when `r < 1`. -/
theorem wTreeUltrafilterNNDistAt_le_two_mul_geom [NeZero n] (U : Ultrafilter ι)
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    wTreeUltrafilterNNDistAt U a₀ ℓ r x y ≤ 2 * ((n / 2 : ℝ≥0) * (1 - r)⁻¹) :=
  le_of_tendsto_of_tendsto' (tendsto_wTreeUltrafilterNNDistAt U a₀ ℓ hr x y) tendsto_const_nhds
    fun i ↦ wTreeNNDistAt_le_two_mul_geom a₀ ℓ hr (x i) (y i)

/-- Supremum domination of the ultrafilter tree distance by the pointwise extended supremum. -/
theorem coe_wTreeUltrafilterNNDistAt_le_iSup [NeZero n] (U : Ultrafilter ι)
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    (wTreeUltrafilterNNDistAt U a₀ ℓ r x y : ℝ≥0∞) ≤
      ⨆ i : ι, wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) (x i) (y i) :=
  le_of_tendsto_of_tendsto' (tendsto_wTreeUltrafilterEDistAt U a₀ ℓ hr x y) tendsto_const_nhds
    fun i ↦ le_iSup (fun j ↦ wTreeEDistAt a₀ ℓ (r : ℝ≥0∞) (x j) (y j)) i

/-- Reflexivity of the ultrafilter `ℝ≥0` tree distance. -/
@[simp] theorem wTreeUltrafilterNNDistAt_self (U : Ultrafilter ι) (a₀ : ZMod n)
    (ℓ : α → ZMod n) (r : ℝ≥0) (x : ι → WType β) :
    wTreeUltrafilterNNDistAt U a₀ ℓ r x x = 0 := by
  simp only [wTreeUltrafilterNNDistAt, wTreeNNDistAt_self]; exact tendsto_const_nhds.limUnder_eq

/-- Symmetry of the ultrafilter `ℝ≥0` tree distance. -/
theorem wTreeUltrafilterNNDistAt_comm (U : Ultrafilter ι) (a₀ : ZMod n)
    (ℓ : α → ZMod n) (r : ℝ≥0) (x y : ι → WType β) :
    wTreeUltrafilterNNDistAt U a₀ ℓ r x y = wTreeUltrafilterNNDistAt U a₀ ℓ r y x := by
  simp only [wTreeUltrafilterNNDistAt, wTreeNNDistAt_comm]

/-- Ultrafilter triangle inequality for `ℝ≥0`-valued discounted cyclic-Lee tree distances on
`WType β`. -/
theorem wTreeUltrafilterNNDistAt_triangle [NeZero n] (U : Ultrafilter ι)
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y z : ι → WType β) :
    wTreeUltrafilterNNDistAt U a₀ ℓ r x z ≤
      wTreeUltrafilterNNDistAt U a₀ ℓ r x y + wTreeUltrafilterNNDistAt U a₀ ℓ r y z :=
  le_of_tendsto_of_tendsto' (tendsto_wTreeUltrafilterNNDistAt U a₀ ℓ hr x z)
    ((tendsto_wTreeUltrafilterNNDistAt U a₀ ℓ hr x y).add
      (tendsto_wTreeUltrafilterNNDistAt U a₀ ℓ hr y z))
    fun i ↦ wTreeNNDistAt_triangle_of_lt_one a₀ ℓ hr (x i) (y i) (z i)

/-- Explicit (non-orphan) `PseudoMetricSpace` structure on sequences `ι → WType β` induced by
`wTreeUltrafilterNNDistAt`. -/
@[instance_reducible] noncomputable def wTreeUltrafilterPseudoMetricSpace [NeZero n]
    (U : Ultrafilter ι) (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) :
    PseudoMetricSpace (ι → WType β) where
  dist x y := (wTreeUltrafilterNNDistAt U a₀ ℓ r x y : ℝ)
  dist_self _ := by simp
  dist_comm _ _ := by simp [wTreeUltrafilterNNDistAt_comm]
  dist_triangle x y z := by exact_mod_cast wTreeUltrafilterNNDistAt_triangle U a₀ ℓ hr x y z

/-- Distance in `wTreeUltrafilterPseudoMetricSpace` equals `(wTreeUltrafilterNNDistAt ... : ℝ)`. -/
@[simp] theorem wTreeUltrafilterPseudoMetricSpace_dist [NeZero n] (U : Ultrafilter ι)
    (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0} (hr : r < 1) (x y : ι → WType β) :
    @dist (ι → WType β) (wTreeUltrafilterPseudoMetricSpace U a₀ ℓ hr).toDist x y =
      (wTreeUltrafilterNNDistAt U a₀ ℓ r x y : ℝ) := by rfl

/-- Along any free ultrafilter `U : Ultrafilter ℕ`, the `ℝ≥0` ultralimit of depth-truncated tree
distances recovers `wTreeNNDistAt`. -/
theorem isFree_limUnder_wTreeDepthTruncNNDistAt [NeZero n] {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (a₀ : ZMod n) (ℓ : α → ZMod n) {r : ℝ≥0}
    (hr : r < 1) (x y : WType β) :
    (U : Filter ℕ).limUnder (fun k ↦ wTreeDepthTruncNNDistAt a₀ ℓ r k x y) =
      wTreeNNDistAt a₀ ℓ r x y :=
  ((tendsto_wTreeDepthTruncNNDistAt a₀ ℓ hr x y).mono_left
    ((Ultrafilter.isFree_iff U).mpr hU).le_atTop).limUnder_eq

end UltrafilterMetric

/-! ### Sharpness of positive discount, Lipschitz radius, ultrametricity, and countability -/

section GeometricProperties

variable {n : ℕ} {α : Type u} {β : α → Type v}

private def zmodFiveBranch (a : ZMod 5) : Type :=
  match a.val with | 0 => Empty | 4 => Empty | _ => Fin 2

private def zmodFiveLeaf0 : WType zmodFiveBranch := ⟨0, fun i : zmodFiveBranch 0 ↦ i.elim⟩

private def zmodFiveLeaf4 : WType zmodFiveBranch := ⟨4, fun i : zmodFiveBranch 4 ↦ i.elim⟩

private def zmodFiveNode1A : WType zmodFiveBranch := ⟨1, fun _ ↦ zmodFiveLeaf0⟩

private def zmodFiveNode1B : WType zmodFiveBranch :=
  ⟨1, fun i : zmodFiveBranch 1 ↦
    let j : Fin 2 := i; if j = 0 then zmodFiveLeaf0 else zmodFiveLeaf4⟩

private theorem zmodFiveNode1A_ne_zmodFiveNode1B : zmodFiveNode1A ≠ zmodFiveNode1B := by
  intro h
  have hc0 := congrArg (fun w : WType zmodFiveBranch ↦ w.head)
    (by
      have hf : (fun _ : zmodFiveBranch 1 ↦ zmodFiveLeaf0) =
          (fun i : zmodFiveBranch 1 ↦
            let j : Fin 2 := i; if j = 0 then zmodFiveLeaf0 else zmodFiveLeaf4) := by
        simpa [zmodFiveNode1A, zmodFiveNode1B] using h
      exact congrFun hf (1 : Fin 2))
  simp only [zmodFiveLeaf0, zmodFiveLeaf4, WType.head_mk] at hc0
  exact absurd hc0 (by decide)

/-- At discount `r = 0`, injectivity of the root coloring `ℓ` does not suffice for definiteness:
there exist a branching signature over `ZMod 5` and distinct trees with zero `wTreeEDist` and
`wTreeNNDist` under `ℓ = id`. -/
theorem exists_ne_wTreeEDist_zero_eq_zero :
    ∃ (β : ZMod 5 → Type) (x y : WType β),
      x ≠ y ∧ wTreeEDist id 0 x y = 0 ∧ wTreeNNDist id 0 x y = 0 := by
  refine ⟨zmodFiveBranch, zmodFiveNode1A, zmodFiveNode1B, zmodFiveNode1A_ne_zmodFiveNode1B, ?_, ?_⟩
  · rw [zmodFiveNode1A, zmodFiveNode1B, wTreeEDist, wTreeEDistAt_mk_same, zero_mul]
  · simp [wTreeNNDist, wTreeNNDistAt, zmodFiveNode1A, zmodFiveNode1B, wTreeEDistAt_mk_same]

/-- `1`-Lipschitz bound on the real-valued discounted subtree radius under `wTreeNNDistAt`. -/
theorem wTreeERadiusAt_toReal_lipschitz [NeZero n] (a₀ : ZMod n) (ℓ : α → ZMod n)
    {r : ℝ≥0} (hr : r < 1) (x y : WType β) :
    dist ((wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) x).toNNReal : ℝ)
      ((wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) y).toNNReal : ℝ) ≤ (wTreeNNDistAt a₀ ℓ r x y : ℝ) := by
  let _ : PseudoMetricSpace (WType β) := wTreePseudoMetricSpace a₀ ℓ hr
  have hb (u v : WType β) : ((wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) u).toNNReal : ℝ) ≤
      (wTreeNNDistAt a₀ ℓ r u v : ℝ) + ((wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) v).toNNReal : ℝ) := by
    exact_mod_cast (show (wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) u).toNNReal ≤
        wTreeNNDistAt a₀ ℓ r u v + (wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) v).toNNReal from by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_add,
        ENNReal.coe_toNNReal (wTreeERadiusAt_ne_top_of_lt_one a₀ ℓ hr u),
        coe_wTreeNNDistAt_of_lt_one a₀ ℓ hr u v,
        ENNReal.coe_toNNReal (wTreeERadiusAt_ne_top_of_lt_one a₀ ℓ hr v)]
      exact wTreeERadiusAt_le_edist_add_radius a₀ ℓ (r : ℝ≥0∞) u v)
  have hlip : LipschitzWith 1 (fun w : WType β ↦
      ((wTreeERadiusAt a₀ ℓ (r : ℝ≥0∞) w).toNNReal : ℝ)) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro u v
    have h1 := hb u v; have h2 := by simpa [wTreeNNDistAt_comm] using hb v u
    change dist _ _ ≤ (1 : ℝ≥0) * (wTreeNNDistAt a₀ ℓ r u v : ℝ)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  simpa using (lipschitzWith_iff_dist_le_mul.mp hlip) x y

/-- At `n = 2` and `r = 0`, the discounted cyclic-Lee tree distance satisfies the strong
ultrametric inequality. -/
theorem wTreeNNDistAt_ultrametric_zmodTwo_zero (a₀ : ZMod 2) (ℓ : α → ZMod 2)
    (x y z : WType β) :
    wTreeNNDistAt a₀ ℓ 0 x z ≤ max (wTreeNNDistAt a₀ ℓ 0 x y) (wTreeNNDistAt a₀ ℓ 0 y z) := by
  let _ : PseudoMetricSpace (WType β) := wTreePseudoMetricSpace a₀ ℓ (by norm_num : (0 : ℝ≥0) < 1)
  have : IsUltrametricDist (WType β) := ⟨fun u v w ↦ by
    change (wTreeNNDistAt a₀ ℓ 0 u w : ℝ) ≤
      max (wTreeNNDistAt a₀ ℓ 0 u v : ℝ) (wTreeNNDistAt a₀ ℓ 0 v w : ℝ)
    have hval (p q : WType β) :
        wTreeNNDistAt a₀ ℓ 0 p q = (ZMod.cyclicDist (ℓ p.head) (ℓ q.head) : ℝ≥0) := by
      cases p with | mk a f => cases q with | mk b g =>
        by_cases h : a = b
        · subst h; simp [wTreeNNDistAt, wTreeEDistAt_mk_same, ZMod.cyclicDist_self]
        · simp [wTreeNNDistAt, wTreeEDistAt_mk_ne a₀ ℓ 0 h]
    rw [hval u w, hval u v, hval v w]
    have h1 : ∀ i j : ZMod 2, i ≠ j → ZMod.cyclicDist i j = 1 := fun i j hij ↦
      le_antisymm (ZMod.cyclicDist_le_half i j) ((ZMod.cyclicDist_pos_iff i j).mpr hij)
    by_cases huw : ℓ u.head = ℓ w.head
    · rw [huw, ZMod.cyclicDist_self]; simp
    · by_cases huv : ℓ u.head = ℓ v.head
      · have hvw : ZMod.cyclicDist (ℓ v.head) (ℓ w.head) = 1 := h1 _ _ (huv ▸ huw)
        rw [h1 _ _ huw, hvw]; exact le_max_right _ _
      · rw [h1 _ _ huw, h1 _ _ huv]; exact le_max_left _ _⟩
  exact_mod_cast IsUltrametricDist.dist_triangle_max x y z

/-- Countability of `WType β` when the head alphabet is countable and branching is finite. -/
theorem wType_countable_of_countable_finite [Countable α] [∀ a, Finite (β a)] :
    Countable (WType β) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact le_trans (WType.cardinalMk_le_max_aleph0_of_finite' (β := β))
    (max_le (by simp [Cardinal.lift_le_aleph0]) le_rfl)

end GeometricProperties

end PaperLib
end
