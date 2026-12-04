module

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Analysis.IntervalCalculus.Topology

/-!
# Hausdorff Completeness, Center–Width Geometry, and Ishibuchi–Tanaka Orderings

This module develops metric completeness, Hausdorff-distance identification, center–width
coordinates, Ishibuchi–Tanaka orderings, and regularity characterizations for compact real
intervals `NonemptyInterval ℝ`:

1. **Completeness, generalized Hukuhara characterization, and Hausdorff distance**:
   completeness of `NonemptyInterval ℝ` (`NonemptyInterval.completeSpace`), the Stefanini–Bede
   generalized Hukuhara equivalence `p = a ⊖ₘ b ↔ a = b + p ∨ b = a + (-1 : ℝ) • p`
   (`NonemptyInterval.eq_markovSub_iff`), and equality of `Metric.hausdorffDist (a : Set ℝ) b`
   with `dist a b` and `‖a ⊖ₘ b‖` (`NonemptyInterval.hausdorffDist_coe`,
   `NonemptyInterval.hausdorffDist_coe_eq_norm_markovSub`).
2. **Center–width coordinates and constructors**: midpoint `center`, half-length `width`,
   `ofCenterWidth c w hw = [c - w, c + w]`, and `ofZeroRight r hr = [0, r]`, with endpoint
   reconstruction, extensionality, and exact formulas under addition, finite sums, scalar
   multiplication, Markov subtraction, norm (`‖a‖ = |a.center| + a.width`), and distance
   (`dist a b = |a.center - b.center| + |a.width - b.width|`).
3. **Ishibuchi–Tanaka center–width orderings** (`leCW` `≼cw`, `ltCW` `≺cw`): partial and strict
   order laws, closed/open sections, translation invariance, finite-sum monotonicity, and
   nonnegative/positive scalar-multiplication preservation and order-embedding equivalences.
4. **Regularity of interval-valued maps** (`IsCWLowerSemicontinuous`, `IsCWLowerSemicontinuousOn`,
   continuity, `LocallyLipschitz`): cone closure, closedness of `leCW`-sublevel sets, endpoint and
   center–width characterizations of continuity and local Lipschitz continuity, and non-vacuity
   separation witnesses.

## Main declarations

* `NonemptyInterval.completeSpace`, `NonemptyInterval.eq_markovSub_iff`,
  `NonemptyInterval.eq_markovSub_iff_sub`, `NonemptyInterval.hausdorffDist_coe`,
  `NonemptyInterval.hausdorffDist_coe_eq_norm_markovSub`,
  `NonemptyInterval.tendsto_iff_hausdorffDist_tendsto_zero`.
* `NonemptyInterval.center`, `NonemptyInterval.width`, `NonemptyInterval.ofCenterWidth`,
  `NonemptyInterval.ofZeroRight`, `NonemptyInterval.ext_center_width`,
  `NonemptyInterval.center_smul`, `NonemptyInterval.width_smul`,
  `NonemptyInterval.center_markovSub`, `NonemptyInterval.width_markovSub`,
  `NonemptyInterval.norm_eq_abs_center_add_width`,
  `NonemptyInterval.dist_eq_abs_center_sub_add_abs_width_sub`,
  `NonemptyInterval.lipschitzWith_one_center`, `NonemptyInterval.lipschitzWith_one_width`,
  `NonemptyInterval.tendsto_iff_center_width`.
* `NonemptyInterval.leCW`, `NonemptyInterval.ltCW`, `NonemptyInterval.leCW_add_iff_right`,
  `NonemptyInterval.ltCW_add_iff_right`, `NonemptyInterval.leCW_sum`, `NonemptyInterval.ltCW_sum`,
  `NonemptyInterval.leCW_smul_of_nonneg`, `NonemptyInterval.ltCW_smul_of_pos`,
  `NonemptyInterval.leCW_smul_iff_of_pos`, `NonemptyInterval.ltCW_smul_iff_of_pos`.
* `NonemptyInterval.IsCWLowerSemicontinuous`, `NonemptyInterval.IsCWLowerSemicontinuousOn`,
  `NonemptyInterval.IsCWLowerSemicontinuous.isClosed_leCW`,
  `NonemptyInterval.continuous_iff_center_and_width`, `NonemptyInterval.continuous_iff_endpoints`,
  `NonemptyInterval.locallyLipschitz_iff_forall_exists_pos`,
  `NonemptyInterval.locallyLipschitz_iff_endpoints`,
  `NonemptyInterval.locallyLipschitz_iff_center_and_width`.
* `NonemptyInterval.not_leCW_total`,
  `NonemptyInterval.exists_compLe_not_leCW_and_leCW_not_compLe`,
  `NonemptyInterval.exists_isCWLowerSemicontinuous_not_continuous`.
-/

@[expose] public section

open Set Filter Topology NNReal

namespace NonemptyInterval

attribute [local instance 2000] NonemptyInterval.metricSpace

/-! ### Private real-arithmetic and Hausdorff helpers -/

private lemma min_add_max_real (u v : ℝ) : min u v + max u v = u + v := by
  rcases le_total u v with h | h <;> simp [h, add_comm]

private lemma max_sub_min_real (u v : ℝ) : max u v - min u v = |u - v| := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma exists_mem_dist_le (a b : NonemptyInterval ℝ) :
    ∀ x ∈ (a : Set ℝ), ∃ y ∈ (b : Set ℝ), dist x y ≤ dist a b := by
  intro x hx
  rcases a.fst_le_snd.eq_or_lt with heq | hlt
  · refine ⟨b.fst, left_mem_Icc.mpr b.fst_le_snd, ?_⟩
    rw [le_antisymm (hx.2.trans_eq heq.symm) hx.1, Real.dist_eq, dist_eq]
    exact le_max_left _ _
  · set t : ℝ := (x - a.fst) / (a.snd - a.fst)
    have hden : 0 < a.snd - a.fst := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx.2 a.fst)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hx_conv : (1 - t) * a.fst + t * a.snd = x := by
      have hmul : t * (a.snd - a.fst) = x - a.fst := div_mul_cancel₀ _ hden.ne'
      linarith
    refine ⟨(1 - t) * b.fst + t * b.snd, ⟨?_, ?_⟩, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left b.fst_le_snd ht0]
    · linarith [mul_le_mul_of_nonneg_left b.fst_le_snd h1t]
    · rw [Real.dist_eq, ← hx_conv]
      calc |((1 - t) * a.fst + t * a.snd) - ((1 - t) * b.fst + t * b.snd)|
          = |(1 - t) * (a.fst - b.fst) + t * (a.snd - b.snd)| := by ring_nf
        _ ≤ |(1 - t) * (a.fst - b.fst)| + |t * (a.snd - b.snd)| := abs_add_le _ _
        _ = (1 - t) * |a.fst - b.fst| + t * |a.snd - b.snd| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
        _ ≤ (1 - t) * dist a b + t * dist a b :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = dist a b := by ring

private lemma hausdorffEDist_coe_ne_top (a b : NonemptyInterval ℝ) :
    Metric.hausdorffEDist (a : Set ℝ) (b : Set ℝ) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded a.coe_nonempty b.coe_nonempty
    isCompact_Icc.isBounded isCompact_Icc.isBounded

private lemma fst_sub_fst_le_hausdorffDist (a b : NonemptyInterval ℝ) :
    b.fst - a.fst ≤ Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) := by
  refine le_trans ((Metric.le_infDist (s := (b : Set ℝ)) b.coe_nonempty).mpr fun y hy ↦ ?_)
    (Metric.infDist_le_hausdorffDist_of_mem (left_mem_Icc.mpr a.fst_le_snd)
      (hausdorffEDist_coe_ne_top a b))
  rw [Real.dist_eq, abs_sub_comm]
  exact (sub_le_sub_right hy.1 a.fst).trans (le_abs_self (y - a.fst))

private lemma snd_sub_snd_le_hausdorffDist (a b : NonemptyInterval ℝ) :
    a.snd - b.snd ≤ Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) := by
  refine le_trans ((Metric.le_infDist (s := (b : Set ℝ)) b.coe_nonempty).mpr fun y hy ↦ ?_)
    (Metric.infDist_le_hausdorffDist_of_mem (right_mem_Icc.mpr a.fst_le_snd)
      (hausdorffEDist_coe_ne_top a b))
  rw [Real.dist_eq]
  exact (sub_le_sub_left hy.2 a.snd).trans (le_abs_self (a.snd - y))

/-! ### Completeness, generalized Hukuhara characterization, and Hausdorff distance -/

/-- The image of `toProd : NonemptyInterval ℝ → ℝ × ℝ` is `{p : ℝ × ℝ | p.1 ≤ p.2}`. -/
theorem range_toProd :
    Set.range (toProd : NonemptyInterval ℝ → ℝ × ℝ) = {p : ℝ × ℝ | p.1 ≤ p.2} := by
  ext p
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.fst_le_snd, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

theorem completeSpace : CompleteSpace (NonemptyInterval ℝ) :=
  toProd_isometry.isUniformInducing.completeSpace isClosed_range_toProd.isComplete

scoped[IntervalCalculus] attribute [instance] NonemptyInterval.completeSpace

/-- Stefanini–Bede generalized Hukuhara characterization of the Markov difference:
`p = markovSub a b` if and only if either `a = b + p` or `b = a + (-1 : ℝ) • p`. -/
theorem eq_markovSub_iff {a b p : NonemptyInterval ℝ} :
    p = markovSub a b ↔ a = b + p ∨ b = a + (-1 : ℝ) • p := by
  constructor
  · rintro rfl
    rcases le_total (a.fst - b.fst) (a.snd - b.snd) with h | h
    · left; ext <;> [simp [fst_markovSub, min_eq_left h]; simp [snd_markovSub, max_eq_right h]]
    · right; rw [neg_one_smul]
      ext <;> [simp [snd_markovSub, max_eq_left h]; simp [fst_markovSub, min_eq_right h]]
  · rintro (rfl | h)
    · ext <;> [simp [fst_markovSub, p.fst_le_snd]; simp [snd_markovSub, p.fst_le_snd]]
    · rw [neg_one_smul] at h; subst h
      ext <;> [simp [fst_markovSub, p.fst_le_snd]; simp [snd_markovSub, p.fst_le_snd]]

/-- Generalized Hukuhara characterization of `markovSub` in terms of Minkowski addition and
Minkowski subtraction `a - p`. -/
theorem eq_markovSub_iff_sub {a b p : NonemptyInterval ℝ} :
    p = markovSub a b ↔ a = b + p ∨ b = a - p := by
  rw [eq_markovSub_iff, neg_one_smul, sub_eq_add_neg]

/-- The set-theoretic Hausdorff distance between compact real intervals `(a : Set ℝ)` and
`(b : Set ℝ)` equals the supremum metric `dist a b`. -/
theorem hausdorffDist_coe (a b : NonemptyInterval ℝ) :
    Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) = dist a b := by
  apply le_antisymm
  · refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg (exists_mem_dist_le a b) fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := exists_mem_dist_le b a y hy
    exact ⟨x, hx, hxy.trans_eq (dist_comm b a)⟩
  · rw [dist_eq]
    refine max_le ?_ ?_
    · rcases le_total a.fst b.fst with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact fst_sub_fst_le_hausdorffDist a b
      · rw [abs_of_nonneg (sub_nonneg.mpr h), Metric.hausdorffDist_comm]
        exact fst_sub_fst_le_hausdorffDist b a
    · rcases le_total a.snd b.snd with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, Metric.hausdorffDist_comm]
        exact snd_sub_snd_le_hausdorffDist b a
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact snd_sub_snd_le_hausdorffDist a b

/-- The Hausdorff distance between `(a : Set ℝ)` and `(b : Set ℝ)` equals `‖markovSub a b‖`. -/
theorem hausdorffDist_coe_eq_norm_markovSub (a b : NonemptyInterval ℝ) :
    Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) = ‖markovSub a b‖ := by
  rw [hausdorffDist_coe, norm_markovSub]

/-- Filter convergence in `NonemptyInterval ℝ` is equivalent to convergence of set-theoretic
Hausdorff distances to `0`. -/
theorem tendsto_iff_hausdorffDist_tendsto_zero {α : Type*} {l : Filter α}
    {f : α → NonemptyInterval ℝ} {a : NonemptyInterval ℝ} :
    Tendsto f l (𝓝 a) ↔
      Tendsto (fun x ↦ Metric.hausdorffDist (f x : Set ℝ) (a : Set ℝ)) l (𝓝 0) := by
  simp_rw [hausdorffDist_coe]
  exact tendsto_iff_dist_tendsto_zero

/-! ### Center and width representation -/

/-- The center (midpoint) `(a.fst + a.snd) / 2` of a compact real interval `a`. -/
noncomputable def center (a : NonemptyInterval ℝ) : ℝ := (a.fst + a.snd) / 2

/-- Definitional expansion of `NonemptyInterval.center`. -/
theorem center_def (a : NonemptyInterval ℝ) : a.center = (a.fst + a.snd) / 2 := rfl

/-- The width (half-length / radius) `(a.snd - a.fst) / 2` of a compact real interval `a`. -/
noncomputable def width (a : NonemptyInterval ℝ) : ℝ := (a.snd - a.fst) / 2

/-- Definitional expansion of `NonemptyInterval.width`. -/
theorem width_def (a : NonemptyInterval ℝ) : a.width = (a.snd - a.fst) / 2 := rfl

/-- Compact real interval `[c - w, c + w]` with prescribed center `c` and nonnegative width `w`. -/
def ofCenterWidth (c w : ℝ) (hw : 0 ≤ w) : NonemptyInterval ℝ := ⟨(c - w, c + w), by linarith⟩

/-- Definitional expansion of `NonemptyInterval.ofCenterWidth`. -/
theorem ofCenterWidth_def (c w : ℝ) (hw : 0 ≤ w) :
    ofCenterWidth c w hw = ⟨(c - w, c + w), by linarith⟩ := rfl

/-- Compact real interval `[0, r]` associated to a nonnegative real number `0 ≤ r`. -/
def ofZeroRight (r : ℝ) (hr : 0 ≤ r) : NonemptyInterval ℝ := ⟨(0, r), hr⟩

/-- Definitional expansion of `NonemptyInterval.ofZeroRight`. -/
theorem ofZeroRight_def (r : ℝ) (hr : 0 ≤ r) : ofZeroRight r hr = ⟨(0, r), hr⟩ := rfl

@[simp, grind =] theorem fst_ofZeroRight (r : ℝ) (hr : 0 ≤ r) : (ofZeroRight r hr).fst = 0 := rfl

@[simp, grind =] theorem snd_ofZeroRight (r : ℝ) (hr : 0 ≤ r) : (ofZeroRight r hr).snd = r := rfl

@[simp, grind =]
theorem center_ofZeroRight (r : ℝ) (hr : 0 ≤ r) : (ofZeroRight r hr).center = r / 2 := by
  simp [center_def]

@[simp, grind =]
theorem width_ofZeroRight (r : ℝ) (hr : 0 ≤ r) : (ofZeroRight r hr).width = r / 2 := by
  simp [width_def]

@[simp, grind =]
theorem ofZeroRight_zero (hr : 0 ≤ (0 : ℝ) := le_rfl) : ofZeroRight 0 hr = 0 := by ext <;> simp

@[simp, grind =]
theorem ofZeroRight_add_ofZeroRight {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ofZeroRight r hr + ofZeroRight s hs = ofZeroRight (r + s) (add_nonneg hr hs) := by
  ext <;> simp

theorem smul_ofZeroRight_of_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    c • ofZeroRight r hr = ofZeroRight (c * r) (mul_nonneg hc hr) := by
  rw [smul_of_nonneg hc]; ext <;> simp

/-- The width of any compact real interval is nonnegative. -/
@[simp]
theorem width_nonneg (a : NonemptyInterval ℝ) : 0 ≤ a.width := by
  rw [width_def]; linarith [a.fst_le_snd]

/-- The width of `a` vanishes if and only if `a` is degenerate (`a.fst = a.snd`). -/
theorem width_eq_zero_iff {a : NonemptyInterval ℝ} : a.width = 0 ↔ a.fst = a.snd := by
  rw [width_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Reconstruction of the lower endpoint from center and width: `a.fst = a.center - a.width`. -/
theorem fst_eq_center_sub_width (a : NonemptyInterval ℝ) : a.fst = a.center - a.width := by
  rw [center_def, width_def]; ring

/-- Reconstruction of the upper endpoint from center and width: `a.snd = a.center + a.width`. -/
theorem snd_eq_center_add_width (a : NonemptyInterval ℝ) : a.snd = a.center + a.width := by
  rw [center_def, width_def]; ring

/-- Two compact real intervals are equal when their centers and widths agree. -/
theorem ext_center_width {a b : NonemptyInterval ℝ}
    (hc : a.center = b.center) (hw : a.width = b.width) : a = b := by
  ext <;> [rw [fst_eq_center_sub_width, fst_eq_center_sub_width, hc, hw];
    rw [snd_eq_center_add_width, snd_eq_center_add_width, hc, hw]]

@[simp, grind =]
theorem fst_ofCenterWidth (c w : ℝ) (hw : 0 ≤ w) : (ofCenterWidth c w hw).fst = c - w := rfl

@[simp, grind =]
theorem snd_ofCenterWidth (c w : ℝ) (hw : 0 ≤ w) : (ofCenterWidth c w hw).snd = c + w := rfl

@[simp, grind =]
theorem center_ofCenterWidth (c w : ℝ) (hw : 0 ≤ w) : (ofCenterWidth c w hw).center = c := by
  rw [center_def, fst_ofCenterWidth, snd_ofCenterWidth]; ring

@[simp, grind =]
theorem width_ofCenterWidth (c w : ℝ) (hw : 0 ≤ w) : (ofCenterWidth c w hw).width = w := by
  rw [width_def, fst_ofCenterWidth, snd_ofCenterWidth]; ring

@[simp, grind =]
theorem ofCenterWidth_center_width (a : NonemptyInterval ℝ) (hw : 0 ≤ a.width := a.width_nonneg) :
    ofCenterWidth a.center a.width hw = a :=
  ext_center_width (center_ofCenterWidth _ _ _) (width_ofCenterWidth _ _ _)

@[simp, grind =]
theorem center_zero : (0 : NonemptyInterval ℝ).center = 0 := by simp [center_def]

@[simp, grind =]
theorem width_zero : (0 : NonemptyInterval ℝ).width = 0 := by simp [width_def]

@[simp, grind =]
theorem center_pure (r : ℝ) : (pure r : NonemptyInterval ℝ).center = r := by rw [center_def]; simp

@[simp, grind =]
theorem width_pure (r : ℝ) : (pure r : NonemptyInterval ℝ).width = 0 := by rw [width_def]; simp

@[simp, grind =]
theorem center_add (a b : NonemptyInterval ℝ) : (a + b).center = a.center + b.center := by
  simp only [center_def, fst_add, snd_add]; ring

@[simp, grind =]
theorem width_add (a b : NonemptyInterval ℝ) : (a + b).width = a.width + b.width := by
  simp only [width_def, fst_add, snd_add]; ring

/-- Center commutes with finite Minkowski sums. -/
theorem center_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).center = ∑ i ∈ s, (f i).center := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Width commutes with finite Minkowski sums. -/
theorem width_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).width = ∑ i ∈ s, (f i).width := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem center_neg (a : NonemptyInterval ℝ) : (-a).center = -a.center := by
  simp only [center_def, fst_neg, snd_neg]; ring

@[simp, grind =]
theorem width_neg (a : NonemptyInterval ℝ) : (-a).width = a.width := by
  simp only [width_def, fst_neg, snd_neg]; ring

@[simp, grind =]
theorem center_sub (a b : NonemptyInterval ℝ) : (a - b).center = a.center - b.center := by
  rw [sub_eq_add_neg, center_add, center_neg, sub_eq_add_neg]

@[simp, grind =]
theorem width_sub (a b : NonemptyInterval ℝ) : (a - b).width = a.width + b.width := by
  rw [sub_eq_add_neg, width_add, width_neg]

/-- Center is homogeneous under scalar multiplication: `(k • a).center = k * a.center`. -/
@[simp, grind =]
theorem center_smul (k : ℝ) (a : NonemptyInterval ℝ) : (k • a).center = k * a.center := by
  rw [center_def, fst_smul, snd_smul, min_add_max_real, center_def]; ring

/-- Width scales by `|k|` under scalar multiplication: `(k • a).width = |k| * a.width`. -/
@[simp, grind =]
theorem width_smul (k : ℝ) (a : NonemptyInterval ℝ) : (k • a).width = |k| * a.width := by
  have ha : 0 ≤ a.snd - a.fst := sub_nonneg.mpr a.fst_le_snd
  rw [width_def, fst_smul, snd_smul, max_sub_min_real, ← mul_sub, abs_mul, abs_sub_comm,
    abs_of_nonneg ha, width_def, mul_div_assoc]

/-- Center of a Markov difference equals the difference of centers. -/
@[simp, grind =]
theorem center_markovSub (a b : NonemptyInterval ℝ) :
    (markovSub a b).center = a.center - b.center := by
  rw [center_def, fst_markovSub, snd_markovSub, min_add_max_real, center_def, center_def]; ring

/-- Width of a Markov difference equals the absolute difference of widths. -/
@[simp, grind =]
theorem width_markovSub (a b : NonemptyInterval ℝ) :
    (markovSub a b).width = |a.width - b.width| := by
  rw [width_def, fst_markovSub, snd_markovSub, max_sub_min_real]
  have hdiff : (a.fst - b.fst) - (a.snd - b.snd) = -2 * (a.width - b.width) := by
    rw [width_def, width_def]; ring
  rw [hdiff, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]; ring

/-- Center–width formula for the interval norm: `‖a‖ = |a.center| + a.width`. -/
theorem norm_eq_abs_center_add_width (a : NonemptyInterval ℝ) : ‖a‖ = |a.center| + a.width := by
  have hw : 0 ≤ a.width := a.width_nonneg
  rw [norm_eq, fst_eq_center_sub_width, snd_eq_center_add_width]
  rcases le_total 0 a.center with hc | hc
  · rw [abs_of_nonneg (by linarith : 0 ≤ a.center + a.width),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg hc]
  · have h1 : |a.center - a.width| = -a.center + a.width := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos hc]

/-- Center–width formula for the supremum metric:
`dist a b = |a.center - b.center| + |a.width - b.width|`. -/
theorem dist_eq_abs_center_sub_add_abs_width_sub (a b : NonemptyInterval ℝ) :
    dist a b = |a.center - b.center| + |a.width - b.width| := by
  rw [← norm_markovSub, norm_eq_abs_center_add_width, center_markovSub, width_markovSub]

theorem abs_center_sub_le_dist (a b : NonemptyInterval ℝ) : |a.center - b.center| ≤ dist a b := by
  rw [dist_eq_abs_center_sub_add_abs_width_sub]; exact le_add_of_nonneg_right (abs_nonneg _)

theorem abs_width_sub_le_dist (a b : NonemptyInterval ℝ) : |a.width - b.width| ≤ dist a b := by
  rw [dist_eq_abs_center_sub_add_abs_width_sub]; exact le_add_of_nonneg_left (abs_nonneg _)

/-- The center functional `a ↦ a.center` is `1`-Lipschitz on `NonemptyInterval ℝ`. -/
theorem lipschitzWith_one_center : LipschitzWith 1 (center : NonemptyInterval ℝ → ℝ) :=
  LipschitzWith.mk_one fun a b ↦ by simpa only [Real.dist_eq] using abs_center_sub_le_dist a b

/-- The width functional `a ↦ a.width` is `1`-Lipschitz on `NonemptyInterval ℝ`. -/
theorem lipschitzWith_one_width : LipschitzWith 1 (width : NonemptyInterval ℝ → ℝ) :=
  LipschitzWith.mk_one fun a b ↦ by simpa only [Real.dist_eq] using abs_width_sub_le_dist a b

@[continuity, fun_prop]
theorem continuous_center : Continuous (center : NonemptyInterval ℝ → ℝ) :=
  lipschitzWith_one_center.continuous

@[continuity, fun_prop]
theorem continuous_width : Continuous (width : NonemptyInterval ℝ → ℝ) :=
  lipschitzWith_one_width.continuous

/-- Filter convergence in `NonemptyInterval ℝ` is equivalent to joint convergence of centers and
widths. -/
theorem tendsto_iff_center_width {α : Type*} {l : Filter α}
    {f : α → NonemptyInterval ℝ} {a : NonemptyInterval ℝ} :
    Tendsto f l (𝓝 a) ↔
      Tendsto (fun x ↦ (f x).center) l (𝓝 a.center) ∧
        Tendsto (fun x ↦ (f x).width) l (𝓝 a.width) := by
  refine ⟨fun h ↦ ⟨(continuous_center.tendsto a).comp h, (continuous_width.tendsto a).comp h⟩, ?_⟩
  rintro ⟨hc, hw⟩
  rw [tendsto_iff_endpoints, show (fun x ↦ (f x).fst) = fun x ↦ (f x).center - (f x).width from
      funext fun x ↦ fst_eq_center_sub_width (f x),
    show (fun x ↦ (f x).snd) = fun x ↦ (f x).center + (f x).width from
      funext fun x ↦ snd_eq_center_add_width (f x),
    fst_eq_center_sub_width a, snd_eq_center_add_width a]
  exact ⟨hc.sub hw, hc.add hw⟩

/-! ### Ishibuchi–Tanaka center–width orderings -/

/-- Ishibuchi–Tanaka weak center–width ordering: `a.center ≤ b.center ∧ a.width ≤ b.width`. -/
def leCW (a b : NonemptyInterval ℝ) : Prop := a.center ≤ b.center ∧ a.width ≤ b.width

/-- Definitional expansion of `NonemptyInterval.leCW`. -/
theorem leCW_def (a b : NonemptyInterval ℝ) :
    leCW a b ↔ a.center ≤ b.center ∧ a.width ≤ b.width := Iff.rfl

/-- Ishibuchi–Tanaka strict center–width ordering: `a.center < b.center ∧ a.width < b.width`. -/
def ltCW (a b : NonemptyInterval ℝ) : Prop := a.center < b.center ∧ a.width < b.width

/-- Definitional expansion of `NonemptyInterval.ltCW`. -/
theorem ltCW_def (a b : NonemptyInterval ℝ) :
    ltCW a b ↔ a.center < b.center ∧ a.width < b.width := Iff.rfl

/-- Scoped infix notation `≼cw` for the Ishibuchi–Tanaka weak ordering `NonemptyInterval.leCW`. -/
scoped[IntervalCalculus] infix:50 " ≼cw " => NonemptyInterval.leCW

/-- Scoped infix notation `≺cw` for the Ishibuchi–Tanaka strict ordering `NonemptyInterval.ltCW`. -/
scoped[IntervalCalculus] infix:50 " ≺cw " => NonemptyInterval.ltCW

@[simp] theorem leCW_refl (a : NonemptyInterval ℝ) : leCW a a := ⟨le_rfl, le_rfl⟩

theorem leCW_trans {a b c : NonemptyInterval ℝ} (hab : leCW a b) (hbc : leCW b c) : leCW a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem leCW_antisymm {a b : NonemptyInterval ℝ} (hab : leCW a b) (hba : leCW b a) : a = b :=
  ext_center_width (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2)

theorem ltCW_irrefl (a : NonemptyInterval ℝ) : ¬ ltCW a a := fun h ↦ lt_irrefl a.center h.1

theorem ltCW_trans {a b c : NonemptyInterval ℝ} (hab : ltCW a b) (hbc : ltCW b c) : ltCW a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem ltCW.leCW {a b : NonemptyInterval ℝ} (h : ltCW a b) : leCW a b := ⟨h.1.le, h.2.le⟩

theorem ltCW_asymm {a b : NonemptyInterval ℝ} (h : ltCW a b) : ¬ ltCW b a :=
  fun hba ↦ lt_asymm h.1 hba.1

theorem not_ltCW_of_leCW {a b : NonemptyInterval ℝ} (h : leCW a b) : ¬ ltCW b a :=
  fun hba ↦ not_lt_of_ge h.1 hba.1

theorem ltCW_of_ltCW_of_leCW {a b c : NonemptyInterval ℝ} (hab : ltCW a b) (hbc : leCW b c) :
    ltCW a c :=
  ⟨lt_of_lt_of_le hab.1 hbc.1, lt_of_lt_of_le hab.2 hbc.2⟩

theorem ltCW_of_leCW_of_ltCW {a b c : NonemptyInterval ℝ} (hab : leCW a b) (hbc : ltCW b c) :
    ltCW a c :=
  ⟨lt_of_le_of_lt hab.1 hbc.1, lt_of_le_of_lt hab.2 hbc.2⟩

@[simp, grind =]
theorem leCW_pure_iff {r s : ℝ} : leCW (pure r) (pure s) ↔ r ≤ s := by simp [leCW_def]

@[simp]
theorem not_ltCW_pure (a : NonemptyInterval ℝ) (r : ℝ) : ¬ ltCW a (pure r) := by
  rw [ltCW_def, width_pure]; exact fun h ↦ not_lt_of_ge a.width_nonneg h.2

@[simp, grind =]
theorem leCW_ofZeroRight_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    leCW (ofZeroRight r hr) (ofZeroRight s hs) ↔ r ≤ s := by
  simp only [leCW_def, center_ofZeroRight, width_ofZeroRight, and_self]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp, grind =]
theorem ltCW_ofZeroRight_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ltCW (ofZeroRight r hr) (ofZeroRight s hs) ↔ r < s := by
  simp only [ltCW_def, center_ofZeroRight, width_ofZeroRight, and_self]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem isClosed_leCW_left (b : NonemptyInterval ℝ) :
    IsClosed {a : NonemptyInterval ℝ | leCW a b} :=
  (isClosed_le continuous_center continuous_const).inter
    (isClosed_le continuous_width continuous_const)

theorem isClosed_leCW_right (a : NonemptyInterval ℝ) :
    IsClosed {b : NonemptyInterval ℝ | leCW a b} :=
  (isClosed_le continuous_const continuous_center).inter
    (isClosed_le continuous_const continuous_width)

theorem isOpen_ltCW_left (b : NonemptyInterval ℝ) : IsOpen {a : NonemptyInterval ℝ | ltCW a b} :=
  (isOpen_lt continuous_center continuous_const).inter (isOpen_lt continuous_width continuous_const)

theorem isOpen_ltCW_right (a : NonemptyInterval ℝ) : IsOpen {b : NonemptyInterval ℝ | ltCW a b} :=
  (isOpen_lt continuous_const continuous_center).inter (isOpen_lt continuous_const continuous_width)

/-- Right Minkowski-translation invariance of `leCW`. -/
@[simp, grind =]
theorem leCW_add_iff_right {a b p : NonemptyInterval ℝ} : leCW (a + p) (b + p) ↔ leCW a b := by
  simp [leCW_def]

/-- Left Minkowski-translation invariance of `leCW`. -/
@[simp, grind =]
theorem leCW_add_iff_left {p a b : NonemptyInterval ℝ} : leCW (p + a) (p + b) ↔ leCW a b := by
  simp [leCW_def]

/-- Right Minkowski-translation invariance of `ltCW`. -/
@[simp, grind =]
theorem ltCW_add_iff_right {a b p : NonemptyInterval ℝ} : ltCW (a + p) (b + p) ↔ ltCW a b := by
  simp [ltCW_def]

/-- Left Minkowski-translation invariance of `ltCW`. -/
@[simp, grind =]
theorem ltCW_add_iff_left {p a b : NonemptyInterval ℝ} : ltCW (p + a) (p + b) ↔ ltCW a b := by
  simp [ltCW_def]

theorem leCW_add {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ} (h₁ : leCW a₁ b₁) (h₂ : leCW a₂ b₂) :
    leCW (a₁ + a₂) (b₁ + b₂) :=
  ⟨by simpa [center_add] using add_le_add h₁.1 h₂.1,
    by simpa [width_add] using add_le_add h₁.2 h₂.2⟩

theorem ltCW_add {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ} (h₁ : ltCW a₁ b₁) (h₂ : ltCW a₂ b₂) :
    ltCW (a₁ + a₂) (b₁ + b₂) :=
  ⟨by simpa [center_add] using add_lt_add h₁.1 h₂.1,
    by simpa [width_add] using add_lt_add h₁.2 h₂.2⟩

theorem ltCW_add_of_ltCW_of_leCW {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ}
    (h₁ : ltCW a₁ b₁) (h₂ : leCW a₂ b₂) : ltCW (a₁ + a₂) (b₁ + b₂) :=
  ⟨by simpa [center_add] using add_lt_add_of_lt_of_le h₁.1 h₂.1,
    by simpa [width_add] using add_lt_add_of_lt_of_le h₁.2 h₂.2⟩

theorem ltCW_add_of_leCW_of_ltCW {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ}
    (h₁ : leCW a₁ b₁) (h₂ : ltCW a₂ b₂) : ltCW (a₁ + a₂) (b₁ + b₂) :=
  ⟨by simpa [center_add] using add_lt_add_of_le_of_lt h₁.1 h₂.1,
    by simpa [width_add] using add_lt_add_of_le_of_lt h₁.2 h₂.2⟩

/-- Finite Minkowski sums preserve `leCW` pointwise. -/
theorem leCW_sum {ι : Type*} {s : Finset ι} {f g : ι → NonemptyInterval ℝ}
    (h : ∀ i ∈ s, leCW (f i) (g i)) : leCW (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [leCW_def, center_sum, center_sum, width_sum, width_sum]
  exact ⟨Finset.sum_le_sum fun i hi ↦ (h i hi).1, Finset.sum_le_sum fun i hi ↦ (h i hi).2⟩

/-- Nonempty finite Minkowski sums preserve `ltCW` pointwise. -/
theorem ltCW_sum {ι : Type*} {s : Finset ι} {f g : ι → NonemptyInterval ℝ}
    (hs : s.Nonempty) (h : ∀ i ∈ s, ltCW (f i) (g i)) : ltCW (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [ltCW_def, center_sum, center_sum, width_sum, width_sum]
  exact ⟨Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ (h i hi).1,
    Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ (h i hi).2⟩

/-- Nonnegative scalar multiplication preserves `leCW`. -/
theorem leCW_smul_of_nonneg {α : ℝ} {a b : NonemptyInterval ℝ} (hα : 0 ≤ α) (h : leCW a b) :
    leCW (α • a) (α • b) := by
  rw [leCW_def, center_smul, center_smul, width_smul, width_smul, abs_of_nonneg hα]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hα, mul_le_mul_of_nonneg_left h.2 hα⟩

/-- Strictly positive scalar multiplication preserves `ltCW`. -/
theorem ltCW_smul_of_pos {α : ℝ} {a b : NonemptyInterval ℝ} (hα : 0 < α) (h : ltCW a b) :
    ltCW (α • a) (α • b) := by
  rw [ltCW_def, center_smul, center_smul, width_smul, width_smul, abs_of_pos hα]
  exact ⟨mul_lt_mul_of_pos_left h.1 hα, mul_lt_mul_of_pos_left h.2 hα⟩

/-- Positive scalar multiplication is an order-embedding with respect to `leCW`. -/
theorem leCW_smul_iff_of_pos {α : ℝ} {a b : NonemptyInterval ℝ} (hα : 0 < α) :
    leCW (α • a) (α • b) ↔ leCW a b := by
  refine ⟨fun h ↦ ?_, leCW_smul_of_nonneg hα.le⟩
  have hinv := leCW_smul_of_nonneg (inv_nonneg.mpr hα.le) h
  rwa [← mul_smul_real, ← mul_smul_real, inv_mul_cancel₀ hα.ne', one_smul, one_smul] at hinv

/-- Positive scalar multiplication is an order-embedding with respect to `ltCW`. -/
theorem ltCW_smul_iff_of_pos {α : ℝ} {a b : NonemptyInterval ℝ} (hα : 0 < α) :
    ltCW (α • a) (α • b) ↔ ltCW a b := by
  refine ⟨fun h ↦ ?_, ltCW_smul_of_pos hα⟩
  have hinv := ltCW_smul_of_pos (inv_pos.mpr hα) h
  rwa [← mul_smul_real, ← mul_smul_real, inv_mul_cancel₀ hα.ne', one_smul, one_smul] at hinv

/-! ### Regularity of interval-valued maps -/

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

private lemma lowerSemicontinuousWithinAt_const_mul_of_nonneg {g : X → ℝ} {S : Set X} {u : X}
    {α : ℝ} (hα : 0 ≤ α) (hg : LowerSemicontinuousWithinAt g S u) :
    LowerSemicontinuousWithinAt (fun v ↦ α * g v) S u := by
  intro y hy
  rcases hα.eq_or_lt with rfl | hpos
  · simp only [zero_mul] at hy ⊢; exact Eventually.of_forall fun _ ↦ hy
  · exact (hg (y / α) ((div_lt_iff₀' hpos).mpr hy)).mono fun _ hv ↦ (div_lt_iff₀' hpos).mp hv

private lemma lowerSemicontinuous_const_mul_of_nonneg {g : X → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun v ↦ α * g v) :=
  fun u ↦ semicontinuousWithinAt_univ_iff.mp
    (lowerSemicontinuousWithinAt_const_mul_of_nonneg hα (hg.lowerSemicontinuousWithinAt _ u))

/-- An interval-valued map `f : X → NonemptyInterval ℝ` is center–width lower semicontinuous if
both `u ↦ (f u).center` and `u ↦ (f u).width` are lower semicontinuous on `X`. -/
def IsCWLowerSemicontinuous (f : X → NonemptyInterval ℝ) : Prop :=
  LowerSemicontinuous (fun u ↦ (f u).center) ∧ LowerSemicontinuous (fun u ↦ (f u).width)

/-- Definitional expansion of `NonemptyInterval.IsCWLowerSemicontinuous`. -/
theorem isCWLowerSemicontinuous_def (f : X → NonemptyInterval ℝ) :
    IsCWLowerSemicontinuous f ↔
      LowerSemicontinuous (fun u ↦ (f u).center) ∧
        LowerSemicontinuous (fun u ↦ (f u).width) := Iff.rfl

/-- An interval-valued map `f : X → NonemptyInterval ℝ` is center–width lower semicontinuous on
`S : Set X` if both `(f ·).center` and `(f ·).width` are lower semicontinuous on `S`. -/
def IsCWLowerSemicontinuousOn (f : X → NonemptyInterval ℝ) (S : Set X) : Prop :=
  LowerSemicontinuousOn (fun u ↦ (f u).center) S ∧ LowerSemicontinuousOn (fun u ↦ (f u).width) S

/-- Definitional expansion of `NonemptyInterval.IsCWLowerSemicontinuousOn`. -/
theorem isCWLowerSemicontinuousOn_def (f : X → NonemptyInterval ℝ) (S : Set X) :
    IsCWLowerSemicontinuousOn f S ↔
      LowerSemicontinuousOn (fun u ↦ (f u).center) S ∧
        LowerSemicontinuousOn (fun u ↦ (f u).width) S := Iff.rfl

@[simp]
theorem isCWLowerSemicontinuousOn_univ {f : X → NonemptyInterval ℝ} :
    IsCWLowerSemicontinuousOn f Set.univ ↔ IsCWLowerSemicontinuous f := by
  simp [isCWLowerSemicontinuousOn_def, isCWLowerSemicontinuous_def, semicontinuousOn_univ_iff]

theorem IsCWLowerSemicontinuous.isCWLowerSemicontinuousOn {f : X → NonemptyInterval ℝ}
    (hf : IsCWLowerSemicontinuous f) (S : Set X) : IsCWLowerSemicontinuousOn f S :=
  ⟨hf.1.lowerSemicontinuousOn S, hf.2.lowerSemicontinuousOn S⟩

theorem IsCWLowerSemicontinuousOn.mono {f : X → NonemptyInterval ℝ} {S T : Set X}
    (hf : IsCWLowerSemicontinuousOn f T) (hST : S ⊆ T) : IsCWLowerSemicontinuousOn f S :=
  ⟨hf.1.mono hST, hf.2.mono hST⟩

theorem IsCWLowerSemicontinuous.add {f g : X → NonemptyInterval ℝ}
    (hf : IsCWLowerSemicontinuous f) (hg : IsCWLowerSemicontinuous g) :
    IsCWLowerSemicontinuous (fun u ↦ f u + g u) := by
  simp only [isCWLowerSemicontinuous_def, center_add, width_add]
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsCWLowerSemicontinuousOn.add {f g : X → NonemptyInterval ℝ} {S : Set X}
    (hf : IsCWLowerSemicontinuousOn f S) (hg : IsCWLowerSemicontinuousOn g S) :
    IsCWLowerSemicontinuousOn (fun u ↦ f u + g u) S := by
  simp only [isCWLowerSemicontinuousOn_def, center_add, width_add]
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsCWLowerSemicontinuous.sum {ι : Type*} {s : Finset ι} {f : ι → X → NonemptyInterval ℝ}
    (hf : ∀ i ∈ s, IsCWLowerSemicontinuous (f i)) :
    IsCWLowerSemicontinuous (fun u ↦ ∑ i ∈ s, f i u) := by
  simp only [isCWLowerSemicontinuous_def, center_sum, width_sum]
  exact ⟨lowerSemicontinuous_sum fun i hi ↦ (hf i hi).1,
    lowerSemicontinuous_sum fun i hi ↦ (hf i hi).2⟩

theorem IsCWLowerSemicontinuousOn.sum {ι : Type*} {s : Finset ι} {f : ι → X → NonemptyInterval ℝ}
    {S : Set X} (hf : ∀ i ∈ s, IsCWLowerSemicontinuousOn (f i) S) :
    IsCWLowerSemicontinuousOn (fun u ↦ ∑ i ∈ s, f i u) S := by
  simp only [isCWLowerSemicontinuousOn_def, center_sum, width_sum]
  exact ⟨lowerSemicontinuousOn_sum fun i hi ↦ (hf i hi).1,
    lowerSemicontinuousOn_sum fun i hi ↦ (hf i hi).2⟩

theorem IsCWLowerSemicontinuous.smul_of_nonneg {f : X → NonemptyInterval ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hf : IsCWLowerSemicontinuous f) :
    IsCWLowerSemicontinuous (fun u ↦ α • f u) := by
  simp only [isCWLowerSemicontinuous_def, center_smul, width_smul, abs_of_nonneg hα]
  exact ⟨lowerSemicontinuous_const_mul_of_nonneg hα hf.1,
    lowerSemicontinuous_const_mul_of_nonneg hα hf.2⟩

theorem IsCWLowerSemicontinuousOn.smul_of_nonneg {f : X → NonemptyInterval ℝ} {S : Set X} {α : ℝ}
    (hα : 0 ≤ α) (hf : IsCWLowerSemicontinuousOn f S) :
    IsCWLowerSemicontinuousOn (fun u ↦ α • f u) S := by
  simp only [isCWLowerSemicontinuousOn_def, center_smul, width_smul, abs_of_nonneg hα]
  exact ⟨fun u hu ↦ lowerSemicontinuousWithinAt_const_mul_of_nonneg hα (hf.1 u hu),
    fun u hu ↦ lowerSemicontinuousWithinAt_const_mul_of_nonneg hα (hf.2 u hu)⟩

/-- Every `leCW`-sublevel set `{u : X | leCW (f u) q}` of a center–width lower semicontinuous map
is closed. -/
theorem IsCWLowerSemicontinuous.isClosed_leCW {f : X → NonemptyInterval ℝ}
    (hf : IsCWLowerSemicontinuous f) (q : NonemptyInterval ℝ) :
    IsClosed {u : X | leCW (f u) q} :=
  (hf.1.isClosed_preimage q.center).inter (hf.2.isClosed_preimage q.width)

/-- Continuity of `f : X → NonemptyInterval ℝ` at `u` is equivalent to continuity of its center
and width functions at `u`. -/
theorem continuousAt_iff_center_and_width {f : X → NonemptyInterval ℝ} {u : X} :
    ContinuousAt f u ↔
      ContinuousAt (fun v ↦ (f v).center) u ∧ ContinuousAt (fun v ↦ (f v).width) u :=
  tendsto_iff_center_width

/-- Global continuity of `f : X → NonemptyInterval ℝ` is equivalent to continuity of its center
and width functions. -/
theorem continuous_iff_center_and_width {f : X → NonemptyInterval ℝ} :
    Continuous f ↔ Continuous (fun u ↦ (f u).center) ∧ Continuous (fun u ↦ (f u).width) := by
  simp only [continuous_iff_continuousAt, continuousAt_iff_center_and_width, forall_and]

/-- Global continuity of `f : X → NonemptyInterval ℝ` is equivalent to continuity of its lower
and upper endpoint functions. -/
theorem continuous_iff_endpoints {f : X → NonemptyInterval ℝ} :
    Continuous f ↔ Continuous (fun u ↦ (f u).fst) ∧ Continuous (fun u ↦ (f u).snd) :=
  ⟨fun hf ↦ ⟨continuous_fst.comp hf, continuous_snd.comp hf⟩,
    fun ⟨h1, h2⟩ ↦ continuous_induced_rng.2 (h1.prodMk h2)⟩

theorem Continuous.isCWLowerSemicontinuous {f : X → NonemptyInterval ℝ} (hf : Continuous f) :
    IsCWLowerSemicontinuous f :=
  ⟨(continuous_center.comp hf).lowerSemicontinuous, (continuous_width.comp hf).lowerSemicontinuous⟩

theorem ContinuousOn.isCWLowerSemicontinuousOn {f : X → NonemptyInterval ℝ} {S : Set X}
    (hf : ContinuousOn f S) : IsCWLowerSemicontinuousOn f S :=
  ⟨(continuous_center.comp_continuousOn hf).lowerSemicontinuousOn,
    (continuous_width.comp_continuousOn hf).lowerSemicontinuousOn⟩

end TopologicalSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise equivalence at `u₀ : X` between local Lipschitzness of `f` on a neighborhood of `u₀`
and local Lipschitzness of both endpoint functions `(f ·).fst` and `(f ·).snd`. -/
theorem exists_nhds_lipschitz_iff_endpoints {f : X → NonemptyInterval ℝ} (u₀ : X) :
    (∃ K, ∃ U ∈ 𝓝 u₀, LipschitzOnWith K f U) ↔
      (∃ K₁, ∃ U₁ ∈ 𝓝 u₀, LipschitzOnWith K₁ (fun u ↦ (f u).fst) U₁) ∧
        (∃ K₂, ∃ U₂ ∈ 𝓝 u₀, LipschitzOnWith K₂ (fun u ↦ (f u).snd) U₂) := by
  constructor
  · rintro ⟨K, U, hU, hLip⟩
    refine ⟨⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩,
      ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩⟩
    · rw [Real.dist_eq]
      exact (le_max_left _ _).trans (hLip.dist_le_mul u₁ hu₁ u₂ hu₂)
    · rw [Real.dist_eq]
      exact (le_max_right _ _).trans (hLip.dist_le_mul u₁ hu₁ u₂ hu₂)
  · rintro ⟨⟨K₁, U₁, hU₁, hLip₁⟩, ⟨K₂, U₂, hU₂, hLip₂⟩⟩
    refine ⟨max K₁ K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ max_le ?_ ?_⟩
    · calc |(f u₁).fst - (f u₂).fst|
          ≤ (K₁ : ℝ) * dist u₁ u₂ := by
            simpa only [Real.dist_eq] using hLip₁.dist_le_mul u₁ hu₁.1 u₂ hu₂.1
        _ ≤ (max K₁ K₂ : ℝ≥0) * dist u₁ u₂ := by gcongr; exact le_max_left K₁ K₂
    · calc |(f u₁).snd - (f u₂).snd|
          ≤ (K₂ : ℝ) * dist u₁ u₂ := by
            simpa only [Real.dist_eq] using hLip₂.dist_le_mul u₁ hu₁.2 u₂ hu₂.2
        _ ≤ (max K₁ K₂ : ℝ≥0) * dist u₁ u₂ := by gcongr; exact le_max_right K₁ K₂

/-- Pointwise equivalence at `u₀ : X` between local Lipschitzness of `f` on a neighborhood of `u₀`
and local Lipschitzness of both `(f ·).center` and `(f ·).width`. -/
theorem exists_nhds_lipschitz_iff_center_and_width {f : X → NonemptyInterval ℝ} (u₀ : X) :
    (∃ K, ∃ U ∈ 𝓝 u₀, LipschitzOnWith K f U) ↔
      (∃ K₁, ∃ U₁ ∈ 𝓝 u₀, LipschitzOnWith K₁ (fun u ↦ (f u).center) U₁) ∧
        (∃ K₂, ∃ U₂ ∈ 𝓝 u₀, LipschitzOnWith K₂ (fun u ↦ (f u).width) U₂) := by
  constructor
  · rintro ⟨K, U, hU, hLip⟩
    refine ⟨⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩,
      ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩⟩
    · rw [Real.dist_eq]
      exact (abs_center_sub_le_dist _ _).trans (hLip.dist_le_mul u₁ hu₁ u₂ hu₂)
    · rw [Real.dist_eq]
      exact (abs_width_sub_le_dist _ _).trans (hLip.dist_le_mul u₁ hu₁ u₂ hu₂)
  · rintro ⟨⟨K₁, U₁, hU₁, hLip₁⟩, ⟨K₂, U₂, hU₂, hLip₂⟩⟩
    refine ⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    rw [dist_eq_abs_center_sub_add_abs_width_sub, NNReal.coe_add, add_mul]
    exact add_le_add (by simpa only [Real.dist_eq] using hLip₁.dist_le_mul u₁ hu₁.1 u₂ hu₂.1)
      (by simpa only [Real.dist_eq] using hLip₂.dist_le_mul u₁ hu₁.2 u₂ hu₂.2)

/-- Characterization of `LocallyLipschitz` for interval-valued maps via positive local Lipschitz
constants and the Markov-difference norm `‖markovSub (f u₁) (f u₂)‖`. -/
theorem locallyLipschitz_iff_forall_exists_pos {f : X → NonemptyInterval ℝ} :
    LocallyLipschitz f ↔
      ∀ u₀ : X, ∃ L > (0 : ℝ), ∃ U ∈ 𝓝 u₀,
        ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖markovSub (f u₁) (f u₂)‖ ≤ L * dist u₁ u₂ := by
  constructor
  · intro hf u₀
    obtain ⟨K, U, hU, hLip⟩ := hf u₀
    refine ⟨(K : ℝ) + 1, by positivity, U, hU, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    rw [norm_markovSub]
    exact (hLip.dist_le_mul u₁ hu₁ u₂ hu₂).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  · intro h u₀
    obtain ⟨L, _, U, hU, hbound⟩ := h u₀
    refine ⟨Real.toNNReal L, U, hU, LipschitzOnWith.of_dist_le' fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    simpa only [norm_markovSub] using hbound u₁ hu₁ u₂ hu₂

/-- An interval-valued map is locally Lipschitz if and only if both endpoint functions are locally
Lipschitz. -/
theorem locallyLipschitz_iff_endpoints {f : X → NonemptyInterval ℝ} :
    LocallyLipschitz f ↔
      LocallyLipschitz (fun u ↦ (f u).fst) ∧ LocallyLipschitz (fun u ↦ (f u).snd) := by
  simp only [LocallyLipschitz, exists_nhds_lipschitz_iff_endpoints, forall_and]

/-- An interval-valued map is locally Lipschitz if and only if both its center and width functions
are locally Lipschitz. -/
theorem locallyLipschitz_iff_center_and_width {f : X → NonemptyInterval ℝ} :
    LocallyLipschitz f ↔
      LocallyLipschitz (fun u ↦ (f u).center) ∧ LocallyLipschitz (fun u ↦ (f u).width) := by
  simp only [LocallyLipschitz, exists_nhds_lipschitz_iff_center_and_width, forall_and]

end PseudoMetricSpace

/-! ### Separating non-vacuity witnesses -/

/-- The Ishibuchi–Tanaka center–width ordering `leCW` is not total: the nondegenerate intervals
`[0, 2]` (`center = 1`, `width = 1`) and `[1, 2]` (`center = 3/2`, `width = 1/2`) are
incomparable. -/
theorem not_leCW_total :
    ∃ a b : NonemptyInterval ℝ, ¬ leCW a b ∧ ¬ leCW b a := by
  refine ⟨⟨(0, 2), by norm_num⟩, ⟨(1, 2), by norm_num⟩, ?_, ?_⟩
  · rw [leCW_def, width_def, width_def]; intro h; linarith [h.2]
  · rw [leCW_def, center_def, center_def]; intro h; linarith [h.1]

/-- The componentwise ordering `compLe` and the center–width ordering `leCW` are mutually
independent on nondegenerate compact real intervals: `[0, 2]` and `[1, 2]` satisfy `compLe` but
not `leCW`, while `[1, 2]` and `[0, 4]` satisfy `leCW` but not `compLe`. -/
theorem exists_compLe_not_leCW_and_leCW_not_compLe :
    (∃ a b : NonemptyInterval ℝ, compLe a b ∧ ¬ leCW a b) ∧
      (∃ a b : NonemptyInterval ℝ, leCW a b ∧ ¬ compLe a b) := by
  refine ⟨⟨⟨(0, 2), by norm_num⟩, ⟨(1, 2), by norm_num⟩, ?_, ?_⟩,
    ⟨⟨(1, 2), by norm_num⟩, ⟨(0, 4), by norm_num⟩, ?_, ?_⟩⟩
  · rw [compLe_def]; norm_num
  · rw [leCW_def, width_def, width_def]; intro h; linarith [h.2]
  · rw [leCW_def, center_def, center_def, width_def, width_def]; norm_num
  · rw [compLe_def]; intro h; linarith [h.1]

private lemma lowerSemicontinuous_step_Iic_zero {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    LowerSemicontinuous (fun x : ℝ ↦ if x ≤ 0 then c₁ else c₂) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases h1 : c₁ ≤ y
  · by_cases h2 : c₂ ≤ y
    · convert isClosed_univ (X := ℝ)
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      split_ifs <;> assumption
    · convert isClosed_Iic (a := (0 : ℝ))
      ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      split_ifs with hx <;> [exact iff_of_true h1 hx; exact iff_of_false h2 hx]
  · have h2 : ¬ c₂ ≤ y := fun hy ↦ h1 (hc.trans hy)
    convert isClosed_empty (X := ℝ)
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> assumption

/-- Center–width lower semicontinuity does not imply continuity: the nondegenerate step map
`x ↦ [0, 2]` (`x ≤ 0`), `x ↦ [1, 5]` (`x > 0`) is center–width lower semicontinuous on `ℝ`,
yet is not continuous. -/
theorem exists_isCWLowerSemicontinuous_not_continuous :
    ∃ f : ℝ → NonemptyInterval ℝ, IsCWLowerSemicontinuous f ∧ ¬ Continuous f := by
  classical
  let f : ℝ → NonemptyInterval ℝ :=
    fun x ↦ if x ≤ 0 then ⟨(0, 2), by norm_num⟩ else ⟨(1, 5), by norm_num⟩
  have hcenter : (fun x ↦ (f x).center) = fun x : ℝ ↦ if x ≤ 0 then 1 else 3 := by
    ext x; dsimp [f]; split_ifs <;> norm_num [center_def]
  have hwidth : (fun x ↦ (f x).width) = fun x : ℝ ↦ if x ≤ 0 then 1 else 2 := by
    ext x; dsimp [f]; split_ifs <;> norm_num [width_def]
  refine ⟨f, ?_, ?_⟩
  · rw [isCWLowerSemicontinuous_def, hcenter, hwidth]
    exact ⟨lowerSemicontinuous_step_Iic_zero (by norm_num),
      lowerSemicontinuous_step_Iic_zero (by norm_num)⟩
  · intro hf
    have hop : IsOpen ((fun x : ℝ ↦ if x ≤ 0 then (1 : ℝ) else 3) ⁻¹' Set.Iio 2) :=
      isOpen_Iio.preimage (hcenter ▸ continuous_center.comp hf)
    have hpre : (fun x : ℝ ↦ if x ≤ 0 then (1 : ℝ) else 3) ⁻¹' Set.Iio 2 = Set.Iic 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Iic]
      split_ifs with hx <;> [norm_num [hx]; exact iff_of_false (by norm_num) hx]
    rw [hpre, Metric.isOpen_iff] at hop
    obtain ⟨ε, hε, hball⟩ := hop 0 le_rfl
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    have hle : ε / 2 ≤ 0 := hball hmem
    linarith

end NonemptyInterval
