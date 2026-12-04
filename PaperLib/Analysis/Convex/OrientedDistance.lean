/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Oriented Distance Functions and Quasiconcave Jensen Bounds

This module develops the Hiriart-Urruty oriented distance function
`Metric.orientedDist s x = Metric.infDist x s - Metric.infDist x sᶜ` and its inward signed
counterpart `Metric.inwardSignedDist s x = Metric.infDist x sᶜ - Metric.infDist x s`, together
with finite quasiconcave Jensen inequalities:

1. **Definitions, symmetries, and translation invariance (`Metric`)**:
   `orientedDist`, `inwardSignedDist`, `_def`, `@[simp, grind =]` `_apply`, negation and
   complement identities, and translation invariance under `{a} + s`.
2. **Lipschitz continuity**: unconditional `2`-Lipschitz continuity on pseudometric spaces and
   sharp `1`-Lipschitz continuity on real normed spaces via segment connectedness.
3. **Sign trichotomy and frontier distance**: sharp nonemptiness-guarded characterizations of
   `interior s`, `interior sᶜ`, `frontier s`, and `closure s`, and
   `inwardSignedDist s x = infDist x (frontier s)` for `x ∈ closure s` on real normed spaces.
4. **Convexity and concavity (Hiriart-Urruty / Zaffaroni)**: `Convex.concaveOn_inwardSignedDist`,
   `Convex.convexOn_orientedDist`, and `Convex.quasiconcaveOn_inwardSignedDist`.
5. **Additive-cone / recession monotonicity (Zaffaroni)**: weak, quantitative ball-radius, and
   strict interior monotonicity under `s + K ⊆ s`, plus self-additive `K = s` specializations.
6. **Finite quasiconcave Jensen inequalities (`QuasiconcaveOn`)**: `le_apply_sum_of_le`,
   `inf'_le_apply_sum`, and `lt_apply_sum_of_lt` on `[AddCommMonoid E] [Module ℝ E]`.
7. **Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`**: exact half-plane formula, interior /
   frontier / exterior / concavity witnesses, and sharpness counterexamples dropping convexity or
   `sᶜ.Nonempty`.

## Main declarations

* `Metric.orientedDist`, `Metric.inwardSignedDist`, `Metric.orientedDist_def`,
  `Metric.orientedDist_apply`, `Metric.inwardSignedDist_def`, `Metric.inwardSignedDist_apply`,
  `Metric.orientedDist_eq_neg_inwardSignedDist`, `Metric.inwardSignedDist_eq_neg_orientedDist`,
  `Metric.orientedDist_compl`, `Metric.inwardSignedDist_compl`,
  `Metric.inwardSignedDist_singleton_add`, `Metric.orientedDist_singleton_add`
* `Metric.lipschitzWith_two_orientedDist`, `Metric.lipschitzWith_two_inwardSignedDist`,
  `Metric.continuous_orientedDist`, `Metric.continuous_inwardSignedDist`,
  `Metric.lipschitzWith_one_orientedDist`, `Metric.lipschitzWith_one_inwardSignedDist`
* `Metric.inwardSignedDist_pos_iff_mem_interior`,
  `Metric.inwardSignedDist_lt_zero_iff_mem_interior_compl`,
  `Metric.inwardSignedDist_eq_zero_iff_mem_frontier`,
  `Metric.inwardSignedDist_nonneg_iff_mem_closure`,
  `Metric.inwardSignedDist_neg_iff_notMem_closure`,
  `Metric.orientedDist_lt_zero_iff_mem_interior`,
  `Metric.orientedDist_eq_zero_iff_mem_frontier`,
  `Metric.orientedDist_pos_iff_mem_interior_compl`,
  `Metric.orientedDist_nonpos_iff_mem_closure`,
  `Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure`
* `Convex.concaveOn_inwardSignedDist`, `Convex.convexOn_orientedDist`,
  `Convex.quasiconcaveOn_inwardSignedDist`
* `Metric.inwardSignedDist_le_of_sub_mem`, `Metric.inwardSignedDist_add_le_of_ball_subset`,
  `Metric.inwardSignedDist_lt_of_sub_mem_interior`, `Metric.inwardSignedDist_le_of_sub_mem_self`,
  `Metric.inwardSignedDist_lt_of_sub_mem_interior_self`
* `QuasiconcaveOn.le_apply_sum_of_le`, `QuasiconcaveOn.inf'_le_apply_sum`,
  `QuasiconcaveOn.lt_apply_sum_of_lt`
* `Metric.inwardSignedDist_halfPlane_euclidean2`,
  `Metric.exists_halfPlane_inwardSignedDist_witnesses`,
  `Metric.not_concaveOn_inwardSignedDist_twoPoints`,
  `Metric.exists_inwardSignedDist_sign_counterexample_univ`
-/

@[expose] public section

open Set
open scoped Pointwise

/-! ### 1. Oriented and inward signed distance definitions and basic API -/

namespace Metric

section Definitions

variable {α : Type*} [PseudoMetricSpace α]

/-- The Hiriart-Urruty oriented distance function to a set `s` in a pseudometric space, defined by
`orientedDist s x = infDist x s - infDist x sᶜ`. -/
noncomputable def orientedDist (s : Set α) (x : α) : ℝ :=
  infDist x s - infDist x sᶜ

/-- The inward signed distance function to a set `s` in a pseudometric space, defined by
`inwardSignedDist s x = infDist x sᶜ - infDist x s`. -/
noncomputable def inwardSignedDist (s : Set α) (x : α) : ℝ :=
  infDist x sᶜ - infDist x s

/-- Definitional formula for `Metric.orientedDist`. -/
theorem orientedDist_def (s : Set α) (x : α) :
    orientedDist s x = infDist x s - infDist x sᶜ := rfl

@[simp, grind =]
theorem orientedDist_apply (s : Set α) (x : α) :
    orientedDist s x = infDist x s - infDist x sᶜ := rfl

/-- Definitional formula for `Metric.inwardSignedDist`. -/
theorem inwardSignedDist_def (s : Set α) (x : α) :
    inwardSignedDist s x = infDist x sᶜ - infDist x s := rfl

@[simp, grind =]
theorem inwardSignedDist_apply (s : Set α) (x : α) :
    inwardSignedDist s x = infDist x sᶜ - infDist x s := rfl

/-- `orientedDist` is the negation of `inwardSignedDist`. -/
theorem orientedDist_eq_neg_inwardSignedDist (s : Set α) (x : α) :
    orientedDist s x = -inwardSignedDist s x := by
  simp only [orientedDist_apply, inwardSignedDist_apply, neg_sub]

/-- `inwardSignedDist` is the negation of `orientedDist`. -/
theorem inwardSignedDist_eq_neg_orientedDist (s : Set α) (x : α) :
    inwardSignedDist s x = -orientedDist s x := by
  simp only [inwardSignedDist_apply, orientedDist_apply, neg_sub]

/-- Complementing the set negates `orientedDist`. -/
theorem orientedDist_compl (s : Set α) (x : α) :
    orientedDist sᶜ x = -orientedDist s x := by
  simp only [orientedDist_apply, compl_compl, neg_sub]

/-- Complementing the set negates `inwardSignedDist`. -/
theorem inwardSignedDist_compl (s : Set α) (x : α) :
    inwardSignedDist sᶜ x = -inwardSignedDist s x := by
  simp only [inwardSignedDist_apply, compl_compl, neg_sub]

/-- Shared helper: if `ball z r ⊆ s` with `0 < r` and `sᶜ` nonempty, then
`r ≤ inwardSignedDist s z`. -/
private lemma le_inwardSignedDist_of_ball {s : Set α} (hsc : sᶜ.Nonempty)
    {z : α} {r : ℝ} (hr : 0 < r) (hball : ball z r ⊆ s) :
    r ≤ inwardSignedDist s z := by
  have hzs : infDist z s = 0 := infDist_zero_of_mem (hball (mem_ball_self hr))
  rw [inwardSignedDist_apply, hzs, sub_zero]
  refine (le_infDist hsc).2 fun q hq ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hq (hball (by rwa [mem_ball, dist_comm]))

/-- Shared limit helper: if `A + c * t ≤ B` for all `t ∈ (0, R)` with `0 < c` and `0 < R`, then
`A + c * R ≤ B`. -/
private lemma add_mul_le_of_forall_lt {A B c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (h : ∀ t : ℝ, 0 < t → t < R → A + c * t ≤ B) : A + c * R ≤ B := by
  by_contra hlt
  push Not at hlt
  set δ := A + c * R - B
  have hδ : 0 < δ := by linarith
  set t := max (R / 2) (R - δ / (2 * c))
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
  have ht_lt : t < R := max_lt (half_lt_self hR) (sub_lt_self R (by positivity))
  have hbound := h t ht_pos ht_lt
  have hmul : c * (R - δ / (2 * c)) ≤ c * t := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  have halg : c * (R - δ / (2 * c)) = c * R - δ / 2 := by field_simp [hc.ne']
  linarith

end Definitions

section Translation

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma infDist_singleton_add (a : E) (s : Set E) (x : E) :
    infDist x ({a} + s) = infDist (x - a) s := by
  have hiso : Isometry (fun y : E ↦ a + y) := Isometry.of_dist_eq fun _ _ ↦ dist_add_left _ _ _
  have hmem : {a} + s = (fun y : E ↦ a + y) '' s := by ext z; simp
  rw [hmem, ← infDist_image hiso (x := x - a), add_sub_cancel]

private lemma infDist_singleton_add_compl (a : E) (s : Set E) (x : E) :
    infDist x ({a} + s)ᶜ = infDist (x - a) sᶜ := by
  have hcompl : ({a} + s)ᶜ = {a} + sᶜ := by
    ext z
    simp only [mem_compl_iff, Set.mem_add, mem_singleton_iff, exists_eq_left]
    refine ⟨fun hz ↦ ⟨z - a, fun hm ↦ hz ⟨z - a, hm, add_sub_cancel a z⟩, add_sub_cancel a z⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ ⟨y', hy', hEq⟩
    exact hy (add_left_cancel hEq ▸ hy')
  rw [hcompl, infDist_singleton_add]

/-- Translation invariance of `inwardSignedDist` on a seminormed additive commutative group. -/
theorem inwardSignedDist_singleton_add (a : E) (s : Set E) (x : E) :
    inwardSignedDist ({a} + s) x = inwardSignedDist s (x - a) := by
  simp only [inwardSignedDist_apply, infDist_singleton_add, infDist_singleton_add_compl]

/-- Translation invariance of `orientedDist` on a seminormed additive commutative group. -/
theorem orientedDist_singleton_add (a : E) (s : Set E) (x : E) :
    orientedDist ({a} + s) x = orientedDist s (x - a) := by
  simp only [orientedDist_apply, infDist_singleton_add, infDist_singleton_add_compl]

end Translation

/-! ### 2. Lipschitz continuity and segment-frontier lemma -/

section Lipschitz

variable {α : Type*} [PseudoMetricSpace α]

/-- On any pseudometric space, `orientedDist s` is `2`-Lipschitz. -/
theorem lipschitzWith_two_orientedDist (s : Set α) : LipschitzWith 2 (orientedDist s) := by
  have h : LipschitzWith (1 + 1) (orientedDist s) :=
    (lipschitz_infDist_pt s).sub (lipschitz_infDist_pt sᶜ)
  simpa only [one_add_one_eq_two] using h

/-- On any pseudometric space, `inwardSignedDist s` is `2`-Lipschitz. -/
theorem lipschitzWith_two_inwardSignedDist (s : Set α) :
    LipschitzWith 2 (inwardSignedDist s) := by
  have h : inwardSignedDist s = orientedDist sᶜ := funext fun x ↦ by
    simp only [inwardSignedDist_apply, orientedDist_apply, compl_compl]
  rw [h]
  exact lipschitzWith_two_orientedDist sᶜ

/-- On any pseudometric space, `orientedDist s` is continuous. -/
theorem continuous_orientedDist (s : Set α) : Continuous (orientedDist s) :=
  (lipschitzWith_two_orientedDist s).continuous

/-- On any pseudometric space, `inwardSignedDist s` is continuous. -/
theorem continuous_inwardSignedDist (s : Set α) : Continuous (inwardSignedDist s) :=
  (lipschitzWith_two_inwardSignedDist s).continuous

end Lipschitz

section NormedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a segment connecting `infDist x sᶜ = 0` to `infDist y s = 0`, some point satisfies
`infDist z s = 0` and `infDist z sᶜ = 0`. -/
private lemma exists_mem_Icc_infDist_zero {s : Set E} {x y : E}
    (hx : infDist x sᶜ = 0) (hy : infDist y s = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      infDist ((1 - t) • x + t • y) s = 0 ∧ infDist ((1 - t) • x + t • y) sᶜ = 0 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg : Continuous (orientedDist s ∘ γ) := (continuous_orientedDist s).comp hγ
  have hg0 : 0 ≤ orientedDist s (γ 0) := by
    simp only [γ, orientedDist_apply, sub_zero, one_smul, zero_smul, add_zero, hx, infDist_nonneg]
  have hg1 : orientedDist s (γ 1) ≤ 0 := by
    simp only [γ, orientedDist_apply, sub_self, zero_smul, one_smul, zero_add, hy, zero_sub,
      neg_nonpos, infDist_nonneg]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨hg1, hg0⟩
  have heq : infDist (γ t) s = infDist (γ t) sᶜ := sub_eq_zero.mp hgt
  refine ⟨t, ht, ?_⟩
  by_cases hz : γ t ∈ s
  · have h1 : infDist (γ t) s = 0 := infDist_zero_of_mem hz
    exact ⟨h1, heq.symm.trans h1⟩
  · have h2 : infDist (γ t) sᶜ = 0 := infDist_zero_of_mem hz
    exact ⟨heq.trans h2, h2⟩

/-- On a real normed space, `orientedDist s` is sharply `1`-Lipschitz. -/
theorem lipschitzWith_one_orientedDist (s : Set E) : LipschitzWith 1 (orientedDist s) := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  by_cases hx : x ∈ closure s
  · have hxs : infDist x s = 0 := infDist_zero_of_mem_closure hx
    by_cases hy : y ∈ closure s
    · have hys : infDist y s = 0 := infDist_zero_of_mem_closure hy
      have htri : infDist y sᶜ ≤ infDist x sᶜ + dist y x := infDist_le_infDist_add_dist
      rw [dist_comm] at htri
      simp only [orientedDist_apply, hxs, hys]
      linarith
    · have hysc : infDist y sᶜ = 0 := infDist_zero_of_mem fun h ↦ hy (subset_closure h)
      have h1 : 0 ≤ infDist x sᶜ := infDist_nonneg
      have h2 : 0 ≤ infDist y s := infDist_nonneg
      have h3 : 0 ≤ dist x y := dist_nonneg
      simp only [orientedDist_apply, hxs, hysc]
      linarith
  · have hxsc : infDist x sᶜ = 0 := infDist_zero_of_mem fun h ↦ hx (subset_closure h)
    by_cases hy : y ∈ closure s
    · have hys : infDist y s = 0 := infDist_zero_of_mem_closure hy
      obtain ⟨t, ht, hzs, hzsc⟩ := exists_mem_Icc_infDist_zero hxsc hys
      set z : E := (1 - t) • x + t • y
      have h1 : infDist x s ≤ dist x z := by
        simpa only [hzs, zero_add] using infDist_le_infDist_add_dist (x := x) (y := z) (s := s)
      have h2 : infDist y sᶜ ≤ dist y z := by
        simpa only [hzsc, zero_add] using infDist_le_infDist_add_dist (x := y) (y := z) (s := sᶜ)
      have hxz : dist x z = t * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, show x - z = t • (x - y) by
          simp only [z, sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.1]
      have hyz : dist y z = (1 - t) * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, show y - z = -(1 - t) • (x - y) by
          simp only [z, sub_smul, one_smul, smul_sub, neg_smul]; abel,
          norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      simp only [orientedDist_apply, hxsc, hys]
      linarith
    · have hysc : infDist y sᶜ = 0 := infDist_zero_of_mem fun h ↦ hy (subset_closure h)
      have htri : infDist x s ≤ infDist y s + dist x y := infDist_le_infDist_add_dist
      simp only [orientedDist_apply, hxsc, hysc]
      linarith

/-- On a real normed space, `inwardSignedDist s` is sharply `1`-Lipschitz. -/
theorem lipschitzWith_one_inwardSignedDist (s : Set E) :
    LipschitzWith 1 (inwardSignedDist s) := by
  have h : inwardSignedDist s = orientedDist sᶜ := funext fun x ↦ by
    simp only [inwardSignedDist_apply, orientedDist_apply, compl_compl]
  rw [h]
  exact lipschitzWith_one_orientedDist sᶜ

end NormedLipschitz

/-! ### 3. Sign trichotomy and frontier distance -/

section SignTrichotomy

variable {α : Type*} [PseudoMetricSpace α]

/-- Under `sᶜ.Nonempty`, `inwardSignedDist s x > 0` iff `x ∈ interior s`. -/
theorem inwardSignedDist_pos_iff_mem_interior {s : Set α} (hsc : sᶜ.Nonempty) {x : α} :
    0 < inwardSignedDist s x ↔ x ∈ interior s := by
  rw [inwardSignedDist_apply, sub_pos]
  constructor
  · intro h
    have hnot : x ∉ closure sᶜ :=
      (infDist_pos_iff_notMem_closure hsc).2 (lt_of_le_of_lt infDist_nonneg h)
    rwa [closure_compl, mem_compl_iff, not_not] at hnot
  · intro hx
    rw [infDist_zero_of_mem (interior_subset hx)]
    exact (infDist_pos_iff_notMem_closure hsc).1 (by rwa [closure_compl, mem_compl_iff, not_not])

/-- Under `s.Nonempty`, `inwardSignedDist s x < 0` iff `x ∈ interior sᶜ`. -/
theorem inwardSignedDist_lt_zero_iff_mem_interior_compl {s : Set α} (hs : s.Nonempty) {x : α} :
    inwardSignedDist s x < 0 ↔ x ∈ interior sᶜ := by
  rw [← neg_pos, ← inwardSignedDist_compl]
  exact inwardSignedDist_pos_iff_mem_interior (by simpa only [compl_compl] using hs)

/-- Under `s.Nonempty`, `inwardSignedDist s x < 0` iff `x ∉ closure s`. -/
theorem inwardSignedDist_neg_iff_notMem_closure {s : Set α} (hs : s.Nonempty) {x : α} :
    inwardSignedDist s x < 0 ↔ x ∉ closure s := by
  rw [inwardSignedDist_lt_zero_iff_mem_interior_compl hs, interior_compl, mem_compl_iff]

/-- Under `s.Nonempty`, `0 ≤ inwardSignedDist s x` iff `x ∈ closure s`. -/
theorem inwardSignedDist_nonneg_iff_mem_closure {s : Set α} (hs : s.Nonempty) {x : α} :
    0 ≤ inwardSignedDist s x ↔ x ∈ closure s := by
  rw [← not_lt, inwardSignedDist_neg_iff_notMem_closure hs, not_not]

/-- Under `s.Nonempty` and `sᶜ.Nonempty`, `inwardSignedDist s x = 0` iff `x ∈ frontier s`. -/
theorem inwardSignedDist_eq_zero_iff_mem_frontier {s : Set α} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) {x : α} : inwardSignedDist s x = 0 ↔ x ∈ frontier s := by
  rw [frontier, mem_sdiff, ← inwardSignedDist_nonneg_iff_mem_closure hs,
    ← inwardSignedDist_pos_iff_mem_interior hsc, not_lt, le_antisymm_iff, and_comm]

/-- Under `sᶜ.Nonempty`, `orientedDist s x < 0` iff `x ∈ interior s`. -/
theorem orientedDist_lt_zero_iff_mem_interior {s : Set α} (hsc : sᶜ.Nonempty) {x : α} :
    orientedDist s x < 0 ↔ x ∈ interior s := by
  rw [orientedDist_eq_neg_inwardSignedDist, neg_lt_zero]
  exact inwardSignedDist_pos_iff_mem_interior hsc

/-- Under `s.Nonempty` and `sᶜ.Nonempty`, `orientedDist s x = 0` iff `x ∈ frontier s`. -/
theorem orientedDist_eq_zero_iff_mem_frontier {s : Set α} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) {x : α} : orientedDist s x = 0 ↔ x ∈ frontier s := by
  rw [orientedDist_eq_neg_inwardSignedDist, neg_eq_zero]
  exact inwardSignedDist_eq_zero_iff_mem_frontier hs hsc

/-- Under `s.Nonempty`, `0 < orientedDist s x` iff `x ∈ interior sᶜ`. -/
theorem orientedDist_pos_iff_mem_interior_compl {s : Set α} (hs : s.Nonempty) {x : α} :
    0 < orientedDist s x ↔ x ∈ interior sᶜ := by
  rw [orientedDist_eq_neg_inwardSignedDist, neg_pos]
  exact inwardSignedDist_lt_zero_iff_mem_interior_compl hs

/-- Under `s.Nonempty`, `orientedDist s x ≤ 0` iff `x ∈ closure s`. -/
theorem orientedDist_nonpos_iff_mem_closure {s : Set α} (hs : s.Nonempty) {x : α} :
    orientedDist s x ≤ 0 ↔ x ∈ closure s := by
  rw [orientedDist_eq_neg_inwardSignedDist, neg_nonpos]
  exact inwardSignedDist_nonneg_iff_mem_closure hs

end SignTrichotomy

section FrontierDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed space, for any `x ∈ closure s` with `s` and `sᶜ` nonempty,
`inwardSignedDist s x` equals the distance from `x` to `frontier s`. -/
theorem inwardSignedDist_eq_infDist_frontier_of_mem_closure {s : Set E} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) {x : E} (hx : x ∈ closure s) :
    inwardSignedDist s x = infDist x (frontier s) := by
  have hxs : infDist x s = 0 := infDist_zero_of_mem_closure hx
  rw [inwardSignedDist_apply, hxs, sub_zero]
  have hfr_ne : (frontier s).Nonempty := nonempty_frontier_iff.mpr ⟨hs, nonempty_compl.mp hsc⟩
  refine le_antisymm ?_ ?_
  · rw [← infDist_closure]
    exact infDist_le_infDist_of_subset (fun z hz ↦ by rw [closure_compl]; exact hz.2) hfr_ne
  · refine (le_infDist hsc).2 fun y hy ↦ ?_
    obtain ⟨t, ht, hzs, hzsc⟩ := exists_mem_Icc_infDist_zero (infDist_zero_of_mem hy) hxs
    set z : E := (1 - t) • y + t • x
    have hzfr : z ∈ frontier s :=
      ⟨(mem_closure_iff_infDist_zero hs).2 hzs, by
        have hzc : z ∈ closure sᶜ := (mem_closure_iff_infDist_zero hsc).2 hzsc
        rwa [closure_compl, mem_compl_iff] at hzc⟩
    have hxz : dist x z = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show x - z = (1 - t) • (x - y) by
        simp only [z, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    calc infDist x (frontier s)
        ≤ dist x z := infDist_le_dist_of_mem hzfr
      _ = (1 - t) * dist x y := hxz
      _ ≤ 1 * dist x y := by gcongr; linarith [ht.1]
      _ = dist x y := one_mul _

end FrontierDistance

end Metric

/-! ### 4. Convexity and concavity of oriented distance functions -/

namespace Convex

section Concavity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of `x ↦ infDist x s` for a convex nonempty set `s`. -/
private lemma infDist_convex_le {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.infDist (a • x + b • y) s ≤ a * Metric.infDist x s + b * Metric.infDist y s := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [show a = 1 by linarith]
  suffices h : (Metric.infDist (a • x + b • y) s - b * Metric.infDist y s) / a ≤
      Metric.infDist x s by linarith [(div_le_iff₀ ha').mp h]
  refine (Metric.le_infDist hne).2 fun u hu ↦ (div_le_iff₀ ha').2 ?_
  suffices h' : (Metric.infDist (a • x + b • y) s - a * dist x u) / b ≤ Metric.infDist y s by
    linarith [(div_le_iff₀ hb').mp h']
  refine (Metric.le_infDist hne).2 fun v hv ↦ (div_le_iff₀ hb').2 ?_
  have hdist := Metric.infDist_le_dist_of_mem (x := a • x + b • y) (hs hu hv ha hb hab)
  have hnorm : dist (a • x + b • y) (a • u + b • v) ≤ a * dist x u + b * dist y v := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show a • x + b • y - (a • u + b • v) = a • (x - u) + b • (y - v) by
        simp only [smul_sub]; abel]
    calc ‖a • (x - u) + b • (y - v)‖
        ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * ‖x - u‖ + b * ‖y - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  linarith

/-- For convex nonempty `s`, `ball (a • x + b • y) (a * infDist x sᶜ - b * infDist y s) ⊆ s`. -/
private lemma ball_sub_subset_of_convex {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Metric.ball (a • x + b • y) (a * Metric.infDist x sᶜ - b * Metric.infDist y s) ⊆ s := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set d := w - (a • x + b • y)
  obtain ⟨p, hp, hpy⟩ := (Metric.infDist_lt_iff hne).mp
    (show Metric.infDist y s < (a * Metric.infDist x sᶜ - ‖d‖) / b by rw [lt_div_iff₀ hb]; linarith)
  rw [dist_eq_norm, lt_div_iff₀ hb] at hpy
  set x' : E := x + a⁻¹ • (d + b • (y - p))
  have hx' : x' ∈ Metric.ball x (Metric.infDist x sᶜ) := by
    rw [Metric.mem_ball, dist_eq_norm, show x' - x = a⁻¹ • (d + b • (y - p)) by
      simp only [x', add_sub_cancel_left], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    calc a⁻¹ * ‖d + b • (y - p)‖
        ≤ a⁻¹ * (‖d‖ + ‖b • (y - p)‖) := by gcongr; exact norm_add_le _ _
      _ = a⁻¹ * (‖d‖ + b * ‖y - p‖) := by rw [norm_smul, Real.norm_of_nonneg hb.le]
      _ < a⁻¹ * (a * Metric.infDist x sᶜ) := by gcongr; linarith
      _ = Metric.infDist x sᶜ := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hw_eq : a • x' + b • p = w := by
    calc a • x' + b • p
        = a • x + (d + b • (y - p)) + b • p := by
          simp only [x', smul_add, smul_inv_smul₀ ha.ne']
      _ = w := by simp only [d, smul_sub]; abel
  rw [← hw_eq]
  exact hs (Metric.ball_infDist_compl_subset hx') hp ha.le hb.le hab

/-- For convex `s` with positive interior radii `r₁, r₂`,
`ball (a • x + b • y) (a * r₁ + b * r₂) ⊆ s`. -/
private lemma ball_add_subset_of_convex {s : Set E} (hs : Convex ℝ s)
    {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hr₁ : 0 < Metric.infDist x sᶜ) (hr₂ : 0 < Metric.infDist y sᶜ) :
    Metric.ball (a • x + b • y) (a * Metric.infDist x sᶜ + b * Metric.infDist y sᶜ) ⊆ s := by
  set r₁ := Metric.infDist x sᶜ; set r₂ := Metric.infDist y sᶜ; set R := a * r₁ + b * r₂
  have hR : 0 < R := by positivity
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set d := w - (a • x + b • y)
  set u := (r₁ / R) • d; set v := (r₂ / R) • d
  have hxu : x + u ∈ Metric.ball x r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₁.le hR.le)]
    exact (mul_lt_mul_of_pos_left hw (div_pos hr₁ hR)).trans_eq (div_mul_cancel₀ r₁ hR.ne')
  have hyv : y + v ∈ Metric.ball y r₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₂.le hR.le)]
    exact (mul_lt_mul_of_pos_left hw (div_pos hr₂ hR)).trans_eq (div_mul_cancel₀ r₂ hR.ne')
  have hw_eq : w = a • (x + u) + b • (y + v) := by
    have hcoeff : a * (r₁ / R) + b * (r₂ / R) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_self hR.ne']
    have huv : a • u + b • v = d := by
      simp only [u, v, ← mul_smul, ← add_smul, hcoeff, one_smul]
    calc w = (a • x + b • y) + d := by simp only [d, add_sub_cancel]
      _ = (a • x + b • y) + (a • u + b • v) := by rw [huv]
      _ = a • (x + u) + b • (y + v) := by simp only [smul_add]; abel
  rw [hw_eq]
  exact hs (Metric.ball_infDist_compl_subset hxu) (Metric.ball_infDist_compl_subset hyv)
    ha.le hb.le hab

/-- Mixed concavity bound when `x ∈ closure s` and `y ∉ closure s`. -/
private lemma concave_mixed_case {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsc : sᶜ.Nonempty) {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ∈ closure s) (hy : y ∉ closure s) :
    a * Metric.inwardSignedDist s x + b * Metric.inwardSignedDist s y ≤
      Metric.inwardSignedDist s (a • x + b • y) := by
  have hxs : Metric.infDist x s = 0 := Metric.infDist_zero_of_mem_closure hx
  have hysc : Metric.infDist y sᶜ = 0 := Metric.infDist_zero_of_mem fun h ↦ hy (subset_closure h)
  have hypos : 0 < Metric.infDist y s := (Metric.infDist_pos_iff_notMem_closure hne).1 hy
  set r₁ := Metric.infDist x sᶜ; set r₂ := Metric.infDist y s
  have hLHS : a * Metric.inwardSignedDist s x + b * Metric.inwardSignedDist s y =
      a * r₁ - b * r₂ := by simp only [Metric.inwardSignedDist_apply, hxs, hysc, r₁, r₂]; ring
  rw [hLHS]
  rcases lt_or_ge 0 (a * r₁ - b * r₂) with hpos | hnonpos
  · exact Metric.le_inwardSignedDist_of_ball hsc hpos (ball_sub_subset_of_convex hs hne ha hb hab)
  · have hzc : 0 ≤ Metric.infDist (a • x + b • y) sᶜ := Metric.infDist_nonneg
    suffices hdist : Metric.infDist (a • x + b • y) s + a * r₁ ≤ b * r₂ by
      rw [Metric.inwardSignedDist_apply]; linarith
    rcases (Metric.infDist_nonneg (x := x) (s := sᶜ)).eq_or_lt with hr₁0 | hr₁pos
    · have hconv := infDist_convex_le hs hne (x := x) (y := y) ha.le hb.le hab
      have hr₁' : r₁ = 0 := hr₁0.symm
      rw [hxs, mul_zero, zero_add] at hconv
      rw [hr₁', mul_zero, add_zero]
      exact hconv
    · suffices hdiv : (Metric.infDist (a • x + b • y) s + a * r₁) / b ≤ r₂ by
        linarith [(div_le_iff₀ hb).mp hdiv]
      refine (Metric.le_infDist hne).2 fun p hp ↦ (div_le_iff₀ hb).2 ?_
      have hdist_yp : r₂ ≤ dist y p := Metric.infDist_le_dist_of_mem hp
      have hnorm_pos : 0 < ‖y - p‖ := by rw [← dist_eq_norm]; linarith
      refine Metric.add_mul_le_of_forall_lt ha hr₁pos fun r hr_pos hr_lt ↦ ?_
      set x' : E := x + (r / ‖y - p‖) • (y - p)
      have hx' : x' ∈ Metric.ball x r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr_pos.le hnorm_pos.le),
          div_mul_cancel₀ r hnorm_pos.ne']
        exact hr_lt
      have hq_mem : a • x' + b • p ∈ s :=
        hs (Metric.ball_infDist_compl_subset hx') hp ha.le hb.le hab
      have hsub : a • x + b • y - (a • x' + b • p) = (b - a * r / ‖y - p‖) • (y - p) := by
        have hm : a * (r / ‖y - p‖) = a * r / ‖y - p‖ := by ring
        simp only [x', smul_add, ← mul_smul, hm, sub_smul, smul_sub]; abel
      have hcoeff : 0 ≤ b - a * r / ‖y - p‖ := by
        rw [sub_nonneg, div_le_iff₀ hnorm_pos]; rw [dist_eq_norm] at hdist_yp; nlinarith
      have hdist_q : dist (a • x + b • y) (a • x' + b • p) = b * dist y p - a * r := by
        rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcoeff,
          sub_mul, div_mul_cancel₀ (a * r) hnorm_pos.ne']
      linarith [Metric.infDist_le_dist_of_mem (x := a • x + b • y) hq_mem]

/-- **Hiriart-Urruty / Zaffaroni concavity theorem**: for a convex set `s` in a real normed space
with both `s` and `sᶜ` nonempty, `Metric.inwardSignedDist s` is concave on `Set.univ`. -/
theorem concaveOn_inwardSignedDist {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsc : sᶜ.Nonempty) : ConcaveOn ℝ Set.univ (Metric.inwardSignedDist s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [show a = 1 by linarith]
  by_cases hx : x ∈ closure s
  · by_cases hy : y ∈ closure s
    · have hxs : Metric.infDist x s = 0 := Metric.infDist_zero_of_mem_closure hx
      have hys : Metric.infDist y s = 0 := Metric.infDist_zero_of_mem_closure hy
      have hzs : Metric.infDist (a • x + b • y) s = 0 :=
        Metric.infDist_zero_of_mem_closure (hs.closure hx hy ha hb hab)
      rcases (Metric.infDist_nonneg (x := x) (s := sᶜ)).eq_or_lt with hr₁ | hr₁
      · rcases (Metric.infDist_nonneg (x := y) (s := sᶜ)).eq_or_lt with hr₂ | hr₂
        · simp only [Metric.inwardSignedDist_apply, hxs, hys, hzs, ← hr₁, ← hr₂, sub_self,
            mul_zero, add_zero, sub_zero, Metric.infDist_nonneg]
        · have hrad : 0 < b * Metric.infDist y sᶜ - a * Metric.infDist x s := by
            rw [hxs, mul_zero, sub_zero]; positivity
          have hball := ball_sub_subset_of_convex hs hne (x := y) (y := x) hb' ha' (by linarith)
          rw [add_comm (b • y) (a • x)] at hball
          have hle := Metric.le_inwardSignedDist_of_ball hsc hrad hball
          simp only [Metric.inwardSignedDist_apply, hxs, hys, ← hr₁] at hle ⊢; linarith
      · rcases (Metric.infDist_nonneg (x := y) (s := sᶜ)).eq_or_lt with hr₂ | hr₂
        · have hrad : 0 < a * Metric.infDist x sᶜ - b * Metric.infDist y s := by
            rw [hys, mul_zero, sub_zero]; positivity
          have hle := Metric.le_inwardSignedDist_of_ball hsc hrad
            (ball_sub_subset_of_convex hs hne (x := x) (y := y) ha' hb' hab)
          simp only [Metric.inwardSignedDist_apply, hxs, hys, ← hr₂] at hle ⊢; linarith
        · have hrad : 0 < a * Metric.infDist x sᶜ + b * Metric.infDist y sᶜ := by positivity
          have hle := Metric.le_inwardSignedDist_of_ball hsc hrad
            (ball_add_subset_of_convex hs ha' hb' hab hr₁ hr₂)
          simp only [Metric.inwardSignedDist_apply, hxs, hys] at hle ⊢; linarith
    · exact concave_mixed_case hs hne hsc ha' hb' hab hx hy
  · by_cases hy : y ∈ closure s
    · have hsym := concave_mixed_case hs hne hsc hb' ha' (by linarith) hy hx
      rw [add_comm (b • y) (a • x), add_comm] at hsym; exact hsym
    · have hxsc : Metric.infDist x sᶜ = 0 :=
        Metric.infDist_zero_of_mem fun h ↦ hx (subset_closure h)
      have hysc : Metric.infDist y sᶜ = 0 :=
        Metric.infDist_zero_of_mem fun h ↦ hy (subset_closure h)
      have hconv := infDist_convex_le hs hne (x := x) (y := y) ha hb hab
      have hzc : 0 ≤ Metric.infDist (a • x + b • y) sᶜ := Metric.infDist_nonneg
      simp only [Metric.inwardSignedDist_apply, hxsc, hysc]; linarith

/-- **Hiriart-Urruty convexity theorem**: for a convex set `s` in a real normed space with both
`s` and `sᶜ` nonempty, `Metric.orientedDist s` is convex on `Set.univ`. -/
theorem convexOn_orientedDist {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsc : sᶜ.Nonempty) : ConvexOn ℝ Set.univ (Metric.orientedDist s) := by
  have hneg : ConvexOn ℝ Set.univ (-Metric.inwardSignedDist s) :=
    (hs.concaveOn_inwardSignedDist hne hsc).neg
  have hfun : Metric.orientedDist s = -Metric.inwardSignedDist s :=
    funext fun x ↦ Metric.orientedDist_eq_neg_inwardSignedDist s x
  rwa [hfun]

/-- For a convex set `s` in a real normed space with both `s` and `sᶜ` nonempty,
`Metric.inwardSignedDist s` is quasiconcave on `Set.univ`. -/
theorem quasiconcaveOn_inwardSignedDist {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsc : sᶜ.Nonempty) : QuasiconcaveOn ℝ Set.univ (Metric.inwardSignedDist s) :=
  (hs.concaveOn_inwardSignedDist hne hsc).quasiconcaveOn

end Concavity

end Convex

/-! ### 5. Additive-cone / recession monotonicity (Zaffaroni) -/

namespace Metric

section RecessionMonotonicity

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Zaffaroni weak recession monotonicity**: if `s + K ⊆ s` with `s` and `sᶜ` nonempty and
`y - x ∈ K`, then `inwardSignedDist s x ≤ inwardSignedDist s y`. -/
theorem inwardSignedDist_le_of_sub_mem {s K : Set E} (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    (hadd : s + K ⊆ s) {x y : E} (hyx : y - x ∈ K) :
    inwardSignedDist s x ≤ inwardSignedDist s y := by
  set k := y - x
  have hy_eq : y = x + k := by simp [k]
  have h1 : infDist y s ≤ infDist x s := (le_infDist hs).2 fun p hp ↦
    (infDist_le_dist_of_mem (hadd (Set.add_mem_add hp hyx))).trans_eq (by
      rw [hy_eq, dist_add_right])
  have h2 : infDist x sᶜ ≤ infDist y sᶜ := (le_infDist hsc).2 fun q hq ↦ by
    have hqk : q - k ∈ sᶜ := fun hm ↦
      hq (by simpa only [sub_add_cancel] using hadd (Set.add_mem_add hm hyx))
    refine (infDist_le_dist_of_mem hqk).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, hy_eq]; congr 1; abel
  simp only [inwardSignedDist_apply]
  linarith

/-- Self-additive specialization of `inwardSignedDist_le_of_sub_mem`. -/
theorem inwardSignedDist_le_of_sub_mem_self {s : Set E} (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    (hadd : s + s ⊆ s) {x y : E} (hyx : y - x ∈ s) :
    inwardSignedDist s x ≤ inwardSignedDist s y :=
  inwardSignedDist_le_of_sub_mem hs hsc hadd hyx

end RecessionMonotonicity

section NormedRecessionMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Zaffaroni quantitative ball-increment bound**: if `s + K ⊆ s` with `s` and `sᶜ` nonempty,
`0 < r`, and `ball (y - x) r ⊆ K`, then `inwardSignedDist s x + r ≤ inwardSignedDist s y`. -/
theorem inwardSignedDist_add_le_of_ball_subset {s K : Set E} (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    (hadd : s + K ⊆ s) {x y : E} {r : ℝ} (hr : 0 < r) (hball : ball (y - x) r ⊆ K) :
    inwardSignedDist s x + r ≤ inwardSignedDist s y := by
  set k := y - x
  have hy_eq : y = x + k := by simp [k]
  by_cases hx : x ∈ closure s
  · have hxs : infDist x s = 0 := infDist_zero_of_mem_closure hx
    set d := infDist x sᶜ
    have hR : 0 < d + r := by linarith [infDist_nonneg (x := x) (s := sᶜ)]
    have hball_y : ball y (d + r) ⊆ s := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      set w := z - y
      rcases (infDist_nonneg (x := x) (s := sᶜ)).eq_or_lt with hd0 | hd_pos
      · obtain ⟨x', hx's, hx'd⟩ := Metric.mem_closure_iff.mp hx (r - ‖w‖) (by linarith)
        rw [dist_eq_norm] at hx'd
        have hk_mem : k + w + (x - x') ∈ ball k r := by
          rw [mem_ball, dist_eq_norm, show k + w + (x - x') - k = w + (x - x') by abel]
          linarith [norm_add_le w (x - x')]
        rw [show z = x' + (k + w + (x - x')) by simp only [w, hy_eq]; abel]
        exact hadd (Set.add_mem_add hx's (hball hk_mem))
      · set u := (d / (d + r)) • w; set v := (r / (d + r)) • w
        have hxu : x + u ∈ ball x d := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hd_pos.le hR.le)]
          exact (mul_lt_mul_of_pos_left hz (div_pos hd_pos hR)).trans_eq (div_mul_cancel₀ d hR.ne')
        have hkv : k + v ∈ ball k r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr.le hR.le)]
          exact (mul_lt_mul_of_pos_left hz (div_pos hr hR)).trans_eq (div_mul_cancel₀ r hR.ne')
        have huv : u + v = w := by
          simp only [u, v, ← add_smul, ← add_div, div_self hR.ne', one_smul]
        rw [show z = (x + u) + (k + v) by
          calc z = y + w := by simp only [w, add_sub_cancel]
            _ = (x + k) + (u + v) := by rw [hy_eq, huv]
            _ = (x + u) + (k + v) := by abel]
        exact hadd (Set.add_mem_add (ball_infDist_compl_subset hxu) (hball hkv))
    simpa only [inwardSignedDist_apply, hxs, sub_zero] using
      le_inwardSignedDist_of_ball hsc hR hball_y
  · have hxsc : infDist x sᶜ = 0 := infDist_zero_of_mem fun h ↦ hx (subset_closure h)
    set d := infDist x s
    have hd_pos : 0 < d := (infDist_pos_iff_notMem_closure hs).1 hx
    rcases le_or_gt r d with hrd | hdr
    · have hyc : 0 ≤ infDist y sᶜ := infDist_nonneg
      suffices hdist : infDist y s + r ≤ d by simp only [inwardSignedDist_apply, hxsc]; linarith
      refine (le_infDist hs).2 fun p hp ↦ ?_
      have hdist_xp : d ≤ dist x p := infDist_le_dist_of_mem hp
      have hnorm_pos : 0 < ‖x - p‖ := by rw [← dist_eq_norm]; linarith
      simpa only [one_mul] using
        add_mul_le_of_forall_lt (A := infDist y s) (B := dist x p) one_pos hr
          fun t ht_pos ht_lt ↦ by
          rw [one_mul]
          set v := (t / ‖x - p‖) • (x - p)
          have hkv : k + v ∈ ball k r := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (div_nonneg ht_pos.le hnorm_pos.le),
              div_mul_cancel₀ t hnorm_pos.ne']
            exact ht_lt
          have hsub : y - (p + (k + v)) = (1 - t / ‖x - p‖) • (x - p) := by
            simp only [hy_eq, v, sub_smul, one_smul]; abel
          have hcoeff : 0 ≤ 1 - t / ‖x - p‖ := by
            rw [sub_nonneg, div_le_one hnorm_pos]; rw [dist_eq_norm] at hdist_xp; linarith
          have hdist_q : dist y (p + (k + v)) = dist x p - t := by
            rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcoeff,
              sub_mul, one_mul, div_mul_cancel₀ t hnorm_pos.ne']
          linarith [infDist_le_dist_of_mem (x := y) (hadd (Set.add_mem_add hp (hball hkv)))]
    · have hR : 0 < r - d := by linarith
      have hball_y : ball y (r - d) ⊆ s := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        obtain ⟨p, hp, hxp⟩ := (infDist_lt_iff hs).mp (show infDist x s < r - ‖z - y‖ by
          dsimp only [d] at hz; linarith)
        rw [dist_eq_norm] at hxp
        have hk_mem : k + (z - y) + (x - p) ∈ ball k r := by
          rw [mem_ball, dist_eq_norm, show k + (z - y) + (x - p) - k = (z - y) + (x - p) by abel]
          linarith [norm_add_le (z - y) (x - p)]
        rw [show z = p + (k + (z - y) + (x - p)) by simp only [hy_eq]; abel]
        exact hadd (Set.add_mem_add hp (hball hk_mem))
      have hle := le_inwardSignedDist_of_ball hsc hR hball_y
      simp only [inwardSignedDist_apply, hxsc] at hle ⊢
      linarith

/-- **Zaffaroni strict recession monotonicity**: if `s + K ⊆ s` with `s` and `sᶜ` nonempty and
`y - x ∈ interior K`, then `inwardSignedDist s x < inwardSignedDist s y`. -/
theorem inwardSignedDist_lt_of_sub_mem_interior {s K : Set E} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) (hadd : s + K ⊆ s) {x y : E} (hyx : y - x ∈ interior K) :
    inwardSignedDist s x < inwardSignedDist s y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyx)
  linarith [inwardSignedDist_add_le_of_ball_subset hs hsc hadd hr hball]

/-- Self-additive strict monotonicity: if `s + s ⊆ s` with `s` and `sᶜ` nonempty and
`y - x ∈ interior s`, then `inwardSignedDist s x < inwardSignedDist s y`. -/
theorem inwardSignedDist_lt_of_sub_mem_interior_self {s : Set E} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) (hadd : s + s ⊆ s) {x y : E} (hyx : y - x ∈ interior s) :
    inwardSignedDist s x < inwardSignedDist s y :=
  inwardSignedDist_lt_of_sub_mem_interior hs hsc hadd hyx

end NormedRecessionMonotonicity

end Metric

/-! ### 6. Finite quasiconcave Jensen inequalities -/

namespace QuasiconcaveOn

section FiniteJensen

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Convex combinations in any real module over an `AddCommMonoid` preserve convex sets. -/
private lemma convex_sum_mem {ι : Type*} {s : Set E} (hs : Convex ℝ s)
    {t : Finset ι} {w : ι → ℝ} {p : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    (∑ i ∈ t, w i • p i) ∈ s := by
  classical
  induction t using Finset.induction generalizing w with
  | empty => simp at hw₁
  | insert a t ha ih =>
    rw [Finset.sum_insert ha] at hw₁ ⊢
    have hwa : 0 ≤ w a := hw₀ a (Finset.mem_insert_self a t)
    have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw₀ i (Finset.mem_insert_of_mem hi)
    have hpt : ∀ i ∈ t, p i ∈ s := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    rcases (Finset.sum_nonneg hwt).eq_or_lt with hS0 | hS_pos
    · have hwa1 : w a = 1 := by linarith
      have hzero : ∀ i ∈ t, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hwt).mp hS0.symm
      rw [hwa1, one_smul, Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi], add_zero]
      exact hp a (Finset.mem_insert_self a t)
    · set S := ∑ i ∈ t, w i
      have hmem_t : (∑ i ∈ t, (S⁻¹ * w i) • p i) ∈ s :=
        ih (fun i hi ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hwt i hi))
          (by rw [← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']) hpt
      have hrew : S • (∑ i ∈ t, (S⁻¹ * w i) • p i) = ∑ i ∈ t, w i • p i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_smul, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
      rw [← hrew]
      exact hs (hp a (Finset.mem_insert_self a t)) hmem_t hwa hS_pos.le hw₁

/-- **Finite quasiconcave Jensen inequality (lower bound)**: if `f` is quasiconcave on `s` and
`c ≤ f (p i)` for every `i ∈ t`, then `c ≤ f (∑ i ∈ t, w i • p i)` for any convex combination. -/
theorem le_apply_sum_of_le {ι β : Type*} [LE β] {s : Set E} {f : E → β}
    (hf : QuasiconcaveOn ℝ s f) {t : Finset ι} {w : ι → ℝ} {p : ι → E} {c : β}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) (hc : ∀ i ∈ t, c ≤ f (p i)) :
    c ≤ f (∑ i ∈ t, w i • p i) :=
  (convex_sum_mem (hf c) hw₀ hw₁ fun i hi ↦ ⟨hp i hi, hc i hi⟩).2

/-- **Finite quasiconcave Jensen inequality (minimum form)**: for a nonempty finite convex
combination of points in `s`, `t.inf' ht (fun i ↦ f (p i)) ≤ f (∑ i ∈ t, w i • p i)`. -/
theorem inf'_le_apply_sum {ι β : Type*} [LinearOrder β] {s : Set E} {f : E → β}
    (hf : QuasiconcaveOn ℝ s f) {t : Finset ι} (ht : t.Nonempty) {w : ι → ℝ} {p : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    t.inf' ht (fun i ↦ f (p i)) ≤ f (∑ i ∈ t, w i • p i) :=
  hf.le_apply_sum_of_le hw₀ hw₁ hp fun _ hi ↦ Finset.inf'_le (fun j ↦ f (p j)) hi

/-- **Finite strict quasiconcave Jensen inequality**: if `f` is quasiconcave on `s` with values
in a linear order and `c < f (p i)` for every `i ∈ t`, then `c < f (∑ i ∈ t, w i • p i)`. -/
theorem lt_apply_sum_of_lt {ι β : Type*} [LinearOrder β] {s : Set E} {f : E → β}
    (hf : QuasiconcaveOn ℝ s f) {t : Finset ι} {w : ι → ℝ} {p : ι → E} {c : β}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) (hc : ∀ i ∈ t, c < f (p i)) :
    c < f (∑ i ∈ t, w i • p i) :=
  (convex_sum_mem (hf.convex_gt c) hw₀ hw₁ fun i hi ↦ ⟨hp i hi, hc i hi⟩).2

end FiniteJensen

end QuasiconcaveOn

/-! ### 7. Nontrivial witnesses and sharpness counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

namespace Metric

section Witnesses

private lemma norm_euclidean2_zero_snd (a : ℝ) : ‖!₂[a, (0 : ℝ)]‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- Exact inward signed distance formula for the closed right half-plane
`{z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0}`: it equals the first coordinate `x 0`. -/
theorem inwardSignedDist_halfPlane_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    inwardSignedDist {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} x = x 0 := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
  have hH_ne : H.Nonempty := ⟨!₂[0, 0], by simp [H]⟩
  have hHc_ne : Hᶜ.Nonempty := ⟨!₂[-1, 0], by simp [H]⟩
  by_cases hx : 0 ≤ x 0
  · have hxs : infDist x H = 0 := infDist_zero_of_mem hx
    have hge : x 0 ≤ infDist x Hᶜ := (le_infDist hHc_ne).2 fun y hy ↦ by
      have hy0 : y 0 < 0 := by simpa [H] using hy
      have hc : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← dist_eq_norm] at hc
      linarith
    have hle : infDist x Hᶜ ≤ x 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      let y : EuclideanSpace ℝ (Fin 2) := !₂[-ε, x 1]
      have hy : y ∈ Hᶜ := by
        simp only [H, mem_compl_iff, mem_ofPred_eq, not_le]; change -ε < 0; linarith
      have hxy : x - y = !₂[x 0 + ε, (0 : ℝ)] := by ext i; fin_cases i <;> simp [y]
      calc infDist x Hᶜ ≤ dist x y := infDist_le_dist_of_mem hy
        _ = |x 0 + ε| := by rw [dist_eq_norm, hxy, norm_euclidean2_zero_snd]
        _ = x 0 + ε := abs_of_nonneg (by linarith)
    rw [inwardSignedDist_apply, hxs, sub_zero]
    exact le_antisymm hle hge
  · push Not at hx
    have hxsc : infDist x Hᶜ = 0 := infDist_zero_of_mem (by simpa [H] using hx)
    have hge : -x 0 ≤ infDist x H := (le_infDist hH_ne).2 fun y hy ↦ by
      have hy0 : 0 ≤ y 0 := hy
      have hc : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonpos (by linarith), ← dist_eq_norm] at hc
      linarith
    have hle : infDist x H ≤ -x 0 := by
      let y : EuclideanSpace ℝ (Fin 2) := !₂[0, x 1]
      have hy : y ∈ H := by simp only [H, mem_ofPred_eq]; change (0 : ℝ) ≤ 0; exact le_rfl
      have hxy : x - y = !₂[x 0, (0 : ℝ)] := by ext i; fin_cases i <;> simp [y]
      calc infDist x H ≤ dist x y := infDist_le_dist_of_mem hy
        _ = |x 0| := by rw [dist_eq_norm, hxy, norm_euclidean2_zero_snd]
        _ = -x 0 := abs_of_neg hx
    rw [inwardSignedDist_apply, hxsc, zero_sub]
    linarith

/-- Non-vacuity witnesses for the closed half-plane on `EuclideanSpace ℝ (Fin 2)`: explicit
interior, frontier, and exterior points together with global concavity of `inwardSignedDist`. -/
theorem exists_halfPlane_inwardSignedDist_witnesses :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
    (!₂[(1 : ℝ), 0] ∈ interior H ∧ 0 < inwardSignedDist H !₂[(1 : ℝ), 0]) ∧
    (!₂[(0 : ℝ), 0] ∈ frontier H ∧ inwardSignedDist H !₂[(0 : ℝ), 0] = 0) ∧
    (!₂[(-1 : ℝ), 0] ∈ interior Hᶜ ∧ inwardSignedDist H !₂[(-1 : ℝ), 0] < 0) ∧
    ConcaveOn ℝ Set.univ (inwardSignedDist H) := by
  intro H
  have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ a * x 0 + b * y 0; have hx' : 0 ≤ x 0 := hx; have hy' : 0 ≤ y 0 := hy; positivity
  have hH_ne : H.Nonempty := ⟨!₂[0, 0], by simp [H]⟩
  have hHc_ne : Hᶜ.Nonempty := ⟨!₂[-1, 0], by simp [H]⟩
  have h1 : inwardSignedDist H !₂[(1 : ℝ), 0] = 1 := by
    simpa using inwardSignedDist_halfPlane_euclidean2 !₂[(1 : ℝ), 0]
  have h0 : inwardSignedDist H !₂[(0 : ℝ), 0] = 0 := by
    simpa using inwardSignedDist_halfPlane_euclidean2 !₂[(0 : ℝ), 0]
  have hm1 : inwardSignedDist H !₂[(-1 : ℝ), 0] = -1 := by
    simpa using inwardSignedDist_halfPlane_euclidean2 !₂[(-1 : ℝ), 0]
  exact ⟨⟨(inwardSignedDist_pos_iff_mem_interior hHc_ne).1 (by linarith), by linarith⟩,
    ⟨(inwardSignedDist_eq_zero_iff_mem_frontier hH_ne hHc_ne).1 h0, h0⟩,
    ⟨(inwardSignedDist_lt_zero_iff_mem_interior_compl hH_ne).1 (by linarith), by linarith⟩,
    hH_conv.concaveOn_inwardSignedDist hH_ne hHc_ne⟩

/-- Sharpness counterexample: dropping convexity of `s` breaks concavity of `inwardSignedDist s`. -/
theorem not_concaveOn_inwardSignedDist_twoPoints :
    ¬ ConcaveOn ℝ Set.univ
        (inwardSignedDist ({!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  set p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  set p₂ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
  set s : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₂}
  have hinf_compl_zero : ∀ a : ℝ, infDist !₂[a, (0 : ℝ)] sᶜ = 0 := fun a ↦
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      let q : EuclideanSpace ℝ (Fin 2) := !₂[a, ε]
      have hq : q ∈ sᶜ := by
        simp only [s, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          [have h1 : q 1 = p₀ 1 := congrArg (· 1) h; have h1 : q 1 = p₂ 1 := congrArg (· 1) h] <;>
          (change ε = 0 at h1; linarith)
      have hdist : dist !₂[a, (0 : ℝ)] q = ε := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [q, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos hε]
      exact (infDist_le_dist_of_mem hq).trans_eq (by rw [hdist, zero_add])) infDist_nonneg
  have hp₀ : inwardSignedDist s p₀ = 0 := by
    rw [inwardSignedDist_apply, hinf_compl_zero 0, infDist_zero_of_mem (by simp [s]), sub_self]
  have hp₂ : inwardSignedDist s p₂ = 0 := by
    rw [inwardSignedDist_apply, hinf_compl_zero 2, infDist_zero_of_mem (by simp [s]), sub_self]
  set m : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hm_eq : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂ = m := by
    ext i; fin_cases i <;> simp [p₀, p₂, m]
  have hm_not : m ∈ sᶜ := by
    simp only [s, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : m 0 = p₀ 0 := congrArg (· 0) h; change (1 : ℝ) = 0 at h0; norm_num at h0
    · have h0 : m 0 = p₂ 0 := congrArg (· 0) h; change (1 : ℝ) = 2 at h0; norm_num at h0
  have hm_inf : 1 ≤ infDist m s := (le_infDist ⟨p₀, by simp [s]⟩).2 fun y hy ↦ by
    simp only [s, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [dist_eq_norm, show m - p₀ = !₂[(1 : ℝ), 0] by ext i; fin_cases i <;> simp [m, p₀],
        norm_euclidean2_zero_snd]; norm_num
    · rw [dist_eq_norm, show m - p₂ = !₂[(-1 : ℝ), 0] by
        ext i; fin_cases i <;> simp [m, p₂]; norm_num, norm_euclidean2_zero_snd]; norm_num
  have hm_val : inwardSignedDist s m ≤ -1 := by
    rw [inwardSignedDist_apply, infDist_zero_of_mem hm_not]; linarith
  intro hconc
  have hineq := hconc.2 (mem_univ p₀) (mem_univ p₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, hm_eq, hp₀, hp₂, mul_zero, add_zero] at hineq
  linarith

/-- Sharpness counterexample: dropping `sᶜ.Nonempty` breaks
`0 < inwardSignedDist s x ↔ x ∈ interior s`. -/
theorem exists_inwardSignedDist_sign_counterexample_univ :
    let s : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    ∃ x : EuclideanSpace ℝ (Fin 2),
      x ∈ interior s ∧ ¬ (0 < inwardSignedDist s x) :=
  ⟨0, by simp, by simp [inwardSignedDist_apply, infDist_zero_of_mem (mem_univ _)]⟩

end Witnesses

end Metric
