/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Lower Convex Envelopes, Caffarelli–Cabré Regularity, and ABP Determinant Selection

Finite-dimensional lower convex envelope and Aleksandrov–Bakelman–Pucci (ABP) selection theory
built directly on `Mathlib`, `TauCeti`, and `PaperLib.Analysis.Convex.SemiConcave`:

1. **Zero-extended nonpositive truncation (`TauCeti.negPartExt`)**: global nonpositivity,
   continuity under boundary nonnegativity (`TauCeti.continuous_negPartExt`), and global
   semi-concavity (`TauCeti.isSemiConcaveOn_univ_negPartExt`).
2. **Lower convex envelope on `closedBall x₀ (2 * r)` (`TauCeti.ballLowerConvexEnvelope`)**:
   convexity on the open and closed balls, vanishing on `sphere x₀ (2 * r)`, explicit radial-cone
   lower barrier (`TauCeti.lowerConvexEnvelope_ge_cone`), continuity up to the sphere,
   Carathéodory convex-hull graph representation (`TauCeti.mem_convexHull_graph_negPartExt`),
   contact-set localization, and the Caffarelli–Cabré affine-segment lemma off the contact set
   (`TauCeti.exists_affine_segment_of_lowerConvexEnvelope_lt`).
3. **Caffarelli–Cabré `C¹`/`C^{1,1}` regularity, normal mapping ball inclusions, and ABP
   selection**: `C¹` regularity (`TauCeti.lowerConvexEnvelope_contDiffOn_ball`), `C^{1,1}`
   semi-concavity on concentric balls (`TauCeti.lowerConvexEnvelope_isSemiConcaveOn_ball`,
   `TauCeti.lowerConvexEnvelope_isSemiConcaveOn_closedBall`), supporting-plane contact lemma
   (`TauCeti.exists_mem_contactSet_subgradient_of_forall_sphere`), `M / (3 * r)` and centered
   `a / (2 * r)` normal mapping ball inclusions
   (`TauCeti.ball_div_three_mul_subset_subgradientImage_contactSet`,
   `TauCeti.ball_div_two_mul_subset_subgradientImage_contactSet`), and the Caffarelli–Cabré ABP
   gradient and determinant selection theorem (`TauCeti.exists_mem_contactSet_t2_det_ge`).
4. **Non-vacuity witnesses**: explicit quadratic-bowl witness on arbitrary `[Nontrivial E]`.

## Main declarations

* `TauCeti.negPartExt`, `TauCeti.negPartExt_def`, `TauCeti.negPartExt_of_mem`,
  `TauCeti.negPartExt_of_notMem`, `TauCeti.negPartExt_nonpos`, `TauCeti.negPartExt_le_self`,
  `TauCeti.continuous_negPartExt`, `TauCeti.isSemiConcaveOn_univ_negPartExt`.
* `TauCeti.ballLowerConvexEnvelope`, `TauCeti.lowerConvexEnvelope_def`,
  `TauCeti.lowerConvexEnvelope_eq_zero_of_notMem_ball`, `TauCeti.le_ballLowerConvexEnvelope`,
  `TauCeti.lowerConvexEnvelope_le_negPartExt`, `TauCeti.lowerConvexEnvelope_nonpos`,
  `TauCeti.lowerConvexEnvelope_le_self`, `TauCeti.lowerConvexEnvelope_eq_zero_on_sphere`,
  `TauCeti.lowerConvexEnvelope_convexOn`, `TauCeti.lowerConvexEnvelope_lt_zero_of_lt_zero`,
  `TauCeti.lowerConvexEnvelope_convexOn_closedBall`, `TauCeti.lowerConvexEnvelope_ge_cone`,
  `TauCeti.mem_and_eq_of_lowerConvexEnvelope_eq_negPartExt_of_lt_zero`.
* `TauCeti.lowerConvexEnvelope_continuousOn_ball`,
  `TauCeti.lowerConvexEnvelope_continuousOn_closedBall`,
  `TauCeti.mem_convexHull_graph_negPartExt`,
  `TauCeti.exists_affine_segment_of_lowerConvexEnvelope_lt`.
* `TauCeti.lowerConvexEnvelope_contDiffOn_ball`,
  `TauCeti.lowerConvexEnvelope_isSemiConcaveOn_ball`,
  `TauCeti.lowerConvexEnvelope_isSemiConcaveOn_closedBall`,
  `TauCeti.exists_mem_contactSet_subgradient_of_forall_sphere`,
  `TauCeti.ball_div_three_mul_subset_subgradientImage_contactSet`,
  `TauCeti.ball_div_two_mul_subset_subgradientImage_contactSet`,
  `TauCeti.exists_mem_contactSet_t2_det_ge`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### Zero-extended nonpositive truncation -/

section NegPartExt

variable {α : Type*}

/-- Zero-extended nonpositive truncation of `w` outside `Ω`:
`negPartExt Ω w x = min (w x) 0` for `x ∈ Ω`, and `0` outside `Ω`. -/
def negPartExt (Ω : Set α) (w : α → ℝ) (x : α) : ℝ :=
  have := Classical.propDecidable (x ∈ Ω); if x ∈ Ω then min (w x) 0 else 0

/-- Definitional unfolding of `negPartExt`. -/
theorem negPartExt_def (Ω : Set α) (w : α → ℝ) (x : α) :
    negPartExt Ω w x =
      (have := Classical.propDecidable (x ∈ Ω); if x ∈ Ω then min (w x) 0 else 0) := rfl

@[simp, grind =]
theorem negPartExt_of_mem {Ω : Set α} {w : α → ℝ} {x : α} (hx : x ∈ Ω) :
    negPartExt Ω w x = min (w x) 0 := by simp [negPartExt, hx]

@[simp, grind =]
theorem negPartExt_of_notMem {Ω : Set α} {w : α → ℝ} {x : α} (hx : x ∉ Ω) :
    negPartExt Ω w x = 0 := by simp [negPartExt, hx]

/-- `negPartExt` is globally nonpositive. -/
theorem negPartExt_nonpos (Ω : Set α) (w : α → ℝ) (x : α) : negPartExt Ω w x ≤ 0 := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- On `Ω`, `negPartExt Ω w` lies below `w`. -/
theorem negPartExt_le_self {Ω : Set α} {w : α → ℝ} {x : α} (hx : x ∈ Ω) :
    negPartExt Ω w x ≤ w x := by simp [hx]

/-- If `w` is continuous on `closure Ω` and nonnegative on `frontier Ω` in a metric space, then
`negPartExt Ω w` is globally continuous. -/
theorem continuous_negPartExt {X : Type*} [MetricSpace X] {Ω : Set X} {w : X → ℝ}
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) :
    Continuous (negPartExt Ω w) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hxcl : x ∈ closure Ω
  · by_cases hxint : x ∈ interior Ω
    · have heq : negPartExt Ω w =ᶠ[𝓝 x] fun y ↦ min (w y) 0 :=
        eventually_of_mem (isOpen_interior.mem_nhds hxint) fun y hy ↦
          negPartExt_of_mem (interior_subset hy)
      exact ContinuousAt.congr ((hcont.continuousAt (mem_nhds_iff.2 ⟨interior Ω,
        interior_subset.trans subset_closure, isOpen_interior, hxint⟩)).min
          continuousAt_const) heq.symm
    · have hwx0 : 0 ≤ w x := hfr x ⟨hxcl, hxint⟩
      have hxval : negPartExt Ω w x = 0 := by by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hwx0]
      rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.1 hcont x hxcl ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩; rw [hxval, Real.dist_eq, sub_zero]
      by_cases hyΩ : y ∈ Ω
      · rw [negPartExt_of_mem hyΩ, abs_of_nonpos (min_le_right _ _)]
        have hwy := (abs_lt.1 (Real.dist_eq (w y) (w x) ▸ hclose y (subset_closure hyΩ) hy)).1
        rcases le_total (w y) 0 with hle | hge
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hge]; simpa using hε
      · simpa [negPartExt_of_notMem hyΩ] using hε
  · have heq : negPartExt Ω w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxcl) fun y hy ↦
        negPartExt_of_notMem fun hyΩ ↦ hy (subset_closure hyΩ)
    exact ContinuousAt.congr continuousAt_const heq.symm

end NegPartExt

/-! ### Lower convex envelope and affine segments off the contact set -/

section LowerConvexEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Global semi-concavity of `negPartExt`.** -/
theorem isSemiConcaveOn_univ_negPartExt {Ω : Set E} {w : E → ℝ} {K : ℝ}
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hsemi : IsSemiConcaveOn K Ω w) : IsSemiConcaveOn (max K 0) univ (negPartExt Ω w) := by
  set K' := max K 0; have hK'0 : 0 ≤ K' := le_max_right K 0
  have hsemi' : IsSemiConcaveOn K' Ω w := hsemi.mono (le_max_left K 0)
  intro x _; by_cases hxneg : negPartExt Ω w x < 0
  · have hxΩ : x ∈ Ω := by
      by_contra hnot; rw [negPartExt_of_notMem hnot] at hxneg; exact lt_irrefl 0 hxneg
    have hwx : w x < 0 := by
      rw [negPartExt_of_mem hxΩ] at hxneg
      by_contra hge; rw [min_eq_right (not_lt.1 hge)] at hxneg; exact lt_irrefl 0 hxneg
    have hxval : negPartExt Ω w x = w x := by rw [negPartExt_of_mem hxΩ, min_eq_left hwx.le]
    obtain ⟨p, hp⟩ := hsemi' x hxΩ; refine ⟨p, fun z _ ↦ ?_⟩; rw [hxval]
    by_cases hzΩ : z ∈ Ω
    · exact (negPartExt_le_self hzΩ).trans (hp z hzΩ)
    · rw [negPartExt_of_notMem hzΩ]
      let T : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | x + s • (z - x) ∉ Ω}
      have h1T : (1 : ℝ) ∈ T := ⟨right_mem_Icc.2 zero_le_one, by simpa using hzΩ⟩
      have hTbdd : BddBelow T := ⟨0, fun s hs ↦ hs.1.1⟩
      set t := sInf T
      have ht0 : 0 ≤ t := le_csInf ⟨1, h1T⟩ fun s hs ↦ hs.1.1
      have ht1 : t ≤ 1 := csInf_le hTbdd h1T
      have hseg_mem : ∀ s ∈ Ico (0 : ℝ) t, x + s • (z - x) ∈ Ω := fun s hs ↦ by
        by_contra hsnot
        exact (not_lt_of_ge (csInf_le hTbdd ⟨⟨hs.1, hs.2.le.trans ht1⟩, hsnot⟩)) hs.2
      set b := x + t • (z - x)
      have hb_not_int : b ∉ interior Ω := fun hbi ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hbi
        have hden : 0 < ‖z - x‖ + 1 := by positivity
        obtain ⟨s, hsT, hslt⟩ := exists_lt_of_csInf_lt ⟨1, h1T⟩
          (lt_add_of_pos_right t (div_pos hδ hden))
        have hts : t ≤ s := csInf_le hTbdd hsT
        have hdist : dist (x + s • (z - x)) b < δ := by
          rw [dist_eq_norm, show x + s • (z - x) - b = (s - t) • (z - x) by simp [b]; module,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hts)]
          have hst_lt : s - t < δ / (‖z - x‖ + 1) := by linarith
          calc (s - t) * ‖z - x‖ ≤ (s - t) * (‖z - x‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hts)
            _ < δ := (lt_div_iff₀ hden).1 hst_lt
        exact hsT.2 (interior_subset (hball hdist))
      have ht_pos : 0 < t := ht0.lt_of_ne' fun ht_eq ↦ by
        have hbx : b = x := by simp [b, ← ht_eq]
        rw [hbx] at hb_not_int; linarith [hfr x ⟨subset_closure hxΩ, hb_not_int⟩]
      set u : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
      have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg ht_pos.le
        (sub_nonneg.2 (div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)))
      have hu_lt : ∀ n, u n < t := fun n ↦
        mul_lt_of_lt_one_right ht_pos (sub_lt_self 1 (by positivity))
      have hu_mem : ∀ n, x + u n • (z - x) ∈ Ω := fun n ↦ hseg_mem (u n) ⟨hu_nonneg n, hu_lt n⟩
      have hseq : Tendsto u atTop (𝓝 t) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp; ring_nf
        have h1 := (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
        simpa only [sub_zero, mul_one] using h1
      have hlim_pt : Tendsto (fun n ↦ x + u n • (z - x)) atTop (𝓝 b) :=
        tendsto_const_nhds.add (hseq.smul_const (z - x))
      have hb_cl : b ∈ closure Ω := mem_closure_iff_seq_limit.2 ⟨_, hu_mem, hlim_pt⟩
      have hwb0 : 0 ≤ w b := hfr b ⟨hb_cl, hb_not_int⟩
      have hpar_b : w b ≤ w x + t * ⟪p, z - x⟫ + (K' / 2) * t ^ 2 * ‖z - x‖ ^ 2 := by
        have hlim_w : Tendsto (fun n ↦ w (x + u n • (z - x))) atTop (𝓝 (w b)) :=
          (hcont b hb_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hlim_pt (Eventually.of_forall fun n ↦ subset_closure (hu_mem n)))
        have hlim_rhs : Tendsto (fun n ↦ w x + u n * ⟪p, z - x⟫ +
            (K' / 2) * (u n) ^ 2 * ‖z - x‖ ^ 2) atTop
            (𝓝 (w x + t * ⟪p, z - x⟫ + (K' / 2) * t ^ 2 * ‖z - x‖ ^ 2)) :=
          (tendsto_const_nhds.add (hseq.mul tendsto_const_nhds)).add
            ((tendsto_const_nhds.mul (hseq.pow 2)).mul tendsto_const_nhds)
        refine le_of_tendsto_of_tendsto hlim_w hlim_rhs (Eventually.of_forall fun n ↦ ?_)
        have hpn := hp (x + u n • (z - x)) (hu_mem n)
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (hu_nonneg n), mul_pow] at hpn
        linarith
      have hdiv : 0 ≤ w x / t + ⟪p, z - x⟫ + (K' / 2) * t * ‖z - x‖ ^ 2 := by
        have := div_nonneg (hwb0.trans hpar_b) ht_pos.le
        rwa [show (w x + t * ⟪p, z - x⟫ + (K' / 2) * t ^ 2 * ‖z - x‖ ^ 2) / t =
          w x / t + ⟪p, z - x⟫ + (K' / 2) * t * ‖z - x‖ ^ 2 by field_simp] at this
      have hwt : w x / t ≤ w x := (div_le_iff₀ ht_pos).2 (by nlinarith)
      have hqt : (K' / 2) * t * ‖z - x‖ ^ 2 ≤ (K' / 2) * ‖z - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht1) (sq_nonneg _)
      linarith
  · have hx0 : negPartExt Ω w x = 0 := le_antisymm (negPartExt_nonpos Ω w x) (not_lt.1 hxneg)
    refine ⟨0, fun z _ ↦ ?_⟩; rw [hx0, inner_zero_left, zero_add, zero_add]
    exact (negPartExt_nonpos Ω w z).trans (by positivity)

/-- The *lower convex envelope* `Γ_w` on `ball x₀ (2 * r)`: the supremum of all functions convex on
`ball x₀ (2 * r)` that lie below `negPartExt Ω w` on `ball x₀ (2 * r)`. -/
def ballLowerConvexEnvelope (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) (x : E) : ℝ :=
  sSup {v x | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
    (_ : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y)}

/-- Definitional unfolding of `ballLowerConvexEnvelope`. -/
theorem lowerConvexEnvelope_def (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) (x : E) :
    ballLowerConvexEnvelope Ω x₀ r w x =
      sSup {v x | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
        (_ : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y)} := rfl

/-- Outside `ball x₀ (2 * r)`, `ballLowerConvexEnvelope Ω x₀ r w x = 0` by `Real.sSup` convention.
-/
theorem lowerConvexEnvelope_eq_zero_of_notMem_ball {Ω : Set E} {x₀ x : E} {r : ℝ} {w : E → ℝ}
    (hx : x ∉ ball x₀ (2 * r)) : ballLowerConvexEnvelope Ω x₀ r w x = 0 := by
  classical
  rw [lowerConvexEnvelope_def]
  rcases ({v x | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
      (_ : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y)}).eq_empty_or_nonempty
    with hemp | ⟨a, v₀, hv₀c, hv₀le, rfl⟩
  · rw [hemp, Real.sSup_empty]
  · refine Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
    let v : E → ℝ := fun y ↦ if y ∈ ball x₀ (2 * r) then v₀ y else B + 1
    have hv_conv : ConvexOn ℝ (ball x₀ (2 * r)) v :=
      hv₀c.congr fun y hy ↦ by dsimp only [v]; simp only [hy, ite_true]
    have hv_le : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y := fun y hy ↦ by
      dsimp only [v]; simp only [hy, ite_true]; exact hv₀le y hy
    have hle : v x ≤ B := hB ⟨v, hv_conv, hv_le, rfl⟩
    dsimp only [v] at hle; simp only [hx, ite_false] at hle; linarith

/-- Every convex minorant of `negPartExt Ω w` on `ball x₀ (2 * r)` lies below
`ballLowerConvexEnvelope Ω x₀ r w`. -/
theorem le_ballLowerConvexEnvelope {Ω : Set E} {x₀ x : E} {r : ℝ} {w v : E → ℝ}
    (hx : x ∈ ball x₀ (2 * r)) (hv : ConvexOn ℝ (ball x₀ (2 * r)) v)
    (hle : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y) :
    v x ≤ ballLowerConvexEnvelope Ω x₀ r w x :=
  le_csSup ⟨0, by rintro _ ⟨u, -, hu, rfl⟩; exact (hu x hx).trans (negPartExt_nonpos Ω w x)⟩
    ⟨v, hv, hle, rfl⟩

/-- `ballLowerConvexEnvelope Ω x₀ r w ≤ negPartExt Ω w` on `ball x₀ (2 * r)` when bounded below. -/
theorem lowerConvexEnvelope_le_negPartExt {Ω : Set E} {x₀ x : E} {r : ℝ} {w : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y ∈ ball x₀ (2 * r), -M ≤ negPartExt Ω w y) (hx : x ∈ ball x₀ (2 * r)) :
    ballLowerConvexEnvelope Ω x₀ r w x ≤ negPartExt Ω w x := by
  obtain ⟨M, hM⟩ := hbdd
  refine csSup_le ⟨-M, fun _ ↦ -M, convexOn_const (-M) (convex_ball x₀ (2 * r)), hM, rfl⟩ ?_
  rintro _ ⟨v, -, hv, rfl⟩; exact hv x hx

/-- `ballLowerConvexEnvelope` is globally nonpositive. -/
theorem lowerConvexEnvelope_nonpos (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) (x : E) :
    ballLowerConvexEnvelope Ω x₀ r w x ≤ 0 := by
  by_cases hx : x ∈ ball x₀ (2 * r)
  · refine Real.sSup_nonpos ?_; rintro _ ⟨v, -, hv, rfl⟩
    exact (hv x hx).trans (negPartExt_nonpos Ω w x)
  · rw [lowerConvexEnvelope_eq_zero_of_notMem_ball hx]

/-- On `Ω ∩ ball x₀ (2 * r)`, `ballLowerConvexEnvelope Ω x₀ r w ≤ w` when `w` is bounded below. -/
theorem lowerConvexEnvelope_le_self {Ω : Set E} {x₀ x : E} {r : ℝ} {w : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y ∈ Ω ∩ ball x₀ (2 * r), -M ≤ w y)
    (hxΩ : x ∈ Ω) (hxB : x ∈ ball x₀ (2 * r)) : ballLowerConvexEnvelope Ω x₀ r w x ≤ w x := by
  obtain ⟨M, hM⟩ := hbdd
  refine (lowerConvexEnvelope_le_negPartExt ⟨max M 0, fun y hy ↦ ?_⟩ hxB).trans
    (negPartExt_le_self hxΩ)
  by_cases hyΩ : y ∈ Ω
  · rw [negPartExt_of_mem hyΩ]
    exact le_min ((neg_le_neg (le_max_left M 0)).trans (hM y ⟨hyΩ, hy⟩))
      (neg_nonpos.2 (le_max_right M 0))
  · rw [negPartExt_of_notMem hyΩ]; exact neg_nonpos.2 (le_max_right M 0)

/-- On `sphere x₀ (2 * r)`, `ballLowerConvexEnvelope Ω x₀ r w` evaluates to `0`. -/
theorem lowerConvexEnvelope_eq_zero_on_sphere {Ω : Set E} {x₀ x : E} {r : ℝ} {w : E → ℝ}
    (hx : x ∈ sphere x₀ (2 * r)) : ballLowerConvexEnvelope Ω x₀ r w x = 0 :=
  lowerConvexEnvelope_eq_zero_of_notMem_ball fun hxB ↦ (mem_ball.1 hxB).ne (mem_sphere.1 hx)

/-- `ballLowerConvexEnvelope Ω x₀ r w` is convex on `ball x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_convexOn (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) :
    ConvexOn ℝ (ball x₀ (2 * r)) (ballLowerConvexEnvelope Ω x₀ r w) := by
  classical
  set C := {v : E → ℝ | ConvexOn ℝ (ball x₀ (2 * r)) v ∧
    ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y}
  rcases C.eq_empty_or_nonempty with hemp | ⟨v₀, hv₀c, hv₀le⟩
  · have h0 : ∀ z, ballLowerConvexEnvelope Ω x₀ r w z = 0 := fun z ↦ by
      rw [lowerConvexEnvelope_def]
      have hemp_z : {v z | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
          (_ : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro _ ⟨v, hvc, hvle, -⟩; exact Set.eq_empty_iff_forall_notMem.1 hemp v ⟨hvc, hvle⟩
      rw [hemp_z, Real.sSup_empty]
    exact (convexOn_const (0 : ℝ) (convex_ball x₀ (2 * r))).congr fun z _ ↦ (h0 z).symm
  · refine ⟨convex_ball x₀ (2 * r), fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hz : a • x + b • y ∈ ball x₀ (2 * r) := (convex_ball x₀ (2 * r)) hx hy ha hb hab
    rw [lowerConvexEnvelope_def]
    refine csSup_le ⟨v₀ (a • x + b • y), v₀, hv₀c, hv₀le, rfl⟩ ?_
    rintro _ ⟨v, hv_c, hv_le, rfl⟩
    have hvxy := hv_c.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hvxy
    exact hvxy.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_ballLowerConvexEnvelope hx hv_c hv_le) ha)
      (mul_le_mul_of_nonneg_left (le_ballLowerConvexEnvelope hy hv_c hv_le) hb))

/-- If `w x₁ < 0` for some `x₁ ∈ Ω ∩ ball x₀ (2 * r)`, then `ballLowerConvexEnvelope < 0` on all of
`ball x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_lt_zero_of_lt_zero {Ω : Set E} {x₀ x₁ x : E} {r : ℝ} {w : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y ∈ Ω ∩ ball x₀ (2 * r), -M ≤ w y)
    (hx₁Ω : x₁ ∈ Ω) (hx₁B : x₁ ∈ ball x₀ (2 * r)) (hw : w x₁ < 0) (hx : x ∈ ball x₀ (2 * r)) :
    ballLowerConvexEnvelope Ω x₀ r w x < 0 := by
  have hx₁_lt : ballLowerConvexEnvelope Ω x₀ r w x₁ < 0 :=
    (lowerConvexEnvelope_le_self hbdd hx₁Ω hx₁B).trans_lt hw
  rcases eq_or_ne x x₁ with rfl | hne
  · exact hx₁_lt
  have hnorm_pos : 0 < ‖x - x₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, hball_x⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  set t := δ / (2 * ‖x - x₁‖)
  have ht_pos : 0 < t := div_pos hδ (mul_pos two_pos hnorm_pos)
  set z := x + t • (x - x₁)
  have hzB : z ∈ ball x₀ (2 * r) := hball_x (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖x - x₁‖ = δ / 2 := by simp only [t]; have := hnorm_pos.ne'; field_simp
    linarith)
  have hx_comb : (t / (1 + t)) • x₁ + (1 / (1 + t)) • z = x := by
    simp only [z]
    calc (t / (1 + t)) • x₁ + (1 / (1 + t)) • (x + t • (x - x₁))
        = ((t + 1) / (1 + t)) • x + ((t - t) / (1 + t)) • x₁ := by module
      _ = x := by rw [sub_self, zero_div, zero_smul, add_zero, add_comm t 1,
        div_self (by positivity), one_smul]
  have hc := (lowerConvexEnvelope_convexOn Ω x₀ r w).2 hx₁B hzB
    (by positivity : 0 ≤ t / (1 + t)) (by positivity : 0 ≤ 1 / (1 + t)) (by field_simp; ring)
  rw [hx_comb] at hc; simp only [smul_eq_mul] at hc
  nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < t / (1 + t)) hx₁_lt,
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (1 + t))
      (lowerConvexEnvelope_nonpos Ω x₀ r w z)]

private theorem lowerConvexEnvelope_seg_ball_closedBall {Ω : Set E} {x₀ x y : E} {r a b : ℝ}
    {w : E → ℝ} (hxB : x ∈ ball x₀ (2 * r)) (hy : y ∈ closedBall x₀ (2 * r))
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ballLowerConvexEnvelope Ω x₀ r w (a • x + b • y) ≤ a * ballLowerConvexEnvelope Ω x₀ r w x := by
  classical
  set S := {v (a • x + b • y) | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
    (_ : ∀ u ∈ ball x₀ (2 * r), v u ≤ negPartExt Ω w u)}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · have hemp_x : {v x | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
        (_ : ∀ u ∈ ball x₀ (2 * r), v u ≤ negPartExt Ω w u)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨v, hvc, hvle, _⟩ ↦
        Set.eq_empty_iff_forall_notMem.1 hemp _ ⟨v, hvc, hvle, rfl⟩
    rw [lowerConvexEnvelope_def, lowerConvexEnvelope_def, hemp_x,
      show {v (a • x + b • y) | (v : E → ℝ) (_ : ConvexOn ℝ (ball x₀ (2 * r)) v)
        (_ : ∀ u ∈ ball x₀ (2 * r), v u ≤ negPartExt Ω w u)} = ∅ from hemp,
      Real.sSup_empty, mul_zero]
  · refine csSup_le hne ?_; rintro _ ⟨v, hv_c, hv_le, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hvx_le : v x ≤ ballLowerConvexEnvelope Ω x₀ r w x :=
      le_ballLowerConvexEnvelope hxB hv_c hv_le
    have hlim : Tendsto (fun s : ℝ ↦ (1 - b / s) * v x) (𝓝[<] 1) (𝓝 (a * v x)) := by
      have h1 : Tendsto (fun s : ℝ ↦ (1 - b / s) * v x) (𝓝[<] 1) (𝓝 ((1 - b / 1) * v x)) :=
        ((continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)).mul
          continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      rwa [div_one, show 1 - b = a by linarith] at h1
    obtain ⟨s, hs_lt, hs_Ioo⟩ := ((hlim.eventually (gt_mem_nhds
      (lt_add_of_pos_right (a * v x) hε))).and (Ioo_mem_nhdsLT (show b < 1 by linarith))).exists
    have hs_pos : 0 < s := hb.trans hs_Ioo.1
    have hys : (1 - s) • x + s • y ∈ ball x₀ (2 * r) := by
      rw [mem_ball, dist_eq_norm,
        show (1 - s) • x + s • y - x₀ = (1 - s) • (x - x₀) + s • (y - x₀) by module]
      have h1s : 0 < 1 - s := sub_pos.2 hs_Ioo.2
      calc ‖(1 - s) • (x - x₀) + s • (y - x₀)‖
          ≤ (1 - s) * ‖x - x₀‖ + s * ‖y - x₀‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s.le, Real.norm_of_nonneg hs_pos.le])
        _ < (1 - s) * (2 * r) + s * (2 * r) := by
            nlinarith [mem_ball_iff_norm.1 hxB, mem_closedBall_iff_norm.1 hy]
        _ = 2 * r := by ring
    have hcomb : a • x + b • y = (1 - b / s) • x + (b / s) • ((1 - s) • x + s • y) := by
      have hbs : (b / s) * s = b := div_mul_cancel₀ b hs_pos.ne'
      have hc1 : 1 - b / s + (b / s) * (1 - s) = a := by
        linarith [show 1 - b / s + (b / s) * (1 - s) = 1 - (b / s) * s by ring]
      calc a • x + b • y
          = (1 - b / s + (b / s) * (1 - s)) • x + ((b / s) * s) • y := by rw [hc1, hbs]
        _ = (1 - b / s) • x + (b / s) • ((1 - s) • x + s • y) := by module
    have hbs0 : 0 ≤ b / s := div_nonneg hb.le hs_pos.le
    have hconv_s := hv_c.2 hxB hys (sub_nonneg.2 ((div_le_one hs_pos).2 hs_Ioo.1.le)) hbs0 (by ring)
    rw [← hcomb] at hconv_s; simp only [smul_eq_mul] at hconv_s
    nlinarith [mul_le_mul_of_nonneg_left hvx_le ha.le,
      mul_nonpos_of_nonneg_of_nonpos hbs0 ((hv_le _ hys).trans (negPartExt_nonpos Ω w _))]

/-- `ballLowerConvexEnvelope Ω x₀ r w` is convex on `closedBall x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_convexOn_closedBall (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) :
    ConvexOn ℝ (closedBall x₀ (2 * r)) (ballLowerConvexEnvelope Ω x₀ r w) := by
  refine ⟨convex_closedBall x₀ (2 * r), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  by_cases hxB : x ∈ ball x₀ (2 * r)
  · by_cases hyB : y ∈ ball x₀ (2 * r)
    · exact (lowerConvexEnvelope_convexOn Ω x₀ r w).2 hxB hyB ha hb hab
    · rw [lowerConvexEnvelope_eq_zero_of_notMem_ball hyB, mul_zero, add_zero]
      exact lowerConvexEnvelope_seg_ball_closedBall hxB hy ha_pos hb_pos hab
  · by_cases hyB : y ∈ ball x₀ (2 * r)
    · rw [lowerConvexEnvelope_eq_zero_of_notMem_ball hxB, mul_zero, zero_add, add_comm (a • x)]
      exact lowerConvexEnvelope_seg_ball_closedBall hyB hx hb_pos ha_pos (by linarith)
    · rw [lowerConvexEnvelope_eq_zero_of_notMem_ball hxB,
        lowerConvexEnvelope_eq_zero_of_notMem_ball hyB, mul_zero, mul_zero, add_zero]
      exact lowerConvexEnvelope_nonpos Ω x₀ r w _

/-- Explicit radial-cone lower barrier for `ballLowerConvexEnvelope` up to `sphere x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_ge_cone {Ω : Set E} {x₀ x : E} {r ρ M : ℝ} {w : E → ℝ}
    (hρ : ρ < 2 * r) (hM : 0 ≤ M) (hsupp : Ω ∩ ball x₀ (2 * r) ⊆ closedBall x₀ ρ)
    (hbound : ∀ y ∈ Ω ∩ ball x₀ (2 * r), -M ≤ w y) (hx : x ∈ closedBall x₀ (2 * r)) :
    -(M / (2 * r - ρ)) * (2 * r - ‖x - x₀‖) ≤ ballLowerConvexEnvelope Ω x₀ r w x := by
  by_cases hxB : x ∈ ball x₀ (2 * r)
  · let v : E → ℝ := fun y ↦ max (-M) ((M / (2 * r - ρ)) * (‖y - x₀‖ - 2 * r))
    have hpos : 0 < 2 * r - ρ := sub_pos.2 hρ
    have hcoeff : 0 ≤ M / (2 * r - ρ) := div_nonneg hM hpos.le
    have hv_conv : ConvexOn ℝ (ball x₀ (2 * r)) v := by
      refine (convexOn_const (-M) (convex_ball x₀ (2 * r))).sup ?_
      have hnorm : ConvexOn ℝ (ball x₀ (2 * r)) (fun y ↦ ‖y - x₀‖ - 2 * r) :=
        (((convexOn_univ_norm.translate_left (-x₀)).subset (subset_univ _)
          (convex_ball x₀ (2 * r))).sub
          (concaveOn_const (2 * r) (convex_ball x₀ (2 * r)))).congr fun y _ ↦ by
            simp [sub_eq_add_neg]
      exact (hnorm.smul hcoeff).congr fun y _ ↦ by simp [smul_eq_mul]
    have hv_le : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y := fun y hy ↦ by
      have h2 : (M / (2 * r - ρ)) * (‖y - x₀‖ - 2 * r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff (sub_nonpos.2 (mem_ball_iff_norm.1 hy).le)
      by_cases hyΩ : y ∈ Ω
      · rw [negPartExt_of_mem hyΩ]
        have hyρ : ‖y - x₀‖ ≤ ρ := mem_closedBall_iff_norm.1 (hsupp ⟨hyΩ, hy⟩)
        have hlin : (M / (2 * r - ρ)) * (‖y - x₀‖ - 2 * r) ≤ -M :=
          (mul_le_mul_of_nonneg_left (show ‖y - x₀‖ - 2 * r ≤ ρ - 2 * r by linarith)
            hcoeff).trans_eq (by field_simp [hpos.ne']; ring)
        dsimp only [v]; rw [max_eq_left hlin]; exact le_min (hbound y ⟨hyΩ, hy⟩) (by linarith)
      · rw [negPartExt_of_notMem hyΩ]; exact max_le (by linarith) h2
    calc -(M / (2 * r - ρ)) * (2 * r - ‖x - x₀‖)
        = (M / (2 * r - ρ)) * (‖x - x₀‖ - 2 * r) := by ring
      _ ≤ v x := le_max_right _ _
      _ ≤ ballLowerConvexEnvelope Ω x₀ r w x := le_ballLowerConvexEnvelope hxB hv_conv hv_le
  · have hnorm : ‖x - x₀‖ = 2 * r :=
      le_antisymm (mem_closedBall_iff_norm.1 hx) (not_lt.1 (mem_ball_iff_norm.not.1 hxB))
    rw [hnorm, sub_self, mul_zero, lowerConvexEnvelope_eq_zero_of_notMem_ball hxB]

/-- **Contact-set localization.** -/
theorem mem_and_eq_of_lowerConvexEnvelope_eq_negPartExt_of_lt_zero {Ω : Set E} {x₀ x : E} {r : ℝ}
    {w : E → ℝ} (heq : ballLowerConvexEnvelope Ω x₀ r w x = negPartExt Ω w x)
    (hlt : ballLowerConvexEnvelope Ω x₀ r w x < 0) :
    x ∈ Ω ∧ w x = ballLowerConvexEnvelope Ω x₀ r w x := by
  have hxΩ : x ∈ Ω := by
    by_contra hx; rw [heq, negPartExt_of_notMem hx] at hlt; exact lt_irrefl 0 hlt
  refine ⟨hxΩ, ?_⟩; rw [heq, negPartExt_of_mem hxΩ] at hlt ⊢
  rcases le_total (w x) 0 with hle | hge
  · exact (min_eq_left hle).symm
  · rw [min_eq_right hge] at hlt; exact absurd hlt (lt_irrefl 0)

section FiniteDimEnvelope

variable [FiniteDimensional ℝ E]

/-- `ballLowerConvexEnvelope Ω x₀ r w` is continuous on `ball x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_continuousOn_ball (Ω : Set E) (x₀ : E) (r : ℝ) (w : E → ℝ) :
    ContinuousOn (ballLowerConvexEnvelope Ω x₀ r w) (ball x₀ (2 * r)) :=
  (lowerConvexEnvelope_convexOn Ω x₀ r w).continuousOn isOpen_ball

/-- **Continuity of `ballLowerConvexEnvelope` up to the boundary of `closedBall x₀ (2 * r)`.** -/
theorem lowerConvexEnvelope_continuousOn_closedBall {Ω : Set E} {x₀ : E} {r : ℝ} {w : E → ℝ}
    (hr : 0 < r) (hΩ : closure Ω ⊆ ball x₀ (2 * r)) (hcont : ContinuousOn w (closure Ω)) :
    ContinuousOn (ballLowerConvexEnvelope Ω x₀ r w) (closedBall x₀ (2 * r)) := by
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall x₀ (2 * r)).of_isClosed_subset isClosed_closure
      (hΩ.trans ball_subset_closedBall)
  obtain ⟨ρ, hρlt, hΩρ⟩ : ∃ ρ < 2 * r, closure Ω ⊆ closedBall x₀ ρ := by
    rcases (closure Ω).eq_empty_or_nonempty with hemp | hne
    · exact ⟨r, by linarith, hemp ▸ empty_subset _⟩
    · obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist y x₀, mem_ball.1 (hΩ hy), fun z hz ↦ mem_closedBall.2 (isMaxOn_iff.1 hmax z hz)⟩
  obtain ⟨M, hM0, hwM⟩ : ∃ M ≥ 0, ∀ y ∈ Ω, -M ≤ w y := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right C 0, fun y hy ↦ ?_⟩
    linarith [(abs_le.1 (Real.norm_eq_abs _ ▸ hC y (subset_closure hy))).1, le_max_left C 0]
  intro x hx; by_cases hxB : x ∈ ball x₀ (2 * r)
  · exact ((lowerConvexEnvelope_continuousOn_ball Ω x₀ r w x hxB).continuousAt
      (isOpen_ball.mem_nhds hxB)).continuousWithinAt
  · have hx_norm : ‖x - x₀‖ = 2 * r :=
      le_antisymm (mem_closedBall_iff_norm.1 hx) (not_lt.1 (mem_ball_iff_norm.not.1 hxB))
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hpos : 0 < 2 * r - ρ := sub_pos.2 hρlt
    set L := M / (2 * r - ρ) + 1; have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun y hy hy_dist ↦ ?_⟩
    rw [lowerConvexEnvelope_eq_zero_of_notMem_ball hxB, Real.dist_eq, sub_zero,
      abs_of_nonpos (lowerConvexEnvelope_nonpos _ _ _ _ _), neg_lt]
    have hcone := lowerConvexEnvelope_ge_cone hρlt hM0
      ((inter_subset_left.trans subset_closure).trans hΩρ) (fun z hz ↦ hwM z hz.1) hy
    have htri : 2 * r - ‖y - x₀‖ ≤ ‖y - x‖ := by
      have := norm_sub_norm_le (x - x₀) (y - x₀)
      rw [sub_sub_sub_cancel_right, hx_norm, norm_sub_rev x y] at this; linarith
    have h1 : (M / (2 * r - ρ)) * (2 * r - ‖y - x₀‖) < L * (ε / L) := by
      have hnonneg : 0 ≤ 2 * r - ‖y - x₀‖ := sub_nonneg.2 (mem_closedBall_iff_norm.1 hy)
      calc (M / (2 * r - ρ)) * (2 * r - ‖y - x₀‖)
          ≤ L * (2 * r - ‖y - x₀‖) := mul_le_mul_of_nonneg_right (by simp [L]) hnonneg
        _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_left htri hL.le
        _ < L * (ε / L) := mul_lt_mul_of_pos_left (dist_eq_norm y x ▸ hy_dist) hL
    linarith [mul_div_cancel₀ ε hL.ne']

/-- **Carathéodory convex-hull representation of `ballLowerConvexEnvelope` on `closedBall`.** -/
theorem mem_convexHull_graph_negPartExt {Ω : Set E} {x₀ z₀ : E} {r : ℝ} {w : E → ℝ}
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hz₀ : z₀ ∈ ball x₀ (2 * r)) :
    (z₀, ballLowerConvexEnvelope Ω x₀ r w z₀) ∈
      convexHull ℝ {(y, negPartExt Ω w y) | y ∈ closedBall x₀ (2 * r)} := by
  set G : Set (E × ℝ) := {(y, negPartExt Ω w y) | y ∈ closedBall x₀ (2 * r)}
  have hneg_cont := continuous_negPartExt hcont hfr
  have hG_comp : IsCompact G := by
    change IsCompact ((fun y ↦ (y, negPartExt Ω w y)) '' closedBall x₀ (2 * r))
    exact (isCompact_closedBall x₀ (2 * r)).image (continuous_id.prodMk hneg_cont)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    hneg_cont.continuousOn
  have hbdd : ∃ B : ℝ, ∀ y ∈ ball x₀ (2 * r), -B ≤ negPartExt Ω w y :=
    ⟨M, fun y hy ↦ (abs_le.1 (Real.norm_eq_abs _ ▸ hM y (ball_subset_closedBall hy))).1⟩
  by_contra hnot
  obtain ⟨L, α, hαL, hL_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ G) hG_comp.convexHull.isClosed hnot
  set b : ℝ := L (0, 1)
  have hdecomp : ∀ y : E, ∀ t : ℝ, L (y, t) = L (y, 0) + t * b := fun y t ↦ by
    rw [show (y, t) = (y, 0) + t • ((0 : E), (1 : ℝ)) by ext <;> simp, map_add, map_smul,
      smul_eq_mul]
  have hL_z₀ := hL_gt _ (subset_convexHull ℝ G ⟨z₀, ball_subset_closedBall hz₀, rfl⟩)
  have hle_z₀ := lowerConvexEnvelope_le_negPartExt hbdd hz₀
  rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
  · rw [hdecomp z₀ (ballLowerConvexEnvelope Ω x₀ r w z₀)] at hαL
    rw [hdecomp z₀ (negPartExt Ω w z₀)] at hL_z₀; nlinarith
  · rw [hdecomp z₀ (ballLowerConvexEnvelope Ω x₀ r w z₀), hb_zero, mul_zero] at hαL
    rw [hdecomp z₀ (negPartExt Ω w z₀), hb_zero, mul_zero] at hL_z₀; linarith
  · let v : E → ℝ := fun y ↦ (α - L (y, 0)) / b
    have hv_conv : ConvexOn ℝ (ball x₀ (2 * r)) v := by
      refine ⟨convex_ball x₀ (2 * r), fun x _ y _ c₁ c₂ _ _ hc ↦ ?_⟩
      have hlin : L (c₁ • x + c₂ • y, (0 : ℝ)) = c₁ * L (x, 0) + c₂ * L (y, 0) := by
        rw [show (c₁ • x + c₂ • y, (0 : ℝ)) = c₁ • (x, (0 : ℝ)) + c₂ • (y, (0 : ℝ)) by ext <;> simp,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [v, smul_eq_mul, hlin]
      have hα : α = (c₁ + c₂) * α := by rw [hc, one_mul]
      exact le_of_eq (by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        conv_lhs => rw [hα]
        ring)
    have hv_le : ∀ y ∈ ball x₀ (2 * r), v y ≤ negPartExt Ω w y := fun y hy ↦ by
      have hyG := hL_gt _ (subset_convexHull ℝ G ⟨y, ball_subset_closedBall hy, rfl⟩)
      rw [hdecomp y (negPartExt Ω w y)] at hyG; exact (div_le_iff₀ hb_pos).2 (by linarith)
    have hv_z₀ : ballLowerConvexEnvelope Ω x₀ r w z₀ < v z₀ := by
      rw [hdecomp z₀ (ballLowerConvexEnvelope Ω x₀ r w z₀)] at hαL
      exact (lt_div_iff₀ hb_pos).2 (by linarith)
    exact hv_z₀.not_ge (le_ballLowerConvexEnvelope hz₀ hv_conv hv_le)

/-- Positive finite convex decomposition of `(z₀, ballLowerConvexEnvelope Ω x₀ r w z₀)` indexed by
`Fin n`. -/
private theorem exists_pos_fintype_of_lowerConvexEnvelope {Ω : Set E} {x₀ z₀ : E} {r : ℝ}
    {w : E → ℝ} (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hz₀ : z₀ ∈ ball x₀ (2 * r)) :
    ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ (∀ i, y i ∈ closedBall x₀ (2 * r)) ∧
      ∑ i, θ i • y i = z₀ ∧
      ∑ i, θ i * negPartExt Ω w (y i) = ballLowerConvexEnvelope Ω x₀ r w z₀ := by
  classical
  have hmem := mem_convexHull_graph_negPartExt hcont hfr hz₀
  rw [convexHull_eq] at hmem
  obtain ⟨ι, t, wt, q, hwt0, hwt1, hqG, hcomb⟩ := hmem
  let S : Finset ι := t.filter fun i ↦ 0 < wt i
  have hwt_zero : ∀ i ∈ t, i ∉ S → wt i = 0 := fun i hit hi ↦
    le_antisymm (not_lt.1 fun hpos ↦ hi (Finset.mem_filter.2 ⟨hit, hpos⟩)) (hwt0 i hit)
  have hS_sum : ∑ i ∈ S, wt i = 1 := by
    rw [← hwt1]; exact Finset.sum_subset (Finset.filter_subset _ t) fun i hit hi ↦ hwt_zero i hit hi
  have hS_comb : ∑ i ∈ S, wt i • q i = (z₀, ballLowerConvexEnvelope Ω x₀ r w z₀) := by
    rw [← hcomb, t.centerMass_eq_of_sum_1 q hwt1]
    exact Finset.sum_subset (Finset.filter_subset _ t) fun i hit hi ↦ by
      rw [hwt_zero i hit hi, zero_smul]
  let e : Fin S.card ≃ S := S.equivFin.symm
  choose y hy_cb hy_eq using fun j : Fin S.card ↦ hqG (e j).1 (Finset.filter_subset _ t (e j).2)
  have hcomb' : ∑ j : Fin S.card, wt (e j).1 • q (e j).1 =
      (z₀, ballLowerConvexEnvelope Ω x₀ r w z₀) := by
    rw [← hS_comb, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ (fun s : S ↦ wt s.1 • q s.1) fun _ ↦ rfl
  refine ⟨S.card, fun j ↦ wt (e j).1, y, fun j ↦ (Finset.mem_filter.1 (e j).2).2, ?_, hy_cb,
    ?_, ?_⟩
  · rw [← hS_sum, ← Finset.sum_coe_sort S]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · simpa only [Prod.fst_sum, Prod.smul_fst, ← hy_eq] using congrArg Prod.fst hcomb'
  · simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← hy_eq] using congrArg Prod.snd hcomb'

/-- Uniform lower bounds on `w` and `negPartExt Ω w` on `ball x₀ (2 * r)`, together with the
closed-ball upper bound `ballLowerConvexEnvelope ≤ negPartExt`. -/
private theorem lowerConvexEnvelope_bounds_of_continuousOn {Ω : Set E} {x₀ : E} {r : ℝ} {w : E → ℝ}
    (hΩ : closure Ω ⊆ ball x₀ (2 * r)) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) :
    (∃ B : ℝ, ∀ y ∈ Ω ∩ ball x₀ (2 * r), -B ≤ w y) ∧
    (∃ B : ℝ, ∀ y ∈ ball x₀ (2 * r), -B ≤ negPartExt Ω w y) ∧
    ∀ u ∈ closedBall x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w u ≤ negPartExt Ω w u := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    (continuous_negPartExt hcont hfr).continuousOn
  have hneg : ∃ B : ℝ, ∀ y ∈ ball x₀ (2 * r), -B ≤ negPartExt Ω w y :=
    ⟨M, fun y hy ↦ (abs_le.1 (Real.norm_eq_abs _ ▸ hM y (ball_subset_closedBall hy))).1⟩
  refine ⟨⟨M, fun y hy ↦ ?_⟩, hneg, fun u _ ↦ ?_⟩
  · have := (abs_le.1 (Real.norm_eq_abs _ ▸ hM y (ball_subset_closedBall hy.2))).1
    rw [negPartExt_of_mem hy.1] at this; exact this.trans (min_le_left _ _)
  · by_cases huB : u ∈ ball x₀ (2 * r)
    · exact lowerConvexEnvelope_le_negPartExt hneg huB
    · rw [lowerConvexEnvelope_eq_zero_of_notMem_ball huB,
        negPartExt_of_notMem fun huΩ ↦ huB (hΩ (subset_closure huΩ))]

/-- **Caffarelli–Cabré affine-segment lemma off the contact set.** -/
theorem exists_affine_segment_of_lowerConvexEnvelope_lt {Ω : Set E} {x₀ z₀ : E} {r : ℝ}
    {w : E → ℝ} (hr : 0 < r) (hΩ : closure Ω ⊆ ball x₀ (2 * r)) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) (hz₀ : z₀ ∈ ball x₀ (2 * r))
    (hlt : ballLowerConvexEnvelope Ω x₀ r w z₀ < negPartExt Ω w z₀) :
    ∃ v ≠ (0 : E), ∃ ε > (0 : ℝ), ∃ c : ℝ,
      (∀ t ∈ Ioo (-ε) ε, z₀ + t • v ∈ ball x₀ (2 * r)) ∧
      ∀ t ∈ Ioo (-ε) ε,
        ballLowerConvexEnvelope Ω x₀ r w (z₀ + t • v) =
          ballLowerConvexEnvelope Ω x₀ r w z₀ + t * c := by
  let Γ := ballLowerConvexEnvelope Ω x₀ r w
  obtain ⟨-, -, hΓ_le_cball⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ hcont hfr
  obtain ⟨n, θ, y, hθ_pos, hθ_sum, hy_ball, hz₀_eq, hΓ_eq⟩ :=
    exists_pos_fintype_of_lowerConvexEnvelope hcont hfr hz₀
  obtain ⟨i₁, hi₁⟩ : ∃ i, y i ≠ z₀ := by
    by_contra hall; push Not at hall
    have : ∑ i, θ i * negPartExt Ω w (y i) = negPartExt Ω w z₀ := by
      simp_rw [hall, ← Finset.sum_mul, hθ_sum, one_mul]
    linarith [show Γ z₀ < negPartExt Ω w z₀ from hlt]
  have hθ1_lt : θ i₁ < 1 := by
    by_contra hge; push Not at hge
    have hother : ∀ i ≠ i₁, θ i = 0 := fun i hi ↦ by
      have hsub : θ i₁ + θ i ≤ ∑ j, θ j := by
        simpa [Finset.sum_pair hi.symm] using
          Finset.sum_le_sum_of_subset_of_nonneg (s := {i₁, i}) (Finset.subset_univ _)
            fun j _ _ ↦ (hθ_pos j).le
      linarith [hθ_pos i]
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₁ := by
      by_contra hall; push Not at hall
      have hsum1 : ∑ j, θ j = θ i₁ :=
        Finset.sum_eq_single i₁ (fun j _ hj ↦ absurd (hall j) hj) (by simp)
      have hy_sum : ∑ j, θ j • y j = θ i₁ • y i₁ :=
        Finset.sum_eq_single i₁ (fun j _ hj ↦ absurd (hall j) hj) (by simp)
      rw [hsum1] at hθ_sum; rw [hy_sum, hθ_sum, one_smul] at hz₀_eq; exact hi₁ hz₀_eq
    linarith [hother j hj, hθ_pos j]
  let v : E := y i₁ - z₀; have hv_ne : v ≠ 0 := sub_ne_zero.2 hi₁
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  have h1θ_pos : 0 < 1 - θ i₁ := sub_pos.2 hθ1_lt
  have hrad_pos : 0 < 2 * r - dist z₀ x₀ := sub_pos.2 (mem_ball.1 hz₀)
  let ε : ℝ := min (min (θ i₁ / 2) ((1 - θ i₁) / 2)) ((2 * r - dist z₀ x₀) / (2 * ‖v‖))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos (hθ_pos i₁)) (half_pos h1θ_pos)) (by positivity)
  have hball_seg : ∀ t ∈ Ioo (-ε) ε, z₀ + t • v ∈ ball x₀ (2 * r) := fun t ht ↦ by
    have ht_abs : |t| < (2 * r - dist z₀ x₀) / (2 * ‖v‖) :=
      (abs_lt.2 ht).trans_le (min_le_right _ _)
    have htv : ‖t • v‖ < (2 * r - dist z₀ x₀) / 2 := by
      rw [norm_smul, Real.norm_eq_abs]; linarith [(lt_div_iff₀ (mul_pos two_pos hv_pos)).1 ht_abs]
    rw [mem_ball, dist_eq_norm, show z₀ + t • v - x₀ = (z₀ - x₀) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by rw [← dist_eq_norm]; linarith)
  have hΓ_conv_ball := lowerConvexEnvelope_convexOn Ω x₀ r w
  have hΓ_conv_cball := lowerConvexEnvelope_convexOn_closedBall Ω x₀ r w
  have hΓ_cont_cball := lowerConvexEnvelope_continuousOn_closedBall hr hΩ hcont
  obtain ⟨p, hp_ball⟩ := hΓ_conv_ball.exists_forall_add_inner_le isOpen_ball hz₀
  have hp_cball : ∀ u ∈ closedBall x₀ (2 * r), Γ z₀ + ⟪u - z₀, p⟫ ≤ Γ u := by
    rw [← closure_ball x₀ (by positivity : (2 * r) ≠ 0)]
    refine le_on_closure hp_ball (continuousOn_const.add
      ((continuous_id.sub continuous_const).inner continuous_const).continuousOn) ?_
    rwa [closure_ball x₀ (by positivity : (2 * r) ≠ 0)]
  have hy_supp : ∀ i, negPartExt Ω w (y i) = Γ z₀ + ⟪y i - z₀, p⟫ := by
    have hle_each : ∀ i, Γ z₀ + ⟪y i - z₀, p⟫ ≤ negPartExt Ω w (y i) :=
      fun i ↦ (hp_cball _ (hy_ball i)).trans (hΓ_le_cball _ (hy_ball i))
    have hsum_supp : ∑ i, θ i * (Γ z₀ + ⟪y i - z₀, p⟫) = Γ z₀ := by
      have h0 : ∑ i, θ i • (y i - z₀) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, hz₀_eq, ← Finset.sum_smul, hθ_sum, one_smul,
          sub_self]
      have hin : ∑ i, θ i * ⟪y i - z₀, p⟫ = 0 := by
        calc ∑ i, θ i * ⟪y i - z₀, p⟫ = ∑ i, ⟪θ i • (y i - z₀), p⟫ :=
              Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
          _ = ⟪∑ i, θ i • (y i - z₀), p⟫ := (sum_inner Finset.univ _ p).symm
          _ = 0 := by rw [h0, inner_zero_left]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul, hin, add_zero]
    intro i; by_contra hne
    have hlt_sum : ∑ j, θ j * (Γ z₀ + ⟪y j - z₀, p⟫) < ∑ j, θ j * negPartExt Ω w (y j) :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hle_each j) (hθ_pos j).le)
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left ((hle_each i).lt_of_ne (Ne.symm hne))
          (hθ_pos i)⟩
    linarith
  have hs_ne : 1 - θ i₁ ≠ 0 := h1θ_pos.ne'
  let s := (1 - θ i₁)⁻¹; have hs_pos : 0 < s := inv_pos.2 h1θ_pos
  have hs_mul : (1 - θ i₁) * s = 1 := mul_inv_cancel₀ hs_ne
  let w_rest : E := ∑ j ∈ Finset.univ.erase i₁, (s * θ j) • y j
  have hsum_θ_erase : ∑ j ∈ Finset.univ.erase i₁, θ j = 1 - θ i₁ := by
    linarith [Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₁)]
  have hweights0 : ∀ j ∈ Finset.univ.erase i₁, 0 ≤ s * θ j :=
    fun j _ ↦ mul_nonneg hs_pos.le (hθ_pos j).le
  have hweights1 : ∑ j ∈ Finset.univ.erase i₁, s * θ j = 1 := by
    rw [← Finset.mul_sum, hsum_θ_erase, mul_comm, hs_mul]
  have hw_rest_ball : w_rest ∈ closedBall x₀ (2 * r) :=
    (convex_closedBall x₀ (2 * r)).sum_mem hweights0 hweights1 fun j _ ↦ hy_ball j
  have hw_rest_eq : (1 - θ i₁) • w_rest + θ i₁ • y i₁ = z₀ := by
    have hsmul : (1 - θ i₁) • w_rest = ∑ j ∈ Finset.univ.erase i₁, θ j • y j := by
      simp only [w_rest, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← mul_assoc, hs_mul, one_mul]
    rw [hsmul, add_comm,
      Finset.add_sum_erase Finset.univ (fun j ↦ θ j • y j) (Finset.mem_univ i₁), hz₀_eq]
  have hΓ_w_rest : Γ w_rest ≤ Γ z₀ - s * θ i₁ * ⟪v, p⟫ := by
    have hconv_sum : Γ w_rest ≤ ∑ j ∈ Finset.univ.erase i₁, (s * θ j) * Γ (y j) :=
      hΓ_conv_cball.map_sum_le hweights0 hweights1 fun j _ ↦ hy_ball j
    have hle_neg : ∑ j ∈ Finset.univ.erase i₁, (s * θ j) * Γ (y j) ≤
        ∑ j ∈ Finset.univ.erase i₁, (s * θ j) * negPartExt Ω w (y j) :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΓ_le_cball _ (hy_ball j)) (hweights0 j hj)
    have hval : ∑ j ∈ Finset.univ.erase i₁, (s * θ j) * negPartExt Ω w (y j) =
        Γ z₀ - s * θ i₁ * ⟪v, p⟫ := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ θ j * negPartExt Ω w (y j))
        (Finset.mem_univ i₁)
      rw [hΓ_eq, hy_supp i₁] at h1
      have h2 : ∑ j ∈ Finset.univ.erase i₁, θ j * negPartExt Ω w (y j) =
          (1 - θ i₁) * Γ z₀ - θ i₁ * ⟪v, p⟫ := by dsimp only [v]; linarith
      simp_rw [mul_assoc, ← Finset.mul_sum, h2]; dsimp only [s]; field_simp
    exact hconv_sum.trans (hle_neg.trans_eq hval)
  refine ⟨v, hv_ne, ε, hε_pos, ⟪v, p⟫, hball_seg, fun t ht ↦ le_antisymm ?_ ?_⟩
  · let u := (1 - θ i₁) * t
    have ht_abs1 : |t| < θ i₁ / 2 :=
      (abs_lt.2 ht).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht_abs2 : |t| < (1 - θ i₁) / 2 :=
      (abs_lt.2 ht).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hu_abs1 : |u| ≤ |t| := by
      dsimp only [u]; rw [abs_mul, abs_of_pos h1θ_pos]
      exact mul_le_of_le_one_left (abs_nonneg t) (by linarith [hθ_pos i₁])
    have ha_nonneg : 0 ≤ 1 - θ i₁ - u := by linarith [(abs_lt.1 (hu_abs1.trans_lt ht_abs2)).2]
    have hb_nonneg : 0 ≤ θ i₁ + u := by
      linarith [(abs_lt.1 (hu_abs1.trans_lt ht_abs1)).1, hθ_pos i₁]
    have hpt : (1 - θ i₁ - u) • w_rest + (θ i₁ + u) • y i₁ = z₀ + t • v := by
      have hw : w_rest = z₀ - (s * θ i₁) • v := by
        have hw_eq' : (1 - θ i₁) • w_rest = z₀ - θ i₁ • y i₁ := eq_sub_of_add_eq hw_rest_eq
        have hstep : (1 - θ i₁) • (w_rest - z₀) = -(θ i₁ • v) := by
          simp only [v, smul_sub, hw_eq']; module
        have hsub : w_rest - z₀ = -(s * θ i₁) • v := by
          calc w_rest - z₀ = s • ((1 - θ i₁) • (w_rest - z₀)) := (inv_smul_smul₀ hs_ne _).symm
            _ = -(s * θ i₁) • v := by rw [hstep, smul_neg, smul_smul, neg_smul]
        rw [← sub_add_cancel w_rest z₀, hsub, neg_smul]; abel
      have hy1 : y i₁ = z₀ + v := by simp [v]
      rw [hw, hy1]
      have hcoef : -((1 - θ i₁ - u) * (s * θ i₁)) + (θ i₁ + u) = t := by
        dsimp only [u, s]; field_simp; ring
      calc (1 - θ i₁ - u) • (z₀ - (s * θ i₁) • v) + (θ i₁ + u) • (z₀ + v)
          = ((1 - θ i₁ - u) + (θ i₁ + u)) • z₀ +
              (-((1 - θ i₁ - u) * (s * θ i₁)) + (θ i₁ + u)) • v := by module
        _ = z₀ + t • v := by rw [show (1 - θ i₁ - u) + (θ i₁ + u) = 1 by ring, one_smul, hcoef]
    have hconv_t := hΓ_conv_cball.2 hw_rest_ball (hy_ball i₁) ha_nonneg hb_nonneg (by ring)
    rw [hpt] at hconv_t; simp only [smul_eq_mul] at hconv_t
    have hy1_le : Γ (y i₁) ≤ Γ z₀ + ⟪v, p⟫ := (hΓ_le_cball _ (hy_ball i₁)).trans_eq (hy_supp i₁)
    have h1 := mul_le_mul_of_nonneg_left hΓ_w_rest ha_nonneg
    have h2 := mul_le_mul_of_nonneg_left hy1_le hb_nonneg
    have halg : (1 - θ i₁ - u) * (Γ z₀ - s * θ i₁ * ⟪v, p⟫) +
        (θ i₁ + u) * (Γ z₀ + ⟪v, p⟫) = Γ z₀ + t * ⟪v, p⟫ := by dsimp only [u, s]; field_simp; ring
    exact hconv_t.trans ((add_le_add h1 h2).trans_eq halg)
  · have hlo := hp_ball (z₀ + t • v) (hball_seg t ht)
    rw [add_sub_cancel_left, real_inner_smul_left] at hlo
    exact hlo

omit [FiniteDimensional ℝ E] in
/-- Vanishing of `ballLowerConvexEnvelope` on `ball x₀ (2 * r)` when `w ≥ 0` on `Ω`. -/
private theorem lowerConvexEnvelope_eq_zero_of_nonneg {Ω : Set E} {x₀ : E} {r : ℝ} {w : E → ℝ}
    (hnonneg : ∀ y ∈ Ω, 0 ≤ w y) {x : E} (hx : x ∈ ball x₀ (2 * r)) :
    ballLowerConvexEnvelope Ω x₀ r w x = 0 := by
  have hneg0 : ∀ y, negPartExt Ω w y = 0 := fun y ↦ by
    by_cases hy : y ∈ Ω <;> simp [hy, hnonneg]
  exact le_antisymm (lowerConvexEnvelope_nonpos Ω x₀ r w x)
    (le_ballLowerConvexEnvelope hx (convexOn_const 0 (convex_ball x₀ (2 * r)))
      fun y _ ↦ by simp [hneg0 y])

/-! ### Caffarelli–Cabré regularity, normal mapping inclusions, and ABP selection -/

/-- **`C¹` regularity of `ballLowerConvexEnvelope` on `ball x₀ (2 * r)`.**
If `closure Ω ⊆ ball x₀ (2 * r)`, `w` is continuous on `closure Ω` with `0 ≤ w` on
`frontier Ω`, and `w` is `K`-semi-concave on `Ω`, then `ballLowerConvexEnvelope Ω x₀ r w` is `C¹`
(`ContDiffOn ℝ 1`) on `ball x₀ (2 * r)`. -/
theorem lowerConvexEnvelope_contDiffOn_ball {Ω : Set E} {x₀ : E} {r K : ℝ} {w : E → ℝ}
    (hΩ : closure Ω ⊆ ball x₀ (2 * r)) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) (hsemi : IsSemiConcaveOn K Ω w) :
    ContDiffOn ℝ 1 (ballLowerConvexEnvelope Ω x₀ r w) (ball x₀ (2 * r)) := by
  let Γ := ballLowerConvexEnvelope Ω x₀ r w
  have hΓ_conv := lowerConvexEnvelope_convexOn Ω x₀ r w
  refine contDiffOn_one_of_convexOn_of_differentiableOn isOpen_ball isOpen_ball
    subset_rfl hΓ_conv ?_
  by_cases hex : ∃ x₁ ∈ Ω, w x₁ < 0
  · obtain ⟨x₁, hx₁Ω, hwx₁⟩ := hex
    obtain ⟨hbdd_w, -, hΓ_le_cball⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ hcont hfr
    have hsemi_neg := isSemiConcaveOn_univ_negPartExt hcont hfr hsemi
    intro z hz
    have hΓz_lt : Γ z < 0 := lowerConvexEnvelope_lt_zero_of_lt_zero hbdd_w hx₁Ω
      (hΩ (subset_closure hx₁Ω)) hwx₁ hz
    obtain ⟨n, θ, y, hθ_pos, hθ_sum, hy_ball, hz_eq, hΓ_eq⟩ :=
      exists_pos_fintype_of_lowerConvexEnvelope hcont hfr hz
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, negPartExt Ω w (y i₀) < 0 := by
      by_contra hall; push Not at hall
      have : 0 ≤ ∑ i, θ i * negPartExt Ω w (y i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_pos i).le (hall i)
      linarith
    have hy0_Ω : y i₀ ∈ Ω := by
      by_contra hnot; rw [negPartExt_of_notMem hnot] at hi₀; exact lt_irrefl 0 hi₀
    have hy0_ball : y i₀ ∈ ball x₀ (2 * r) := hΩ (subset_closure hy0_Ω)
    obtain ⟨δ₀, hδ₀, hy0_sub⟩ := Metric.isOpen_iff.1 isOpen_ball (y i₀) hy0_ball
    obtain ⟨p₀, hp₀⟩ := hsemi_neg (y i₀) (mem_univ _)
    have hΓ_cball := lowerConvexEnvelope_convexOn_closedBall Ω x₀ r w
    classical
    have hpar : ∀ᶠ u in 𝓝 z,
        Γ u ≤ Γ z + ⟪p₀, u - z⟫ + ((max K 0 / θ i₀) / 2) * ‖u - z‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hz,
        Metric.ball_mem_nhds z (mul_pos (hθ_pos i₀) hδ₀)] with u _ hu_dist
      set h := u - z
      have hshift_ball : y i₀ + (θ i₀)⁻¹ • h ∈ ball x₀ (2 * r) := hy0_sub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (hθ_pos i₀).le)]
        exact (inv_mul_lt_iff₀ (hθ_pos i₀)).2 (by simpa [h, dist_eq_norm] using hu_dist))
      let y' : Fin n → E := fun i ↦ if i = i₀ then y i₀ + (θ i₀)⁻¹ • h else y i
      have hy'_cball : ∀ i, y' i ∈ closedBall x₀ (2 * r) := fun i ↦ by
        dsimp only [y']; split_ifs with hi
        · exact ball_subset_closedBall hshift_ball
        · exact hy_ball i
      have hy'_sum : ∑ i, θ i • y' i = u := by
        have : ∑ i, θ i • y' i = (∑ i, θ i • y i) + θ i₀ • ((θ i₀)⁻¹ • h) := by
          simp only [y']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i ↦ θ i • y i) (Finset.mem_univ i₀)]
          simp only [ite_true, smul_add]
          have heq_er :
              ∑ x ∈ Finset.univ.erase i₀,
                  θ x • (if x = i₀ then y i₀ + (θ i₀)⁻¹ • h else y x) =
                ∑ x ∈ Finset.univ.erase i₀, θ x • y x :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [heq_er]; abel
        rw [this, hz_eq, smul_inv_smul₀ (hθ_pos i₀).ne']; simp [h]
      have hconv_u := hΓ_cball.map_sum_le (t := Finset.univ) (fun i _ ↦ (hθ_pos i).le) hθ_sum
        fun i _ ↦ hy'_cball i
      rw [hy'_sum] at hconv_u
      have hle_neg : ∑ i, θ i * Γ (y' i) ≤ ∑ i, θ i * negPartExt Ω w (y' i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hΓ_le_cball _ (hy'_cball i))
          (hθ_pos i).le
      have hsplit : ∑ i, θ i * negPartExt Ω w (y' i) =
          Γ z + θ i₀ * (negPartExt Ω w (y i₀ + (θ i₀)⁻¹ • h) - negPartExt Ω w (y i₀)) := by
        dsimp only [Γ]
        rw [← hΓ_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ (fun i ↦ θ i * negPartExt Ω w (y i)) (Finset.mem_univ i₀)]
        have heq_er : ∑ j ∈ Finset.univ.erase i₀, θ j * negPartExt Ω w (y' j) =
            ∑ j ∈ Finset.univ.erase i₀, θ j * negPartExt Ω w (y j) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [y', Finset.ne_of_mem_erase hj]
        rw [heq_er]; simp only [y', ite_true]; ring
      have hp_step := hp₀ (y i₀ + (θ i₀)⁻¹ • h) (mem_univ _)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hθ_pos i₀).le), mul_pow] at hp_step
      have hmul_step := mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add'.2 hp_step) (hθ_pos i₀).le
      have hsimp : θ i₀ * ((θ i₀)⁻¹ * ⟪p₀, h⟫ + max K 0 / 2 * ((θ i₀)⁻¹ ^ 2 * ‖h‖ ^ 2)) =
          ⟪p₀, h⟫ + ((max K 0 / θ i₀) / 2) * ‖h‖ ^ 2 := by
        have hne0 := (hθ_pos i₀).ne'; field_simp
      exact (hconv_u.trans hle_neg).trans (by rw [hsplit]; linarith)
    exact (hasGradientAt_of_convexOn_of_paraboloid isOpen_ball hΓ_conv hz
      hpar).differentiableAt.differentiableWithinAt
  · push Not at hex
    exact (differentiableOn_const (0 : ℝ)).congr fun x hx ↦
      lowerConvexEnvelope_eq_zero_of_nonneg hex hx

private lemma lowerConvexEnvelope_local_paraboloid {Ω : Set E} {x₀ : E} {r R S' K M c δ : ℝ}
    {w : E → ℝ} (hRlt : R < 2 * r) (hS'r : S' < 2 * r) (hΩ : closure Ω ⊆ closedBall x₀ R)
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hsemi_neg : IsSemiConcaveOn (max K 0) univ (negPartExt Ω w))
    (hM_pos : 0 < M) (hneg_le : ∀ y ∈ closedBall x₀ (2 * r), -M ≤ negPartExt Ω w y)
    (hΓ_le_cball : ∀ y ∈ closedBall x₀ (2 * r),
      ballLowerConvexEnvelope Ω x₀ r w y ≤ negPartExt Ω w y)
    (hc_pos : 0 < c) (hΓ_le_neg_c : ∀ z ∈ ball x₀ S', ballLowerConvexEnvelope Ω x₀ r w z ≤ -c)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (c / M) * ((2 * r - R) / 2))
    (hdiff : ∀ z ∈ ball x₀ (2 * r), DifferentiableAt ℝ (ballLowerConvexEnvelope Ω x₀ r w) z) :
    ∀ z ∈ ball x₀ S', ∀ u ∈ closedBall z δ,
      ballLowerConvexEnvelope Ω x₀ r w u ≤ ballLowerConvexEnvelope Ω x₀ r w z +
        ⟪∇ (ballLowerConvexEnvelope Ω x₀ r w) z, u - z⟫ + (max K 0 * M / c / 2) * ‖u - z‖ ^ 2 := by
  let Γ := ballLowerConvexEnvelope Ω x₀ r w
  let K' : ℝ := max K 0 * M / c
  have hΓ_cball := lowerConvexEnvelope_convexOn_closedBall Ω x₀ r w
  intro z hz
  obtain ⟨n, θ, y, hθ_pos, hθ_sum, hy_ball, hz_eq, hΓ_eq⟩ :=
    exists_pos_fintype_of_lowerConvexEnvelope hcont hfr (ball_subset_ball hS'r.le hz)
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ negPartExt Ω w (y i) < 0
  let lam : ℝ := ∑ i ∈ A, θ i
  have hlam_ge : c / M ≤ lam := by
    have hΓ_A : Γ z = ∑ i ∈ A, θ i * negPartExt Ω w (y i) := by
      rw [show Γ z = ∑ i, θ i * negPartExt Ω w (y i) from hΓ_eq.symm,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ negPartExt Ω w (y i) < 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬negPartExt Ω w (y i) < 0),
          θ i * negPartExt Ω w (y i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [le_antisymm (negPartExt_nonpos Ω w _) (not_lt.1 (Finset.mem_filter.1 hi).2), mul_zero]
      rw [hzero, add_zero]
    have hbound_A : -M * lam ≤ ∑ i ∈ A, θ i * negPartExt Ω w (y i) := by
      rw [show -M * lam = ∑ i ∈ A, (-M) * θ i from Finset.mul_sum ..]
      exact Finset.sum_le_sum fun i _ ↦ by
        linarith [mul_le_mul_of_nonneg_left (hneg_le (y i) (hy_ball i)) (hθ_pos i).le]
    exact (div_le_iff₀' hM_pos).2
      (by linarith [hbound_A, show Γ z ≤ -c from hΓ_le_neg_c z hz])
  have hlam_pos : 0 < lam := (div_pos hc_pos hM_pos).trans_le hlam_ge
  choose p_y hp_y using fun i : Fin n ↦ hsemi_neg (y i) (mem_univ _)
  let p_z : E := lam⁻¹ • ∑ i ∈ A, θ i • p_y i
  have hpar_raw : ∀ u ∈ closedBall z δ,
      Γ u ≤ Γ z + ⟪p_z, u - z⟫ + (K' / 2) * ‖u - z‖ ^ 2 := fun u hu ↦ by
    set h := u - z
    have hh_le : ‖h‖ ≤ δ := by simpa [h, dist_eq_norm] using mem_closedBall.1 hu
    have hh_shift : ‖lam⁻¹ • h‖ < 2 * r - R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le)]
      have h1 : ‖h‖ ≤ lam * ((2 * r - R) / 2) :=
        (hh_le.trans hδ_le).trans (mul_le_mul_of_nonneg_right hlam_ge (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam_pos.le)
      rw [inv_mul_cancel_left₀ hlam_pos.ne'] at h2; linarith
    let y' : Fin n → E := fun i ↦ if i ∈ A then y i + lam⁻¹ • h else y i
    have hy'_cball : ∀ i, y' i ∈ closedBall x₀ (2 * r) := fun i ↦ by
      dsimp only [y']; split_ifs with hi
      · have hyΩ : y i ∈ Ω := by
          have hlt_i := (Finset.mem_filter.1 hi).2
          by_contra hn; rw [negPartExt_of_notMem hn] at hlt_i; exact lt_irrefl 0 hlt_i
        have hyR : ‖y i - x₀‖ ≤ R := mem_closedBall_iff_norm.1 (hΩ (subset_closure hyΩ))
        rw [mem_closedBall, dist_eq_norm,
          show y i + lam⁻¹ • h - x₀ = (y i - x₀) + lam⁻¹ • h by abel]
        exact (norm_add_le _ _).trans (by linarith)
      · exact hy_ball i
    have hy'_sum : ∑ i, θ i • y' i = u := by
      have hsplit : ∑ i, θ i • y' i = (∑ i, θ i • y i) + lam • (lam⁻¹ • h) := by
        simp only [y', ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
        have hA1 : ∑ x ∈ Finset.univ.filter (· ∈ A),
            θ x • (if x ∈ A then y x + lam⁻¹ • h else y x) =
            (∑ x ∈ A, θ x • y x) + lam • (lam⁻¹ • h) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_smul,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, smul_add]
        have hA2 : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ A),
            θ x • (if x ∈ A then y x + lam⁻¹ • h else y x) =
            ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ A), θ x • y x :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2]
        rw [hA1, hA2, Finset.filter_mem_eq_inter, Finset.univ_inter]; abel
      rw [hsplit, hz_eq, smul_inv_smul₀ hlam_pos.ne']; simp [h]
    have hconv_u := hΓ_cball.map_sum_le (t := Finset.univ) (fun i _ ↦ (hθ_pos i).le) hθ_sum
      fun i _ ↦ hy'_cball i
    rw [hy'_sum] at hconv_u
    have hle_neg : ∑ i, θ i * Γ (y' i) ≤ ∑ i, θ i * negPartExt Ω w (y' i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hΓ_le_cball _ (hy'_cball i))
        (hθ_pos i).le
    have hupper_each : ∀ i, θ i * negPartExt Ω w (y' i) ≤
        θ i * negPartExt Ω w (y i) + (if i ∈ A then
          θ i * (⟪p_y i, lam⁻¹ • h⟫ + (max K 0 / 2) * ‖lam⁻¹ • h‖ ^ 2) else 0) := fun i ↦ by
      dsimp only [y']; split_ifs with hi
      · have hp_i := hp_y i (y i + lam⁻¹ • h) (mem_univ _)
        rw [add_sub_cancel_left] at hp_i; nlinarith [hθ_pos i]
      · simp
    have hsum_up := (hconv_u.trans hle_neg).trans (Finset.sum_le_sum fun i _ ↦ hupper_each i)
    rw [Finset.sum_add_distrib, hΓ_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum_up
    have hlin_term : ∑ i ∈ A, θ i * ⟪p_y i, lam⁻¹ • h⟫ = ⟪p_z, h⟫ := by
      simp only [p_z, real_inner_smul_left, sum_inner, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad_term : ∑ i ∈ A, θ i * ((max K 0 / 2) * ‖lam⁻¹ • h‖ ^ 2) ≤
        (K' / 2) * ‖h‖ ^ 2 := by
      rw [← Finset.sum_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le), mul_pow,
        show lam * ((max K 0 / 2) * (lam⁻¹ ^ 2 * ‖h‖ ^ 2)) =
          ((max K 0 / lam) / 2) * ‖h‖ ^ 2 by have := hlam_pos.ne'; field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : max K 0 / lam ≤ K' := by
        rw [div_le_div_iff₀ hlam_pos hc_pos]
        nlinarith [le_max_right K 0, (div_le_iff₀ hM_pos).1 hlam_ge]
      linarith
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_up; linarith
  have hp_eq : p_z = ∇ Γ z := eq_gradient_of_paraboloid
    (hdiff z (ball_subset_ball hS'r.le hz))
    (eventually_of_mem (closedBall_mem_nhds z hδ_pos) hpar_raw)
  rwa [← hp_eq]

/-- **`C^{1,1}` / semi-concavity regularity of `ballLowerConvexEnvelope` on concentric balls.**
If `0 < r`, `closure Ω ⊆ closedBall x₀ R` with `R ≤ S` and `S < 2 * r` (for instance `R = r` and
`S = (3 / 2) * r`, so `closedBall x₀ r ⊆ ball x₀ S`), `w` is continuous on `closure Ω` with
`0 ≤ w` on `frontier Ω`, and `w` is `K`-semi-concave on `Ω`, then there exists `K' ≥ 0` such that
`ballLowerConvexEnvelope Ω x₀ r w` is `K'`-semi-concave on `ball x₀ S` (with `K'`-Lipschitz gradient
on `ball x₀ S`). -/
theorem lowerConvexEnvelope_isSemiConcaveOn_ball {Ω : Set E} {x₀ : E} {r R S K : ℝ} {w : E → ℝ}
    (hr : 0 < r) (hRS : R ≤ S) (hSr : S < 2 * r) (hΩ : closure Ω ⊆ closedBall x₀ R)
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hsemi : IsSemiConcaveOn K Ω w) :
    ∃ K' ≥ 0, IsSemiConcaveOn K' (ball x₀ S) (ballLowerConvexEnvelope Ω x₀ r w) ∧
      LipschitzOnWith K'.toNNReal (∇ (ballLowerConvexEnvelope Ω x₀ r w)) (ball x₀ S) := by
  let Γ := ballLowerConvexEnvelope Ω x₀ r w
  have hRlt : R < 2 * r := hRS.trans_lt hSr
  have hΩ_ball : closure Ω ⊆ ball x₀ (2 * r) := hΩ.trans (closedBall_subset_ball hRlt)
  have hΓ_conv := lowerConvexEnvelope_convexOn Ω x₀ r w
  have hC1 := lowerConvexEnvelope_contDiffOn_ball hΩ_ball hcont hfr hsemi
  have hdiff : ∀ z ∈ ball x₀ (2 * r), DifferentiableAt ℝ Γ z := fun z hz ↦
    ((hC1.differentiableOn one_ne_zero) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  by_cases hex : ∃ x₁ ∈ Ω, w x₁ < 0
  · obtain ⟨x₁, hx₁Ω, hwx₁⟩ := hex
    let S' : ℝ := (S + 2 * r) / 2
    have hSS' : S < S' := by dsimp only [S']; linarith
    have hS'r : S' < 2 * r := by dsimp only [S']; linarith
    have hRS' : R < S' := hRS.trans_lt hSS'
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
      (continuous_negPartExt hcont hfr).continuousOn
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
    have hneg_le : ∀ y ∈ closedBall x₀ (2 * r), -M ≤ negPartExt Ω w y := fun y hy ↦ by
      have := (abs_le.1 (Real.norm_eq_abs _ ▸ hM₀ y hy)).1
      linarith [le_max_left M₀ 1]
    obtain ⟨hbdd_w, -, hΓ_le_cball⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ_ball hcont hfr
    have hS'_nonempty : (closedBall x₀ S').Nonempty :=
      ⟨x₁, ball_subset_closedBall (closedBall_subset_ball hRS' (hΩ (subset_closure hx₁Ω)))⟩
    have hΓ_cont := lowerConvexEnvelope_continuousOn_closedBall hr hΩ_ball hcont
    obtain ⟨z_max, hz_max, hmax⟩ := (isCompact_closedBall x₀ S').exists_isMaxOn hS'_nonempty
      (hΓ_cont.mono (closedBall_subset_closedBall hS'r.le))
    have hΓ_zmax_lt : Γ z_max < 0 := lowerConvexEnvelope_lt_zero_of_lt_zero hbdd_w hx₁Ω
      (hΩ_ball (subset_closure hx₁Ω)) hwx₁ (closedBall_subset_ball hS'r hz_max)
    let c : ℝ := -Γ z_max
    have hc_pos : 0 < c := neg_pos.2 hΓ_zmax_lt
    have hΓ_le_neg_c : ∀ z ∈ ball x₀ S', Γ z ≤ -c := fun z hz ↦ by
      simpa [c] using isMaxOn_iff.1 hmax z (ball_subset_closedBall hz)
    have hsemi_neg := isSemiConcaveOn_univ_negPartExt hcont hfr hsemi
    let K' : ℝ := max K 0 * M / c
    have hK'0 : 0 ≤ K' := div_nonneg (mul_nonneg (le_max_right K 0) hM_pos.le) hc_pos.le
    let δ : ℝ := min ((2 * r - S') / 2) ((c / M) * ((2 * r - R) / 2))
    have hδ_pos : 0 < δ := lt_min (by linarith)
      (mul_pos (div_pos hc_pos hM_pos) (by linarith))
    have hpar_V := lowerConvexEnvelope_local_paraboloid hRlt hS'r hΩ hcont hfr hsemi_neg hM_pos
      hneg_le hΓ_le_cball hc_pos hΓ_le_neg_c hδ_pos (min_le_right _ _) hdiff
    have hlip : LipschitzOnWith K'.toNNReal (∇ Γ) (ball x₀ S) :=
      lipschitzOnWith_gradient_of_convexOn_of_local_paraboloid (V := ball x₀ S')
        isOpen_ball hΓ_conv hK'0 hδ_pos (convex_ball x₀ S)
        (ball_subset_ball hSS'.le) (ball_subset_ball hS'r.le)
        (fun z hz ↦ hdiff z (ball_subset_ball hS'r.le hz))
        (fun z hz ↦ closedBall_subset_ball' (by
          linarith [min_le_left ((2 * r - S') / 2) ((c / M) * ((2 * r - R) / 2)), mem_ball.1 hz]))
        hpar_V
    refine ⟨K', hK'0, ?_, hlip⟩
    have hsemi_lip := isSemiConcaveOn_of_lipschitzOnWith_gradient (convex_ball x₀ S)
      (fun z hz ↦ hdiff z (ball_subset_ball hSr.le hz)) hlip
    rwa [Real.coe_toNNReal K' hK'0] at hsemi_lip
  · push Not at hex
    have h0 : ∀ x ∈ ball x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w x = 0 := fun x hx ↦
      lowerConvexEnvelope_eq_zero_of_nonneg hex hx
    have hgrad0 : ∀ x ∈ ball x₀ S, ∇ (ballLowerConvexEnvelope Ω x₀ r w) x = 0 := fun x hx ↦ by
      have hev : ballLowerConvexEnvelope Ω x₀ r w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hSr.le hx)) h0
      rw [hev.gradient_eq]; simp
    refine ⟨0, le_rfl, fun x hx ↦ ⟨0, fun y hy ↦ by simp [h0 x (ball_subset_ball hSr.le hx),
      h0 y (ball_subset_ball hSr.le hy)]⟩, ?_⟩
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by simp [hgrad0 x hx, hgrad0 y hy]

/-- Specialization of `lowerConvexEnvelope_isSemiConcaveOn_ball` to `closedBall x₀ r` when
`closure Ω ⊆ closedBall x₀ r`. -/
theorem lowerConvexEnvelope_isSemiConcaveOn_closedBall {Ω : Set E} {x₀ : E} {r K : ℝ} {w : E → ℝ}
    (hr : 0 < r) (hΩ : closure Ω ⊆ closedBall x₀ r) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) (hsemi : IsSemiConcaveOn K Ω w) :
    ∃ K' ≥ 0, IsSemiConcaveOn K' (closedBall x₀ r) (ballLowerConvexEnvelope Ω x₀ r w) ∧
      LipschitzOnWith K'.toNNReal (∇ (ballLowerConvexEnvelope Ω x₀ r w)) (closedBall x₀ r) := by
  obtain ⟨K', hK'0, hsc, hlip⟩ := lowerConvexEnvelope_isSemiConcaveOn_ball hr
    (by linarith : r ≤ (3 / 2) * r) (by linarith : (3 / 2) * r < 2 * r) hΩ hcont hfr hsemi
  exact ⟨K', hK'0, hsc.subset (closedBall_subset_ball (by linarith)),
    hlip.mono (closedBall_subset_ball (by linarith))⟩

/-- **Core supporting-plane contact lemma for `ballLowerConvexEnvelope`.**
If `0 < r`, `closure Ω ⊆ ball x₀ (2 * r)`, `w` is continuous on `closure Ω` with `0 ≤ w` on
`frontier Ω`, `x₁ ∈ Ω` satisfies `w x₁ < 0`, and `p : E` satisfies
`∀ y ∈ sphere x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w x₁ + ⟪y - x₁, p⟫ < 0`, then there exists
a
contact point `z ∈ Ω` with `w z = ballLowerConvexEnvelope Ω x₀ r w z < 0` at which `p` supports
`ballLowerConvexEnvelope Ω x₀ r w` on `ball x₀ (2 * r)`. -/
theorem exists_mem_contactSet_subgradient_of_forall_sphere {Ω : Set E} {x₀ x₁ p : E} {r : ℝ}
    {w : E → ℝ} (hr : 0 < r) (hΩ : closure Ω ⊆ ball x₀ (2 * r)) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) (hx₁ : x₁ ∈ Ω) (hwx₁ : w x₁ < 0)
    (hsph : ∀ y ∈ sphere x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w x₁ + ⟪y - x₁, p⟫ < 0) :
    ∃ z ∈ Ω, w z = ballLowerConvexEnvelope Ω x₀ r w z ∧ ballLowerConvexEnvelope Ω x₀ r w z < 0 ∧
      ∀ y ∈ ball x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w z + ⟪y - z, p⟫ ≤
        ballLowerConvexEnvelope Ω x₀ r w y := by
  let Γ := ballLowerConvexEnvelope Ω x₀ r w
  have hx₁B : x₁ ∈ ball x₀ (2 * r) := hΩ (subset_closure hx₁)
  obtain ⟨hbdd_w, hbdd_neg, -⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ hcont hfr
  let φ : E → ℝ := fun y ↦ Γ y - ⟪y - x₁, p⟫
  have hφ_cont : ContinuousOn φ (closedBall x₀ (2 * r)) :=
    (lowerConvexEnvelope_continuousOn_closedBall hr hΩ hcont).sub
      ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
  obtain ⟨z_min, hz_min_cb, hz_min⟩ := (isCompact_closedBall x₀ (2 * r)).exists_isMinOn
    ⟨x₁, ball_subset_closedBall hx₁B⟩ hφ_cont
  let Mp : Set E := closedBall x₀ (2 * r) ∩ φ ⁻¹' Iic (φ z_min)
  have hMp_closed : IsClosed Mp :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hMp_comp : IsCompact Mp :=
    (isCompact_closedBall x₀ (2 * r)).of_isClosed_subset hMp_closed inter_subset_left
  obtain ⟨z, hzMp, hz_max_norm⟩ := hMp_comp.exists_isMaxOn ⟨z_min, hz_min_cb, le_rfl⟩
    (f := fun y : E ↦ ‖y - x₀‖ ^ 2) (((continuous_id.sub continuous_const).norm).pow 2).continuousOn
  have hz_phi_eq : φ z = φ z_min := le_antisymm hzMp.2 (isMinOn_iff.1 hz_min z hzMp.1)
  have hφ_x₁ : φ z ≤ Γ x₁ := by
    have h1 := isMinOn_iff.1 hz_min x₁ (ball_subset_closedBall hx₁B)
    rw [← hz_phi_eq] at h1; simpa [φ] using h1
  have hzB : z ∈ ball x₀ (2 * r) := by
    by_contra hz_notB
    have hz_sph : z ∈ sphere x₀ (2 * r) := by
      rw [mem_sphere]
      exact le_antisymm (mem_closedBall.1 hzMp.1) (not_lt.1 (mem_ball.not.1 hz_notB))
    have h1 := hsph z hz_sph
    have h0 : Γ z = 0 := lowerConvexEnvelope_eq_zero_on_sphere hz_sph
    dsimp only [φ] at hφ_x₁; linarith
  have hsupp : ∀ y ∈ ball x₀ (2 * r), Γ z + ⟪y - z, p⟫ ≤ Γ y := fun y hy ↦ by
    have h1 : φ z ≤ φ y := hz_phi_eq.trans_le (isMinOn_iff.1 hz_min y (ball_subset_closedBall hy))
    dsimp only [φ] at h1
    have hid : ⟪y - x₁, p⟫ - ⟪z - x₁, p⟫ = ⟪y - z, p⟫ := by rw [← inner_sub_left]; congr 1; abel
    linarith
  have hz_eq_neg : Γ z = negPartExt Ω w z := by
    refine le_antisymm (lowerConvexEnvelope_le_negPartExt hbdd_neg hzB) ?_
    by_contra hgt
    obtain ⟨v, hv_ne, ε, hε_pos, c, hv_ball, hv_aff⟩ :=
      exists_affine_segment_of_lowerConvexEnvelope_lt hr hΩ hcont hfr hzB (lt_of_not_ge hgt)
    let t : ℝ := ε / 2
    have ht_mem : t ∈ Ioo (-ε) ε := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hnt_mem : -t ∈ Ioo (-ε) ε := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hc_eq : c = ⟪v, p⟫ := by
      have hp1 := hsupp (z + t • v) (hv_ball t ht_mem)
      have hp2 := hsupp (z + (-t) • v) (hv_ball (-t) hnt_mem)
      dsimp only [Γ] at hp1 hp2
      rw [hv_aff t ht_mem, add_sub_cancel_left, real_inner_smul_left] at hp1
      rw [hv_aff (-t) hnt_mem, add_sub_cancel_left, real_inner_smul_left] at hp2
      have ht_pos : 0 < t := half_pos hε_pos
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) ht_pos)
        (le_of_mul_le_mul_left (by linarith) ht_pos)
    have hpm_mem : z + t • v ∈ Mp ∧ z + (-t) • v ∈ Mp := by
      have hphi_pm : ∀ s ∈ Ioo (-ε) ε, φ (z + s • v) = φ z_min := fun s hs ↦ by
        dsimp only [φ, Γ]
        rw [hv_aff s hs, hc_eq, show z + s • v - x₁ = (z - x₁) + s • v by abel, inner_add_left,
          real_inner_smul_left]
        linarith [show Γ z - ⟪z - x₁, p⟫ = φ z_min from hz_phi_eq]
      exact ⟨⟨ball_subset_closedBall (hv_ball t ht_mem), (hphi_pm t ht_mem).le⟩,
        ⟨ball_subset_closedBall (hv_ball (-t) hnt_mem), (hphi_pm (-t) hnt_mem).le⟩⟩
    have hmax1 : ‖(z + t • v) - x₀‖ ^ 2 ≤ ‖z - x₀‖ ^ 2 := isMaxOn_iff.1 hz_max_norm _ hpm_mem.1
    have hmax2 : ‖(z + -(t • v)) - x₀‖ ^ 2 ≤ ‖z - x₀‖ ^ 2 := by
      simpa only [neg_smul] using isMaxOn_iff.1 hz_max_norm _ hpm_mem.2
    have hsq1 := norm_add_sq_real (z - x₀) (t • v)
    have hsq2 := norm_add_sq_real (z - x₀) (-(t • v))
    rw [show (z - x₀) + t • v = (z + t • v) - x₀ by abel] at hsq1
    rw [show (z - x₀) + -(t • v) = (z + -(t • v)) - x₀ by abel, inner_neg_right, norm_neg] at hsq2
    have htv_pos : 0 < ‖t • v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (smul_ne_zero (half_pos hε_pos).ne' hv_ne))
    linarith
  have hz_lt : Γ z < 0 := lowerConvexEnvelope_lt_zero_of_lt_zero hbdd_w hx₁ hx₁B hwx₁ hzB
  obtain ⟨hzΩ, hwz⟩ := mem_and_eq_of_lowerConvexEnvelope_eq_negPartExt_of_lt_zero hz_eq_neg hz_lt
  exact ⟨z, hzΩ, hwz, hz_lt, hsupp⟩

/-- **General normal mapping ball inclusion (`M / (3 * r)`).**
Suppose `0 < r`, `Ω ⊆ ball x₀ r`, and `w` is continuous on `closure Ω` with `0 ≤ w` on
`frontier Ω`. Set `M := sSup {max (-w x) 0 | x ∈ Ω}`. Then `ball 0 (M / (3 * r))` is contained in
the subgradient image of `{x ∈ Ω | w x = ballLowerConvexEnvelope Ω x₀ r w x}` under
`ballLowerConvexEnvelope Ω x₀ r w` restricted to `ball x₀ (2 * r)`. -/
theorem ball_div_three_mul_subset_subgradientImage_contactSet {Ω : Set E} {x₀ : E} {r : ℝ}
    {w : E → ℝ} [DecidablePred (· ∈ ball x₀ (2 * r))] (hr : 0 < r)
    (hΩ : Ω ⊆ ball x₀ r) (hcont : ContinuousOn w (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) :
    ball (0 : E) (sSup {max (-w x) 0 | x ∈ Ω} / (3 * r)) ⊆
      subgradientImage (innerₗ E)
        (fun x ↦ if x ∈ ball x₀ (2 * r) then (ballLowerConvexEnvelope Ω x₀ r w x : EReal) else ⊤)
        {x ∈ Ω | w x = ballLowerConvexEnvelope Ω x₀ r w x} := by
  let S := {max (-w x) 0 | x ∈ Ω}
  have hΩ2 : closure Ω ⊆ ball x₀ (2 * r) :=
    (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  obtain ⟨hbdd_w, -, -⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ2 hcont hfr
  intro p hp
  have hp_lt : ‖p‖ < sSup S / (3 * r) := by simpa using mem_ball_zero_iff.1 hp
  have hS_pos : 0 < sSup S := by
    have : 0 ≤ ‖p‖ * (3 * r) := by positivity
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * r)).1 hp_lt]
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.1 hemp, Real.sSup_empty] at hS_pos
    exact lt_irrefl 0 hS_pos
  obtain ⟨_, ⟨x₁, hx₁Ω, rfl⟩, hx₁_gt⟩ :=
    exists_lt_of_lt_csSup hS_ne ((lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * r)).1 hp_lt)
  have hwx₁ : w x₁ < 0 := by
    by_contra hge; rw [max_eq_right (neg_nonpos.2 (not_lt.1 hge))] at hx₁_gt
    linarith [mul_nonneg (norm_nonneg p) (by positivity : (0 : ℝ) ≤ 3 * r)]
  rw [max_eq_left (by linarith)] at hx₁_gt
  have hsph : ∀ y ∈ sphere x₀ (2 * r), ballLowerConvexEnvelope Ω x₀ r w x₁ + ⟪y - x₁, p⟫ < 0 :=
    fun y hy ↦ by
      have h1 := lowerConvexEnvelope_le_self hbdd_w hx₁Ω (hΩ2 (subset_closure hx₁Ω))
      have hdist : ‖y - x₁‖ ≤ 3 * r := by
        rw [show y - x₁ = (y - x₀) - (x₁ - x₀) by abel]
        exact (norm_sub_le _ _).trans (by
          linarith [mem_sphere_iff_norm.1 hy, mem_ball_iff_norm.1 (hΩ hx₁Ω)])
      have hin : ⟪y - x₁, p⟫ ≤ ‖p‖ * (3 * r) :=
        (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg p])
      linarith
  obtain ⟨z, hzΩ, hwz, -, hsupp⟩ :=
    exists_mem_contactSet_subgradient_of_forall_sphere hr hΩ2 hcont hfr hx₁Ω hwx₁ hsph
  exact (mem_subgradientImage_iff _).2 ⟨z, ⟨hzΩ, hwz⟩,
    (mem_subdifferential_ite_iff (innerₗ E) (hΩ2 (subset_closure hzΩ))).2 fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hsupp y hy⟩

/-- **Centered sharp normal mapping ball inclusion (`a / (2 * r)`).**
Suppose `0 < r`, `x_min ∈ Ω` satisfies `w x_min = -a` with `0 < a`, `closure Ω ⊆ closedBall x_min r`
(which in particular holds when `closure Ω ⊆ ball x_min r` or when `r = diam Ω`), and `w` is
continuous on `closure Ω` with `0 ≤ w` on `frontier Ω`. Then `ball 0 (a / (2 * r))` is contained in
the subgradient image of `{x ∈ Ω | w x = ballLowerConvexEnvelope Ω x_min r w x}` under
`ballLowerConvexEnvelope Ω x_min r w` restricted to `ball x_min (2 * r)`. -/
theorem ball_div_two_mul_subset_subgradientImage_contactSet {Ω : Set E} {x_min : E} {r a : ℝ}
    {w : E → ℝ} [DecidablePred (· ∈ ball x_min (2 * r))] (hr : 0 < r) (ha : 0 < a)
    (hx_min : x_min ∈ Ω) (hw_min : w x_min = -a) (hΩ : closure Ω ⊆ closedBall x_min r)
    (hcont : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x) :
    ball (0 : E) (a / (2 * r)) ⊆
      subgradientImage (innerₗ E)
        (fun x ↦ if x ∈ ball x_min (2 *
          r) then (ballLowerConvexEnvelope Ω x_min r w x : EReal) else ⊤)
        {x ∈ Ω | w x = ballLowerConvexEnvelope Ω x_min r w x} := by
  have hΩ2 : closure Ω ⊆ ball x_min (2 * r) := hΩ.trans (closedBall_subset_ball (by linarith))
  obtain ⟨hbdd_w, -, -⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ2 hcont hfr
  intro p hp
  have hp_lt : ‖p‖ * (2 * r) < a :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).1 (by simpa using mem_ball_zero_iff.1 hp)
  have hsph : ∀ y ∈ sphere x_min (2 * r),
      ballLowerConvexEnvelope Ω x_min r w x_min + ⟪y - x_min, p⟫ < 0 := fun y hy ↦ by
    have h1 := lowerConvexEnvelope_le_self hbdd_w hx_min (mem_ball_self (by positivity))
    have hin : ⟪y - x_min, p⟫ ≤ ‖p‖ * (2 * r) := by
      have := real_inner_le_norm (y - x_min) p
      rwa [mem_sphere_iff_norm.1 hy, mul_comm] at this
    linarith
  obtain ⟨z, hzΩ, hwz, -, hsupp⟩ := exists_mem_contactSet_subgradient_of_forall_sphere hr hΩ2
    hcont hfr hx_min (by linarith) hsph
  exact (mem_subgradientImage_iff _).2 ⟨z, ⟨hzΩ, hwz⟩,
    (mem_subdifferential_ite_iff (innerₗ E) (hΩ2 (subset_closure hzΩ))).2 fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hsupp y hy⟩

/-- **Caffarelli–Cabré ABP gradient and determinant selection.**
Let `Ω` be a bounded open subset of `E` with `d := diam Ω` (`0 < d`), let `w` be continuous on
`closure Ω`, `K`-semi-concave on `Ω`, and nonnegative on `frontier Ω`, and suppose `x_min ∈ Ω`
satisfies `w x_min = -a < 0`. Given any subset `S : Set E` with `μ (Ω \ S) = 0` and
any `δ ∈ Ioo 0 (a / (2 * d))`, setting `Γ_w := ballLowerConvexEnvelope Ω x_min d w`, there exists
`z₀ ∈ Ω ∩ S` such that:
1. `w z₀ = Γ_w z₀ < 0`,
2. `Γ_w` is second-order differentiable (`T₂`) at `z₀` with `‖∇ Γ_w z₀‖ < δ`, positive Hessian
   `A = fderiv ℝ (∇ Γ_w) z₀`, and `((δ / d) ^ finrank ℝ E) ≤ A.det` (and
   `δ / d ≤ A.det ^ (1 / (finrank ℝ E : ℝ))`). -/
theorem exists_mem_contactSet_t2_det_ge [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω S : Set E} {x_min : E} {K a δ : ℝ} {w : E → ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hcont : ContinuousOn w (closure Ω))
    (hsemi : IsSemiConcaveOn K Ω w) (hfr : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hx_min : x_min ∈ Ω) (ha : 0 < a) (hw_min : w x_min = -a)
    (hS_null : μ (Ω \ S) = 0)
    (hd : 0 < diam Ω) (hδ : δ ∈ Ioo 0 (a / (2 * diam Ω))) :
    let d := diam Ω
    let Γ_w := ballLowerConvexEnvelope Ω x_min d w
    ∃ z₀ ∈ Ω ∩ S, w z₀ = Γ_w z₀ ∧ Γ_w z₀ < 0 ∧
      DifferentiableAt ℝ Γ_w z₀ ∧ DifferentiableAt ℝ (∇ Γ_w) z₀ ∧
      ‖∇ Γ_w z₀‖ < δ ∧ (fderiv ℝ (∇ Γ_w) z₀).IsPositive ∧
      (δ / d) ^ finrank ℝ E ≤ (fderiv ℝ (∇ Γ_w) z₀).det ∧
      δ / d ≤ ((fderiv ℝ (∇ Γ_w) z₀).det) ^ (1 / (finrank ℝ E : ℝ)) := by
  classical
  dsimp only
  let d : ℝ := diam Ω
  let Γ_w := ballLowerConvexEnvelope Ω x_min d w
  have hE_nontriv : Nontrivial E := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    linarith [Metric.diam_subsingleton (s := Ω) (fun x _ y _ ↦ Subsingleton.elim x y)]
  have hn_pos : 0 < finrank ℝ E := finrank_pos
  have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
  have hΩ_cb : closure Ω ⊆ closedBall x_min d := fun y hy ↦ by
    rw [mem_closedBall,
      show d = diam (closure Ω) by simp only [d, Metric.diam, Metric.ediam_closure]]
    exact dist_le_diam_of_mem hΩb.closure hy (subset_closure hx_min)
  have hΩ_V : closure Ω ⊆ ball x_min ((3 / 2) * d) :=
    hΩ_cb.trans (closedBall_subset_ball (by linarith))
  have hΩ_U : closure Ω ⊆ ball x_min (2 * d) :=
    hΩ_cb.trans (closedBall_subset_ball (by linarith))
  obtain ⟨K', -, hsemi_Γ, -⟩ := lowerConvexEnvelope_isSemiConcaveOn_ball hd
    (by linarith : d ≤ (3 / 2) * d) (by linarith : (3 / 2) * d < 2 * d) hΩ_cb hcont hfr hsemi
  let U : Set E := ball x_min (2 * d)
  let V : Set E := ball x_min ((3 / 2) * d)
  have hVU : V ⊆ U := ball_subset_ball (by linarith)
  have hΓ_conv := lowerConvexEnvelope_convexOn Ω x_min d w
  have hC1 := lowerConvexEnvelope_contDiffOn_ball hΩ_U hcont hfr hsemi
  have hdiff_U : DifferentiableOn ℝ Γ_w U := hC1.differentiableOn one_ne_zero
  have hgrad_cont : ContinuousOn (∇ Γ_w) Ω :=
    (ContinuousOn.congr ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)) fun x hx ↦ by
        have hd_x := (hdiff_U x hx).differentiableAt (isOpen_ball.mem_nhds hx)
        rw [Function.comp_apply, hd_x.hasGradientAt.hasFDerivAt.fderiv,
          LinearIsometryEquiv.symm_apply_apply]).mono (subset_closure.trans hΩ_U)
  let C : Set E := {x ∈ Ω | w x = Γ_w x}
  let Cδ : Set E := {x ∈ C | ∇ Γ_w x ∈ ball 0 δ}
  have hC_meas : MeasurableSet C := by
    have heq_C : C = Ω ∩ {x ∈ closure Ω | w x - Γ_w x = 0} := by
      ext x; simp only [C, mem_sep_iff, mem_inter_iff, sub_eq_zero]
      exact ⟨fun ⟨hx, hw⟩ ↦ ⟨hx, subset_closure hx, hw⟩, fun ⟨hx, _, hw⟩ ↦ ⟨hx, hw⟩⟩
    rw [heq_C]
    exact hΩo.measurableSet.inter ((hcont.sub
      ((lowerConvexEnvelope_continuousOn_closedBall hd hΩ_U hcont).mono
        (hΩ_U.trans ball_subset_closedBall))).preimage_isClosed_of_isClosed
      isClosed_closure isClosed_singleton).measurableSet
  have hCδ_meas : MeasurableSet Cδ := by
    have heq_Cδ : Cδ = C ∩ (Ω ∩ (∇ Γ_w) ⁻¹' ball 0 δ) := by
      ext x; exact ⟨fun ⟨h, hg⟩ ↦ ⟨h, h.1, hg⟩, fun ⟨h, _, hg⟩ ↦ ⟨h, hg⟩⟩
    rw [heq_Cδ]
    exact hC_meas.inter (hgrad_cont.isOpen_inter_preimage hΩo isOpen_ball).measurableSet
  have hCδ_sub_Ω : Cδ ⊆ Ω := fun x hx ↦ hx.1.1
  have hCδ_sub_V : Cδ ⊆ V := hCδ_sub_Ω.trans (subset_closure.trans hΩ_V)
  have hMA_eq := mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn
    μ isOpen_ball isOpen_ball hVU hΓ_conv hsemi_Γ hCδ_meas hCδ_sub_V
  have hball_sub_C : ball (0 : E) δ ⊆
      subgradientImage (innerₗ E) (fun x ↦ if x ∈ U then (Γ_w x : EReal) else ⊤) C :=
    (ball_subset_ball hδ.2.le).trans
      (ball_div_two_mul_subset_subgradientImage_contactSet hd ha hx_min hw_min hΩ_cb hcont hfr)
  have hball_sub_Cδ : ball (0 : E) δ ⊆
      subgradientImage (innerₗ E) (fun x ↦ if x ∈ U then (Γ_w x : EReal) else ⊤) Cδ := by
    intro p hp
    obtain ⟨x, hxC, hpx⟩ := (mem_subgradientImage_iff _).1 (hball_sub_C hp)
    have hxU : x ∈ U := hΩ_U (subset_closure hxC.1)
    have hf_eq : (fun z ↦ (if z ∈ U then (Γ_w z : EReal) else ⊤).toReal) =ᶠ[𝓝 x] Γ_w :=
      eventually_of_mem (isOpen_ball.mem_nhds hxU) fun z (hz : z ∈ U) ↦ by simp [hz]
    have hdx : DifferentiableAt ℝ (fun z ↦ (if z ∈ U then (Γ_w z : EReal) else ⊤).toReal) x :=
      ((hdiff_U x hxU).differentiableAt (isOpen_ball.mem_nhds hxU)).congr_of_eventuallyEq hf_eq
    have hp_grad : ∇ Γ_w x = p := by
      have := gradient_toReal_eq_of_mem_subdifferential hpx
        (eventually_of_mem (isOpen_ball.mem_nhds hxU) fun z (hz : z ∈ U) ↦ by simp [hz]) hdx
      rwa [hf_eq.gradient_eq] at this
    exact (mem_subgradientImage_iff _).2 ⟨x, ⟨hxC, hp_grad.symm ▸ hp⟩, hpx⟩
  have hvol_ball_le_MA : μ (ball (0 : E) δ) ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (Γ_w x : EReal) else ⊤) Cδ := by
    rw [mongeAmpereMeasure_apply μ (convexOn_iff_convex_epigraph_ite.1 hΓ_conv) ite_ne_bot
      AbsolutelyContinuous.rfl hCδ_meas, setOf_ite_ne_top, isOpen_ball.interior_eq,
      inter_eq_left.2 (hCδ_sub_V.trans hVU)]
    exact measure_mono hball_sub_Cδ
  have hCδ_le_ball : μ Cδ ≤ μ (ball (0 : E) d) :=
    (measure_mono (hCδ_sub_Ω.trans (subset_closure.trans hΩ_cb))).trans_eq
      ((addHaar_closedBall_eq_addHaar_ball μ x_min d).trans (addHaar_ball_center μ x_min d))
  have hball_ratio : μ (ball (0 : E) δ) =
      ENNReal.ofReal ((δ / d) ^ finrank ℝ E) * μ (ball (0 : E) d) := by
    conv_lhs => rw [← div_mul_cancel₀ δ hd.ne']
    exact addHaar_ball_mul_of_pos μ (0 : E) (div_pos hδ.1 hd) d
  have hvol_Cδ_pos : 0 < μ Cδ := by
    by_contra h0
    have hMA0 : mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (Γ_w x : EReal) else ⊤) Cδ = 0 := by
      rw [hMA_eq, setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.1 (not_lt.1 h0))]
    exact (measure_ball_pos μ (0 : E) hδ.1).ne' (nonpos_iff_eq_zero.1 (hMA0 ▸ hvol_ball_le_MA))
  have hae_T2 := ae_differentiableAt_gradient_and_isLittleO_of_convexOn_of_isSemiConcaveOn
    μ isOpen_ball isOpen_ball hVU hΓ_conv hsemi_Γ
  let Good := {x ∈ Cδ ∩ S | DifferentiableAt ℝ Γ_w x ∧ DifferentiableAt ℝ (∇ Γ_w) x ∧
    (fderiv ℝ (∇ Γ_w) x).IsPositive}
  have hdiff_null : μ (Cδ \ Good) = 0 := by
    refine measure_mono_null (t := (Ω \ S) ∪ {x ∈ V | ¬(DifferentiableAt ℝ Γ_w x ∧
        DifferentiableAt ℝ (∇ Γ_w) x ∧ (fderiv ℝ (∇ Γ_w) x).IsPositive)}) ?_
      (measure_union_null hS_null ?_)
    · intro x ⟨hxCδ, hxnot⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hCδ_sub_V hxCδ, fun hT2 ↦ hxnot ⟨⟨hxCδ, hxS⟩, hT2⟩⟩
      · exact Or.inl ⟨hCδ_sub_Ω hxCδ, hxS⟩
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_T2] with x hx ⟨hxV, hnot⟩
      exact hnot ⟨(hx hxV).1, (hx hxV).2.1, (hx hxV).2.2.1⟩
  have hex_good : ∃ z₀ ∈ Good, (δ / d) ^ finrank ℝ E ≤ (fderiv ℝ (∇ Γ_w) z₀).det := by
    by_contra hall; push Not at hall
    have hae_lt : ∀ᵐ x ∂(μ.restrict Cδ),
        ENNReal.ofReal (fderiv ℝ (∇ Γ_w) x).det < ENNReal.ofReal ((δ / d) ^ finrank ℝ E) := by
      rw [ae_restrict_iff' hCδ_meas]
      filter_upwards [compl_mem_ae_iff.2 hdiff_null] with x hx hxCδ
      exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (div_pos hδ.1 hd) _)).2
        (hall x (by by_contra hn; exact hx ⟨hxCδ, hn⟩))
    have hconst_lt_top : ∫⁻ _ in Cδ, ENNReal.ofReal ((δ / d) ^ finrank ℝ E) ∂μ ≠ ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hCδ_le_ball.trans_lt measure_ball_lt_top).ne
    have hdet_lt_top : ∫⁻ x in Cδ, ENNReal.ofReal (fderiv ℝ (∇ Γ_w) x).det ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top hconst_lt_top (lintegral_mono_ae (hae_lt.mono fun _ h ↦ h.le))
    have hstrict := lintegral_strict_mono_of_ae_le_of_ae_lt_on aemeasurable_const hdet_lt_top
      (hae_lt.mono fun _ h ↦ h.le) (s := univ)
      (by rw [Measure.restrict_apply_univ]; exact hvol_Cδ_pos.ne') (hae_lt.mono fun _ h _ ↦ h)
    have hupper : ∫⁻ _ in Cδ, ENNReal.ofReal ((δ / d) ^ finrank ℝ E) ∂μ ≤ μ (ball (0 : E) δ) := by
      rw [setLIntegral_const, hball_ratio]; exact mul_le_mul_right hCδ_le_ball _
    exact not_lt_of_ge (hvol_ball_le_MA.trans_eq hMA_eq) (hstrict.trans_le hupper)
  obtain ⟨z₀, ⟨⟨⟨⟨hz₀Ω, hwz₀⟩, hz₀_grad_ball⟩, hz₀S⟩, hdu, hdG, hpos⟩, hdet_ge⟩ := hex_good
  obtain ⟨hbdd_w, -, -⟩ := lowerConvexEnvelope_bounds_of_continuousOn hΩ_U hcont hfr
  have hΓ_lt0 : Γ_w z₀ < 0 := lowerConvexEnvelope_lt_zero_of_lt_zero hbdd_w hx_min
    (mem_ball_self (by positivity)) (by linarith) (hΩ_U (subset_closure hz₀Ω))
  have hδd_nonneg : 0 ≤ δ / d := div_nonneg hδ.1.le hd.le
  have hrpow_ge : δ / d ≤ ((fderiv ℝ (∇ Γ_w) z₀).det) ^ (1 / (finrank ℝ E : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hδd_nonneg _) hdet_ge
      (by positivity : 0 ≤ 1 / (finrank ℝ E : ℝ))
    rwa [← Real.rpow_natCast (δ / d), ← Real.rpow_mul hδd_nonneg,
      mul_one_div_cancel hn_ne, Real.rpow_one] at h1
  exact ⟨z₀, ⟨hz₀Ω, hz₀S⟩, hwz₀, hΓ_lt0, hdu, hdG, by simpa using mem_ball_zero_iff.1 hz₀_grad_ball,
    hpos, hdet_ge, hrpow_ge⟩

end FiniteDimEnvelope

end LowerConvexEnvelope

/-! ### Non-vacuity witness on nontrivial finite-dimensional inner product spaces -/

section NonVacuity

/-- Non-vacuity witness for `ballLowerConvexEnvelope` and `exists_mem_contactSet_t2_det_ge` on an
arbitrary nontrivial finite-dimensional real inner product space `E`: the quadratic bowl
`w(x) := ‖x‖ ^ 2 - 1` on `Ω := ball 0 1` satisfies all hypotheses with `a = 1`, `K = 2`,
`x_min = 0`, and `S = Ω`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ z₀ ∈ ball (0 : E) 1,
      ‖z₀‖ ^ 2 - 1 = ballLowerConvexEnvelope (ball (0 : E) 1) 0 (Metric.diam (ball (0 : E) 1))
        (fun x ↦ ‖x‖ ^ 2 - 1) z₀ ∧
      ballLowerConvexEnvelope (ball (0 : E) 1) 0 (Metric.diam (ball (0 : E) 1))
        (fun x ↦ ‖x‖ ^ 2 - 1) z₀ < 0 ∧
      0 < (fderiv ℝ (∇ (ballLowerConvexEnvelope (ball (0 : E) 1) 0 (Metric.diam (ball (0 : E) 1))
        (fun x ↦ ‖x‖ ^ 2 - 1))) z₀).det := by
  let Ω : Set E := ball 0 1; let w : E → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have hw_cont : ContinuousOn w (closure Ω) :=
    ((continuous_norm.pow 2).sub continuous_const).continuousOn
  have hw_bdry : ∀ x ∈ frontier Ω, 0 ≤ w x := fun x hx ↦ by
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hx; simp [w, hx]
  have hw_semi : IsSemiConcaveOn 2 Ω w := by
    rw [isSemiConcaveOn_iff_convexOn isOpen_ball (convex_ball 0 1)]
    convert convexOn_const (1 : ℝ) (convex_ball (0 : E) 1) using 1; ext x; simp [w]
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
  have hv_mem : (1 / (2 * ‖v‖)) • v ∈ Ω := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      show 1 / (2 * ‖v‖) * ‖v‖ = 1 / 2 by have := norm_pos_iff.2 hv_ne; field_simp]
    norm_num
  have hd_pos : 0 < Metric.diam Ω := lt_of_lt_of_le
    (dist_pos.2 (show (1 / (2 * ‖v‖)) • v ≠ 0 from smul_ne_zero
      (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hv_ne))) hv_ne))
    (Metric.dist_le_diam_of_mem isBounded_ball hv_mem (mem_ball_self one_pos))
  let d : ℝ := Metric.diam Ω
  obtain ⟨z₀, ⟨hz₀, -⟩, hwz₀, hlt, -, -, -, -, hdet, -⟩ :=
    exists_mem_contactSet_t2_det_ge μ isOpen_ball isBounded_ball hw_cont hw_semi hw_bdry
      (mem_ball_self one_pos) one_pos (by simp [w]) (S := Ω) (by rw [sdiff_self, measure_empty])
      hd_pos (δ := 1 / (4 * d))
      ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  exact ⟨z₀, hz₀, hwz₀, hlt, lt_of_lt_of_le (pow_pos (by positivity) _) hdet⟩

end NonVacuity

end TauCeti
