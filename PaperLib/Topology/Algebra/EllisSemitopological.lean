/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

import PaperLib.Topology.Algebra.CompactRightTopological
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UrysohnsLemma

/-!
# Ellis's Theorem on Compact Hausdorff Semitopological Groups

This module proves **Ellis's theorem** (Ellis, *Duke Math. J.* 24, 1957, Theorem 2): every
compact Hausdorff semitopological group is a topological group.

## Main results

- `ContinuousInv.of_compactSpace_t2_continuousMul`,
  `IsTopologicalGroup.of_compactSpace_t2_continuousMul`: every compact Hausdorff paratopological
  group is a topological group (Numakura's theorem via compactness of `{(x, y) | x * y = 1}`).
- `TopologicalSpace.exists_jointContinuousAt_of_separatelyContinuous_metric`: every separately
  continuous real-valued function on a product of nonempty compact metric spaces admits a point of
  joint continuity.
- `IsTopologicalGroup.of_compactSpace_metricSpace_separatelyContinuousMul`: every compact metric
  semitopological group is a topological group.
- `IsTopologicalGroup.of_compactSpace_t2_separatelyContinuousMul`: **Ellis's theorem**, proving
  that every compact Hausdorff semitopological group is a topological group.

## References

- [R. Ellis, *Locally compact transformation groups*][ellis1957], *Duke Math. J.* **24** (1957),
  119–125, doi:10.1215/S0012-7094-57-02417-1.
- [I. Namioka, *Separate continuity and joint continuity*][namioka1974], *Pacific J. Math.* **51**
  (1974), 515–531, doi:10.2140/pjm.1974.51.515.
- [A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*][at2008]
  (2008), Atlantis Studies in Mathematics, doi:10.2991/978-94-91216-35-0.
- [J. F. Berglund, H. D. Junghenn, and P. Milnes, *Compact Right Topological Semigroups and
  Generalizations of Almost Periodicity*][bjm1978] (1978), Lecture Notes in Mathematics 663,
  Springer, doi:10.1007/BFb0061381.

## Tags

semitopological group, paratopological group, topological group, Ellis's theorem, joint continuity
-/

public section

open Filter Set Topology

/-! ### Compact Hausdorff paratopological groups are topological groups -/

/-- Every compact Hausdorff group with jointly continuous multiplication has continuous
inversion. -/
theorem ContinuousInv.of_compactSpace_t2_continuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [ContinuousMul G] : ContinuousInv G := by
  let S : Set (G × G) := {p | p.1 * p.2 = 1}
  have hSclosed : IsClosed S := isClosed_eq continuous_mul continuous_const
  have hScomp : IsCompact S := hSclosed.isCompact
  have _ : CompactSpace S := isCompact_iff_compactSpace.1 hScomp
  let π : S ≃ G :=
    { toFun := fun p ↦ p.1.1
      invFun := fun x ↦ ⟨(x, x⁻¹), mul_inv_cancel x⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        (mul_left_cancel (p.2.trans (mul_inv_cancel p.1.1).symm)).symm)
      right_inv := fun _ ↦ rfl }
  have hπcont : Continuous π := continuous_fst.comp continuous_subtype_val
  let e : S ≃ₜ G := hπcont.homeoOfEquivCompactToT2
  have hinv_eq : (fun x : G ↦ x⁻¹) = Prod.snd ∘ Subtype.val ∘ e.symm := by
    ext x
    have hprod : (e.symm x).1.1 * (e.symm x).1.2 = 1 := (e.symm x).2
    have hfst : π (e.symm x) = x := e.apply_symm_apply x
    change (e.symm x).1.1 = x at hfst
    rw [hfst] at hprod
    exact mul_left_cancel ((mul_inv_cancel x).trans hprod.symm)
  refine ⟨?_⟩
  rw [hinv_eq]
  exact continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)

/-- Every compact Hausdorff paratopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_t2_continuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G] : IsTopologicalGroup G :=
  have _ : ContinuousInv G := ContinuousInv.of_compactSpace_t2_continuousMul G
  { continuous_mul := continuous_mul
    continuous_inv := continuous_inv }

/-! ### Joint continuity on compact metric spaces -/

private def oscOpenSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y → ℝ) (ε : ℝ) : Set (X × Y) :=
  ⋃₀ {P : Set (X × Y) | ∃ U V, IsOpen U ∧ IsOpen V ∧ P = U ×ˢ V ∧
    ∀ p ∈ P, ∀ q ∈ P, |f p.1 p.2 - f q.1 q.2| ≤ ε}

private lemma isOpen_oscOpenSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y → ℝ) (ε : ℝ) : IsOpen (oscOpenSet f ε) := by
  refine isOpen_sUnion ?_
  rintro _ ⟨U, V, hUo, hVo, rfl, _⟩
  exact hUo.prod hVo

private structure OscStep {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U₀ : Set X) (V₀ : Set Y) where
  U : Set X
  V : Set Y
  p₁ : X × Y
  p₂ : X × Y
  side : Bool
  hUo : IsOpen U
  hUne : U.Nonempty
  hUU₀ : U ⊆ U₀
  hVo : IsOpen V
  hVne : V.Nonempty
  hVV₀ : V ⊆ V₀

private structure OscNext {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y → ℝ) (ε r : ℝ) (U₀ : Set X) (V₀ : Set Y) (s : OscStep U₀ V₀) where
  step : OscStep U₀ V₀
  hU_cl : closure step.U ⊆ s.U
  hU_ball : step.U ⊆ Metric.ball step.p₁.1 r
  hV_cl : closure step.V ⊆ s.V
  hV_ball : step.V ⊆ Metric.ball step.p₁.2 r
  hp₁_mem : step.p₁ ∈ step.U ×ˢ step.V
  hp₂_mem : step.p₂ ∈ s.U ×ˢ s.V
  hosc_lower :
    if step.side then ∀ y ∈ step.V, ε / 2 < |f step.p₂.1 y - f step.p₁.1 y|
    else ∀ x ∈ step.U, ε / 2 < |f x step.p₂.2 - f x step.p₁.2|

private lemma metric_shrink_open_nhds {X : Type*} [MetricSpace X] {x : X} {W : Set X}
    (hWo : IsOpen W) (hxW : x ∈ W) {r : ℝ} (hr : 0 < r) :
    ∃ U' : Set X, IsOpen U' ∧ x ∈ U' ∧ closure U' ⊆ W ∧ U' ⊆ Metric.ball x r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWo x hxW
  let δ' : ℝ := min (δ / 2) (r / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  refine ⟨Metric.ball x δ', Metric.isOpen_ball, Metric.mem_ball_self hδ', ?_, ?_⟩
  · refine (Metric.closure_ball_subset_closedBall).trans fun y hy ↦ hball ?_
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith))

private lemma tendsto_of_dist_lt_two_div {α : Type*} [PseudoMetricSpace α]
    {u v : ℕ → α} {a : α}
    (huv : ∀ n, dist (u n) (v n) < 1 / (n + 1 : ℝ))
    (hav : ∀ n, dist a (v n) < 1 / (n + 1 : ℝ)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ le_of_lt ?_) hdist
  calc
    dist (u n) a ≤ dist (u n) (v n) + dist (v n) a := dist_triangle _ _ _
    _ < 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by
      rw [dist_comm (v n) a]
      exact add_lt_add (huv n) (hav n)
    _ = 2 / (n + 1 : ℝ) := by ring

private lemma dense_oscOpenSet_metric {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (f : X → Y → ℝ)
    (hfX : ∀ y, Continuous (fun x ↦ f x y)) (hfY : ∀ x, Continuous (f x))
    {ε : ℝ} (hε : 0 < ε) : Dense (oscOpenSet f ε) := by
  rw [dense_iff_inter_open]
  intro O hOo hOne
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hOne
  rw [isOpen_prod_iff] at hOo
  obtain ⟨U₀, V₀, hU₀o, hV₀o, hx₀U₀, hy₀V₀, hsubO⟩ := hOo x₀ y₀ hxy₀
  by_contra hdisj
  -- Step 1: Every nonempty open subrectangle inside `U₀ × V₀` has oscillation > `ε`.
  have hno_rect : ∀ U V, IsOpen U → U.Nonempty → U ⊆ U₀ → IsOpen V → V.Nonempty → V ⊆ V₀ →
      ∃ x₁ ∈ U, ∃ y₁ ∈ V, ∃ x₂ ∈ U, ∃ y₂ ∈ V, ε < |f x₂ y₂ - f x₁ y₁| := by
    intro U V hUo hUne hUU₀ hVo hVne hVV₀
    by_contra hall
    push Not at hall
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨y, hyV⟩ := hVne
    refine hdisj ⟨(x, y), hsubO ⟨hUU₀ hxU, hVV₀ hyV⟩, ?_⟩
    refine Set.mem_sUnion.2 ⟨U ×ˢ V, ⟨U, V, hUo, hVo, rfl, ?_⟩, ⟨hxU, hyV⟩⟩
    rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
    exact hall a₂ ha₂ b₂ hb₂ a₁ ha₁ b₁ hb₁
  -- Step 2: Refine any open subrectangle by splitting the > `ε` jump along one coordinate.
  have hstep : ∀ (s : OscStep U₀ V₀) (r : ℝ), 0 < r →
      Nonempty (OscNext f ε r U₀ V₀ s) := by
    intro s r hr
    obtain ⟨x₁, hx₁U, y₁, hy₁V, x₂, hx₂U, y₂, hy₂V, hgt⟩ :=
      hno_rect s.U s.V s.hUo s.hUne s.hUU₀ s.hVo s.hVne s.hVV₀
    have htri : |f x₂ y₂ - f x₁ y₁| ≤ |f x₂ y₁ - f x₁ y₁| + |f x₂ y₂ - f x₂ y₁| := by
      have := abs_add_le (f x₂ y₁ - f x₁ y₁) (f x₂ y₂ - f x₂ y₁)
      simpa [sub_add_sub_cancel] using this
    by_cases hcase : ε / 2 < |f x₂ y₁ - f x₁ y₁|
    · have hcont_y : Continuous (fun y ↦ |f x₂ y - f x₁ y|) := ((hfY x₂).sub (hfY x₁)).abs
      have hopen_y : IsOpen {y : Y | ε / 2 < |f x₂ y - f x₁ y|} :=
        isOpen_lt continuous_const hcont_y
      obtain ⟨U', hU'o, hx₁U', hU'cl, hU'ball⟩ := metric_shrink_open_nhds s.hUo hx₁U hr
      obtain ⟨V', hV'o, hy₁V', hV'cl, hV'ball⟩ :=
        metric_shrink_open_nhds (s.hVo.inter hopen_y) ⟨hy₁V, hcase⟩ hr
      refine ⟨⟨⟨U', V', (x₁, y₁), (x₂, y₁), true, hU'o, ⟨x₁, hx₁U'⟩,
        (subset_closure.trans hU'cl).trans s.hUU₀, hV'o, ⟨y₁, hy₁V'⟩,
        (subset_closure.trans (hV'cl.trans Set.inter_subset_left)).trans s.hVV₀⟩,
        hU'cl, hU'ball, hV'cl.trans Set.inter_subset_left, hV'ball,
        ⟨hx₁U', hy₁V'⟩, ⟨hx₂U, hy₁V⟩, ?_⟩⟩
      intro y hyV'
      exact (hV'cl (subset_closure hyV')).2
    · have hcase2 : ε / 2 < |f x₂ y₂ - f x₂ y₁| := by linarith
      have hcont_x : Continuous (fun x ↦ |f x y₂ - f x y₁|) := ((hfX y₂).sub (hfX y₁)).abs
      have hopen_x : IsOpen {x : X | ε / 2 < |f x y₂ - f x y₁|} :=
        isOpen_lt continuous_const hcont_x
      obtain ⟨U', hU'o, hx₂U', hU'cl, hU'ball⟩ :=
        metric_shrink_open_nhds (s.hUo.inter hopen_x) ⟨hx₂U, hcase2⟩ hr
      obtain ⟨V', hV'o, hy₁V', hV'cl, hV'ball⟩ := metric_shrink_open_nhds s.hVo hy₁V hr
      refine ⟨⟨⟨U', V', (x₂, y₁), (x₂, y₂), false, hU'o, ⟨x₂, hx₂U'⟩,
        (subset_closure.trans (hU'cl.trans Set.inter_subset_left)).trans s.hUU₀,
        hV'o, ⟨y₁, hy₁V'⟩, (subset_closure.trans hV'cl).trans s.hVV₀⟩,
        hU'cl.trans Set.inter_subset_left, hU'ball, hV'cl, hV'ball,
        ⟨hx₂U', hy₁V'⟩, ⟨hx₂U, hy₂V⟩, ?_⟩⟩
      intro x hxU'
      exact (hU'cl (subset_closure hxU')).2
  -- Step 3: Build nested compact closures intersecting at `(a, b)` and shrinking to radius 0.
  let s₀ : OscStep U₀ V₀ :=
    ⟨U₀, V₀, (x₀, y₀), (x₀, y₀), true, hU₀o, ⟨x₀, hx₀U₀⟩, Set.Subset.rfl,
      hV₀o, ⟨y₀, hy₀V₀⟩, Set.Subset.rfl⟩
  let seq : ℕ → OscStep U₀ V₀ := Nat.rec s₀ fun n s ↦
    (Classical.choice (hstep s (1 / (n + 1 : ℝ)) (by positivity))).step
  let hnext (n : ℕ) : OscNext f ε (1 / (n + 1 : ℝ)) U₀ V₀ (seq n) :=
    Classical.choice (hstep (seq n) (1 / (n + 1 : ℝ)) (by positivity))
  let U : ℕ → Set X := fun n ↦ (seq (n + 1)).U
  let V : ℕ → Set Y := fun n ↦ (seq (n + 1)).V
  let p₁ : ℕ → X × Y := fun n ↦ (seq (n + 1)).p₁
  let p₂ : ℕ → X × Y := fun n ↦ (seq (n + 1)).p₂
  let side : ℕ → Bool := fun n ↦ (seq (n + 1)).side
  have hUanti : ∀ n, closure (U (n + 1)) ⊆ closure (U n) := fun n ↦
    (hnext (n + 1)).hU_cl.trans subset_closure
  have hVanti : ∀ n, closure (V (n + 1)) ⊆ closure (V n) := fun n ↦
    (hnext (n + 1)).hV_cl.trans subset_closure
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (U n)) hUanti
    (fun n ↦ (seq (n + 1)).hUne.closure)
    isClosed_closure.isCompact
    (fun _ ↦ isClosed_closure)
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (V n)) hVanti
    (fun n ↦ (seq (n + 1)).hVne.closure)
    isClosed_closure.isCompact
    (fun _ ↦ isClosed_closure)
  have haU : ∀ n, a ∈ U n := fun n ↦
    (hnext (n + 1)).hU_cl (Set.mem_iInter.1 ha (n + 1))
  have hbV : ∀ n, b ∈ V n := fun n ↦
    (hnext (n + 1)).hV_cl (Set.mem_iInter.1 hb (n + 1))
  have hp₂U : ∀ n, (p₂ (n + 1)).1 ∈ U n := fun n ↦ (hnext (n + 1)).hp₂_mem.1
  have hp₂V : ∀ n, (p₂ (n + 1)).2 ∈ V n := fun n ↦ (hnext (n + 1)).hp₂_mem.2
  have hUball : ∀ n, U n ⊆ Metric.ball (p₁ n).1 (1 / (n + 1 : ℝ)) :=
    fun n ↦ (hnext n).hU_ball
  have hVball : ∀ n, V n ⊆ Metric.ball (p₁ n).2 (1 / (n + 1 : ℝ)) :=
    fun n ↦ (hnext n).hV_ball
  have hp₁_tendsto_a : Tendsto (fun n ↦ (p₁ n).1) atTop (𝓝 a) :=
    tendsto_of_dist_lt_two_div
      (fun n ↦ by rw [dist_self]; positivity)
      (fun n ↦ Metric.mem_ball.1 (hUball n (haU n)))
  have hp₂_tendsto_a : Tendsto (fun n ↦ (p₂ (n + 1)).1) atTop (𝓝 a) :=
    tendsto_of_dist_lt_two_div
      (fun n ↦ Metric.mem_ball.1 (hUball n (hp₂U n)))
      (fun n ↦ Metric.mem_ball.1 (hUball n (haU n)))
  have hp₁_tendsto_b : Tendsto (fun n ↦ (p₁ n).2) atTop (𝓝 b) :=
    tendsto_of_dist_lt_two_div
      (fun n ↦ by rw [dist_self]; positivity)
      (fun n ↦ Metric.mem_ball.1 (hVball n (hbV n)))
  have hp₂_tendsto_b : Tendsto (fun n ↦ (p₂ (n + 1)).2) atTop (𝓝 b) :=
    tendsto_of_dist_lt_two_div
      (fun n ↦ Metric.mem_ball.1 (hVball n (hp₂V n)))
      (fun n ↦ Metric.mem_ball.1 (hVball n (hbV n)))
  -- Step 4: Pigeonhole on `side` gives an infinite subsequence contradicting separate continuity.
  by_cases htrue : {n : ℕ | side (n + 1) = true}.Infinite
  · have hlim : Tendsto (fun n ↦ |f (p₂ (n + 1)).1 b - f (p₁ (n + 1)).1 b|) atTop (𝓝 0) := by
      have h1 := ((hfX b).continuousAt.tendsto.comp hp₂_tendsto_a).sub
        ((hfX b).continuousAt.tendsto.comp (hp₁_tendsto_a.comp (tendsto_add_atTop_nat 1)))
      simpa using h1.abs
    have hev : ∀ᶠ n in atTop, |f (p₂ (n + 1)).1 b - f (p₁ (n + 1)).1 b| < ε / 2 :=
      hlim.eventually (Iio_mem_nhds (by positivity))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨n, hn_side, hnN⟩ := htrue.exists_gt N
    have hprop := (hnext (n + 1)).hosc_lower
    change if side (n + 1) then _ else _ at hprop
    split_ifs at hprop with hif
    · have hgt_n := hprop b (hbV (n + 1))
      linarith [hN n hnN.le]
    · exact (hif hn_side).elim
  · have hfalse : {n : ℕ | side (n + 1) = false}.Infinite := by
      have hfin : {n : ℕ | side (n + 1) = true}.Finite := Set.not_infinite.1 htrue
      intro hfinF
      have huniv : (Set.univ : Set ℕ) ⊆
          {n : ℕ | side (n + 1) = true} ∪ {n : ℕ | side (n + 1) = false} := by
        intro n _
        cases side (n + 1) <;> simp
      exact Set.infinite_univ ((hfin.union hfinF).subset huniv)
    have hlim : Tendsto (fun n ↦ |f a (p₂ (n + 1)).2 - f a (p₁ (n + 1)).2|) atTop (𝓝 0) := by
      have h1 := ((hfY a).continuousAt.tendsto.comp hp₂_tendsto_b).sub
        ((hfY a).continuousAt.tendsto.comp (hp₁_tendsto_b.comp (tendsto_add_atTop_nat 1)))
      simpa using h1.abs
    have hev : ∀ᶠ n in atTop, |f a (p₂ (n + 1)).2 - f a (p₁ (n + 1)).2| < ε / 2 :=
      hlim.eventually (Iio_mem_nhds (by positivity))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨n, hn_side, hnN⟩ := hfalse.exists_gt N
    have hprop := (hnext (n + 1)).hosc_lower
    change if side (n + 1) then _ else _ at hprop
    split_ifs at hprop with hif
    · exact (Bool.eq_false_iff.1 hn_side hif).elim
    · have hgt_n := hprop a (haU (n + 1))
      linarith [hN n hnN.le]

/-- Every separately continuous real-valued function on a product of nonempty compact metric
spaces admits a point of joint continuity. -/
theorem TopologicalSpace.exists_jointContinuousAt_of_separatelyContinuous_metric {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : X → Y → ℝ) (hfX : ∀ y, Continuous (fun x ↦ f x y)) (hfY : ∀ x, Continuous (f x)) :
    ∃ p : X × Y, ContinuousAt (Function.uncurry f) p := by
  have hdense : Dense (⋂ n : ℕ, oscOpenSet f (1 / (n + 1 : ℝ))) :=
    dense_iInter_of_isOpen_nat
      (fun n ↦ isOpen_oscOpenSet f (1 / (n + 1 : ℝ)))
      (fun n ↦ dense_oscOpenSet_metric f hfX hfY (by positivity))
  obtain ⟨p, hp⟩ := hdense.nonempty
  refine ⟨p, ?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, ⟨U, V, hUo, hVo, rfl, hosc⟩, hpUV⟩ := Set.mem_sUnion.1 (Set.mem_iInter.1 hp n)
  have hnhds : U ×ˢ V ∈ 𝓝 p := (hUo.prod hVo).mem_nhds hpUV
  rw [Metric.nhds_basis_ball.mem_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  have hqUV : q ∈ U ×ˢ V := hball hq
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hosc q hqUV p hpUV) hn

/-! ### Compact metric semitopological groups are topological groups -/

/-- Every compact metric semitopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_metricSpace_separatelyContinuousMul (M : Type*)
    [Group M] [MetricSpace M] [CompactSpace M] [SeparatelyContinuousMul M] :
    IsTopologicalGroup M := by
  have _ : Nonempty M := ⟨1⟩
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq M
  let W : ℕ × ℕ → Set (M × M) := fun k ↦
    oscOpenSet (fun x y : M ↦ dist (x * y) (c k.1)) (1 / (k.2 + 1 : ℝ))
  have hdense : Dense (⋂ k : ℕ × ℕ, W k) :=
    dense_iInter_of_isOpen
      (fun k ↦ isOpen_oscOpenSet _ _)
      (fun k ↦ dense_oscOpenSet_metric _
        (fun y ↦ (continuous_mul_const y).dist continuous_const)
        (fun x ↦ (continuous_const_mul x).dist continuous_const)
        (by positivity))
  obtain ⟨⟨a, b⟩, hab⟩ := hdense.nonempty
  have hcont_ab : ContinuousAt (fun p : M × M ↦ p.1 * p.2) (a, b) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨k₁, hk₁⟩ := hc.exists_dist_lt (a * b) hε3
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hε3
    obtain ⟨P, ⟨U, V, hUo, hVo, rfl, hosc⟩, habUV⟩ :=
      Set.mem_sUnion.1 (Set.mem_iInter.1 hab (k₁, k₂))
    have hnhds : U ×ˢ V ∈ 𝓝 (a, b) := (hUo.prod hVo).mem_nhds habUV
    rw [Metric.nhds_basis_ball.mem_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
    have hqUV : q ∈ U ×ˢ V := hball hq
    have hdiff : |dist (q.1 * q.2) (c k₁) - dist (a * b) (c k₁)| < ε / 3 :=
      lt_of_le_of_lt (hosc q hqUV (a, b) habUV) hk₂
    have h1 : dist (q.1 * q.2) (c k₁) ≤ dist (a * b) (c k₁) +
        |dist (q.1 * q.2) (c k₁) - dist (a * b) (c k₁)| := by
      linarith [le_abs_self (dist (q.1 * q.2) (c k₁) - dist (a * b) (c k₁))]
    calc
      dist (q.1 * q.2) (a * b) ≤ dist (q.1 * q.2) (c k₁) + dist (c k₁) (a * b) :=
        dist_triangle _ _ _
      _ = dist (q.1 * q.2) (c k₁) + dist (a * b) (c k₁) := by rw [dist_comm (c k₁) (a * b)]
      _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
      _ = ε := by ring
  have hmul : ContinuousMul M := by
    refine ⟨?_⟩
    rw [continuous_iff_continuousAt]
    rintro ⟨g, h⟩
    let L : M × M → M × M := fun p ↦ (a * g⁻¹ * p.1, p.2 * h⁻¹ * b)
    let R : M → M := fun z ↦ (g * a⁻¹) * z * (b⁻¹ * h)
    have hL : ContinuousAt L (g, h) :=
      ((continuous_const_mul (a * g⁻¹)).comp continuous_fst).continuousAt.prodMk
        ((continuous_mul_const b).comp
          ((continuous_mul_const h⁻¹).comp continuous_snd)).continuousAt
    have hLab : L (g, h) = (a, b) := by
      simp [L, mul_assoc]
    have hR : Continuous R :=
      (continuous_mul_const (b⁻¹ * h)).comp (continuous_const_mul (g * a⁻¹))
    have hcomp : (fun p : M × M ↦ p.1 * p.2) = R ∘ (fun p : M × M ↦ p.1 * p.2) ∘ L := by
      ext ⟨x, y⟩
      simp only [Function.comp_apply, L, R]
      group
    rw [hcomp]
    refine hR.continuousAt.comp (ContinuousAt.comp ?_ hL)
    rwa [hLab]
  exact IsTopologicalGroup.of_compactSpace_t2_continuousMul M

/-! ### Equicontinuity of translates and Ellis's theorem -/

private lemma closure_subgroup_mul_mem {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (F : Subgroup G)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ closure (F : Set G)) (hh₂ : h₂ ∈ closure (F : Set G)) :
    h₁ * h₂ ∈ closure (F : Set G) := by
  have _ : IsRightTopologicalSemigroup G := IsRightTopologicalSemigroup.of_separatelyContinuousMul
  have hsub : (F.toSubsemigroup : Set G) ⊆ topologicalCentre G := by
    rw [topologicalCentre_eq_top_of_separatelyContinuousMul]
    exact Set.subset_univ _
  exact F.toSubsemigroup.closure_mul_mem_of_subset_topologicalCentre hsub hh₁ hh₂

private def closureSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] (F : Subgroup G) : Subgroup G where
  carrier := closure (F : Set G)
  one_mem' := subset_closure F.one_mem
  mul_mem' hh₁ hh₂ := closure_subgroup_mul_mem F hh₁ hh₂
  inv_mem' {h} hh := by
    have _ : IsRightTopologicalSemigroup G := IsRightTopologicalSemigroup.of_separatelyContinuousMul
    let I : Set G := (Homeomorph.mulRight h) '' closure (F : Set G)
    have hI_comp : IsCompact I := isClosed_closure.isCompact.image (continuous_mul_const h)
    let SI : Subsemigroup G :=
      { carrier := I
        mul_mem' := by
          rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          refine ⟨x₁ * (h * x₂),
            closure_subgroup_mul_mem F hx₁ (closure_subgroup_mul_mem F hh hx₂), ?_⟩
          simp [mul_assoc] }
    have _ : Nonempty SI := ⟨⟨1 * h, 1, subset_closure F.one_mem, rfl⟩⟩
    have _ : CompactSpace SI := isCompact_iff_compactSpace.1 hI_comp
    obtain ⟨e, he⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := SI)
    have he_mul : (e : G) * (e : G) = (e : G) := congrArg Subtype.val he.eq
    have he1 : (e : G) = 1 := mul_left_cancel (he_mul.trans (mul_one (e : G)).symm)
    obtain ⟨x, hxH, hxh⟩ := e.2
    rw [he1] at hxh
    have hinv_eq : h⁻¹ = x := inv_eq_of_mul_eq_one_left hxh
    rwa [hinv_eq]

private lemma left_translate_equicontinuous_at_one {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G]
    (φ : G → ℝ) (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ x ∈ W, ∀ a : G, |φ (a * x) - φ a| ≤ ε := by
  classical
  by_contra hcontra
  have hnot_nhds : ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ x ∈ U, ∃ a : G, ε < |φ (a * x) - φ a| := by
    intro U hUo h1U
    by_contra hall
    push Not at hall
    exact hcontra ⟨U, hUo, h1U, hall⟩
  -- Step 1: Build nested finite subsets `Fseq n` and counterexample pairs `(xseq n, aseq n)`.
  let nextPair : (n : ℕ) → (F : Finset G) → Σ' (xa : G × G),
      (∀ u ∈ F, ∀ v ∈ F, |φ (u * xa.1 * v) - φ (u * v)| < 1 / (n + 1 : ℝ)) ∧
      ε < |φ (xa.2 * xa.1) - φ xa.2| := fun n F ↦ by
    let U : Set G :=
      ⋂ (p : F × F), {x : G | |φ (p.1.1 * x * p.2.1) - φ (p.1.1 * p.2.1)| < 1 / (n + 1 : ℝ)}
    have hUo : IsOpen U := by
      refine isOpen_iInter_of_finite fun p ↦ ?_
      have hc : Continuous (fun x : G ↦ |φ (p.1.1 * x * p.2.1) - φ (p.1.1 * p.2.1)|) :=
        ((hφ.comp ((continuous_mul_const p.2.1).comp (continuous_const_mul p.1.1))).sub
          continuous_const).abs
      exact isOpen_lt hc continuous_const
    have h1U : (1 : G) ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, mul_one, sub_self, abs_zero]
      intro _
      positivity
    have hex := hnot_nhds U hUo h1U
    let x := Classical.choose hex
    have hx := Classical.choose_spec hex
    let a := Classical.choose hx.2
    have ha := Classical.choose_spec hx.2
    refine ⟨(x, a), fun u hu v hv ↦ ?_, ha⟩
    exact Set.mem_iInter.1 hx.1 ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  let Fseq : ℕ → Finset G := Nat.rec {1} fun n F ↦
    let xa := (nextPair n F).1
    F ∪ {xa.1, xa.2} ∪ F.image (·⁻¹) ∪ (F ×ˢ F).image (fun p ↦ p.1 * p.2)
  let xseq : ℕ → G := fun n ↦ (nextPair n (Fseq n)).1.1
  let aseq : ℕ → G := fun n ↦ (nextPair n (Fseq n)).1.2
  have hF_succ : ∀ n, Fseq n ⊆ Fseq (n + 1) := fun _ _ hz ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hF_mono : Monotone Fseq := monotone_nat_of_le_succ hF_succ
  let Fall : Subgroup G :=
    { carrier := {g : G | ∃ n, g ∈ Fseq n}
      one_mem' := ⟨0, Finset.mem_singleton_self 1⟩
      mul_mem' := by
        rintro u v ⟨n₁, hu⟩ ⟨n₂, hv⟩
        refine ⟨max n₁ n₂ + 1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(u, v), ?_, rfl⟩)⟩
        exact Finset.mem_product.2 ⟨hF_mono (le_max_left _ _) hu, hF_mono (le_max_right _ _) hv⟩
      inv_mem' := by
        rintro u ⟨n, hu⟩
        refine ⟨n + 1, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image.2 ⟨u, hu, rfl⟩ }
  have hx_mem_Fall : ∀ n, xseq n ∈ Fall := fun n ↦ by
    refine ⟨n + 1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))⟩
    simp [Fseq, xseq]
  have ha_mem_Fall : ∀ n, aseq n ∈ Fall := fun n ↦ by
    refine ⟨n + 1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))⟩
    simp [Fseq, aseq]
  -- Step 2: Enumerate the countable family `Ψ` of two-sided `Fall`-translates of `φ`.
  let Ψ : Set (G → ℝ) := {f : G → ℝ | ∃ u ∈ Fall, ∃ v ∈ Fall, f = fun g ↦ φ (u * g * v)}
  have hΨ_ne : Ψ.Nonempty := ⟨φ, 1, Fall.one_mem, 1, Fall.one_mem, by ext g; simp⟩
  have hΨ_cnt : Ψ.Countable := by
    have hFall_cnt : (Fall : Set G).Countable := by
      have heq : (Fall : Set G) = ⋃ n : ℕ, {g : G | g ∈ Fseq n} := by ext g; simp [Fall]
      rw [heq]
      exact Set.countable_iUnion fun n ↦ (Finset.finite_toSet (Fseq n)).countable
    have := hFall_cnt.to_subtype
    have hsub : Ψ ⊆ Set.range (fun p : Fall × Fall ↦ fun g : G ↦ φ (p.1.1 * g * p.2.1)) := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
    exact (Set.countable_range _).mono hsub
  obtain ⟨ψ, hψ_enum⟩ := hΨ_cnt.exists_eq_range hΨ_ne
  have hψ_spec : ∀ k : ℕ, ∃ u ∈ Fall, ∃ v ∈ Fall, ψ k = fun g ↦ φ (u * g * v) := by
    intro k
    have hk : ψ k ∈ Ψ := hψ_enum ▸ Set.mem_range_self k
    exact hk
  have hψ_cont : ∀ k : ℕ, Continuous (ψ k) := by
    intro k
    obtain ⟨u, _, v, _, hk⟩ := hψ_spec k
    rw [hk]
    exact hφ.comp ((continuous_mul_const v).comp (continuous_const_mul u))
  -- Step 3: Form the compact subgroup `H := closure Fall` and its compact metric quotient `M`.
  let H : Subgroup G := closureSubgroup Fall
  have hH_closed : IsClosed (H : Set G) := isClosed_closure
  have hH_comp : IsCompact (H : Set G) := hH_closed.isCompact
  have _ : CompactSpace H := isCompact_iff_compactSpace.1 hH_comp
  let π : G → (ℕ → ℝ) := fun z k ↦ ψ k z
  have hπ_cont : Continuous π := continuous_pi hψ_cont
  let M := π '' (H : Set G)
  have hMcomp : IsCompact M := hH_comp.image hπ_cont
  have _ : CompactSpace M := isCompact_iff_compactSpace.1 hMcomp
  have _ : Nonempty M := ⟨⟨π 1, 1, H.one_mem, rfl⟩⟩
  have _ : TopologicalSpace.MetrizableSpace M := UniformSpace.metrizableSpace
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let πH : H → M := fun h ↦ ⟨π h.1, h.1, h.2, rfl⟩
  have hπH_cont : Continuous πH := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨_, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hπH_quot : Topology.IsQuotientMap πH :=
    hπH_cont.isClosedMap.isQuotientMap hπH_cont hπH_surj
  -- Step 4: Transfer the group law from `H` to `M` and apply the compact metric theorem.
  have hπH_eq_iff : ∀ h₁ h₂ : H, πH h₁ = πH h₂ ↔
      ∀ u ∈ Fall, ∀ v ∈ Fall, φ (u * h₁.1 * v) = φ (u * h₂.1 * v) := by
    intro h₁ h₂
    constructor
    · intro heq u hu v hv
      have hmem : (fun g ↦ φ (u * g * v)) ∈ Ψ := ⟨u, hu, v, hv, rfl⟩
      rw [hψ_enum] at hmem
      obtain ⟨k, hk⟩ := hmem
      simpa [πH, π, hk] using congrArg (fun w : M ↦ w.1 k) heq
    · intro hall
      apply Subtype.ext
      ext k
      obtain ⟨u, hu, v, hv, hk⟩ := hψ_spec k
      simpa [πH, π, hk] using hall u hu v hv
  have hπH_left_mul : ∀ {h₁ h₂ : H}, πH h₁ = πH h₂ → ∀ a : H, φ (a.1 * h₁.1) = φ (a.1 * h₂.1) := by
    intro h₁ h₂ hh a
    have hagree : ∀ u ∈ Fall, φ (u * h₁.1) = φ (u * h₂.1) := fun u hu ↦ by
      simpa using (hπH_eq_iff h₁ h₂).1 hh u hu 1 Fall.one_mem
    have hcl_eq : EqOn (fun z : G ↦ φ (z * h₁.1)) (fun z : G ↦ φ (z * h₂.1)) (H : Set G) :=
      EqOn.closure hagree (hφ.comp (continuous_mul_const h₁.1))
        (hφ.comp (continuous_mul_const h₂.1))
    exact hcl_eq a.2
  have hπH_right_mul : ∀ {h₁ h₂ : H}, πH h₁ = πH h₂ → ∀ b : H, φ (h₁.1 * b.1) = φ (h₂.1 * b.1) := by
    intro h₁ h₂ hh b
    have hagree : ∀ v ∈ Fall, φ (h₁.1 * v) = φ (h₂.1 * v) := fun v hv ↦ by
      simpa using (hπH_eq_iff h₁ h₂).1 hh 1 Fall.one_mem v hv
    have hcl_eq : EqOn (fun z : G ↦ φ (h₁.1 * z)) (fun z : G ↦ φ (h₂.1 * z)) (H : Set G) :=
      EqOn.closure hagree (hφ.comp (continuous_const_mul h₁.1))
        (hφ.comp (continuous_const_mul h₂.1))
    exact hcl_eq b.2
  have hmul_cong : ∀ h₁ h₂ k₁ k₂ : H, πH h₁ = πH h₂ → πH k₁ = πH k₂ →
      πH (h₁ * k₁) = πH (h₂ * k₂) := by
    intro h₁ h₂ k₁ k₂ hh hk
    rw [hπH_eq_iff]
    intro u hu v hv
    let uH : H := ⟨u, subset_closure hu⟩
    let vH : H := ⟨v, subset_closure hv⟩
    have hs1 : φ ((u * h₁.1) * (k₁.1 * v)) = φ ((u * h₁.1) * (k₂.1 * v)) := by
      have hkv : πH (k₁ * vH) = πH (k₂ * vH) := by
        rw [hπH_eq_iff] at hk ⊢
        intro a ha b hb
        simpa [mul_assoc, uH, vH] using hk a ha (v * b) (Fall.mul_mem hv hb)
      exact hπH_left_mul hkv (uH * h₁)
    have hs2 : φ ((u * h₁.1) * (k₂.1 * v)) = φ ((u * h₂.1) * (k₂.1 * v)) := by
      have huh : πH (uH * h₁) = πH (uH * h₂) := by
        rw [hπH_eq_iff] at hh ⊢
        intro a ha b hb
        simpa [mul_assoc, uH, vH] using hh (a * u) (Fall.mul_mem ha hu) b hb
      exact hπH_right_mul huh (k₂ * vH)
    simpa [mul_assoc] using hs1.trans hs2
  let liftH (w : M) : H := Classical.choose (hπH_surj w)
  have hliftH : ∀ w : M, πH (liftH w) = w := fun w ↦ Classical.choose_spec (hπH_surj w)
  have hπH_lift_mul : ∀ a b : H, πH (liftH (πH a) * liftH (πH b)) = πH (a * b) := fun a b ↦
    hmul_cong (liftH (πH a)) a (liftH (πH b)) b (hliftH _) (hliftH _)
  let instGroupM : Group M :=
    { mul := fun w₁ w₂ ↦ πH (liftH w₁ * liftH w₂)
      mul_assoc := fun w₁ w₂ w₃ ↦ by
        obtain ⟨h₁, rfl⟩ := hπH_surj w₁
        obtain ⟨h₂, rfl⟩ := hπH_surj w₂
        obtain ⟨h₃, rfl⟩ := hπH_surj w₃
        have hL := hmul_cong _ (h₁ * h₂) (liftH (πH h₃)) h₃
          ((hliftH _).trans (hπH_lift_mul h₁ h₂)) (hliftH _)
        have hR := hmul_cong (liftH (πH h₁)) h₁ _ (h₂ * h₃)
          (hliftH _) ((hliftH _).trans (hπH_lift_mul h₂ h₃))
        change πH (liftH (πH (liftH (πH h₁) * liftH (πH h₂))) * liftH (πH h₃)) =
          πH (liftH (πH h₁) * liftH (πH (liftH (πH h₂) * liftH (πH h₃))))
        rw [hL, hR, mul_assoc]
      one := πH 1
      one_mul := fun w ↦ by
        obtain ⟨h, rfl⟩ := hπH_surj w
        change πH (liftH (πH 1) * liftH (πH h)) = πH h
        rw [hπH_lift_mul 1 h, one_mul]
      mul_one := fun w ↦ by
        obtain ⟨h, rfl⟩ := hπH_surj w
        change πH (liftH (πH h) * liftH (πH 1)) = πH h
        rw [hπH_lift_mul h 1, mul_one]
      inv := fun w ↦ πH (liftH w)⁻¹
      inv_mul_cancel := fun w ↦ by
        obtain ⟨h, rfl⟩ := hπH_surj w
        let h₁ : H := liftH (πH h)
        have hinv : πH h₁⁻¹ = πH h⁻¹ := by
          have h12 := hmul_cong h₁⁻¹ h₁⁻¹ h₁ h rfl (hliftH _)
          have h123 := hmul_cong _ _ h⁻¹ h⁻¹ h12 rfl
          simpa [mul_assoc] using h123.symm
        change πH (liftH (πH h₁⁻¹) * liftH (πH h)) = πH 1
        calc
          πH (liftH (πH h₁⁻¹) * liftH (πH h)) = πH (h₁⁻¹ * h) := hπH_lift_mul h₁⁻¹ h
          _ = πH (liftH (πH h⁻¹) * liftH (πH h)) :=
              hmul_cong h₁⁻¹ (liftH (πH h⁻¹)) h (liftH (πH h))
                (hinv.trans (hliftH _).symm) (hliftH _).symm
          _ = πH (h⁻¹ * h) := hπH_lift_mul h⁻¹ h
          _ = πH 1 := by rw [inv_mul_cancel] }
  have hπH_mul : ∀ h₁ h₂ : H, πH (h₁ * h₂) = @HMul.hMul M M M _ (πH h₁) (πH h₂) := fun h₁ h₂ ↦
    (hπH_lift_mul h₁ h₂).symm
  have hsepM : @SeparatelyContinuousMul M _ instGroupM.toMul :=
    { continuous_const_mul := fun {w₁} ↦ by
        obtain ⟨h₁, rfl⟩ := hπH_surj w₁
        rw [hπH_quot.continuous_iff]
        have hcomp : ((fun w₂ : M ↦ @HMul.hMul M M M _ (πH h₁) w₂) ∘ πH) =
            πH ∘ (fun h₂ : H ↦ h₁ * h₂) := funext fun h₂ ↦ (hπH_mul h₁ h₂).symm
        rw [hcomp]
        exact hπH_cont.comp (((continuous_const_mul h₁.1).comp continuous_subtype_val).subtype_mk _)
      continuous_mul_const := fun {w₂} ↦ by
        obtain ⟨h₂, rfl⟩ := hπH_surj w₂
        rw [hπH_quot.continuous_iff]
        have hcomp : ((fun w₁ : M ↦ @HMul.hMul M M M _ w₁ (πH h₂)) ∘ πH) =
            πH ∘ (fun h₁ : H ↦ h₁ * h₂) := funext fun h₁ ↦ (hπH_mul h₁ h₂).symm
        rw [hcomp]
        exact hπH_cont.comp
          (((continuous_mul_const h₂.1).comp continuous_subtype_val).subtype_mk _) }
  have htopM : @IsTopologicalGroup M _ instGroupM :=
    @IsTopologicalGroup.of_compactSpace_metricSpace_separatelyContinuousMul M instGroupM _ _ hsepM
  -- Step 5: Extract a convergent subsequence of `πH (aseq n)` while `πH (xseq n) → 1` in `M`.
  let useq : ℕ → M := fun n ↦ πH ⟨aseq n, subset_closure (ha_mem_Fall n)⟩
  let vseq : ℕ → M := fun n ↦ πH ⟨xseq n, subset_closure (hx_mem_Fall n)⟩
  obtain ⟨uStar, r, hr_mono, hu_tendsto⟩ := CompactSpace.tendsto_subseq useq
  have hv_tendsto : Tendsto vseq atTop (𝓝 (@One.one M instGroupM.toOne)) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro k
    obtain ⟨u, ⟨n₁, hu⟩, v, ⟨n₂, hv⟩, hk⟩ := hψ_spec k
    let N := max n₁ n₂
    have huN : u ∈ Fseq N := hF_mono (le_max_left _ _) hu
    have hvN : v ∈ Fseq N := hF_mono (le_max_right _ _) hv
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hη
    refine ⟨max N M₀, fun n hn ↦ ?_⟩
    have hu_n : u ∈ Fseq n := hF_mono (le_trans (le_max_left N M₀) hn) huN
    have hv_n : v ∈ Fseq n := hF_mono (le_trans (le_max_left N M₀) hn) hvN
    have hlt := (nextPair n (Fseq n)).2.1 u hu_n v hv_n
    rw [Real.dist_eq]
    have heq_val : (vseq n).1 k - ((@One.one M instGroupM.toOne) : M).1 k =
        φ (u * xseq n * v) - φ (u * v) := by
      simp [vseq, πH, π, hk, instGroupM, One.one]
    rw [heq_val]
    have hM₀le : (M₀ : ℝ) ≤ n := Nat.cast_le.2 (le_trans (le_max_right N M₀) hn)
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (M₀ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_trans hlt (lt_of_le_of_lt hle hM₀)
  have hprod_tendsto : Tendsto (fun i ↦ @HMul.hMul M M M _ (useq (r i)) (vseq (r i)))
      atTop (𝓝 (@HMul.hMul M M M _ uStar (@One.one M instGroupM.toOne))) := by
    have hmul_cont : Continuous (fun p : M × M ↦ @HMul.hMul M M M _ p.1 p.2) :=
      @ContinuousMul.continuous_mul M _ instGroupM.toMul htopM.toContinuousMul
    exact hmul_cont.continuousAt.tendsto.comp
      (hu_tendsto.prodMk_nhds (hv_tendsto.comp hr_mono.tendsto_atTop))
  have hmul_oneM : @HMul.hMul M M M _ uStar (@One.one M instGroupM.toOne) = uStar :=
    @mul_one M instGroupM.toMulOneClass uStar
  rw [hmul_oneM] at hprod_tendsto
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ψ k₀ = φ := by
    have hmem : φ ∈ Ψ := ⟨1, Fall.one_mem, 1, Fall.one_mem, by ext g; simp⟩
    rw [hψ_enum] at hmem
    exact hmem
  have hcoord : Tendsto (fun i ↦
      |((@HMul.hMul M M M _ (useq (r i)) (vseq (r i))) : M).1 k₀ - (useq (r i)).1 k₀|)
      atTop (𝓝 |uStar.1 k₀ - uStar.1 k₀|) := by
    have hc1 : Tendsto (fun i ↦ ((@HMul.hMul M M M _ (useq (r i)) (vseq (r i))) : M).1 k₀)
        atTop (𝓝 (uStar.1 k₀)) :=
      ((continuous_apply k₀).comp continuous_subtype_val).continuousAt.tendsto.comp hprod_tendsto
    have hc2 : Tendsto (fun i ↦ (useq (r i)).1 k₀) atTop (𝓝 (uStar.1 k₀)) :=
      ((continuous_apply k₀).comp continuous_subtype_val).continuousAt.tendsto.comp hu_tendsto
    exact (hc1.sub hc2).abs
  rw [sub_self, abs_zero] at hcoord
  have hev := hcoord.eventually (Iio_mem_nhds hε)
  obtain ⟨i, hi⟩ := hev.exists
  have hgt_i : ε < |φ (aseq (r i) * xseq (r i)) - φ (aseq (r i))| :=
    (nextPair (r i) (Fseq (r i))).2.2
  have heq_coord : ((@HMul.hMul M M M _ (useq (r i)) (vseq (r i))) : M).1 k₀ - (useq (r i)).1 k₀ =
      φ (aseq (r i) * xseq (r i)) - φ (aseq (r i)) := by
    have hmul_ri : @HMul.hMul M M M _ (useq (r i)) (vseq (r i)) =
        πH (⟨aseq (r i), subset_closure (ha_mem_Fall (r i))⟩ *
          ⟨xseq (r i), subset_closure (hx_mem_Fall (r i))⟩) :=
      (hπH_mul ⟨aseq (r i), subset_closure (ha_mem_Fall (r i))⟩
        ⟨xseq (r i), subset_closure (hx_mem_Fall (r i))⟩).symm
    rw [hmul_ri]
    simp [useq, πH, π, hk₀]
  rw [heq_coord] at hi
  linarith

private lemma right_translate_equicontinuous_at_one {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G]
    (φ : G → ℝ) (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ x ∈ W, ∀ b : G, |φ (x * b) - φ b| ≤ ε := by
  have _ : SeparatelyContinuousMul Gᵐᵒᵖ :=
    ⟨fun {a} ↦ MulOpposite.continuous_op.comp ((continuous_mul_const a.unop).comp
      MulOpposite.continuous_unop),
     fun {a} ↦ MulOpposite.continuous_op.comp ((continuous_const_mul a.unop).comp
      MulOpposite.continuous_unop)⟩
  obtain ⟨Wop, hWopo, h1Wop, hbound⟩ :=
    left_translate_equicontinuous_at_one (G := Gᵐᵒᵖ) (φ ∘ MulOpposite.unop)
      (hφ.comp MulOpposite.continuous_unop) hε
  refine ⟨MulOpposite.op ⁻¹' Wop, hWopo.preimage MulOpposite.continuous_op, h1Wop, fun x hx b ↦ ?_⟩
  simpa using hbound (MulOpposite.op x) hx (MulOpposite.op b)

/-- **Ellis's theorem** (Ellis, *Duke Math. J.* 24, 1957, Theorem 2): every compact Hausdorff
semitopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_t2_separatelyContinuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G := by
  have hmul : ContinuousMul G := by
    refine ⟨?_⟩
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, h₀⟩
    rw [continuousAt_def]
    intro U hU
    rw [mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVo, hghV⟩ := hU
    obtain ⟨φ, hφ_gh, hφ_compl, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton hVo.isClosed_compl
        (Set.disjoint_singleton_left.2 (Set.notMem_compl_iff.2 hghV))
    have hφ_cont : Continuous φ := φ.continuous
    have hφ0 : φ (g₀ * h₀) = 0 := hφ_gh rfl
    obtain ⟨W₁, hW₁o, h1W₁, hW₁b⟩ :=
      right_translate_equicontinuous_at_one (fun z ↦ φ (g₀ * z))
        (hφ_cont.comp (continuous_const_mul g₀)) (show (0 : ℝ) < 1 / 3 by positivity)
    have hcont_mid : ContinuousAt (fun x : G ↦ |φ (g₀ * x * h₀) - φ (g₀ * h₀)|) 1 :=
      (((hφ_cont.comp ((continuous_mul_const h₀).comp (continuous_const_mul g₀))).sub
        continuous_const).abs).continuousAt
    have hW₂_nhds : {x : G | |φ (g₀ * x * h₀) - φ (g₀ * h₀)| < 1 / 3} ∈ 𝓝 (1 : G) :=
      hcont_mid (by
        have : |φ (g₀ * 1 * h₀) - φ (g₀ * h₀)| < 1 / 3 := by simp
        exact Iio_mem_nhds this)
    rw [mem_nhds_iff] at hW₂_nhds
    obtain ⟨W₂, hW₂sub, hW₂o, h1W₂⟩ := hW₂_nhds
    let Ug : Set G := (fun g ↦ g₀⁻¹ * g) ⁻¹' W₁
    let Uh : Set G := (fun h ↦ h * h₀⁻¹) ⁻¹' W₂
    have hUgo : IsOpen Ug := hW₁o.preimage (continuous_const_mul g₀⁻¹)
    have hUho : IsOpen Uh := hW₂o.preimage (continuous_mul_const h₀⁻¹)
    have hg₀Ug : g₀ ∈ Ug := by simp [Ug, h1W₁]
    have hh₀Uh : h₀ ∈ Uh := by simp [Uh, h1W₂]
    refine Filter.mem_of_superset ((hUgo.prod hUho).mem_nhds ⟨hg₀Ug, hh₀Uh⟩) ?_
    rintro ⟨g, h⟩ ⟨hg, hh⟩
    apply hVU
    by_contra hnotV
    have hφ1 : φ (g * h) = 1 := hφ_compl hnotV
    have heq_gh : g * h = g₀ * ((g₀⁻¹ * g) * ((h * h₀⁻¹) * h₀)) := by group
    have hb1 : |φ (g₀ * ((g₀⁻¹ * g) * ((h * h₀⁻¹) * h₀))) - φ (g₀ * ((h * h₀⁻¹) * h₀))| ≤ 1 / 3 :=
      hW₁b (g₀⁻¹ * g) hg ((h * h₀⁻¹) * h₀)
    have hb2 : |φ (g₀ * (h * h₀⁻¹) * h₀) - φ (g₀ * h₀)| < 1 / 3 := hW₂sub hh
    have htri : |φ (g * h) - φ (g₀ * h₀)| < 1 := by
      rw [heq_gh]
      calc
        |φ (g₀ * ((g₀⁻¹ * g) * ((h * h₀⁻¹) * h₀))) - φ (g₀ * h₀)|
          ≤ |φ (g₀ * ((g₀⁻¹ * g) * ((h * h₀⁻¹) * h₀))) - φ (g₀ * ((h * h₀⁻¹) * h₀))| +
            |φ (g₀ * (h * h₀⁻¹) * h₀) - φ (g₀ * h₀)| := by
              have := abs_add_le
                (φ (g₀ * ((g₀⁻¹ * g) * ((h * h₀⁻¹) * h₀))) - φ (g₀ * ((h * h₀⁻¹) * h₀)))
                (φ (g₀ * (h * h₀⁻¹) * h₀) - φ (g₀ * h₀))
              simpa [mul_assoc, sub_add_sub_cancel] using this
        _ < 1 / 3 + 1 / 3 := by linarith
        _ < 1 := by norm_num
    rw [hφ1, hφ0] at htri
    norm_num at htri
  exact IsTopologicalGroup.of_compactSpace_t2_continuousMul G

end
