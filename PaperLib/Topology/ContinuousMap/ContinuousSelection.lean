module

public import PaperLib.Topology.Compactness.Michael
public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Lower Semicontinuous Set-Valued Maps, Michael's Selection Theorem, and Slater Feasibility

This module develops lower semicontinuous set-valued maps
(`PaperLib.SetValued.IsLowerSemicontinuous`),
approximate continuous selections via convex partitions of unity, Ernest Michael's continuous
selection theorem (1956, Theorem 3.2'') for lower semicontinuous closed-convex-valued
correspondences from normal paracompact spaces into Banach spaces (together with specializations to
$R_1$ paracompact and pseudometric domains), Slater-type convex feasibility correspondences for
jointly continuous affine/convex-in-control norm constraints (both via Michael's theorem and via
direct partition-of-unity selection without `CompleteSpace`), and domain-authentic positive and
sharpness witnesses on $\mathbb{R}$ and `TopologicalSpace.ThreePointOverlap`.

## Main declarations

- `PaperLib.SetValued.IsLowerSemicontinuous`, `PaperLib.SetValued.isLowerSemicontinuous_def`,
  `PaperLib.SetValued.isLowerSemicontinuous_iff`,
  `PaperLib.SetValued.isLowerSemicontinuous_iff_lowerHemicontinuous`,
  `PaperLib.SetValued.IsLowerSemicontinuous.lowerHemicontinuous`,
  `PaperLib.SetValued.isLowerSemicontinuous_iff_nhds`,
  `PaperLib.SetValued.IsLowerSemicontinuous.preimage_nhds`,
  `PaperLib.SetValued.IsLowerSemicontinuous.inter_openBall`: lower semicontinuous correspondences,
  equivalence with `LowerHemicontinuous` and neighborhood characterizations, and stability under
  intersection with open metric balls centered at continuous functions.
- `PaperLib.SetValued.exists_continuous_approx_selection`: Michael's approximate continuous
  selection lemma via `exists_continuous_forall_mem_convex_of_local_const` for normal paracompact
  domains and real normed codomains.
- `PaperLib.SetValued.michael_selection`, `PaperLib.SetValued.michael_selection_of_r1Space`,
  `PaperLib.SetValued.michael_selection_of_pseudoMetricSpace`: Michael's continuous selection
  theorem on normal paracompact, $R_1$ paracompact, and pseudometric domains into Banach spaces.
- `PaperLib.SetValued.strictlyFeasible_isLowerSemicontinuous`,
  `PaperLib.SetValued.strictlyFeasible_closed_convex`,
  `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible`,
  `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible_direct`: Slater-type convex
  feasibility under finitely many jointly continuous segment-affine constraints, together with the
  `IsAffineMap` variants
  (`PaperLib.SetValued.strictlyFeasible_isLowerSemicontinuous_of_isAffineMap`,
  `PaperLib.SetValued.strictlyFeasible_closed_convex_of_isAffineMap`,
  `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible_of_isAffineMap`,
  `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible_direct_of_isAffineMap`).
- `PaperLib.SetValued.exists_nontrivial_strictlyFeasible_selection_real`,
  `PaperLib.SetValued.exists_nontrivial_michael_selection_real`,
  `PaperLib.SetValued.not_michael_selection_threePointOverlap`,
  `PaperLib.SetValued.not_normalSpace_threePointOverlap`,
  `PaperLib.SetValued.not_r1Space_threePointOverlap`,
  `PaperLib.SetValued.not_michael_selection_nonconvex_real`,
  `PaperLib.SetValued.not_michael_selection_not_lsc_real`: domain-authentic positive witness on
  $\mathbb{R}$ and sharpness counterexamples for normality/$R_1$, convexity, and lower
  semicontinuity.
-/

public section

open Set Filter Topology

namespace PaperLib.SetValued

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set-valued map $\Theta : X \to \mathcal{P}(Y)$ between topological spaces is
*lower semicontinuous* if for every open subset $U \subseteq Y$, its lower inverse
$\{x \in X \mid (\Theta(x) \cap U).\mathrm{Nonempty}\}$ is open in $X$. -/
@[expose] def IsLowerSemicontinuous (Θ : X → Set Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsOpen {x : X | (Θ x ∩ U).Nonempty}

/-- Definitional unfolding of `PaperLib.SetValued.IsLowerSemicontinuous`. -/
lemma isLowerSemicontinuous_def (Θ : X → Set Y) :
    IsLowerSemicontinuous Θ =
      ∀ U : Set Y, IsOpen U → IsOpen {x : X | (Θ x ∩ U).Nonempty} :=
  rfl

/-- Characterization of `PaperLib.SetValued.IsLowerSemicontinuous` via openness of lower inverses
of open sets. -/
@[grind =]
theorem isLowerSemicontinuous_iff {Θ : X → Set Y} :
    IsLowerSemicontinuous Θ ↔ ∀ U : Set Y, IsOpen U → IsOpen {x : X | (Θ x ∩ U).Nonempty} :=
  Iff.rfl

/-- Bridge between `PaperLib.SetValued.IsLowerSemicontinuous` and Mathlib's
`LowerHemicontinuous`. -/
theorem isLowerSemicontinuous_iff_lowerHemicontinuous {Θ : X → Set Y} :
    IsLowerSemicontinuous Θ ↔ LowerHemicontinuous Θ :=
  lowerHemicontinuous_iff_isOpen_inter_nonempty.symm

/-- View a `PaperLib.SetValued.IsLowerSemicontinuous` map as a Mathlib `LowerHemicontinuous`
map. -/
theorem IsLowerSemicontinuous.lowerHemicontinuous {Θ : X → Set Y}
    (hΘ : IsLowerSemicontinuous Θ) : LowerHemicontinuous Θ :=
  isLowerSemicontinuous_iff_lowerHemicontinuous.mp hΘ

/-- Neighborhood preimage property for lower semicontinuous maps: if $\Theta$ is lower
semicontinuous, $y \in \Theta(x)$, and $U \in \mathcal{N}(y)$, then
$\{x' \in X \mid (\Theta(x') \cap U).\mathrm{Nonempty}\} \in \mathcal{N}(x)$. -/
theorem IsLowerSemicontinuous.preimage_nhds {Θ : X → Set Y} (hΘ : IsLowerSemicontinuous Θ)
    {x : X} {y : Y} (hy : y ∈ Θ x) {U : Set Y} (hU : U ∈ 𝓝 y) :
    {x' : X | (Θ x' ∩ U).Nonempty} ∈ 𝓝 x := by
  obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
  refine Filter.mem_of_superset ((hΘ V hVo).mem_nhds ⟨y, hy, hyV⟩) ?_
  intro x' ⟨w, hwΘ, hwV⟩
  exact ⟨w, hwΘ, hVU hwV⟩

/-- Neighborhood characterization of lower semicontinuity: $\Theta$ is lower semicontinuous if and
only if for every $x \in X$, $y \in \Theta(x)$, and neighborhood $U \in \mathcal{N}(y)$, the lower
inverse $\{x' \in X \mid (\Theta(x') \cap U).\mathrm{Nonempty}\}$ belongs to $\mathcal{N}(x)$. -/
theorem isLowerSemicontinuous_iff_nhds {Θ : X → Set Y} :
    IsLowerSemicontinuous Θ ↔
      ∀ x y, y ∈ Θ x → ∀ U ∈ 𝓝 y, {x' : X | (Θ x' ∩ U).Nonempty} ∈ 𝓝 x := by
  refine ⟨fun hΘ x y hy U hU ↦ hΘ.preimage_nhds hy hU, fun h U hU ↦ isOpen_iff_mem_nhds.mpr ?_⟩
  rintro x ⟨y, hyΘ, hyU⟩
  exact h x y hyΘ U (hU.mem_nhds hyU)

end Basic

section MetricBall

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- Intersecting a lower semicontinuous correspondence $\Theta$ with open metric balls centered at
a continuous function $f : X \to Y$ preserves lower semicontinuity. -/
theorem IsLowerSemicontinuous.inter_openBall {Θ : X → Set Y} (hΘ : IsLowerSemicontinuous Θ)
    {f : X → Y} (hf : Continuous f) (r : ℝ) :
    IsLowerSemicontinuous (fun x ↦ Θ x ∩ Metric.ball (f x) r) := by
  refine isLowerSemicontinuous_iff.mpr fun U hU ↦ isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦ ?_
  rcases hx₀ with ⟨y₀, ⟨hy₀Θ, hy₀ball⟩, hy₀U⟩
  have hdist : dist y₀ (f x₀) < r := Metric.mem_ball.mp hy₀ball
  let δ : ℝ := (r - dist y₀ (f x₀)) / 2
  have hδ_def : δ = (r - dist y₀ (f x₀)) / 2 := rfl
  have hδ : 0 < δ := half_pos (sub_pos.mpr hdist)
  have hV : U ∩ Metric.ball y₀ δ ∈ 𝓝 y₀ :=
    Filter.inter_mem (hU.mem_nhds hy₀U) (Metric.ball_mem_nhds y₀ hδ)
  have hΘ_nhds : {x : X | (Θ x ∩ (U ∩ Metric.ball y₀ δ)).Nonempty} ∈ 𝓝 x₀ :=
    hΘ.preimage_nhds hy₀Θ hV
  have hf_nhds : {x : X | dist (f x) (f x₀) < δ} ∈ 𝓝 x₀ :=
    hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x₀) hδ)
  refine Filter.mem_of_superset (Filter.inter_mem hΘ_nhds hf_nhds) fun x hx ↦ ?_
  rcases hx with ⟨⟨y, hyΘ, hyU, hyball⟩, hfx⟩
  refine ⟨y, ⟨hyΘ, Metric.mem_ball.mpr ?_⟩, hyU⟩
  have h1 : dist y y₀ < δ := Metric.mem_ball.mp hyball
  have h2 : dist (f x₀) (f x) < δ := by simpa [dist_comm] using hfx
  linarith [dist_triangle y y₀ (f x), dist_triangle y₀ (f x₀) (f x), hδ_def]

end MetricBall

section ApproxAndMichael

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Approximate continuous selection lemma: for a normal paracompact space $X$, a real normed
space $Y$, a lower semicontinuous correspondence $\Theta : X \to \mathcal{P}(Y)$ with nonempty
convex values, and a radius $r > 0$, there exists a continuous map $g \in C(X, Y)$ satisfying
$\exists w \in \Theta(x),\, \mathrm{dist}(g(x), w) < r$ for every $x \in X$. -/
theorem exists_continuous_approx_selection [NormalSpace X] [ParacompactSpace X] {Θ : X → Set Y}
    (hΘ : IsLowerSemicontinuous Θ) (hne : ∀ x, (Θ x).Nonempty) (hconv : ∀ x, Convex ℝ (Θ x))
    {r : ℝ} (hr : 0 < r) :
    ∃ g : C(X, Y), ∀ x, ∃ w ∈ Θ x, dist (g x) w < r := by
  let t : X → Set Y := fun x ↦ {z : Y | ∃ w ∈ Θ x, dist z w < r}
  have ht_conv : ∀ x, Convex ℝ (t x) := fun x z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    obtain ⟨w₁, hw₁, hd₁⟩ := hz₁
    obtain ⟨w₂, hw₂, hd₂⟩ := hz₂
    refine ⟨a • w₁ + b • w₂, hconv x hw₁ hw₂ ha hb hab, ?_⟩
    have hdiff : (a • z₁ + b • z₂) - (a • w₁ + b • w₂) = a • (z₁ - w₁) + b • (z₂ - w₂) := by
      simp only [smul_sub]
      abel
    rw [dist_eq_norm, hdiff]
    have htri : ‖a • (z₁ - w₁) + b • (z₂ - w₂)‖ ≤ a * dist z₁ w₁ + b * dist z₂ w₂ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, dist_eq_norm]
      rfl
    have hlt : a * dist z₁ w₁ + b * dist z₂ w₂ < r := by
      have hsum : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hd₂
      · have ha_lt : a * dist z₁ w₁ < a * r := mul_lt_mul_of_pos_left hd₁ ha_pos
        have hb_le : b * dist z₂ w₂ ≤ b * r := mul_le_mul_of_nonneg_left hd₂.le hb
        linarith
    exact htri.trans_lt hlt
  have ht_loc : ∀ x : X, ∃ c : Y, ∀ᶠ y in 𝓝 x, c ∈ t y := fun x ↦ by
    obtain ⟨c, hc⟩ := hne x
    refine ⟨c, ?_⟩
    filter_upwards [hΘ.preimage_nhds hc (Metric.ball_mem_nhds c hr)] with y ⟨w, hwΘ, hwball⟩
    exact ⟨w, hwΘ, by simpa [dist_comm] using Metric.mem_ball.mp hwball⟩
  exact exists_continuous_forall_mem_convex_of_local_const ht_conv ht_loc

/-- **Michael's continuous selection theorem** (1956, Theorem 3.2''): if $X$ is normal and
paracompact, $Y$ is a real Banach space, and $\Theta : X \to \mathcal{P}(Y)$ is lower
semicontinuous with nonempty closed convex values, then there exists a continuous selection
$a \in C(X, Y)$ such that $a(x) \in \Theta(x)$ for every $x \in X$. -/
theorem michael_selection [NormalSpace X] [ParacompactSpace X] [CompleteSpace Y]
    {Θ : X → Set Y} (hΘ : IsLowerSemicontinuous Θ)
    (hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) :
    ∃ a : C(X, Y), ∀ x, a x ∈ Θ x := by
  have hne : ∀ x, (Θ x).Nonempty := fun x ↦ (hvals x).1
  have hclosed : ∀ x, IsClosed (Θ x) := fun x ↦ (hvals x).2.1
  have hconv : ∀ x, Convex ℝ (Θ x) := fun x ↦ (hvals x).2.2
  let P (n : ℕ) (f : C(X, Y)) : Prop := ∀ x, ∃ w ∈ Θ x, dist (f x) w < (1 / 2 : ℝ) ^ (n + 1)
  have h0_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 + 1) := by norm_num
  obtain ⟨a₀, ha₀⟩ := exists_continuous_approx_selection hΘ hne hconv h0_pos
  have hstep : ∀ (n : ℕ) (f : C(X, Y)), P n f →
      ∃ g : C(X, Y), P (n + 1) g ∧ ∀ x, dist (g x) (f x) < (1 / 2 : ℝ) ^ n := by
    intro n f hf
    let Ψ : X → Set Y := fun x ↦ Θ x ∩ Metric.ball (f x) ((1 / 2 : ℝ) ^ (n + 1))
    have hΨ_lsc : IsLowerSemicontinuous Ψ :=
      hΘ.inter_openBall f.continuous ((1 / 2 : ℝ) ^ (n + 1))
    have hΨ_ne : ∀ x, (Ψ x).Nonempty := fun x ↦ by
      obtain ⟨w, hwΘ, hwd⟩ := hf x
      exact ⟨w, hwΘ, Metric.mem_ball.mpr (by simpa [dist_comm] using hwd)⟩
    have hΨ_conv : ∀ x, Convex ℝ (Ψ x) := fun x ↦
      (hconv x).inter (convex_ball (f x) ((1 / 2 : ℝ) ^ (n + 1)))
    have hr_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1 + 1) := by positivity
    obtain ⟨g, hg⟩ := exists_continuous_approx_selection hΨ_lsc hΨ_ne hΨ_conv hr_pos
    refine ⟨g, fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨w, ⟨hwΘ, -⟩, hwd⟩ := hg x
      exact ⟨w, hwΘ, hwd⟩
    · obtain ⟨w, ⟨-, hwball⟩, hwd⟩ := hg x
      have hw_f : dist w (f x) < (1 / 2 : ℝ) ^ (n + 1) := Metric.mem_ball.mp hwball
      have hg_w : dist (g x) w < (1 / 2 : ℝ) ^ (n + 1 + 1) := hwd
      have hhalf : (1 / 2 : ℝ) ^ (n + 1 + 1) < (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      have hsum : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        ring
      exact (dist_triangle (g x) w (f x)).trans_lt (by linarith)
  choose! F hF using hstep
  let a : ℕ → C(X, Y) := Nat.rec a₀ F
  have ha_approx : ∀ n, P n (a n) := fun n ↦ by
    induction n with
    | zero => exact ha₀
    | succ n ih => exact (hF n (a n) ih).1
  have ha_dist : ∀ x n, dist (a n x) (a (n + 1) x) ≤ (2 : ℝ) / 2 / 2 ^ n := fun x n ↦ by
    have hlt := (hF n (a n) (ha_approx n)).2 x
    rw [dist_comm] at hlt
    have heq : (1 / 2 : ℝ) ^ n = (2 : ℝ) / 2 / 2 ^ n := by simp
    exact heq ▸ hlt.le
  have hlim_ex : ∀ x, ∃ y : Y, Tendsto (fun n ↦ a n x) atTop (𝓝 y) := fun x ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (ha_dist x))
  choose L hL using hlim_ex
  have hdist_L : ∀ x n, dist (a n x) (L x) ≤ (2 : ℝ) / 2 ^ n := fun x n ↦
    dist_le_of_le_geometric_two_of_tendsto (ha_dist x) (hL x) n
  have hunif : TendstoUniformly (fun n x ↦ a n x) L atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [eventually_atTop]
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h1 : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 : ℝ) ^ n := by
      simp [div_eq_mul_inv, inv_pow]
    rw [dist_comm]
    calc
      dist (a n x) (L x) ≤ (2 : ℝ) / 2 ^ n := hdist_L x n
      _ = 2 * (1 / 2 : ℝ) ^ n := h1
      _ ≤ 2 * (1 / 2 : ℝ) ^ N := by gcongr
      _ < ε := by linarith
  have hL_cont : Continuous L := hunif.continuous (.of_forall fun n ↦ (a n).continuous)
  refine ⟨⟨L, hL_cont⟩, fun x ↦ ?_⟩
  refine (hclosed x).closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 3)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨w, hwΘ, hwd⟩ := ha_approx N x
  refine ⟨w, hwΘ, ?_⟩
  have h1 : dist (L x) (a N x) ≤ (2 : ℝ) / 2 ^ N := by
    rw [dist_comm]
    exact hdist_L x N
  have h2 : (2 : ℝ) / 2 ^ N = 2 * (1 / 2 : ℝ) ^ N := by
    simp [div_eq_mul_inv, inv_pow]
  have h3 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N := by
    rw [pow_succ]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  change dist (L x) w < ε
  linarith [dist_triangle (L x) (a N x) w]

/-- Specialization of Michael's continuous selection theorem to $R_1$ paracompact spaces via
Dieudonné's normality theorem (`NormalSpace.of_paracompactSpace_r1Space`). -/
theorem michael_selection_of_r1Space [R1Space X] [ParacompactSpace X] [CompleteSpace Y]
    {Θ : X → Set Y} (hΘ : IsLowerSemicontinuous Θ)
    (hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) :
    ∃ a : C(X, Y), ∀ x, a x ∈ Θ x := by
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  exact michael_selection hΘ hvals

end ApproxAndMichael

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Specialization of Michael's continuous selection theorem to pseudometric (in particular metric)
domains into real Banach spaces. -/
theorem michael_selection_of_pseudoMetricSpace [CompleteSpace Y] {Θ : X → Set Y}
    (hΘ : IsLowerSemicontinuous Θ)
    (hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) :
    ∃ a : C(X, Y), ∀ x, a x ∈ Θ x :=
  michael_selection_of_r1Space hΘ hvals

end PseudoMetric

section StrictlyFeasible

variable {X Y Z : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Slater-type convex feasibility correspondence: if $I$ is finite and $V : I \to X \to Y \to Z$
is jointly continuous and segment-affine in $Y$ satisfying the uniform Slater condition
$\forall x, \exists y^\star,\, \forall i,\, \|V_i(x, y^\star)\| \le M - \alpha$ with $\alpha > 0$,
then $x \mapsto \{y \in Y \mid \forall i,\, \|V_i(x, y)\| \le M\}$ is lower semicontinuous. -/
theorem strictlyFeasible_isLowerSemicontinuous {ι : Type*} [Finite ι]
    {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (hconv : ∀ i x y₁ y₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂)
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    IsLowerSemicontinuous (fun x ↦ {y : Y | ∀ i, ‖V i x y‖ ≤ M}) := by
  refine isLowerSemicontinuous_iff.mpr fun U hU ↦ isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦ ?_
  rcases hx₀ with ⟨y₀, hy₀_feas, hy₀_U⟩
  obtain ⟨yStar, hyStar⟩ := hSlater x₀
  let γ : ℝ → Y := fun t ↦ t • yStar + (1 - t) • y₀
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγU : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hU.mem_nhds hy₀_U)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hγU
  let t : ℝ := min 1 (δ / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ)
  have ht_le : t ≤ 1 := min_le_left 1 (δ / 2)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right 1 (δ / 2)).trans_lt (half_lt_self hδ)
  let y₁ : Y := γ t
  have hy₁_U : y₁ ∈ U := hδ_ball ht_ball
  have hy₁_strict : ∀ i, ‖V i x₀ y₁‖ < M := fun i ↦ by
    have heq : V i x₀ y₁ = t • V i x₀ yStar + (1 - t) • V i x₀ y₀ :=
      hconv i x₀ yStar y₀ t ht_pos.le ht_le
    have htri : ‖V i x₀ y₁‖ ≤ t * ‖V i x₀ yStar‖ + (1 - t) * ‖V i x₀ y₀‖ := by
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (sub_nonneg.mpr ht_le)]
      rfl
    have hstar_le : t * ‖V i x₀ yStar‖ ≤ t * (M - α) :=
      mul_le_mul_of_nonneg_left (hyStar i) ht_pos.le
    have hy0_le : (1 - t) * ‖V i x₀ y₀‖ ≤ (1 - t) * M :=
      mul_le_mul_of_nonneg_left (hy₀_feas i) (sub_nonneg.mpr ht_le)
    have htα : 0 < t * α := mul_pos ht_pos hα
    linarith
  have hopen : IsOpen {x : X | ∀ i, ‖V i x y₁‖ < M} := by
    have heq : {x : X | ∀ i, ‖V i x y₁‖ < M} = ⋂ i : ι, {x : X | ‖V i x y₁‖ < M} := by
      ext x
      simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hci : Continuous (fun x : X ↦ ‖V i x y₁‖) :=
      ((hcont i).comp (continuous_id.prodMk continuous_const)).norm
    exact isOpen_lt hci continuous_const
  refine Filter.mem_of_superset (hopen.mem_nhds hy₁_strict) fun x hx ↦ ?_
  exact ⟨y₁, fun i ↦ (hx i).le, hy₁_U⟩

/-- Nonemptiness, closedness, and convexity of $\{y \in Y \mid \forall i,\, \|V_i(x, y)\| \le M\}$
under jointly continuous segment-affine constraints and the Slater condition with $\alpha > 0$. -/
theorem strictlyFeasible_closed_convex {ι : Type*} {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (hconv : ∀ i x y₁ y₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂)
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) (x : X) :
    ({y : Y | ∀ i, ‖V i x y‖ ≤ M}).Nonempty ∧
      IsClosed {y : Y | ∀ i, ‖V i x y‖ ≤ M} ∧
      Convex ℝ {y : Y | ∀ i, ‖V i x y‖ ≤ M} := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨yStar, hyStar⟩ := hSlater x
    exact ⟨yStar, fun i ↦ (hyStar i).trans (sub_le_self M hα.le)⟩
  · have heq : {y : Y | ∀ i, ‖V i x y‖ ≤ M} = ⋂ i : ι, {y : Y | ‖V i x y‖ ≤ M} := by
      ext y
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hci : Continuous (fun y : Y ↦ ‖V i x y‖) :=
      ((hcont i).comp (continuous_const.prodMk continuous_id)).norm
    exact isClosed_le hci continuous_const
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
    have hb_eq : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    rw [hb_eq, hconv i x y₁ y₂ a ha ha1]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.mpr ha1)]
    have h1 : a * ‖V i x y₁‖ ≤ a * M := mul_le_mul_of_nonneg_left (hy₁ i) ha
    have h2 : (1 - a) * ‖V i x y₂‖ ≤ (1 - a) * M :=
      mul_le_mul_of_nonneg_left (hy₂ i) (sub_nonneg.mpr ha1)
    linarith

/-- Continuous selection for Slater-feasible convex constraints via Michael's selection theorem
when $X$ is normal paracompact and $Y$ is a real Banach space. -/
theorem exists_continuous_selection_strictlyFeasible [NormalSpace X] [ParacompactSpace X]
    [CompleteSpace Y] {ι : Type*} [Finite ι] {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (hconv : ∀ i x y₁ y₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂)
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    ∃ a : C(X, Y), ∀ x i, ‖V i x (a x)‖ ≤ M :=
  michael_selection
    (strictlyFeasible_isLowerSemicontinuous hcont hconv hα hSlater)
    (strictlyFeasible_closed_convex hcont hconv hα hSlater)

/-- Direct continuous selection for Slater-feasible convex constraints via partition of unity
(`exists_continuous_forall_mem_convex_of_local_const`), without requiring `CompleteSpace Y`. -/
theorem exists_continuous_selection_strictlyFeasible_direct [NormalSpace X] [ParacompactSpace X]
    {ι : Type*} [Finite ι] {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (hconv : ∀ i x y₁ y₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂)
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    ∃ a : C(X, Y), ∀ x i, ‖V i x (a x)‖ ≤ M := by
  let Θ : X → Set Y := fun x ↦ {y : Y | ∀ i, ‖V i x y‖ ≤ M}
  have hΘ_conv : ∀ x, Convex ℝ (Θ x) := fun x ↦
    (strictlyFeasible_closed_convex hcont hconv hα hSlater x).2.2
  have hΘ_loc : ∀ x : X, ∃ c : Y, ∀ᶠ x' in 𝓝 x, c ∈ Θ x' := fun x ↦ by
    obtain ⟨yStar, hyStar⟩ := hSlater x
    refine ⟨yStar, ?_⟩
    have hopen : IsOpen {x' : X | ∀ i, ‖V i x' yStar‖ < M} := by
      have heq : {x' : X | ∀ i, ‖V i x' yStar‖ < M} =
          ⋂ i : ι, {x' : X | ‖V i x' yStar‖ < M} := by
        ext x'
        simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hci : Continuous (fun x' : X ↦ ‖V i x' yStar‖) :=
        ((hcont i).comp (continuous_id.prodMk continuous_const)).norm
      exact isOpen_lt hci continuous_const
    have hx_mem : x ∈ {x' : X | ∀ i, ‖V i x' yStar‖ < M} := fun i ↦
      (hyStar i).trans_lt (sub_lt_self M hα)
    exact Filter.mem_of_superset (hopen.mem_nhds hx_mem) fun x' hx' i ↦ (hx' i).le
  exact exists_continuous_forall_mem_convex_of_local_const hΘ_conv hΘ_loc

section AffineMapVariants

open Convexity

omit [TopologicalSpace X] in
private lemma segment_eq_of_isAffineMap [ConvexSpace ℝ Y] [IsModuleConvexSpace ℝ Y]
    [ConvexSpace ℝ Z] [IsModuleConvexSpace ℝ Z] {ι : Type*} {V : ι → X → Y → Z}
    (haff : ∀ i x, IsAffineMap ℝ (V i x)) (i : ι) (x : X) (y₁ y₂ : Y) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂ :=
  (haff i x).map_smul_add_smul ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1) y₁ y₂

/-- Variant of `PaperLib.SetValued.strictlyFeasible_isLowerSemicontinuous` taking
`Convexity.IsAffineMap ℝ (V i x)`. -/
theorem strictlyFeasible_isLowerSemicontinuous_of_isAffineMap
    [ConvexSpace ℝ Y] [IsModuleConvexSpace ℝ Y] [ConvexSpace ℝ Z] [IsModuleConvexSpace ℝ Z]
    {ι : Type*} [Finite ι] {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (haff : ∀ i x, IsAffineMap ℝ (V i x))
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    IsLowerSemicontinuous (fun x ↦ {y : Y | ∀ i, ‖V i x y‖ ≤ M}) :=
  strictlyFeasible_isLowerSemicontinuous hcont (segment_eq_of_isAffineMap haff) hα hSlater

/-- Variant of `PaperLib.SetValued.strictlyFeasible_closed_convex` taking
`Convexity.IsAffineMap ℝ (V i x)`. -/
theorem strictlyFeasible_closed_convex_of_isAffineMap
    [ConvexSpace ℝ Y] [IsModuleConvexSpace ℝ Y] [ConvexSpace ℝ Z] [IsModuleConvexSpace ℝ Z]
    {ι : Type*} {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (haff : ∀ i x, IsAffineMap ℝ (V i x))
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) (x : X) :
    ({y : Y | ∀ i, ‖V i x y‖ ≤ M}).Nonempty ∧
      IsClosed {y : Y | ∀ i, ‖V i x y‖ ≤ M} ∧
      Convex ℝ {y : Y | ∀ i, ‖V i x y‖ ≤ M} :=
  strictlyFeasible_closed_convex hcont (segment_eq_of_isAffineMap haff) hα hSlater x

/-- Variant of `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible` taking
`Convexity.IsAffineMap ℝ (V i x)`. -/
theorem exists_continuous_selection_strictlyFeasible_of_isAffineMap
    [NormalSpace X] [ParacompactSpace X] [CompleteSpace Y]
    [ConvexSpace ℝ Y] [IsModuleConvexSpace ℝ Y] [ConvexSpace ℝ Z] [IsModuleConvexSpace ℝ Z]
    {ι : Type*} [Finite ι] {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (haff : ∀ i x, IsAffineMap ℝ (V i x))
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    ∃ a : C(X, Y), ∀ x i, ‖V i x (a x)‖ ≤ M :=
  exists_continuous_selection_strictlyFeasible hcont (segment_eq_of_isAffineMap haff) hα hSlater

/-- Variant of `PaperLib.SetValued.exists_continuous_selection_strictlyFeasible_direct` taking
`Convexity.IsAffineMap ℝ (V i x)`. -/
theorem exists_continuous_selection_strictlyFeasible_direct_of_isAffineMap
    [NormalSpace X] [ParacompactSpace X]
    [ConvexSpace ℝ Y] [IsModuleConvexSpace ℝ Y] [ConvexSpace ℝ Z] [IsModuleConvexSpace ℝ Z]
    {ι : Type*} [Finite ι] {V : ι → X → Y → Z}
    (hcont : ∀ i, Continuous (fun p : X × Y ↦ V i p.1 p.2))
    (haff : ∀ i x, IsAffineMap ℝ (V i x))
    {M α : ℝ} (hα : 0 < α)
    (hSlater : ∀ x, ∃ yStar : Y, ∀ i, ‖V i x yStar‖ ≤ M - α) :
    ∃ a : C(X, Y), ∀ x i, ‖V i x (a x)‖ ≤ M :=
  exists_continuous_selection_strictlyFeasible_direct hcont
    (segment_eq_of_isAffineMap haff) hα hSlater

end AffineMapVariants

end StrictlyFeasible

section Witnesses

/-- Domain-authentic positive witness on $\mathbb{R}$ for Slater-feasible convex constraints:
the two-constraint family $V_0(x, y) = y - x^2$, $V_1(x, y) = y - x^2 + 1/2$ with $M = 1$ and
$\alpha = 1/2$ satisfies joint continuity, affineness in $y$, the uniform Slater condition at
$y^\star(x) = x^2$, and admits a continuous selection $a \in C(\mathbb{R}, \mathbb{R})$. -/
theorem exists_nontrivial_strictlyFeasible_selection_real :
    ∃ (V : Fin 2 → ℝ → ℝ → ℝ) (M α : ℝ), 0 < M ∧ 0 < α ∧
      (∀ i, Continuous (fun p : ℝ × ℝ ↦ V i p.1 p.2)) ∧
      (∀ i x, Convexity.IsAffineMap ℝ (V i x)) ∧
      (∀ x, ∃ yStar : ℝ, ∀ i, ‖V i x yStar‖ ≤ M - α) ∧
      ∃ a : C(ℝ, ℝ), ∀ x i, ‖V i x (a x)‖ ≤ M := by
  let V : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦ if i.val = 0 then y - x ^ 2 else y - x ^ 2 + 1 / 2
  have hcont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ V i p.1 p.2) := by
    rintro ⟨_ | _ | k, hk⟩
    · change Continuous (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2 + 1 / 2)
      fun_prop
    · omega
  have haff : ∀ i x, Convexity.IsAffineMap ℝ (V i x) := by
    rintro ⟨_ | _ | k, hk⟩ x
    · have heq : V ⟨0, hk⟩ x = (fun y : ℝ ↦ y - x ^ 2) := rfl
      rw [heq]
      exact Convexity.IsAffineMap.id.sub (Convexity.IsAffineMap.const _)
    · have heq : V ⟨1, hk⟩ x = (fun y : ℝ ↦ y - x ^ 2 + 1 / 2) := rfl
      rw [heq]
      exact (Convexity.IsAffineMap.id.sub (Convexity.IsAffineMap.const _)).add
        (Convexity.IsAffineMap.const _)
    · omega
  have hSlater : ∀ x, ∃ yStar : ℝ, ∀ i, ‖V i x yStar‖ ≤ (1 : ℝ) - 1 / 2 := fun x ↦ by
    refine ⟨x ^ 2, ?_⟩
    rintro ⟨_ | _ | k, hk⟩
    · simp [V]; norm_num
    · simp [V]; norm_num
    · omega
  exact ⟨V, 1, 1 / 2, zero_lt_one, by norm_num, hcont, haff, hSlater,
    exists_continuous_selection_strictlyFeasible_of_isAffineMap hcont haff (by norm_num) hSlater⟩

/-- Domain-authentic positive witness on $\mathbb{R}$ for Michael's selection theorem: the
correspondence $\Theta(x) = [x^2 - 1, x^2 + 1/2]$ has nontrivial closed convex values at every
$x \in \mathbb{R}$, is lower semicontinuous, and admits a continuous selection. -/
theorem exists_nontrivial_michael_selection_real :
    ∃ Θ : ℝ → Set ℝ, IsLowerSemicontinuous Θ ∧
      (∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) ∧
      (∀ x, (Θ x).Nontrivial) ∧
      ∃ a : C(ℝ, ℝ), ∀ x, a x ∈ Θ x := by
  let V : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦ if i.val = 0 then y - x ^ 2 else y - x ^ 2 + 1 / 2
  let Θ : ℝ → Set ℝ := fun x ↦ {y : ℝ | ∀ i, ‖V i x y‖ ≤ (1 : ℝ)}
  have hcont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ V i p.1 p.2) := by
    rintro ⟨_ | _ | k, hk⟩
    · change Continuous (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2 + 1 / 2)
      fun_prop
    · omega
  have hconv : ∀ i x y₁ y₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      V i x (t • y₁ + (1 - t) • y₂) = t • V i x y₁ + (1 - t) • V i x y₂ := by
    rintro ⟨_ | _ | k, hk⟩ x y₁ y₂ t _ _
    · simp only [V, ↓reduceIte, smul_eq_mul]
      ring
    · simp only [V, Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul]
      ring
    · omega
  have hSlater : ∀ x, ∃ yStar : ℝ, ∀ i, ‖V i x yStar‖ ≤ (1 : ℝ) - 1 / 2 := fun x ↦ by
    refine ⟨x ^ 2, ?_⟩
    rintro ⟨_ | _ | k, hk⟩
    · simp [V]; norm_num
    · simp [V]; norm_num
    · omega
  have hLSC : IsLowerSemicontinuous Θ :=
    strictlyFeasible_isLowerSemicontinuous hcont hconv (by norm_num) hSlater
  have hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x) :=
    strictlyFeasible_closed_convex hcont hconv (by norm_num) hSlater
  have hnt : ∀ x, (Θ x).Nontrivial := fun x ↦ by
    refine ⟨x ^ 2, ?_, x ^ 2 + 1 / 2, ?_, by linarith⟩
    · rintro ⟨_ | _ | k, hk⟩
      · simp [V]
      · simp [V]; norm_num
      · omega
    · rintro ⟨_ | _ | k, hk⟩
      · simp [V]; norm_num
      · simp [V]; norm_num
      · omega
  exact ⟨Θ, hLSC, hvals, hnt, michael_selection hLSC hvals⟩

private lemma isOpen_threePointOverlap_of_zero_mem {U : Set TopologicalSpace.ThreePointOverlap}
    (hU : IsOpen U) :
    (0 : TopologicalSpace.ThreePointOverlap) ∈ U →
      (1 : TopologicalSpace.ThreePointOverlap) ∈ U := by
  induction hU with
  | basic t ht =>
    rcases ht with rfl | rfl
    · exact fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · decide
  | univ => exact fun _ ↦ trivial
  | inter s t _ _ ihs iht => exact fun h0 ↦ ⟨ihs h0.1, iht h0.2⟩
  | sUnion S _ ih =>
    rintro ⟨t, htS, h0t⟩
    exact ⟨t, htS, ih t htS h0t⟩

private lemma isOpen_threePointOverlap_of_two_mem {U : Set TopologicalSpace.ThreePointOverlap}
    (hU : IsOpen U) :
    (2 : TopologicalSpace.ThreePointOverlap) ∈ U →
      (1 : TopologicalSpace.ThreePointOverlap) ∈ U := by
  induction hU with
  | basic t ht =>
    rcases ht with rfl | rfl
    · decide
    · exact fun _ ↦ Set.mem_insert _ _
  | univ => exact fun _ ↦ trivial
  | inter s t _ _ ihs iht => exact fun h2 ↦ ⟨ihs h2.1, iht h2.2⟩
  | sUnion S _ ih =>
    rintro ⟨t, htS, h2t⟩
    exact ⟨t, htS, ih t htS h2t⟩

private lemma threePointOverlap_cases {P : TopologicalSpace.ThreePointOverlap → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x, P x := by
  rintro ⟨⟨v, hv⟩⟩
  match v with
  | 0 => exact (TopologicalSpace.ThreePointOverlap.ext (Fin.ext rfl) :
      ({ val := ⟨0, hv⟩ } : TopologicalSpace.ThreePointOverlap) = 0) ▸ h0
  | 1 => exact (TopologicalSpace.ThreePointOverlap.ext (Fin.ext rfl) :
      ({ val := ⟨1, hv⟩ } : TopologicalSpace.ThreePointOverlap) = 1) ▸ h1
  | 2 => exact (TopologicalSpace.ThreePointOverlap.ext (Fin.ext rfl) :
      ({ val := ⟨2, hv⟩ } : TopologicalSpace.ThreePointOverlap) = 2) ▸ h2
  | _ + 3 => omega

private lemma isOpen_threePointOverlap_iff {S : Set TopologicalSpace.ThreePointOverlap} :
    IsOpen S ↔
      ((0 : TopologicalSpace.ThreePointOverlap) ∈ S →
        (1 : TopologicalSpace.ThreePointOverlap) ∈ S) ∧
      ((2 : TopologicalSpace.ThreePointOverlap) ∈ S →
        (1 : TopologicalSpace.ThreePointOverlap) ∈ S) := by
  refine ⟨fun hS ↦ ⟨isOpen_threePointOverlap_of_zero_mem hS,
      isOpen_threePointOverlap_of_two_mem hS⟩, fun ⟨h01, h21⟩ ↦ ?_⟩
  have ho01 : IsOpen ({0, 1} : Set TopologicalSpace.ThreePointOverlap) := by
    simpa using TopologicalSpace.isOpen_boolRec_threePointOverlap false
  have ho12 : IsOpen ({1, 2} : Set TopologicalSpace.ThreePointOverlap) := by
    simpa using TopologicalSpace.isOpen_boolRec_threePointOverlap true
  have ho1 : IsOpen ({1} : Set TopologicalSpace.ThreePointOverlap) := by
    have heq : ({1} : Set TopologicalSpace.ThreePointOverlap) = {0, 1} ∩ {1, 2} := by
      ext x
      revert x
      refine threePointOverlap_cases ?_ ?_ ?_ <;>
        simp [TopologicalSpace.ThreePointOverlap.ext_iff]
    exact heq ▸ ho01.inter ho12
  by_cases h1 : (1 : TopologicalSpace.ThreePointOverlap) ∈ S
  · by_cases h0 : (0 : TopologicalSpace.ThreePointOverlap) ∈ S <;>
      by_cases h2 : (2 : TopologicalSpace.ThreePointOverlap) ∈ S
    · have heq : S = Set.univ := by
        ext x
        revert x
        exact threePointOverlap_cases ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
          ⟨fun _ ↦ trivial, fun _ ↦ h1⟩ ⟨fun _ ↦ trivial, fun _ ↦ h2⟩
      exact heq ▸ isOpen_univ
    · have heq : S = {0, 1} := by
        ext x
        revert x
        refine threePointOverlap_cases ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ h0⟩
          ⟨fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _), fun _ ↦ h1⟩ ?_
        simp [TopologicalSpace.ThreePointOverlap.ext_iff, h2]
      exact heq ▸ ho01
    · have heq : S = {1, 2} := by
        ext x
        revert x
        refine threePointOverlap_cases ?_ ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ h1⟩
          ⟨fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _), fun _ ↦ h2⟩
        simp [TopologicalSpace.ThreePointOverlap.ext_iff, h0]
      exact heq ▸ ho12
    · have heq : S = {1} := by
        ext x
        revert x
        refine threePointOverlap_cases ?_ ⟨fun _ ↦ Set.mem_singleton _, fun _ ↦ h1⟩ ?_ <;>
          simp [TopologicalSpace.ThreePointOverlap.ext_iff, h0, h2]
      exact heq ▸ ho1
  · have heq : S = ∅ := by
      ext x
      revert x
      exact threePointOverlap_cases ⟨fun h ↦ absurd (h01 h) h1, False.elim⟩
        ⟨fun h ↦ absurd h h1, False.elim⟩ ⟨fun h ↦ absurd (h21 h) h1, False.elim⟩
    exact heq ▸ isOpen_empty

/-- Sharpness of `NormalSpace` / `R1Space` in Michael's selection theorem: although
`TopologicalSpace.ThreePointOverlap` is finite, compact, and paracompact, there exists a lower
semicontinuous correspondence $\Theta : \mathrm{ThreePointOverlap} \to \mathcal{P}(\mathbb{R})$
with nonempty closed convex values ($\Theta(0) = \{0\}$, $\Theta(1) = [0, 1]$, $\Theta(2) = \{1\}$)
that admits no continuous selection. -/
theorem not_michael_selection_threePointOverlap :
    ∃ Θ : TopologicalSpace.ThreePointOverlap → Set ℝ,
      IsLowerSemicontinuous Θ ∧
        (∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) ∧
        ¬ ∃ a : C(TopologicalSpace.ThreePointOverlap, ℝ), ∀ x, a x ∈ Θ x := by
  let Θ : TopologicalSpace.ThreePointOverlap → Set ℝ := fun x ↦
    if x = 0 then {0} else if x = 2 then {1} else Set.Icc 0 1
  have h0_ne_2 : (0 : TopologicalSpace.ThreePointOverlap) ≠ 2 := by decide
  have h1_ne_0 : (1 : TopologicalSpace.ThreePointOverlap) ≠ 0 := by decide
  have h1_ne_2 : (1 : TopologicalSpace.ThreePointOverlap) ≠ 2 := by decide
  have hΘ0 : Θ 0 = {0} := by simp [Θ]
  have hΘ2 : Θ 2 = {1} := by simp [Θ, h0_ne_2.symm]
  have hΘ1 : Θ 1 = Set.Icc 0 1 := by simp [Θ, h1_ne_0, h1_ne_2]
  have hLSC : IsLowerSemicontinuous Θ := by
    refine isLowerSemicontinuous_iff.mpr fun U hU ↦ isOpen_threePointOverlap_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨y, hy0, hyU⟩
      rw [hΘ0, Set.mem_singleton_iff] at hy0
      refine ⟨0, ?_, hy0 ▸ hyU⟩
      rw [hΘ1]
      exact ⟨le_rfl, zero_le_one⟩
    · rintro ⟨y, hy2, hyU⟩
      rw [hΘ2, Set.mem_singleton_iff] at hy2
      refine ⟨1, ?_, hy2 ▸ hyU⟩
      rw [hΘ1]
      exact ⟨zero_le_one, le_rfl⟩
  have hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x) :=
    threePointOverlap_cases
      (hΘ0 ▸ ⟨Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩)
      (hΘ1 ▸ ⟨⟨0, le_rfl, zero_le_one⟩, isClosed_Icc, convex_Icc 0 1⟩)
      (hΘ2 ▸ ⟨Set.singleton_nonempty 1, isClosed_singleton, convex_singleton 1⟩)
  refine ⟨Θ, hLSC, hvals, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a 0 = 0 := by simpa [hΘ0] using ha 0
  have ha2 : a 2 = 1 := by simpa [hΘ2] using ha 2
  have ha01 : a 0 = a 1 := by
    by_contra hne
    have hpre : IsOpen (a ⁻¹' ({a 1}ᶜ : Set ℝ)) :=
      isOpen_compl_singleton.preimage a.continuous
    have h1 : (1 : TopologicalSpace.ThreePointOverlap) ∈ a ⁻¹' ({a 1}ᶜ : Set ℝ) :=
      isOpen_threePointOverlap_of_zero_mem hpre hne
    exact h1 rfl
  have ha21 : a 2 = a 1 := by
    by_contra hne
    have hpre : IsOpen (a ⁻¹' ({a 1}ᶜ : Set ℝ)) :=
      isOpen_compl_singleton.preimage a.continuous
    have h1 : (1 : TopologicalSpace.ThreePointOverlap) ∈ a ⁻¹' ({a 1}ᶜ : Set ℝ) :=
      isOpen_threePointOverlap_of_two_mem hpre hne
    exact h1 rfl
  have h01 : (0 : ℝ) = 1 := ha0.symm.trans (ha01.trans (ha21.symm.trans ha2))
  exact zero_ne_one h01

/-- Consequence of `not_michael_selection_threePointOverlap`: `TopologicalSpace.ThreePointOverlap`
is paracompact (`TopologicalSpace.paracompactSpace_threePointOverlap`) yet not normal. -/
theorem not_normalSpace_threePointOverlap : ¬ NormalSpace TopologicalSpace.ThreePointOverlap := by
  intro hnorm
  obtain ⟨Θ, hLSC, hvals, hno⟩ := not_michael_selection_threePointOverlap
  exact hno (michael_selection hLSC hvals)

/-- Consequence of `not_michael_selection_threePointOverlap`: `TopologicalSpace.ThreePointOverlap`
is paracompact yet fails `R1Space`. -/
theorem not_r1Space_threePointOverlap : ¬ R1Space TopologicalSpace.ThreePointOverlap := by
  intro hr1
  obtain ⟨Θ, hLSC, hvals, hno⟩ := not_michael_selection_threePointOverlap
  exact hno (michael_selection_of_r1Space hLSC hvals)

/-- Sharpness of convexity in Michael's selection theorem: the correspondence
$\Theta : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ taking $\{0\}$ on $(-\infty, 0]$, $\{0, 1\}$ on
$(0, 1)$, and $\{1\}$ on $[1, \infty)$ is lower semicontinuous with nonempty closed values, yet
fails convexity on $(0, 1)$ and admits no continuous selection. -/
theorem not_michael_selection_nonconvex_real :
    ∃ Θ : ℝ → Set ℝ,
      IsLowerSemicontinuous Θ ∧
        (∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x)) ∧
        (∃ x, Θ x = {0, 1} ∧ ¬ Convex ℝ (Θ x)) ∧
        ¬ ∃ a : C(ℝ, ℝ), ∀ x, a x ∈ Θ x := by
  let Θ : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then {0} else if x < 1 then {0, 1} else {1}
  have hLSC : IsLowerSemicontinuous Θ := by
    refine isLowerSemicontinuous_iff.mpr fun U hU ↦ ?_
    by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
    · have heq : {x : ℝ | (Θ x ∩ U).Nonempty} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hx0 : x ≤ 0
        · exact ⟨0, by simp [Θ, hx0], h0⟩
        · by_cases hx1 : x < 1
          · exact ⟨0, by simp [Θ, hx0, hx1], h0⟩
          · exact ⟨1, by simp [Θ, hx0, hx1], h1⟩
      exact heq ▸ isOpen_univ
    · have heq : {x : ℝ | (Θ x ∩ U).Nonempty} = Set.Iio 1 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · rintro ⟨y, hyΘ, hyU⟩
          by_contra hx1
          have hx0 : ¬ x ≤ 0 := by linarith
          have hx1' : ¬ x < 1 := hx1
          have hy1 : y = 1 := by simpa [Θ, hx0, hx1'] using hyΘ
          exact h1 (hy1 ▸ hyU)
        · intro hx1
          by_cases hx0 : x ≤ 0
          · exact ⟨0, by simp [Θ, hx0], h0⟩
          · exact ⟨0, by simp [Θ, hx0, hx1], h0⟩
      exact heq ▸ isOpen_Iio
    · have heq : {x : ℝ | (Θ x ∩ U).Nonempty} = Set.Ioi 0 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor
        · rintro ⟨y, hyΘ, hyU⟩
          by_contra hx0
          have hx0' : x ≤ 0 := le_of_not_gt hx0
          have hy0 : y = 0 := by simpa [Θ, hx0'] using hyΘ
          exact h0 (hy0 ▸ hyU)
        · intro hx0
          have hx0' : ¬ x ≤ 0 := not_le_of_gt hx0
          by_cases hx1 : x < 1
          · exact ⟨1, by simp [Θ, hx0', hx1], h1⟩
          · exact ⟨1, by simp [Θ, hx0', hx1], h1⟩
      exact heq ▸ isOpen_Ioi
    · have heq : {x : ℝ | (Θ x ∩ U).Nonempty} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, hyΘ, hyU⟩
        by_cases hx0 : x ≤ 0
        · have hy0 : y = 0 := by simpa [Θ, hx0] using hyΘ
          exact h0 (hy0 ▸ hyU)
        · by_cases hx1 : x < 1
          · rcases (by simpa [Θ, hx0, hx1] using hyΘ : y = 0 ∨ y = 1) with rfl | rfl
            · exact h0 hyU
            · exact h1 hyU
          · have hy1 : y = 1 := by simpa [Θ, hx0, hx1] using hyΘ
            exact h1 (hy1 ▸ hyU)
      exact heq ▸ isOpen_empty
  have hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) := fun x ↦ by
    by_cases hx0 : x ≤ 0
    · simp only [Θ, hx0, ↓reduceIte]
      exact ⟨Set.singleton_nonempty 0, isClosed_singleton⟩
    · by_cases hx1 : x < 1
      · simp only [Θ, hx0, hx1, ↓reduceIte]
        exact ⟨⟨0, Set.mem_insert _ _⟩, isClosed_singleton.union isClosed_singleton⟩
      · simp only [Θ, hx0, hx1, ↓reduceIte]
        exact ⟨Set.singleton_nonempty 1, isClosed_singleton⟩
  have hΘ_half : Θ (1 / 2) = {0, 1} := by
    dsimp [Θ]
    split_ifs with h1 h2
    · norm_num at h1
    · rfl
    · norm_num at h2
  have hnonconv : ∃ x, Θ x = {0, 1} ∧ ¬ Convex ℝ (Θ x) := by
    refine ⟨1 / 2, hΘ_half, ?_⟩
    intro hconv
    rw [hΘ_half] at hconv
    have hmem := hconv (Set.mem_insert (0 : ℝ) {1})
      (Set.mem_insert_of_mem 0 (Set.mem_singleton (1 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp [smul_eq_mul] at hmem
  refine ⟨Θ, hLSC, hvals, hnonconv, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a 0 = 0 := by
    have h := ha 0
    simp only [Θ, le_refl, ↓reduceIte, Set.mem_singleton_iff] at h
    exact h
  have ha1 : a 1 = 1 := by
    have h := ha 1
    simp only [Θ, not_le.mpr zero_lt_one, ↓reduceIte, lt_self_iff_false,
      Set.mem_singleton_iff] at h
    exact h
  have hivt : (1 / 2 : ℝ) ∈ a '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one a.continuous.continuousOn ?_
    rw [ha0, ha1]
    norm_num
  obtain ⟨c, -, hca⟩ := hivt
  have hcΘ : (1 / 2 : ℝ) ∈ Θ c := hca ▸ ha c
  dsimp [Θ] at hcΘ
  split_ifs at hcΘ with hc0 hc1
  · norm_num at hcΘ
  · rcases hcΘ with h | h <;> norm_num at h
  · norm_num at hcΘ

/-- Sharpness of lower semicontinuity in Michael's selection theorem: the step correspondence
$\Theta : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ taking $\{0\}$ on $(-\infty, 0]$ and $\{1\}$ on
$(0, \infty)$ has nonempty closed convex values everywhere, yet is not lower semicontinuous and
admits no continuous selection. -/
theorem not_michael_selection_not_lsc_real :
    ∃ Θ : ℝ → Set ℝ,
      ¬ IsLowerSemicontinuous Θ ∧
        (∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x)) ∧
        ¬ ∃ a : C(ℝ, ℝ), ∀ x, a x ∈ Θ x := by
  let Θ : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then {0} else {1}
  have hnotLSC : ¬ IsLowerSemicontinuous Θ := by
    intro hLSC
    have hopen := hLSC (Set.Iio (1 / 2 : ℝ)) isOpen_Iio
    have heq : {x : ℝ | (Θ x ∩ Set.Iio (1 / 2 : ℝ)).Nonempty} = Set.Iic 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      by_cases hx : x ≤ 0
      · simp only [Θ, hx, ↓reduceIte, iff_true]
        exact ⟨0, rfl, by norm_num⟩
      · simp only [Θ, hx, ↓reduceIte, iff_false]
        rintro ⟨y, hy1, hyhalf⟩
        rw [Set.mem_singleton_iff] at hy1
        rw [hy1, Set.mem_Iio] at hyhalf
        linarith
    rw [heq] at hopen
    have hnhds : Set.Iic (0 : ℝ) ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds le_rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    have hle : ε / 2 ≤ 0 := hball hmem
    linarith
  have hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x) := fun x ↦ by
    by_cases hx : x ≤ 0
    · simp only [Θ, hx, ↓reduceIte]
      exact ⟨Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩
    · simp only [Θ, hx, ↓reduceIte]
      exact ⟨Set.singleton_nonempty 1, isClosed_singleton, convex_singleton 1⟩
  refine ⟨Θ, hnotLSC, hvals, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a 0 = 0 := by
    have h := ha 0
    dsimp [Θ] at h
    split_ifs at h with h1
    · exact h
    · exact absurd le_rfl h1
  have ha1 : a 1 = 1 := by
    have h := ha 1
    dsimp [Θ] at h
    split_ifs at h with h1
    · norm_num at h1
    · exact h
  have hivt : (1 / 2 : ℝ) ∈ a '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one a.continuous.continuousOn ?_
    rw [ha0, ha1]
    norm_num
  obtain ⟨c, -, hca⟩ := hivt
  have hcΘ : (1 / 2 : ℝ) ∈ Θ c := hca ▸ ha c
  dsimp [Θ] at hcΘ
  split_ifs at hcΘ with hc
  · norm_num at hcΘ
  · norm_num at hcΘ

end Witnesses

end PaperLib.SetValued
