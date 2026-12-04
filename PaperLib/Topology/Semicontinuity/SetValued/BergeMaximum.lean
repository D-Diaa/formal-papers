module

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sequential/Metric Hemicontinuity and Berge's Maximum Theorem

This module develops sequential and metric characterizations of lower and upper hemicontinuity
together with Berge's Maximum Theorem (Aliprantis–Border Theorem 17.31) and continuous selection
theorems for strictly quasiconvex and strictly convex parametric objectives:

- **Sequential and metric characterizations of hemicontinuity**:
  - `PaperLib.SetValued.lowerHemicontinuousWithinAt_iff_seq`,
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_iff_seq_of_nonempty`,
    `PaperLib.SetValued.lowerHemicontinuousAt_iff_seq`,
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_iff_metric`,
    `PaperLib.SetValued.lowerHemicontinuousAt_iff_metric`.
  - Compact-valued characterizations
    `PaperLib.SetValued.upperHemicontinuousWithinAt_iff_seq_of_isCompact`,
    `PaperLib.SetValued.upperHemicontinuousAt_iff_seq_of_isCompact`,
    `PaperLib.SetValued.upperHemicontinuousWithinAt_iff_metric_of_isCompact`,
    `PaperLib.SetValued.upperHemicontinuousAt_iff_metric_of_isCompact`.
- **Value function and minimizer correspondence**: `PaperLib.SetValued.valueOn` and
  `PaperLib.SetValued.minimizersOn`, with membership characterizations, attainment
  (`PaperLib.SetValued.nonempty_minimizersOn_of_isCompact`), and compactness/closedness of optimal
  sets (`PaperLib.SetValued.isCompact_minimizersOn_of_isCompact`,
  `PaperLib.SetValued.isClosed_minimizersOn_of_isClosed`).
- **Berge's Maximum Theorem**:
  - Lower semicontinuity of the optimal value under upper hemicontinuity and compact values
    (`PaperLib.SetValued.lowerSemicontinuousWithinAt_valueOn_of_upperHemicontinuousWithinAt`),
    upper semicontinuity of the optimal value under lower hemicontinuity
    (`PaperLib.SetValued.upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt`), and
    joint continuity (`PaperLib.SetValued.continuousWithinAt_valueOn_of_continuousWithinAt`,
    `PaperLib.SetValued.continuousOn_valueOn`).
  - Upper hemicontinuity of the minimizer correspondence
    (`PaperLib.SetValued.upperHemicontinuousWithinAt_minimizersOn`,
    `PaperLib.SetValued.upperHemicontinuousOn_minimizersOn`).
  - Continuity of unique minimizer selectors
    (`PaperLib.SetValued.continuousWithinAt_selector_of_subsingleton_minimizersOn`,
    `PaperLib.SetValued.continuousOn_selector_of_subsingleton_minimizersOn`) and specializations
    to strictly quasiconvex and strictly convex objectives
    (`PaperLib.SetValued.continuousWithinAt_selector_of_strictQuasiconvexOn`,
    `PaperLib.SetValued.continuousOn_selector_of_strictQuasiconvexOn`,
    `PaperLib.SetValued.continuousWithinAt_selector_of_strictConvexOn`,
    `PaperLib.SetValued.continuousOn_selector_of_strictConvexOn`).

## Main definitions

- `PaperLib.SetValued.valueOn`, `PaperLib.SetValued.minimizersOn`.

## Main results

- `PaperLib.SetValued.lowerHemicontinuousWithinAt_iff_seq`,
  `PaperLib.SetValued.lowerHemicontinuousAt_iff_seq`,
  `PaperLib.SetValued.lowerHemicontinuousWithinAt_iff_metric`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_iff_seq_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_iff_metric_of_isCompact`.
- `PaperLib.SetValued.nonempty_minimizersOn_of_isCompact`,
  `PaperLib.SetValued.isCompact_minimizersOn_of_isCompact`.
- `PaperLib.SetValued.lowerSemicontinuousWithinAt_valueOn_of_upperHemicontinuousWithinAt`,
  `PaperLib.SetValued.upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt`,
  `PaperLib.SetValued.continuousWithinAt_valueOn_of_continuousWithinAt`,
  `PaperLib.SetValued.continuousOn_valueOn`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_minimizersOn`,
  `PaperLib.SetValued.upperHemicontinuousOn_minimizersOn`.
- `PaperLib.SetValued.continuousWithinAt_selector_of_subsingleton_minimizersOn`,
  `PaperLib.SetValued.continuousOn_selector_of_subsingleton_minimizersOn`,
  `PaperLib.SetValued.continuousWithinAt_selector_of_strictQuasiconvexOn`,
  `PaperLib.SetValued.continuousOn_selector_of_strictQuasiconvexOn`,
  `PaperLib.SetValued.continuousWithinAt_selector_of_strictConvexOn`,
  `PaperLib.SetValued.continuousOn_selector_of_strictConvexOn`.

## References

- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  Springer-Verlag, Berlin, 2006, doi:10.1007/978-3-662-03961-8.
- J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, Boston, 2009,
  doi:10.1007/978-0-8176-4848-0.
-/

public section

open Filter Set Topology

namespace PaperLib.SetValued

/-! ### Sequential and metric characterizations of hemicontinuity -/

section SequentialAndMetric

variable {X Y : Type*}

/-- **Sequential characterization of lower hemicontinuity within a subset**: on first-countable
spaces, `S : X → Set Y` is lower hemicontinuous at `x₀` within `A` if and only if for every
sequence `x : ℕ → X` in `A` converging to `x₀` and every `y₀ ∈ S x₀`, there exists a sequence
`y : ℕ → Y` converging to `y₀` with `y n ∈ S (x n)` eventually. -/
theorem lowerHemicontinuousWithinAt_iff_seq
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : X → Set Y} {A : Set X} {x₀ : X} :
    LowerHemicontinuousWithinAt S A x₀ ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → Tendsto x atTop (𝓝 x₀) →
        ∀ y₀ ∈ S x₀, ∃ y : ℕ → Y, (∀ᶠ n in atTop, y n ∈ S (x n)) ∧ Tendsto y atTop (𝓝 y₀) := by
  classical
  constructor
  · intro hS x hxA hx y₀ hy₀
    obtain ⟨U, hU, hUbasis⟩ := (nhds_basis_opens y₀).exists_antitone_subbasis
    have hx' : Tendsto x atTop (𝓝[A] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx (Eventually.of_forall hxA)
    have hev (k : ℕ) : ∀ᶠ n in atTop, (S (x n) ∩ U k).Nonempty :=
      hx'.eventually (lowerHemicontinuousWithinAt_iff.mp hS (U k) (hU k).2 ⟨y₀, hy₀, (hU k).1⟩)
    let g : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun k ↦ (S (x n) ∩ U k).Nonempty) n
    have key (n k : ℕ) (hkn : k ≤ n) (hk : (S (x n) ∩ U k).Nonempty) :
        (S (x n) ∩ U (g n)).Nonempty :=
      Nat.findGreatest_spec (P := fun k ↦ (S (x n) ∩ U k).Nonempty) hkn hk
    let y : ℕ → Y := fun n ↦ if h : (S (x n) ∩ U (g n)).Nonempty then h.some else y₀
    have hy (n : ℕ) (h : (S (x n) ∩ U (g n)).Nonempty) : y n ∈ S (x n) ∩ U (g n) := by
      simpa only [y, dite_eq_left h] using h.some_mem
    refine ⟨y, (hev 0).mono fun n hn ↦ (hy n (key n 0 (Nat.zero_le n) hn)).1, ?_⟩
    rw [hUbasis.tendsto_right_iff]
    intro k _
    filter_upwards [hev k, eventually_ge_atTop k] with n hk hkn
    exact hUbasis.antitone (Nat.le_findGreatest hkn hk) (hy n (key n k hkn hk)).2
  · intro hseq
    rw [lowerHemicontinuousWithinAt_iff]
    intro V hV ⟨y₀, hy₀S, hy₀V⟩
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ x' in 𝓝[A] x₀, ¬ (S x' ∩ V).Nonempty ∧ x' ∈ A :=
      hnot.and_eventually self_mem_nhdsWithin
    obtain ⟨x, hx_lim, hx_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq
    obtain ⟨y, hy_mem, hy_lim⟩ :=
      hseq x (fun n ↦ (hx_prop n).2) (hx_lim.mono_right nhdsWithin_le_nhds) y₀ hy₀S
    obtain ⟨n, hnS, hnV⟩ := (hy_mem.and (hy_lim.eventually (hV.mem_nhds hy₀V))).exists
    exact (hx_prop n).1 ⟨y n, hnS, hnV⟩

/-- When `S` has nonempty values on `A`, lower hemicontinuity at `x₀` within `A` is equivalent
to the existence of a companion sequence `y n ∈ S (x n)` for all `n` converging to `y₀`. -/
theorem lowerHemicontinuousWithinAt_iff_seq_of_nonempty
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : X → Set Y} {A : Set X} {x₀ : X} (hne : ∀ x ∈ A, (S x).Nonempty) :
    LowerHemicontinuousWithinAt S A x₀ ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → Tendsto x atTop (𝓝 x₀) →
        ∀ y₀ ∈ S x₀, ∃ y : ℕ → Y, (∀ n, y n ∈ S (x n)) ∧ Tendsto y atTop (𝓝 y₀) := by
  classical
  rw [lowerHemicontinuousWithinAt_iff_seq]
  constructor
  · intro h x hxA hx y₀ hy₀
    obtain ⟨y, hy_ev, hy_lim⟩ := h x hxA hx y₀ hy₀
    let y' : ℕ → Y := fun n ↦ if hmem : y n ∈ S (x n) then y n else (hne (x n) (hxA n)).some
    refine ⟨y', fun n ↦ ?_, ?_⟩
    · by_cases hmem : y n ∈ S (x n)
      · simp [y', hmem]
      · simp only [y', hmem, ↓reduceDIte]
        exact (hne (x n) (hxA n)).some_mem
    · refine hy_lim.congr' (hy_ev.mono fun n hn ↦ ?_)
      simp [y', hn]
  · intro h x hxA hx y₀ hy₀
    obtain ⟨y, hy_all, hy_lim⟩ := h x hxA hx y₀ hy₀
    exact ⟨y, Eventually.of_forall hy_all, hy_lim⟩

/-- **Sequential characterization of lower hemicontinuity**: on first-countable spaces,
`LowerHemicontinuousAt S x₀` holds if and only if every sequence `x n → x₀` and `y₀ ∈ S x₀`
admit a sequence `y n → y₀` with `y n ∈ S (x n)` eventually. -/
theorem lowerHemicontinuousAt_iff_seq
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : X → Set Y} {x₀ : X} :
    LowerHemicontinuousAt S x₀ ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∀ y₀ ∈ S x₀, ∃ y : ℕ → Y, (∀ᶠ n in atTop, y n ∈ S (x n)) ∧ Tendsto y atTop (𝓝 y₀) := by
  rw [← lowerHemicontinuousWithinAt_univ_iff, lowerHemicontinuousWithinAt_iff_seq]
  simp only [mem_univ, forall_const]

/-- **Metric `ε`-`δ` characterization of lower hemicontinuity within a subset**: in pseudometric
spaces, `S` is lower hemicontinuous at `x₀` within `A` if and only if for every `y₀ ∈ S x₀` and
`ε > 0`, there is `δ > 0` such that every `x ∈ A` with `dist x x₀ < δ` satisfies
`dist y y₀ < ε` for some `y ∈ S x`. -/
theorem lowerHemicontinuousWithinAt_iff_metric
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {A : Set X} {x₀ : X} :
    LowerHemicontinuousWithinAt S A x₀ ↔
      ∀ y₀ ∈ S x₀, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, dist x x₀ < δ → ∃ y ∈ S x, dist y y₀ < ε := by
  rw [lowerHemicontinuousWithinAt_iff]
  constructor
  · intro h y₀ hy₀ ε hε
    have hev := h (Metric.ball y₀ ε) Metric.isOpen_ball ⟨y₀, hy₀, Metric.mem_ball_self hε⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun x hxA hdx ↦ ?_⟩
    obtain ⟨y, hyS, hyB⟩ := hball hdx hxA
    exact ⟨y, hyS, Metric.mem_ball.mp hyB⟩
  · intro h V hV ⟨y₀, hy₀S, hy₀V⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y₀ hy₀V
    obtain ⟨δ, hδ, hδ_prop⟩ := h y₀ hy₀S ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun {x} hdx hxA ↦ ?_⟩
    obtain ⟨y, hyS, hyd⟩ := hδ_prop x hxA hdx
    exact ⟨y, hyS, hball (Metric.mem_ball.mpr hyd)⟩

/-- **Metric `ε`-`δ` characterization of lower hemicontinuity** in pseudometric spaces. -/
theorem lowerHemicontinuousAt_iff_metric
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {x₀ : X} :
    LowerHemicontinuousAt S x₀ ↔
      ∀ y₀ ∈ S x₀, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∃ y ∈ S x, dist y y₀ < ε := by
  rw [← lowerHemicontinuousWithinAt_univ_iff, lowerHemicontinuousWithinAt_iff_metric]
  simp only [mem_univ, forall_const]

/-- **Sequential characterization of compact-valued upper hemicontinuity within a subset**: on
first-countable spaces, if `S x₀` is compact, then `S` is upper hemicontinuous at `x₀` within `A`
if and only if every sequence `y n ∈ S (x n)` along `x n ∈ A`, `x n → x₀` has a subsequence
converging to a point of `S x₀`. -/
theorem upperHemicontinuousWithinAt_iff_seq_of_isCompact
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : X → Set Y} {A : Set X} {x₀ : X} (hK : IsCompact (S x₀)) :
    UpperHemicontinuousWithinAt S A x₀ ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → Tendsto x atTop (𝓝 x₀) →
        ∀ y : ℕ → Y, (∀ n, y n ∈ S (x n)) →
          ∃ y₀ ∈ S x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀) := by
  classical
  constructor
  · intro hS x hxA hx y hy
    have hcl : ∃ y₀ ∈ S x₀, MapClusterPt y₀ atTop y := by
      by_contra hno
      push Not at hno
      have hcov_ex : ∀ z : S x₀, ∃ W : Set Y, ∃ N : ℕ,
          IsOpen W ∧ z.1 ∈ W ∧ ∀ n ≥ N, y n ∉ W := by
        intro z
        have hnc : ¬ ClusterPt z.1 (map y atTop) := hno z.1 z.2
        rw [ClusterPt, not_neBot, inf_eq_bot_iff] at hnc
        obtain ⟨U, hU_nhds, B, hB_map, hdisj⟩ := hnc
        obtain ⟨W, hWU, hWopen, hzW⟩ := mem_nhds_iff.mp hU_nhds
        obtain ⟨N, hN⟩ := eventually_atTop.mp (mem_map.mp hB_map)
        refine ⟨W, N, hWopen, hzW, fun n hn hyW ↦ ?_⟩
        have hmem : y n ∈ U ∩ B := ⟨hWU hyW, hN n hn⟩
        rw [hdisj] at hmem
        exact hmem
      choose W N hW_open hzW hN_out using hcov_ex
      obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover W hW_open
        (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩)
      let V : Set Y := ⋃ z ∈ s, W z
      have hV_open : IsOpen V := isOpen_biUnion fun z _ ↦ hW_open z
      have hSV : S x₀ ⊆ V := hs_cov
      have hevV := hS.forall_isOpen V hV_open hSV
      have hx' : Tendsto x atTop (𝓝[A] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx (Eventually.of_forall hxA)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hx'.eventually hevV)
      let n : ℕ := max N₁ (s.sup N)
      have hynV : y n ∈ V := hN₁ n (le_max_left _ _) (hy n)
      obtain ⟨z, hzs, hynW⟩ := mem_iUnion₂.mp hynV
      exact hN_out z n ((Finset.le_sup hzs).trans (le_max_right _ _)) hynW
    obtain ⟨y₀, hy₀, hcl_pt⟩ := hcl
    obtain ⟨φ, hφ_mono, hyφ⟩ := hcl_pt.tendsto_subseq
    exact ⟨y₀, hy₀, φ, hφ_mono, hyφ⟩
  · intro hseq
    rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
    intro V hV hSV
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ x' in 𝓝[A] x₀, ¬ (S x' ⊆ V) ∧ x' ∈ A :=
      hnot.and_eventually self_mem_nhdsWithin
    obtain ⟨x, hx_lim, hx_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq
    have hy_ex : ∀ n, ∃ y, y ∈ S (x n) ∧ y ∉ V := fun n ↦ not_subset.mp (hx_prop n).1
    choose y hyS hyV using hy_ex
    obtain ⟨y₀, hy₀, φ, _, hyφ⟩ :=
      hseq x (fun n ↦ (hx_prop n).2) (hx_lim.mono_right nhdsWithin_le_nhds) y hyS
    obtain ⟨k, hk⟩ := (hyφ.eventually (hV.mem_nhds (hSV hy₀))).exists
    exact hyV (φ k) hk

/-- **Sequential characterization of compact-valued upper hemicontinuity** at a point. -/
theorem upperHemicontinuousAt_iff_seq_of_isCompact
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : X → Set Y} {x₀ : X} (hK : IsCompact (S x₀)) :
    UpperHemicontinuousAt S x₀ ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∀ y : ℕ → Y, (∀ n, y n ∈ S (x n)) →
          ∃ y₀ ∈ S x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀) := by
  rw [← upperHemicontinuousWithinAt_univ_iff, upperHemicontinuousWithinAt_iff_seq_of_isCompact hK]
  simp only [mem_univ, forall_const]

/-- **Metric `ε`-`δ` characterization of compact-valued upper hemicontinuity within a subset**:
in pseudometric spaces, if `S x₀` is compact, then `S` is upper hemicontinuous at `x₀` within `A`
if and only if for every `ε > 0`, there is `δ > 0` such that for all `x ∈ A` with
`dist x x₀ < δ`, every `y ∈ S x` lies within distance `ε` of some `y₀ ∈ S x₀`. -/
theorem upperHemicontinuousWithinAt_iff_metric_of_isCompact
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {A : Set X} {x₀ : X} (hK : IsCompact (S x₀)) :
    UpperHemicontinuousWithinAt S A x₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, dist x x₀ < δ → ∀ y ∈ S x, ∃ y₀ ∈ S x₀, dist y y₀ < ε := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  constructor
  · intro h ε hε
    have hev := h (Metric.thickening ε (S x₀)) Metric.isOpen_thickening
      (Metric.self_subset_thickening hε (S x₀))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun x hxA hdx y hyS ↦ ?_⟩
    exact Metric.mem_thickening_iff.mp (hball hdx hxA hyS)
  · intro h V hV hSV
    obtain ⟨ε, hε, hthick⟩ := hK.exists_thickening_subset_open hV hSV
    obtain ⟨δ, hδ, hδ_prop⟩ := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun {x} hdx hxA y hyS ↦ ?_⟩
    exact hthick (Metric.mem_thickening_iff.mpr (hδ_prop x hxA hdx y hyS))

/-- **Metric `ε`-`δ` characterization of compact-valued upper hemicontinuity** at a point. -/
theorem upperHemicontinuousAt_iff_metric_of_isCompact
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {x₀ : X} (hK : IsCompact (S x₀)) :
    UpperHemicontinuousAt S x₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ y ∈ S x, ∃ y₀ ∈ S x₀, dist y y₀ < ε := by
  rw [← upperHemicontinuousWithinAt_univ_iff,
    upperHemicontinuousWithinAt_iff_metric_of_isCompact hK]
  simp only [mem_univ, forall_const]

end SequentialAndMetric

/-! ### Value function and minimizer correspondence -/

section ValueAndMinimizers

variable {X Y : Type*}

/-- The optimal value function `x ↦ inf_{y ∈ U x} f x y` of a parametric objective
`f : X → Y → ℝ` subject to a correspondence `U : X → Set Y`. -/
noncomputable def valueOn (U : X → Set Y) (f : X → Y → ℝ) (x : X) : ℝ :=
  sInf (f x '' U x)

/-- Definitional equality for `PaperLib.SetValued.valueOn`. -/
theorem valueOn_def (U : X → Set Y) (f : X → Y → ℝ) (x : X) :
    valueOn U f x = sInf (f x '' U x) := by rfl

/-- The optimal value bounds every feasible objective value from below whenever `f x '' U x` is
bounded below. -/
theorem valueOn_le {U : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hbdd : BddBelow (f x '' U x)) {y : Y} (hy : y ∈ U x) :
    valueOn U f x ≤ f x y :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- A uniform lower bound on `f x` over nonempty `U x` bounds `valueOn U f x` from below. -/
theorem le_valueOn_of_forall_le {U : X → Set Y} {f : X → Y → ℝ} {x : X} {r : ℝ}
    (hne : (U x).Nonempty) (h : ∀ y ∈ U x, r ≤ f x y) :
    r ≤ valueOn U f x :=
  le_csInf (hne.image (f x)) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ h y hy

/-- Lower-bound characterization for `PaperLib.SetValued.valueOn`. -/
theorem le_valueOn_iff {U : X → Set Y} {f : X → Y → ℝ} {x : X} {r : ℝ}
    (hne : (U x).Nonempty) (hbdd : BddBelow (f x '' U x)) :
    r ≤ valueOn U f x ↔ ∀ y ∈ U x, r ≤ f x y :=
  ⟨fun hr _ hy ↦ hr.trans (valueOn_le hbdd hy), le_valueOn_of_forall_le hne⟩

/-- Strict upper-bound characterization for `PaperLib.SetValued.valueOn`. -/
theorem valueOn_lt_iff {U : X → Set Y} {f : X → Y → ℝ} {x : X} {r : ℝ}
    (hne : (U x).Nonempty) (hbdd : BddBelow (f x '' U x)) :
    valueOn U f x < r ↔ ∃ y ∈ U x, f x y < r := by
  rw [valueOn_def, csInf_lt_iff hbdd (hne.image (f x))]
  simp only [mem_image, exists_exists_and_eq_and]

/-- The parametric minimizer correspondence `x ↦ argmin_{y ∈ U x} f x y`. -/
def minimizersOn (U : X → Set Y) (f : X → Y → ℝ) (x : X) : Set Y :=
  Optimization.argminOn (U x) (f x)

/-- Definitional equality for `PaperLib.SetValued.minimizersOn`. -/
theorem minimizersOn_def (U : X → Set Y) (f : X → Y → ℝ) (x : X) :
    minimizersOn U f x = Optimization.argminOn (U x) (f x) := by rfl

@[grind =]
theorem mem_minimizersOn_iff {U : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ minimizersOn U f x ↔ y ∈ U x ∧ ∀ z ∈ U x, f x y ≤ f x z := by rfl

/-- Every optimal point lies in the constraint set `U x`. -/
theorem minimizersOn_subset (U : X → Set Y) (f : X → Y → ℝ) (x : X) :
    minimizersOn U f x ⊆ U x :=
  fun _ hy ↦ (mem_minimizersOn_iff.mp hy).1

/-- Every minimizer in `minimizersOn U f x` achieves the value `valueOn U f x`. -/
theorem valueOn_eq_of_mem_minimizersOn {U : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hy : y ∈ minimizersOn U f x) :
    valueOn U f x = f x y :=
  IsLeast.csInf_eq ⟨⟨y, (mem_minimizersOn_iff.mp hy).1, rfl⟩,
    fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ (mem_minimizersOn_iff.mp hy).2 z hz⟩

/-- Characterization of minimizers via equality with `valueOn U f x`. -/
theorem mem_minimizersOn_iff_eq_valueOn {U : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hbdd : BddBelow (f x '' U x)) :
    y ∈ minimizersOn U f x ↔ y ∈ U x ∧ f x y = valueOn U f x := by
  constructor
  · intro hy
    exact ⟨(mem_minimizersOn_iff.mp hy).1, (valueOn_eq_of_mem_minimizersOn hy).symm⟩
  · rintro ⟨hy, heq⟩
    refine mem_minimizersOn_iff.mpr ⟨hy, fun z hz ↦ ?_⟩
    rw [heq]
    exact valueOn_le hbdd hz

variable [TopologicalSpace Y]

/-- **Weierstrass attainment for `minimizersOn`**: if `U x` is nonempty and compact and `f x` is
continuous on `U x`, then `minimizersOn U f x` is nonempty. -/
theorem nonempty_minimizersOn_of_isCompact {U : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hne : (U x).Nonempty) (hcomp : IsCompact (U x)) (hf : ContinuousOn (f x) (U x)) :
    (minimizersOn U f x).Nonempty :=
  hcomp.exists_isMinOn hne hf

/-- If `U x` is compact and `f x` is continuous on `U x`, then `f x '' U x` is bounded below. -/
theorem bddBelow_image_of_isCompact {U : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hcomp : IsCompact (U x)) (hf : ContinuousOn (f x) (U x)) :
    BddBelow (f x '' U x) :=
  (hcomp.image_of_continuousOn hf).bddBelow

/-- Strict lower-bound characterization for `PaperLib.SetValued.valueOn` on nonempty compact sets.
-/
theorem lt_valueOn_iff_of_isCompact {U : X → Set Y} {f : X → Y → ℝ} {x : X} {r : ℝ}
    (hne : (U x).Nonempty) (hcomp : IsCompact (U x)) (hf : ContinuousOn (f x) (U x)) :
    r < valueOn U f x ↔ ∀ y ∈ U x, r < f x y := by
  have hbdd : BddBelow (f x '' U x) := bddBelow_image_of_isCompact hcomp hf
  refine ⟨fun hr y hy ↦ hr.trans_le (valueOn_le hbdd hy), fun hr ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := nonempty_minimizersOn_of_isCompact hne hcomp hf
  rw [valueOn_eq_of_mem_minimizersOn hy₀]
  exact hr y₀ (mem_minimizersOn_iff.mp hy₀).1

/-- **Compactness of optimal sets**: if `U x` is compact and `f x` is continuous on `U x`, then
`minimizersOn U f x` is compact. -/
theorem isCompact_minimizersOn_of_isCompact {U : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hcomp : IsCompact (U x)) (hf : ContinuousOn (f x) (U x)) :
    IsCompact (minimizersOn U f x) := by
  rcases (U x).eq_empty_or_nonempty with hemp | hne
  · have hm : minimizersOn U f x = ∅ := by
      ext y; simp [mem_minimizersOn_iff, hemp]
    rw [hm]
    exact isCompact_empty
  · have hbdd : BddBelow (f x '' U x) := bddBelow_image_of_isCompact hcomp hf
    have heq : minimizersOn U f x = U x ∩ (f x) ⁻¹' Set.Iic (valueOn U f x) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_minimizersOn_iff_eq_valueOn hbdd]
      exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, h.le⟩, fun ⟨hy, h⟩ ↦ ⟨hy, le_antisymm h (valueOn_le hbdd hy)⟩⟩
    rw [heq]
    exact hf.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hcomp (valueOn U f x)

/-- **Closedness of optimal sets**: if `U x` is closed and `f x` is continuous on `U x` and
bounded below on `U x`, then `minimizersOn U f x` is closed. -/
theorem isClosed_minimizersOn_of_isClosed {U : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hclosed : IsClosed (U x)) (hf : ContinuousOn (f x) (U x))
    (hbdd : BddBelow (f x '' U x)) :
    IsClosed (minimizersOn U f x) := by
  have heq : minimizersOn U f x = U x ∩ (f x) ⁻¹' Set.Iic (valueOn U f x) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_minimizersOn_iff_eq_valueOn hbdd]
    exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, h.le⟩, fun ⟨hy, h⟩ ↦ ⟨hy, le_antisymm h (valueOn_le hbdd hy)⟩⟩
  rw [heq]
  exact hf.preimage_isClosed_of_isClosed hclosed isClosed_Iic

end ValueAndMinimizers

/-! ### Berge's Maximum Theorem and continuous selector theorems -/

section BergeMaximum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Auxiliary compact-cover extraction: if `f x₀ y > c` on a nonempty compact set `K` and
`Function.uncurry f` is continuous at `(x₀, y)` within `A ×ˢ univ` for all `y ∈ K`, then there
exist `m > c`, an open neighborhood `O` of `K`, and a neighborhood `W ∈ 𝓝[A] x₀` such that
`f x y' > m` for all `x ∈ W` and `y' ∈ O`. -/
private lemma exists_nhds_open_gt_of_isCompact
    {f : X → Y → ℝ} {A : Set X} {x₀ : X} {K : Set Y}
    (hK : IsCompact K) (hKne : K.Nonempty) (c : ℝ) (hc : ∀ y ∈ K, c < f x₀ y)
    (hf : ∀ y ∈ K, ContinuousWithinAt (Function.uncurry f) (A ×ˢ Set.univ) (x₀, y)) :
    ∃ (m : ℝ) (W : Set X) (O : Set Y),
      c < m ∧ W ∈ 𝓝[A] x₀ ∧ IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ W, ∀ y' ∈ O, m < f x y' := by
  classical
  have hloc : ∀ y : K, ∃ (m_y : ℝ) (W_y : Set X) (O_y : Set Y),
      c < m_y ∧ IsOpen W_y ∧ IsOpen O_y ∧ x₀ ∈ W_y ∧ y.1 ∈ O_y ∧
      ∀ x ∈ W_y ∩ A, ∀ y' ∈ O_y, m_y < f x y' := by
    intro y
    obtain ⟨m_y, hcm, hmf⟩ := exists_between (hc y.1 y.2)
    have hev := (hf y.1 y.2).eventually (Ioi_mem_nhds hmf)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
    obtain ⟨W₀, hW₀, O₀, hO₀, hWO⟩ := Filter.eventually_prod_iff.mp hev
    obtain ⟨W₁, hW₁_open, hx₀W₁, hW₁A⟩ := mem_nhdsWithin.mp hW₀
    obtain ⟨O₁, hO₁, hO₁_open, hyO₁⟩ := mem_nhds_iff.mp hO₀
    refine ⟨m_y, W₁, O₁, hcm, hW₁_open, hO₁_open, hx₀W₁, hyO₁, fun x hx y' hy' ↦ ?_⟩
    exact hWO (hW₁A hx) (hO₁ hy')
  choose m_y W_y O_y hcm hW_open hO_open hx₀W hyO hgt using hloc
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover O_y hO_open
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    obtain ⟨z, hzs, _⟩ := mem_iUnion₂.mp (hs_cov hy₀)
    exact ⟨z, hzs⟩
  let m : ℝ := s.inf' hs_ne m_y
  have hm_gt : c < m := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hcm z
  let W_open : Set X := ⋂ z ∈ s, W_y z
  have hW_isOpen : IsOpen W_open := isOpen_biInter_finset fun z _ ↦ hW_open z
  have hx₀_W : x₀ ∈ W_open := mem_iInter₂.mpr fun z _ ↦ hx₀W z
  have hW_mem : W_open ∩ A ∈ 𝓝[A] x₀ :=
    Filter.inter_mem (nhdsWithin_le_nhds (hW_isOpen.mem_nhds hx₀_W)) self_mem_nhdsWithin
  let O : Set Y := ⋃ z ∈ s, O_y z
  have hO_isOpen : IsOpen O := isOpen_biUnion fun z _ ↦ hO_open z
  refine ⟨m, W_open ∩ A, O, hm_gt, hW_mem, hO_isOpen, hs_cov, fun x hx y' hy' ↦ ?_⟩
  obtain ⟨z, hzs, hy'O⟩ := mem_iUnion₂.mp hy'
  have hm_le : m ≤ m_y z := Finset.inf'_le m_y hzs
  exact lt_of_le_of_lt hm_le (hgt z x ⟨mem_iInter₂.mp hx.1 z hzs, hx.2⟩ y' hy'O)

/-- **Berge's Maximum Theorem (lower semicontinuity of value)**: if `U` is upper hemicontinuous
at `x₀` within `A` with nonempty compact value `U x₀`, `U x` is nonempty for `x` near `x₀` within
`A`, and `f` is continuous at `{x₀} ×ˢ U x₀` within `A ×ˢ univ`, then `valueOn U f` is lower
semicontinuous at `x₀` within `A`. -/
theorem lowerSemicontinuousWithinAt_valueOn_of_upperHemicontinuousWithinAt
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X} {x₀ : X}
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_comp : IsCompact (U x₀))
    (hU_ne₀ : (U x₀).Nonempty)
    (hU_ne : ∀ᶠ x in 𝓝[A] x₀, (U x).Nonempty)
    (hf₀ : ContinuousOn (f x₀) (U x₀))
    (hf : ∀ y ∈ U x₀, ContinuousWithinAt (Function.uncurry f) (A ×ˢ Set.univ) (x₀, y)) :
    LowerSemicontinuousWithinAt (valueOn U f) A x₀ := by
  intro r hr
  have hr_pt : ∀ y ∈ U x₀, r < f x₀ y :=
    (lt_valueOn_iff_of_isCompact hU_ne₀ hU_comp hf₀).mp hr
  obtain ⟨m, W, O, hrm, hW, hO, hUO, hgt⟩ :=
    exists_nhds_open_gt_of_isCompact hU_comp hU_ne₀ r hr_pt hf
  have hev_U : ∀ᶠ x in 𝓝[A] x₀, U x ⊆ O := hU_uhc.forall_isOpen O hO hUO
  filter_upwards [hW, hev_U, hU_ne] with x hxW hxUO hxne
  have hle : m ≤ valueOn U f x :=
    le_valueOn_of_forall_le hxne fun y' hy' ↦ (hgt x hxW y' (hxUO hy')).le
  exact lt_of_lt_of_le hrm hle

/-- **Berge's Maximum Theorem (upper semicontinuity of value)**: if `U` is lower hemicontinuous
at `x₀` within `A` with `(U x₀).Nonempty`, `f x '' U x` is bounded below near `x₀` within `A`, and
`f` is continuous at `{x₀} ×ˢ U x₀` within `A ×ˢ univ`, then `valueOn U f` is upper
semicontinuous at `x₀` within `A`. -/
theorem upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X} {x₀ : X}
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_ne₀ : (U x₀).Nonempty)
    (hbdd₀ : BddBelow (f x₀ '' U x₀))
    (hbdd : ∀ᶠ x in 𝓝[A] x₀, BddBelow (f x '' U x))
    (hf : ∀ y ∈ U x₀, ContinuousWithinAt (Function.uncurry f) (A ×ˢ Set.univ) (x₀, y)) :
    UpperSemicontinuousWithinAt (valueOn U f) A x₀ := by
  intro r hr
  obtain ⟨y₀, hy₀, hfy₀⟩ := (valueOn_lt_iff hU_ne₀ hbdd₀).mp hr
  have hev := (hf y₀ hy₀).eventually (Iio_mem_nhds hfy₀)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
  obtain ⟨W, hW, O, hO, hWO⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨V, hVO, hV_open, hy₀V⟩ := mem_nhds_iff.mp hO
  have hev_U : ∀ᶠ x in 𝓝[A] x₀, (U x ∩ V).Nonempty :=
    lowerHemicontinuousWithinAt_iff.mp hU_lhc V hV_open ⟨y₀, hy₀, hy₀V⟩
  filter_upwards [hW, hev_U, hbdd] with x hxW ⟨y, hyU, hyV⟩ hxbdd
  have hle : valueOn U f x ≤ f x y := valueOn_le hxbdd hyU
  have hlt : f x y < r := hWO hxW (hVO hyV)
  exact lt_of_le_of_lt hle hlt

/-- **Berge's Maximum Theorem (continuity of optimal value at a point)**: if `x₀ ∈ A`, `U` is both
upper and lower hemicontinuous at `x₀` within `A`, `U x₀` is nonempty, `U x` is compact for `x` near
`x₀` within `A`, and `f` is continuous on `A ×ˢ univ`, then `valueOn U f` is continuous at `x₀`
within `A`. -/
theorem continuousWithinAt_valueOn_of_continuousWithinAt
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_ne₀ : (U x₀).Nonempty)
    (hU_comp : ∀ᶠ x in 𝓝[A] x₀, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ)) :
    ContinuousWithinAt (valueOn U f) A x₀ := by
  have hcomp₀ : IsCompact (U x₀) := hU_comp.self_of_nhdsWithin hx₀
  have hcont_slice : ∀ x ∈ A, ContinuousOn (f x) (U x) := fun x hx ↦
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ ↦ ⟨hx, mem_univ y⟩)).mono (subset_univ _)
  have hf₀ : ContinuousOn (f x₀) (U x₀) := hcont_slice x₀ hx₀
  have hbdd₀ : BddBelow (f x₀ '' U x₀) := bddBelow_image_of_isCompact hcomp₀ hf₀
  have hbdd : ∀ᶠ x in 𝓝[A] x₀, BddBelow (f x '' U x) := by
    filter_upwards [hU_comp, self_mem_nhdsWithin] with x hx_comp hxA
    exact bddBelow_image_of_isCompact hx_comp (hcont_slice x hxA)
  have hU_ne : ∀ᶠ x in 𝓝[A] x₀, (U x).Nonempty := by
    have hev := lowerHemicontinuousWithinAt_iff.mp hU_lhc Set.univ isOpen_univ
      (by simpa using hU_ne₀)
    simpa using hev
  have hf_pt : ∀ y ∈ U x₀, ContinuousWithinAt (Function.uncurry f) (A ×ˢ Set.univ) (x₀, y) :=
    fun y _ ↦ hf (x₀, y) ⟨hx₀, mem_univ y⟩
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  exact ⟨lowerSemicontinuousWithinAt_valueOn_of_upperHemicontinuousWithinAt
      hU_uhc hcomp₀ hU_ne₀ hU_ne hf₀ hf_pt,
    upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt
      hU_lhc hU_ne₀ hbdd₀ hbdd hf_pt⟩

/-- **Berge's Maximum Theorem (continuity of optimal value on a set)**: if `U` is both upper and
lower hemicontinuous on `A` with nonempty compact values on `A` and `f` is continuous on
`A ×ˢ univ`, then `valueOn U f` is continuous on `A`. -/
theorem continuousOn_valueOn
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X}
    (hU_uhc : UpperHemicontinuousOn U A)
    (hU_lhc : LowerHemicontinuousOn U A)
    (hU_ne : ∀ x ∈ A, (U x).Nonempty)
    (hU_comp : ∀ x ∈ A, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ)) :
    ContinuousOn (valueOn U f) A :=
  fun x hx ↦ continuousWithinAt_valueOn_of_continuousWithinAt hx (hU_uhc x hx) (hU_lhc x hx)
    (hU_ne x hx) (eventually_nhdsWithin_of_forall hU_comp) hf

/-- **Berge's Maximum Theorem (upper hemicontinuity of minimizers at a point)**: if `x₀ ∈ A`,
`U` is both upper and lower hemicontinuous at `x₀` within `A`, `U x₀` is nonempty, `U x` is compact
for `x` near `x₀` within `A`, and `f` is continuous on `A ×ˢ univ`, then `minimizersOn U f` is
upper hemicontinuous at `x₀` within `A`. -/
theorem upperHemicontinuousWithinAt_minimizersOn
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_ne₀ : (U x₀).Nonempty)
    (hU_comp : ∀ᶠ x in 𝓝[A] x₀, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ)) :
    UpperHemicontinuousWithinAt (minimizersOn U f) A x₀ := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hMV
  have hcomp₀ : IsCompact (U x₀) := hU_comp.self_of_nhdsWithin hx₀
  have hcont_slice : ∀ x ∈ A, ContinuousOn (f x) (U x) := fun x hx ↦
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ ↦ ⟨hx, mem_univ y⟩)).mono (subset_univ _)
  have hf₀ : ContinuousOn (f x₀) (U x₀) := hcont_slice x₀ hx₀
  have hbdd₀ : BddBelow (f x₀ '' U x₀) := bddBelow_image_of_isCompact hcomp₀ hf₀
  let C : Set Y := U x₀ \ V
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · have hUV : U x₀ ⊆ V := Set.sdiff_eq_empty.mp hC_empty
    filter_upwards [hU_uhc.forall_isOpen V hV hUV] with x hxV
    exact (minimizersOn_subset U f x).trans hxV
  · have hC_comp : IsCompact C := hcomp₀.inter_right hV.isClosed_compl
    have hc_lt : ∀ y ∈ C, valueOn U f x₀ < f x₀ y := by
      intro y ⟨hyU, hyV⟩
      refine lt_of_le_of_ne (valueOn_le hbdd₀ hyU) fun heq ↦ hyV (hMV ?_)
      exact (mem_minimizersOn_iff_eq_valueOn hbdd₀).mpr ⟨hyU, heq.symm⟩
    have hf_pt : ∀ y ∈ C, ContinuousWithinAt (Function.uncurry f) (A ×ˢ Set.univ) (x₀, y) :=
      fun y _ ↦ hf (x₀, y) ⟨hx₀, mem_univ y⟩
    obtain ⟨m, W, O, hm_gt, hW, hO, hCO, hgt⟩ :=
      exists_nhds_open_gt_of_isCompact hC_comp hC_ne (valueOn U f x₀) hc_lt hf_pt
    have hUVO : U x₀ ⊆ V ∪ O := fun y hy ↦ by
      by_cases hyV : y ∈ V
      · exact Or.inl hyV
      · exact Or.inr (hCO ⟨hy, hyV⟩)
    have hev_U : ∀ᶠ x in 𝓝[A] x₀, U x ⊆ V ∪ O :=
      hU_uhc.forall_isOpen (V ∪ O) (hV.union hO) hUVO
    have hbdd : ∀ᶠ x in 𝓝[A] x₀, BddBelow (f x '' U x) := by
      filter_upwards [hU_comp, self_mem_nhdsWithin] with x hx_comp hxA
      exact bddBelow_image_of_isCompact hx_comp (hcont_slice x hxA)
    have husc : UpperSemicontinuousWithinAt (valueOn U f) A x₀ :=
      upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt
        hU_lhc hU_ne₀ hbdd₀ hbdd (fun y _ ↦ hf (x₀, y) ⟨hx₀, mem_univ y⟩)
    have hev_val : ∀ᶠ x in 𝓝[A] x₀, valueOn U f x < m := husc m hm_gt
    filter_upwards [hW, hev_U, hev_val] with x hxW hxUVO hxval y hyM
    rcases hxUVO hyM.1 with hyV | hyO
    · exact hyV
    · exfalso
      have h1 : m < f x y := hgt x hxW y hyO
      have h2 : f x y = valueOn U f x := (valueOn_eq_of_mem_minimizersOn hyM).symm
      linarith

/-- **Berge's Maximum Theorem (upper hemicontinuity of minimizers on a set)**: if `U` is both
upper and lower hemicontinuous on `A` with nonempty compact values on `A` and `f` is continuous on
`A ×ˢ univ`, then `minimizersOn U f` is upper hemicontinuous on `A`. -/
theorem upperHemicontinuousOn_minimizersOn
    {U : X → Set Y} {f : X → Y → ℝ} {A : Set X}
    (hU_uhc : UpperHemicontinuousOn U A)
    (hU_lhc : LowerHemicontinuousOn U A)
    (hU_ne : ∀ x ∈ A, (U x).Nonempty)
    (hU_comp : ∀ x ∈ A, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ)) :
    UpperHemicontinuousOn (minimizersOn U f) A :=
  fun x hx ↦ upperHemicontinuousWithinAt_minimizersOn hx (hU_uhc x hx) (hU_lhc x hx)
    (hU_ne x hx) (eventually_nhdsWithin_of_forall hU_comp) hf

/-- Any selector of an upper hemicontinuous correspondence `M` that is single-valued at `x₀` is
continuous at `x₀` within `A`. -/
theorem continuousWithinAt_of_upperHemicontinuousWithinAt_subsingleton
    {M : X → Set Y} {k : X → Y} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hM_uhc : UpperHemicontinuousWithinAt M A x₀)
    (hM_sub : (M x₀).Subsingleton)
    (hk : ∀ᶠ x in 𝓝[A] x₀, k x ∈ M x) :
    ContinuousWithinAt k A x₀ := by
  rw [ContinuousWithinAt, tendsto_nhds]
  intro V hV hkV
  have hMV : M x₀ ⊆ V := by
    intro y hy
    have hk₀ : k x₀ ∈ M x₀ := hk.self_of_nhdsWithin hx₀
    rwa [hM_sub hy hk₀]
  filter_upwards [hM_uhc.forall_isOpen V hV hMV, hk] with x hxMV hkx
  exact hxMV hkx

/-- **Continuity of a unique minimizer selector at a point**: if `minimizersOn U f x₀` is a
subsingleton, any selector `k x ∈ minimizersOn U f x` is continuous at `x₀` within `A`. -/
theorem continuousWithinAt_selector_of_subsingleton_minimizersOn
    {U : X → Set Y} {f : X → Y → ℝ} {k : X → Y} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_ne₀ : (U x₀).Nonempty)
    (hU_comp : ∀ᶠ x in 𝓝[A] x₀, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hsub : (minimizersOn U f x₀).Subsingleton)
    (hk : ∀ᶠ x in 𝓝[A] x₀, k x ∈ minimizersOn U f x) :
    ContinuousWithinAt k A x₀ :=
  continuousWithinAt_of_upperHemicontinuousWithinAt_subsingleton hx₀
    (upperHemicontinuousWithinAt_minimizersOn hx₀ hU_uhc hU_lhc hU_ne₀ hU_comp hf) hsub hk

/-- **Continuity of a unique minimizer selector on a set**: if `minimizersOn U f x` is a
subsingleton for all `x ∈ A`, any selector `k x ∈ minimizersOn U f x` on `A` is continuous on `A`.
-/
theorem continuousOn_selector_of_subsingleton_minimizersOn
    {U : X → Set Y} {f : X → Y → ℝ} {k : X → Y} {A : Set X}
    (hU_uhc : UpperHemicontinuousOn U A)
    (hU_lhc : LowerHemicontinuousOn U A)
    (hU_ne : ∀ x ∈ A, (U x).Nonempty)
    (hU_comp : ∀ x ∈ A, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hsub : ∀ x ∈ A, (minimizersOn U f x).Subsingleton)
    (hk : ∀ x ∈ A, k x ∈ minimizersOn U f x) :
    ContinuousOn k A :=
  fun x hx ↦ continuousWithinAt_selector_of_subsingleton_minimizersOn hx (hU_uhc x hx)
    (hU_lhc x hx) (hU_ne x hx) (eventually_nhdsWithin_of_forall hU_comp) hf (hsub x hx)
    (eventually_nhdsWithin_of_forall hk)

section ConvexSelectors

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **Unique minimizer continuity under strict quasiconvexity at a point**: if `f x₀` is strictly
quasiconvex on `U x₀`, any selector `k x ∈ minimizersOn U f x` is continuous at `x₀` within `A`.
-/
theorem continuousWithinAt_selector_of_strictQuasiconvexOn
    {U : X → Set E} {f : X → E → ℝ} {k : X → E} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_comp : ∀ᶠ x in 𝓝[A] x₀, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hsqcx : Optimization.StrictQuasiconvexOn ℝ (U x₀) (f x₀))
    (hk : ∀ᶠ x in 𝓝[A] x₀, k x ∈ minimizersOn U f x) :
    ContinuousWithinAt k A x₀ :=
  continuousWithinAt_selector_of_subsingleton_minimizersOn hx₀ hU_uhc hU_lhc
    ⟨k x₀, (hk.self_of_nhdsWithin hx₀).1⟩ hU_comp hf
    (Optimization.subsingleton_argminOn_of_strictQuasiconvexOn hsqcx) hk

/-- **Unique minimizer continuity under strict quasiconvexity on a set**: if `f x` is strictly
quasiconvex on `U x` for every `x ∈ A`, any selector `k x ∈ minimizersOn U f x` is continuous on
`A`. -/
theorem continuousOn_selector_of_strictQuasiconvexOn
    {U : X → Set E} {f : X → E → ℝ} {k : X → E} {A : Set X}
    (hU_uhc : UpperHemicontinuousOn U A)
    (hU_lhc : LowerHemicontinuousOn U A)
    (hU_comp : ∀ x ∈ A, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hsqcx : ∀ x ∈ A, Optimization.StrictQuasiconvexOn ℝ (U x) (f x))
    (hk : ∀ x ∈ A, k x ∈ minimizersOn U f x) :
    ContinuousOn k A :=
  continuousOn_selector_of_subsingleton_minimizersOn hU_uhc hU_lhc
    (fun x hx ↦ ⟨k x, (hk x hx).1⟩) hU_comp hf
    (fun x hx ↦ Optimization.subsingleton_argminOn_of_strictQuasiconvexOn (hsqcx x hx)) hk

/-- **Unique minimizer continuity under strict convexity at a point**: if `f x₀` is strictly
convex on `U x₀`, any selector `k x ∈ minimizersOn U f x` is continuous at `x₀` within `A`. -/
theorem continuousWithinAt_selector_of_strictConvexOn
    {U : X → Set E} {f : X → E → ℝ} {k : X → E} {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_uhc : UpperHemicontinuousWithinAt U A x₀)
    (hU_lhc : LowerHemicontinuousWithinAt U A x₀)
    (hU_comp : ∀ᶠ x in 𝓝[A] x₀, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hscx : StrictConvexOn ℝ (U x₀) (f x₀))
    (hk : ∀ᶠ x in 𝓝[A] x₀, k x ∈ minimizersOn U f x) :
    ContinuousWithinAt k A x₀ :=
  continuousWithinAt_selector_of_strictQuasiconvexOn hx₀ hU_uhc hU_lhc hU_comp hf
    (Optimization.StrictConvexOn.strictQuasiconvexOn hscx) hk

/-- **Unique minimizer continuity under strict convexity on a set**: if `f x` is strictly convex
on `U x` for every `x ∈ A`, any selector `k x ∈ minimizersOn U f x` is continuous on `A`. -/
theorem continuousOn_selector_of_strictConvexOn
    {U : X → Set E} {f : X → E → ℝ} {k : X → E} {A : Set X}
    (hU_uhc : UpperHemicontinuousOn U A)
    (hU_lhc : LowerHemicontinuousOn U A)
    (hU_comp : ∀ x ∈ A, IsCompact (U x))
    (hf : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ))
    (hscx : ∀ x ∈ A, StrictConvexOn ℝ (U x) (f x))
    (hk : ∀ x ∈ A, k x ∈ minimizersOn U f x) :
    ContinuousOn k A :=
  continuousOn_selector_of_strictQuasiconvexOn hU_uhc hU_lhc hU_comp hf
    (fun x hx ↦ Optimization.StrictConvexOn.strictQuasiconvexOn (hscx x hx)) hk

end ConvexSelectors

end BergeMaximum

/-! ### Nontrivial benchmark and sharpness witnesses -/

section Witnesses

/-- Positive benchmark witness for Berge's Maximum Theorem: for `U x = [x, x + 2]` and
`f x y = (y - (x + 1)) ^ 2 + x` on `A = [0, 1]`, `U` has non-singleton compact convex values,
`valueOn U f x = x` is continuous on `A`, `minimizersOn U f x = {x + 1}` is upper
hemicontinuous on `A`, and the unique selector `k x = x + 1` is continuous on `A`. -/
private theorem exists_nontrivial_berge_maximum_witness :
    ∃ (A : Set ℝ) (U : ℝ → Set ℝ) (f : ℝ → ℝ → ℝ) (k : ℝ → ℝ),
      (∀ x ∈ A, ¬ (U x).Subsingleton ∧ IsCompact (U x) ∧ Convex ℝ (U x)) ∧
      UpperHemicontinuousOn U A ∧
      LowerHemicontinuousOn U A ∧
      ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ) ∧
      (∀ x ∈ A, StrictConvexOn ℝ (U x) (f x)) ∧
      ContinuousOn (valueOn U f) A ∧
      UpperHemicontinuousOn (minimizersOn U f) A ∧
      (∀ x ∈ A, minimizersOn U f x = {k x}) ∧
      ContinuousOn k A := by
  let A : Set ℝ := Set.Icc 0 1
  let U : ℝ → Set ℝ := fun x ↦ Set.Icc x (x + 2)
  let f : ℝ → ℝ → ℝ := fun x y ↦ (y - (x + 1)) ^ 2 + x
  let k : ℝ → ℝ := fun x ↦ x + 1
  have hU_prop : ∀ x ∈ A, ¬ (U x).Subsingleton ∧ IsCompact (U x) ∧ Convex ℝ (U x) := by
    intro x _
    refine ⟨fun hsub ↦ ?_, isCompact_Icc, convex_Icc x (x + 2)⟩
    have hle := hsub ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    linarith
  have hU_uhc : UpperHemicontinuousOn U A := by
    intro x _
    refine (upperHemicontinuousWithinAt_iff_metric_of_isCompact (S := U) isCompact_Icc).mpr ?_
    intro ε hε
    refine ⟨ε, hε, fun x' _ hdx y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hdx
    by_cases hyx : y ≤ x
    · exact ⟨x, ⟨le_rfl, by linarith⟩,
        by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1]⟩
    · push Not at hyx
      by_cases hyx2 : x + 2 ≤ y
      · exact ⟨x + 2, ⟨by linarith, le_rfl⟩,
          by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.2]⟩
      · push Not at hyx2
        exact ⟨y, ⟨hyx.le, hyx2.le⟩, by simpa using hε⟩
  have hU_lhc : LowerHemicontinuousOn U A := by
    intro x _
    change LowerHemicontinuousWithinAt U A x
    rw [lowerHemicontinuousWithinAt_iff_metric]
    intro y₀ hy₀ ε hε
    refine ⟨ε, hε, fun x' _ hdx ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hdx
    by_cases hyx' : y₀ < x'
    · exact ⟨x', ⟨le_rfl, by linarith⟩,
        by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy₀.1]⟩
    · push Not at hyx'
      by_cases hyx'2 : x' + 2 < y₀
      · exact ⟨x' + 2, ⟨by linarith, le_rfl⟩,
          by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy₀.2]⟩
      · push Not at hyx'2
        exact ⟨y₀, ⟨hyx', hyx'2⟩, by simpa using hε⟩
  have hf_cont : ContinuousOn (Function.uncurry f) (A ×ˢ Set.univ) :=
    (((continuous_snd.sub (continuous_fst.add continuous_const)).pow 2).add
      continuous_fst).continuousOn
  have hf_scx : ∀ x ∈ A, StrictConvexOn ℝ (U x) (f x) := by
    intro x _
    refine ⟨convex_Icc x (x + 2), fun y₁ _ y₂ _ hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hdiff : a * ((y₁ - (x + 1)) ^ 2 + x) + (1 - a) * ((y₂ - (x + 1)) ^ 2 + x) -
        (((a * y₁ + (1 - a) * y₂) - (x + 1)) ^ 2 + x) =
        a * (1 - a) * (y₁ - y₂) ^ 2 := by ring
    have hpos : 0 < a * (1 - a) * (y₁ - y₂) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    linarith
  have hk_mem : ∀ x ∈ A, k x ∈ minimizersOn U f x := by
    intro x _
    refine mem_minimizersOn_iff.mpr ⟨⟨by linarith, by linarith⟩, fun z _ ↦ ?_⟩
    dsimp [f, k]
    nlinarith [sq_nonneg (z - (x + 1))]
  have hk_eq : ∀ x ∈ A, minimizersOn U f x = {k x} := by
    intro x hx
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hk_mem x hx⟩
    exact Optimization.subsingleton_argminOn_of_strictQuasiconvexOn
      (Optimization.StrictConvexOn.strictQuasiconvexOn (hf_scx x hx)) hy (hk_mem x hx)
  refine ⟨A, U, f, k, hU_prop, hU_uhc, hU_lhc, hf_cont, hf_scx,
    continuousOn_valueOn hU_uhc hU_lhc (fun x _ ↦ ⟨x, le_rfl, by linarith⟩)
      (fun x hx ↦ (hU_prop x hx).2.1) hf_cont,
    upperHemicontinuousOn_minimizersOn hU_uhc hU_lhc (fun x _ ↦ ⟨x, le_rfl, by linarith⟩)
      (fun x hx ↦ (hU_prop x hx).2.1) hf_cont,
    hk_eq,
    continuousOn_selector_of_strictConvexOn hU_uhc hU_lhc
      (fun x hx ↦ (hU_prop x hx).2.1) hf_cont hf_scx hk_mem⟩

/-- Multi-valued minimizer witness: for `U x = [-1, 1]` and `f x y = x * y`, `minimizersOn U f`
is upper hemicontinuous at `0` with `minimizersOn U f 0 = [-1, 1]`, `valueOn U f x = -|x|` is
continuous everywhere, yet `minimizersOn U f` fails lower hemicontinuity at `0`. -/
private theorem exists_multivalued_minimizersOn_witness :
    ∃ (U : ℝ → Set ℝ) (f : ℝ → ℝ → ℝ),
      UpperHemicontinuous (minimizersOn U f) ∧
      Continuous (valueOn U f) ∧
      minimizersOn U f 0 = Set.Icc (-1) 1 ∧
      ¬ LowerHemicontinuousAt (minimizersOn U f) 0 := by
  let U : ℝ → Set ℝ := fun _ ↦ Set.Icc (-1) 1
  let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
  have hU_uhc : UpperHemicontinuousOn U Set.univ := fun _ _ ↦ UpperHemicontinuousWithinAt.const
  have hU_lhc : LowerHemicontinuousOn U Set.univ := fun _ _ ↦ LowerHemicontinuousWithinAt.const
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.univ) :=
    (continuous_fst.mul continuous_snd).continuousOn
  have huhc : UpperHemicontinuous (minimizersOn U f) :=
    upperHemicontinuousOn_univ_iff.mp
      (upperHemicontinuousOn_minimizersOn hU_uhc hU_lhc
        (fun _ _ ↦ ⟨0, by norm_num, by norm_num⟩) (fun _ _ ↦ isCompact_Icc) hf_cont)
  have hcont : Continuous (valueOn U f) :=
    continuousOn_univ.mp
      (continuousOn_valueOn hU_uhc hU_lhc
        (fun _ _ ↦ ⟨0, by norm_num, by norm_num⟩) (fun _ _ ↦ isCompact_Icc) hf_cont)
  have hm0 : minimizersOn U f 0 = Set.Icc (-1) 1 := by
    ext y
    simp only [mem_minimizersOn_iff, U, f, zero_mul, le_refl, implies_true, and_true]
  refine ⟨U, f, huhc, hcont, hm0, fun hlhc ↦ ?_⟩
  have hmeet : (minimizersOn U f 0 ∩ Set.Ioi (0 : ℝ)).Nonempty := by
    rw [hm0]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hev := lowerHemicontinuousAt_iff.mp hlhc (Set.Ioi 0) isOpen_Ioi hmeet
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨y, hyM, hy_pos⟩ := hball hdx
  have hle : (δ / 2) * y ≤ (δ / 2) * (-1) :=
    (mem_minimizersOn_iff.mp hyM).2 (-1) ⟨le_rfl, by norm_num⟩
  nlinarith [half_pos hδ, Set.mem_Ioi.mp hy_pos]

/-- Sharpness witness for lower hemicontinuity of `U`: `U 0 = [0, 1]` and `U x = {0}` for
`x ≠ 0` is upper hemicontinuous at `0` (not lower hemicontinuous), and for `f x y = -y` the value
function `valueOn U f` is lower semicontinuous at `0` (`valueOn U f 0 = -1`, `valueOn U f x = 0`
for `x ≠ 0`) yet fails upper semicontinuity at `0`. -/
private theorem exists_not_lhc_not_continuous_valueOn_witness :
    ∃ (U : ℝ → Set ℝ) (f : ℝ → ℝ → ℝ),
      UpperHemicontinuousAt U 0 ∧
      ¬ LowerHemicontinuousAt U 0 ∧
      Continuous (Function.uncurry f) ∧
      LowerSemicontinuousAt (valueOn U f) 0 ∧
      ¬ UpperSemicontinuousAt (valueOn U f) 0 := by
  let U : ℝ → Set ℝ := fun x ↦ if x = 0 then Set.Icc 0 1 else {0}
  let f : ℝ → ℝ → ℝ := fun _ y ↦ -y
  have hU_uhc : UpperHemicontinuousAt U 0 := by
    rw [upperHemicontinuousAt_iff_forall_isOpen]
    intro V hV hU0
    have h0V : (0 : ℝ) ∈ V := hU0 (by simp [U])
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; exact hU0
    · simp [U, hx, h0V]
  have hU_not_lhc : ¬ LowerHemicontinuousAt U 0 := by
    intro hlhc
    have hmeet : (U 0 ∩ Set.Ioi (1 / 2 : ℝ)).Nonempty :=
      ⟨1, by simp [U], by norm_num⟩
    have hev := lowerHemicontinuousAt_iff.mp hlhc _ isOpen_Ioi hmeet
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hdx : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    obtain ⟨y, hyU, hy_gt⟩ := hball hdx
    have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
    simp only [U, hx0, ↓reduceIte, mem_singleton_iff] at hyU
    linarith [Set.mem_Ioi.mp hy_gt]
  have hf_cont : Continuous (Function.uncurry f) := continuous_snd.neg
  have hU_ne : ∀ᶠ x in 𝓝 (0 : ℝ), (U x).Nonempty := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; exact ⟨0, by simp [U]⟩
    · exact ⟨0, by simp [U, hx]⟩
  have hlsc : LowerSemicontinuousAt (valueOn U f) 0 := by
    rw [← lowerSemicontinuousWithinAt_univ_iff]
    refine lowerSemicontinuousWithinAt_valueOn_of_upperHemicontinuousWithinAt
      (upperHemicontinuousWithinAt_univ_iff.mpr hU_uhc)
      (by simpa [U] using isCompact_Icc)
      ⟨0, by simp [U]⟩
      (by simpa [nhdsWithin_univ] using hU_ne)
      continuous_neg.continuousOn
      (fun _ _ ↦ hf_cont.continuousAt.continuousWithinAt)
  refine ⟨U, f, hU_uhc, hU_not_lhc, hf_cont, hlsc, fun husc ↦ ?_⟩
  have hval0 : valueOn U f 0 = -1 := by
    refine IsLeast.csInf_eq ⟨⟨1, by simp [U], by norm_num [f]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [U, ↓reduceIte, mem_Icc] at hy
    dsimp [f]
    linarith
  have hev := husc (-1 / 2) (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hx_lt : valueOn U f (δ / 2) < -1 / 2 := hball hdx
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  have hvalx : valueOn U f (δ / 2) = 0 := by
    simp [valueOn_def, U, hx0, f]
  linarith

/-- Sharpness witness for upper hemicontinuity of `U`: `U 0 = {0}` and `U x = [0, 1]` for
`x ≠ 0` is lower hemicontinuous at `0` (not upper hemicontinuous), and for `f x y = -y` the value
function `valueOn U f` is upper semicontinuous at `0` (`valueOn U f 0 = 0`, `valueOn U f x = -1`
for `x ≠ 0`) yet fails lower semicontinuity at `0`. -/
private theorem exists_not_uhc_not_continuous_valueOn_witness :
    ∃ (U : ℝ → Set ℝ) (f : ℝ → ℝ → ℝ),
      LowerHemicontinuousAt U 0 ∧
      ¬ UpperHemicontinuousAt U 0 ∧
      Continuous (Function.uncurry f) ∧
      UpperSemicontinuousAt (valueOn U f) 0 ∧
      ¬ LowerSemicontinuousAt (valueOn U f) 0 := by
  let U : ℝ → Set ℝ := fun x ↦ if x = 0 then {0} else Set.Icc 0 1
  let f : ℝ → ℝ → ℝ := fun _ y ↦ -y
  have hU_lhc : LowerHemicontinuousAt U 0 := by
    rw [lowerHemicontinuousAt_iff]
    intro V hV ⟨y₀, hy₀U, hy₀V⟩
    simp only [U, ↓reduceIte, mem_singleton_iff] at hy₀U
    subst hy₀U
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; exact ⟨0, by simp [U], hy₀V⟩
    · exact ⟨0, by simp [U, hx], hy₀V⟩
  have hU_not_uhc : ¬ UpperHemicontinuousAt U 0 := by
    intro huhc
    have hU0 : U 0 ⊆ Set.Ioo (-1 / 2) (1 / 2) := by
      simp [U]; norm_num
    have hev := (upperHemicontinuousAt_iff_forall_isOpen.mp huhc) _ isOpen_Ioo hU0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hdx : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
    have hmem : (1 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2) :=
      hball hdx (by simp [U, hx0])
    linarith [hmem.2]
  have hf_cont : Continuous (Function.uncurry f) := continuous_snd.neg
  have hbdd : ∀ x : ℝ, BddBelow (f x '' U x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [U]
    · simp only [U, hx, ↓reduceIte]
      exact (isCompact_Icc.image continuous_neg).bddBelow
  have husc : UpperSemicontinuousAt (valueOn U f) 0 := by
    rw [← upperSemicontinuousWithinAt_univ_iff]
    refine upperSemicontinuousWithinAt_valueOn_of_lowerHemicontinuousWithinAt
      (lowerHemicontinuousWithinAt_univ_iff.mpr hU_lhc)
      ⟨0, by simp [U]⟩
      (hbdd 0)
      (Filter.Eventually.of_forall hbdd)
      (fun _ _ ↦ hf_cont.continuousAt.continuousWithinAt)
  refine ⟨U, f, hU_lhc, hU_not_uhc, hf_cont, husc, fun hlsc ↦ ?_⟩
  have hval0 : valueOn U f 0 = 0 := by
    simp [valueOn_def, U, f]
  have hev := hlsc (-1 / 2) (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hx_gt : -1 / 2 < valueOn U f (δ / 2) := hball hdx
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  have hvalx : valueOn U f (δ / 2) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨1, by simp [U, hx0], by norm_num [f]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [U, hx0, ↓reduceIte, mem_Icc] at hy
    dsimp [f]
    linarith
  linarith

end Witnesses

end PaperLib.SetValued
