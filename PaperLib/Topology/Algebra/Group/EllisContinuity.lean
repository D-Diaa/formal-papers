/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Topology.Order.SorgenfreyLine

import Mathlib.Topology.UrysohnsLemma

/-!
# Ellis's Continuity Theorem for Locally Compact Semitopological Groups

A group `G` equipped with a topology in which left and right translations `x ↦ g * x` and
`x ↦ x * g` are continuous (`SeparatelyContinuousMul G`) is called a *semitopological group*.
R. Ellis (1957) proved that every locally compact Hausdorff semitopological group is automatically
a topological group: multiplication `G × G → G` is jointly continuous (`ContinuousMul G`) and
inversion `G → G` is continuous (`ContinuousInv G`).

This module proves Ellis's theorem unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in two reusable stages:

1. **Compact separate-to-joint oscillation lemma**: for compact `R₁` spaces `X` and `Y`, a
   pseudometric target `Z`, and a separately continuous map `F : X → Y → Z`, every nonempty open
   subset `U₀ ⊆ X` and `ε > 0` admit a nonempty open subset `U ⊆ U₀` on which `F` oscillates in its
   first variable by less than `ε` uniformly across all `y : Y`. The proof uses an elementary
   inductive refinement of open subsets of `X` and closed subsets of `Y` combined with ultrafilter
   limits, avoiding game-theoretic or metrization prerequisites.
2. **One-point compactification action and Ellis's theorem**: for a (weakly) locally compact
   Hausdorff group `G` with `SeparatelyContinuousMul G`, right translation extends to a separately
   continuous right action `TopologicalGroup.onePointMulRight : OnePoint G → G → OnePoint G` fixing
   `∞`. Applying the compact oscillation lemma on a compact neighborhood of `1 : G` against
   `OnePoint G` and translating back to `1` yields equicontinuity at `1` along every continuous real
   function on `OnePoint G`; Urysohn's lemma on the normal space `OnePoint G` upgrades this to joint
   continuity of `onePointMulRight`, from which joint continuity of multiplication and continuity of
   inversion on `G` follow via the open embedding `G → OnePoint G` and ultrafilter cluster points in
   `OnePoint G`.

We also establish sharpness of both topological hypotheses:
- Dropping Hausdorffness (`T2Space`): every infinite group equipped with
  `TopologicalSpace.cofinite` (in particular `ℤ`) is `T₁`, compact, locally compact, and has
  separately continuous group operations and continuous inversion, yet fails to have jointly
  continuous multiplication.
- Dropping local compactness (`LocallyCompactSpace`): `TopologicalSpace.SorgenfreyLine` is a
  Hausdorff (in fact `T₃.₅` and first-countable) additive group with jointly continuous addition
  whose negation is discontinuous, whence by Ellis's theorem it is not weakly locally compact.

## Main definitions

- `TopologicalGroup.onePointMulRight`, `TopologicalAddGroup.onePointAddRight`,
  `TopologicalGroup.onePointMulRightHomeomorph`,
  `TopologicalAddGroup.onePointAddRightHomeomorph`:
  canonical extension of right translation on `G` to the one-point compactification `OnePoint G`
  fixing `∞`, and its induced homeomorphism for each `g : G`.

## Main results

- `TopologicalSpace.exists_nonempty_isOpen_dist_lt_of_separatelyContinuous`,
  `TopologicalSpace.exists_nonempty_isOpen_abs_sub_lt_of_separatelyContinuous`: uniform oscillation
  control on nonempty open subsets for separately continuous maps on compact `R₁` spaces.
- `TopologicalGroup.onePointMulRight_def`, `TopologicalGroup.onePointMulRight_infty`,
  `TopologicalGroup.onePointMulRight_coe`, `TopologicalGroup.onePointMulRight_one`,
  `TopologicalGroup.onePointMulRight_mul`, `TopologicalGroup.bijective_onePointMulRight`,
  `TopologicalGroup.continuous_onePointMulRight_left`,
  `TopologicalGroup.continuous_onePointMulRight_right`,
  `TopologicalGroup.exists_nhds_one_abs_sub_onePointMulRight_lt`,
  `TopologicalGroup.continuous_onePointMulRight` (and additive counterparts): algebraic and
  topological laws and joint continuity of the extended right action on `OnePoint G`.
- `ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `ContinuousMul.of_locallyCompact_t2_separatelyContinuousMul`,
  `ContinuousMul.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's joint continuity of multiplication.
- `ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `ContinuousInv.of_locallyCompact_t2_separatelyContinuousMul`,
  `ContinuousInv.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's continuity of inversion.
- `IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul`,
  `IsTopologicalGroup.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's theorem concluding `IsTopologicalGroup G`.
- `TopologicalSpace.isCompact_of_cofinite`, `TopologicalSpace.compactSpace_cofinite`,
  `TopologicalSpace.locallyCompactSpace_cofinite`, `TopologicalSpace.t1Space_cofinite`,
  `TopologicalSpace.not_t2Space_cofinite`, `TopologicalGroup.separatelyContinuousMul_cofinite`,
  `TopologicalGroup.continuousInv_cofinite`, `TopologicalGroup.not_continuousMul_cofinite`,
  `TopologicalGroup.not_isTopologicalGroup_cofinite` (and additive counterparts),
  `TopologicalAddGroup.cofinite_int_ellis_sharpness`,
  `TopologicalSpace.SorgenfreyLine.not_weaklyLocallyCompactSpace`,
  `TopologicalSpace.SorgenfreyLine.not_locallyCompactSpace`,
  `TopologicalGroup.isTopologicalGroup_multiplicative_real_ellis`,
  `TopologicalAddGroup.sorgenfreyLine_ellis_sharpness`: positive and sharpness results.

## References

- R. Ellis, *Locally compact transformation groups*, Duke Math. J. **24** (1957), no. 2,
  119–125, `doi:10.1215/s0012-7094-57-02417-1`.
- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, `doi:10.2991/978-94-91216-35-0`.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, Grundlehren der mathematischen
  Wissenschaften, Springer, 1963, `doi:10.1007/978-3-662-40409-6`, `ISBN 978-3-662-39358-1`.

## Tags

semitopological group, topological group, Ellis's theorem, locally compact group,
one-point compactification, separate continuity, joint continuity, cofinite topology,
Sorgenfrey line
-/

public section

open Filter Function Set Topology
open scoped OnePoint

namespace TopologicalSpace

/-! ### Compact Separate-to-Joint Oscillation Lemma -/

section CompactOscillation

universe u v w

private def IsBadOsc {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [PseudoMetricSpace Z] (F : X → Y → Z) (ε : ℝ) (U : Set X) (B : Set Y) : Prop :=
  IsOpen U ∧ U.Nonempty ∧
    ∀ U' : Set X, IsOpen U' → U'.Nonempty → U' ⊆ U →
      ∃ x₁ ∈ U', ∃ x₂ ∈ U', ∃ y ∈ B, ε ≤ dist (F x₁ y) (F x₂ y)

private lemma isBadOsc_biUnion_finset {ι : Type*} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [PseudoMetricSpace Z] {F : X → Y → Z} {ε : ℝ} {U : Set X}
    {I : Finset ι} {B : ι → Set Y} (h : IsBadOsc F ε U (⋃ i ∈ I, B i)) :
    ∃ i ∈ I, ∃ U' : Set X, U' ⊆ U ∧ IsBadOsc F ε U' (B i) := by
  classical
  induction I using Finset.induction generalizing U with
  | empty =>
    obtain ⟨_, -, _, -, y, hy, -⟩ := h.2.2 U h.1 h.2.1 Subset.rfl
    simp at hy
  | insert a s _ha ih =>
    by_cases ha_bad : IsBadOsc F ε U (B a)
    · exact ⟨a, Finset.mem_insert_self a s, U, Subset.rfl, ha_bad⟩
    · simp only [IsBadOsc, h.1, h.2.1, true_and, not_forall, exists_prop] at ha_bad
      obtain ⟨U₁, hOU₁, hU₁ne, hU₁sub, hosc₁⟩ := ha_bad
      push Not at hosc₁
      have hs_bad : IsBadOsc F ε U₁ (⋃ i ∈ s, B i) := by
        refine ⟨hOU₁, hU₁ne, fun U' hOU' hU'ne hU'sub ↦ ?_⟩
        obtain ⟨x₁, hx₁, x₂, hx₂, y, hy, hdist⟩ := h.2.2 U' hOU' hU'ne (hU'sub.trans hU₁sub)
        rw [Finset.set_biUnion_insert, mem_union] at hy
        rcases hy with hya | hys
        · exact absurd hdist (not_le_of_gt (hosc₁ x₁ (hU'sub hx₁) x₂ (hU'sub hx₂) y hya))
        · exact ⟨x₁, hx₁, x₂, hx₂, y, hys, hdist⟩
      obtain ⟨i, his, U', hU'sub, hU'bad⟩ := ih hs_bad
      exact ⟨i, Finset.mem_insert_of_mem his, U', hU'sub.trans hU₁sub, hU'bad⟩

private lemma isBadOsc_step {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]
    [PseudoMetricSpace Z] {F : X → Y → Z}
    (hFx : ∀ x : X, Continuous (F x)) (hFy : ∀ y : Y, Continuous fun x ↦ F x y)
    {ε : ℝ} (hε : 0 < ε) {U : Set X} {B : Set Y}
    (hB : IsClosed B) (hbad : IsBadOsc F ε U B) :
    ∃ (U' : Set X) (B' : Set Y) (p : X) (y₀ : Y),
      p ∈ U ∧ y₀ ∈ B' ∧ B' ⊆ B ∧ IsClosed B' ∧ closure U' ⊆ U ∧ IsBadOsc F ε U' B' ∧
        (∀ y₁ ∈ B', ∀ y₂ ∈ B', dist (F p y₁) (F p y₂) < ε / 8) ∧
        (∀ x ∈ closure U', 3 * ε / 8 < dist (F x y₀) (F p y₀)) := by
  -- Step 1: Partition `B` into finitely many closed neighborhoods and pick a bad piece `B'`.
  obtain ⟨p, hpU⟩ := hbad.2.1
  have hnhdsY : ∀ y : Y, ∃ C ∈ 𝓝 y, IsClosed C ∧
      C ⊆ {y' : Y | dist (F p y') (F p y) < ε / 16} := by
    intro y
    apply exists_mem_nhds_isClosed_subset
    have hopen : IsOpen {y' : Y | dist (F p y') (F p y) < ε / 16} :=
      isOpen_lt ((hFx p).dist continuous_const) continuous_const
    exact hopen.mem_nhds (by simp [div_pos hε (by norm_num : (0 : ℝ) < 16)])
  choose C hC_nhds hC_closed hC_sub using hnhdsY
  obtain ⟨I, -, hBI⟩ := hB.isCompact.elim_nhds_subcover C (fun y _ ↦ hC_nhds y)
  have hB_eq : B = ⋃ i ∈ I, (B ∩ C i) := by
    ext y
    simp only [mem_iUnion, exists_prop, mem_inter_iff]
    exact ⟨fun hy ↦ by
      obtain ⟨i, hi, hyC⟩ := mem_iUnion₂.mp (hBI hy)
      exact ⟨i, hi, hy, hyC⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  have hbad_union : IsBadOsc F ε U (⋃ i ∈ I, (B ∩ C i)) := hB_eq ▸ hbad
  obtain ⟨i, -, U_star, hU_star_sub, hbad_star⟩ := isBadOsc_biUnion_finset hbad_union
  let B' : Set Y := B ∩ C i
  have hB'_closed : IsClosed B' := hB.inter (hC_closed i)
  have hB'_osc : ∀ y₁ ∈ B', ∀ y₂ ∈ B', dist (F p y₁) (F p y₂) < ε / 8 := by
    intro y₁ hy₁ y₂ hy₂
    have h₁ : dist (F p y₁) (F p i) < ε / 16 := hC_sub i hy₁.2
    have h₂ : dist (F p y₂) (F p i) < ε / 16 := hC_sub i hy₂.2
    linarith [dist_triangle_right (F p y₁) (F p y₂) (F p i)]
  -- Step 2: Locate `q ∈ U_star` and `y₀ ∈ B'` with `ε / 2 ≤ dist (F q y₀) (F p y₀)`.
  obtain ⟨z₁, hz₁, z₂, hz₂, y₀, hy₀, hdist_z⟩ :=
    hbad_star.2.2 U_star hbad_star.1 hbad_star.2.1 Subset.rfl
  have hq_exists : ∃ q ∈ U_star, ε / 2 ≤ dist (F q y₀) (F p y₀) := by
    by_contra! hlt
    have h₁ := hlt z₁ hz₁
    have h₂ := hlt z₂ hz₂
    linarith [dist_triangle_right (F z₁ y₀) (F z₂ y₀) (F p y₀)]
  obtain ⟨q, hqU, hq_dist⟩ := hq_exists
  -- Step 3: Shrink around `q` to a closed neighborhood `K ⊆ W` and set `U' = interior K`.
  let W : Set X := U_star ∩ {x : X | dist (F x y₀) (F q y₀) < ε / 8}
  have hW_open : IsOpen W :=
    hbad_star.1.inter (isOpen_lt ((hFy y₀).dist continuous_const) continuous_const)
  have hqW : q ∈ W := ⟨hqU, by simp [div_pos hε (by norm_num : (0 : ℝ) < 8)]⟩
  obtain ⟨K, hK_nhds, hK_closed, hKW⟩ := exists_mem_nhds_isClosed_subset (hW_open.mem_nhds hqW)
  let U' : Set X := interior K
  have hU'_open : IsOpen U' := isOpen_interior
  have hqU' : q ∈ U' := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hclU'_K : closure U' ⊆ K := hK_closed.closure_subset_iff.mpr interior_subset
  have hclU'_W : closure U' ⊆ W := hclU'_K.trans hKW
  have hU'_star : U' ⊆ U_star := subset_closure.trans (hclU'_W.trans inter_subset_left)
  have hbad_U' : IsBadOsc F ε U' B' :=
    ⟨hU'_open, ⟨q, hqU'⟩, fun V hOV hVne hVsub ↦
      hbad_star.2.2 V hOV hVne (hVsub.trans hU'_star)⟩
  refine ⟨U', B', p, y₀, hpU, hy₀, inter_subset_left, hB'_closed,
    hclU'_W.trans (inter_subset_left.trans hU_star_sub), hbad_U', hB'_osc, ?_⟩
  intro x hx
  have hxW : dist (F x y₀) (F q y₀) < ε / 8 := (hclU'_W hx).2
  linarith [dist_triangle (F q y₀) (F x y₀) (F p y₀), dist_comm (F q y₀) (F x y₀)]

/-- Let `X` and `Y` be compact `R₁` spaces, let `Z` be a pseudometric space, and let
`F : X → Y → Z` be separately continuous (`x ↦ F x y` is continuous for each `y`, and `y ↦ F x y`
is continuous for each `x`). Then inside every nonempty open set `U₀ ⊆ X` and for every `ε > 0`,
there exists a nonempty open set `U ⊆ U₀` on which `x ↦ F x y` has oscillation strictly less than
`ε` uniformly for all `y : Y`. -/
theorem exists_nonempty_isOpen_dist_lt_of_separatelyContinuous
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]
    [PseudoMetricSpace Z] {F : X → Y → Z}
    (hFx : ∀ x : X, Continuous (F x)) (hFy : ∀ y : Y, Continuous fun x ↦ F x y)
    {U₀ : Set X} (hOU₀ : IsOpen U₀) (hU₀ : U₀.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ U₀ ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, dist (F x₁ y) (F x₂ y) < ε := by
  by_contra hnot
  -- Step 1: Assume no small-oscillation open subset exists and iterate `isBadOsc_step`.
  have hbad₀ : IsBadOsc F ε U₀ univ := by
    refine ⟨hOU₀, hU₀, fun U' hOU' hU'ne hU'sub ↦ ?_⟩
    by_contra hosc
    push Not at hosc
    exact hnot ⟨U', hOU', hU'ne, hU'sub, fun x₁ hx₁ x₂ hx₂ y ↦ hosc x₁ hx₁ x₂ hx₂ y (mem_univ y)⟩
  let State := { st : Set X × Set Y // IsClosed st.2 ∧ IsBadOsc F ε st.1 st.2 }
  have hnext : ∀ s : State, ∃ (s' : State) (py : X × Y),
      py.1 ∈ s.1.1 ∧ py.2 ∈ s'.1.2 ∧ s'.1.2 ⊆ s.1.2 ∧ closure s'.1.1 ⊆ s.1.1 ∧
        (∀ y₁ ∈ s'.1.2, ∀ y₂ ∈ s'.1.2, dist (F py.1 y₁) (F py.1 y₂) < ε / 8) ∧
        (∀ x ∈ closure s'.1.1, 3 * ε / 8 < dist (F x py.2) (F py.1 py.2)) := by
    intro s
    obtain ⟨U', B', p, y₀, hp, hy₀, hB'sub, hB'cl, hclU', hbad', hoscB', hsep⟩ :=
      isBadOsc_step hFx hFy hε s.2.1 s.2.2
    exact ⟨⟨(U', B'), hB'cl, hbad'⟩, (p, y₀), hp, hy₀, hB'sub, hclU', hoscB', hsep⟩
  choose nextState nextPt hp_mem hy_mem hB_sub hclU_sub hB_osc hU_sep using hnext
  let st : ℕ → State := Nat.rec ⟨(U₀, univ), isClosed_univ, hbad₀⟩ fun _ s ↦ nextState s
  let p : ℕ → X := fun m ↦ (nextPt (st m)).1
  let y : ℕ → Y := fun m ↦ (nextPt (st m)).2
  have hU_anti : Antitone (fun m ↦ (st m).1.1) :=
    antitone_nat_of_succ_le fun m ↦ subset_closure.trans (hclU_sub (st m))
  have hB_anti : Antitone (fun m ↦ (st m).1.2) :=
    antitone_nat_of_succ_le fun m ↦ hB_sub (st m)
  -- Step 2: Extract cluster points `x_inf` and `y_inf` along an ultrafilter `𝒰 ≤ atTop`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨x_inf, -, hx_lim⟩ :=
    isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ (𝒰.map p) (le_principal_iff.mpr univ_mem)
  obtain ⟨y_inf, -, hy_lim⟩ :=
    isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ (𝒰.map y) (le_principal_iff.mpr univ_mem)
  have hx_tendsto : Tendsto p 𝒰 (𝓝 x_inf) := hx_lim
  have hy_tendsto : Tendsto y 𝒰 (𝓝 y_inf) := hy_lim
  -- Step 3: Deduce the uniform lower bound `ε / 4 < dist (F x_inf (y m)) (F (p m) y_inf)`.
  have hgap : ∀ m : ℕ, ε / 4 < dist (F x_inf (y m)) (F (p m) y_inf) := by
    intro m
    have hx_mem : x_inf ∈ closure (st (m + 1)).1.1 := by
      refine isClosed_closure.mem_of_tendsto hx_tendsto ?_
      have h_atTop : {j : ℕ | m + 1 ≤ j} ∈ (𝒰 : Filter ℕ) := h𝒰_le (mem_atTop (m + 1))
      filter_upwards [h_atTop] with j hj
      exact subset_closure (hU_anti hj (hp_mem (st j)))
    have hy_mem_inf : y_inf ∈ (st (m + 1)).1.2 := by
      refine (st (m + 1)).2.1.mem_of_tendsto hy_tendsto ?_
      have h_atTop : {k : ℕ | m ≤ k} ∈ (𝒰 : Filter ℕ) := h𝒰_le (mem_atTop m)
      filter_upwards [h_atTop] with k hk
      exact hB_anti (Nat.succ_le_succ hk) (hy_mem (st k))
    have h₁ : 3 * ε / 8 < dist (F x_inf (y m)) (F (p m) (y m)) := hU_sep (st m) x_inf hx_mem
    have h₂ : dist (F (p m) (y m)) (F (p m) y_inf) < ε / 8 :=
      hB_osc (st m) (y m) (hy_mem (st m)) y_inf hy_mem_inf
    linarith [dist_triangle (F x_inf (y m)) (F (p m) y_inf) (F (p m) (y m)),
      dist_comm (F (p m) y_inf) (F (p m) (y m))]
  -- Step 4: Contradict separate continuity of `F` at `(x_inf, y_inf)` along `𝒰`.
  have hlim_left : Tendsto (fun m ↦ F x_inf (y m)) 𝒰 (𝓝 (F x_inf y_inf)) :=
    (hFx x_inf).continuousAt.tendsto.comp hy_tendsto
  have hlim_right : Tendsto (fun m ↦ F (p m) y_inf) 𝒰 (𝓝 (F x_inf y_inf)) :=
    (hFy y_inf).continuousAt.tendsto.comp hx_tendsto
  have hlim_dist : Tendsto (fun m ↦ dist (F x_inf (y m)) (F (p m) y_inf)) 𝒰 (𝓝 0) := by
    simpa only [dist_self] using hlim_left.dist hlim_right
  have hev_lt : {m : ℕ | dist (F x_inf (y m)) (F (p m) y_inf) < ε / 4} ∈ (𝒰 : Filter ℕ) :=
    hlim_dist (Iio_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := Filter.nonempty_of_mem hev_lt
  exact absurd hm₀ (not_lt_of_ge (hgap m₀).le)

/-- Real-valued specialization of
`TopologicalSpace.exists_nonempty_isOpen_dist_lt_of_separatelyContinuous`: for compact `R₁` spaces
`X` and `Y` and a separately continuous function `F : X → Y → ℝ`, every nonempty open set
`U₀ ⊆ X` and `ε > 0` admit a nonempty open subset `U ⊆ U₀` on which `|F x₁ y - F x₂ y| < ε` holds
for all `x₁, x₂ ∈ U` and all `y : Y`. -/
theorem exists_nonempty_isOpen_abs_sub_lt_of_separatelyContinuous
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]
    {F : X → Y → ℝ}
    (hFx : ∀ x : X, Continuous (F x)) (hFy : ∀ y : Y, Continuous fun x ↦ F x y)
    {U₀ : Set X} (hOU₀ : IsOpen U₀) (hU₀ : U₀.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ U₀ ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, |F x₁ y - F x₂ y| < ε := by
  simpa only [Real.dist_eq] using
    exists_nonempty_isOpen_dist_lt_of_separatelyContinuous hFx hFy hOU₀ hU₀ hε

end CompactOscillation

end TopologicalSpace

namespace TopologicalGroup

/-! ### Right Translation on the One-Point Compactification -/

section OnePointAction

universe u

/-- Canonical extension of right multiplication `(· * g)` on `G` to the one-point compactification
`OnePoint G`, fixing the point at infinity `∞`. -/
@[expose, to_additive TopologicalAddGroup.onePointAddRight
  /-- Canonical extension of right addition `(· + g)` on `G` to the one-point compactification
  `OnePoint G`, fixing the point at infinity `∞`. -/]
def onePointMulRight {G : Type u} [Mul G] (x : OnePoint G) (g : G) : OnePoint G :=
  OnePoint.map (· * g) x

/-- Equation lemma unfolding `onePointMulRight` to `OnePoint.map (· * g) x`. -/
@[to_additive TopologicalAddGroup.onePointAddRight_def
  /-- Equation lemma unfolding `onePointAddRight` to `OnePoint.map (· + g) x`. -/]
theorem onePointMulRight_def {G : Type u} [Mul G] :
    onePointMulRight (G := G) = fun x g ↦ OnePoint.map (· * g) x := by
  rfl

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_infty]
theorem onePointMulRight_infty {G : Type u} [Mul G] (g : G) :
    onePointMulRight (∞ : OnePoint G) g = ∞ := by
  simp [onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_coe]
theorem onePointMulRight_coe {G : Type u} [Mul G] (a g : G) :
    onePointMulRight (a : OnePoint G) g = ((a * g : G) : OnePoint G) := by
  simp [onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_zero]
theorem onePointMulRight_one {G : Type u} [MulOneClass G] (x : OnePoint G) :
    onePointMulRight x (1 : G) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe a => simp

/-- Right-action associativity for `onePointMulRight` in a semigroup `G`. -/
@[to_additive TopologicalAddGroup.onePointAddRight_add
  /-- Right-action associativity for `onePointAddRight` in an additive semigroup `G`. -/]
theorem onePointMulRight_mul {G : Type u} [Semigroup G] (x : OnePoint G) (g h : G) :
    onePointMulRight x (g * h) = onePointMulRight (onePointMulRight x g) h := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe a => simp [mul_assoc]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_add_neg_cancel]
theorem onePointMulRight_mul_inv_cancel {G : Type u} [Group G] (x : OnePoint G) (g : G) :
    onePointMulRight (onePointMulRight x g) g⁻¹ = x := by
  rw [← onePointMulRight_mul, mul_inv_cancel, onePointMulRight_one]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_neg_add_cancel]
theorem onePointMulRight_inv_mul_cancel {G : Type u} [Group G] (x : OnePoint G) (g : G) :
    onePointMulRight (onePointMulRight x g⁻¹) g = x := by
  rw [← onePointMulRight_mul, inv_mul_cancel, onePointMulRight_one]

/-- Right translation by `g : G` on `OnePoint G` is bijective for any group `G`. -/
@[to_additive TopologicalAddGroup.bijective_onePointAddRight
  /-- Right translation by `g : G` on `OnePoint G` is bijective for any additive group `G`. -/]
theorem bijective_onePointMulRight {G : Type u} [Group G] (g : G) :
    Bijective (fun x : OnePoint G ↦ onePointMulRight x g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ onePointMulRight x g⁻¹,
      fun x ↦ onePointMulRight_mul_inv_cancel x g,
      fun x ↦ onePointMulRight_inv_mul_cancel x g⟩

/-- In a semitopological group `G`, right translation by `g : G` extends to a homeomorphism of
`OnePoint G`. -/
@[expose, to_additive TopologicalAddGroup.onePointAddRightHomeomorph
  /-- In a semitopological additive group `G`, right translation by `g : G` extends to a
  homeomorphism of `OnePoint G`. -/]
def onePointMulRightHomeomorph {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) : OnePoint G ≃ₜ OnePoint G :=
  (Homeomorph.mulRight g).onePointCongr

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRightHomeomorph_apply]
theorem onePointMulRightHomeomorph_apply {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) (x : OnePoint G) :
    onePointMulRightHomeomorph g x = onePointMulRight x g := by
  simp [onePointMulRightHomeomorph, onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRightHomeomorph_symm]
theorem onePointMulRightHomeomorph_symm {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) :
    (onePointMulRightHomeomorph g).symm = onePointMulRightHomeomorph g⁻¹ := by
  ext x
  simp [onePointMulRightHomeomorph, Homeomorph.mulRight_symm]

/-- For fixed `g : G`, `x ↦ onePointMulRight x g` is continuous on `OnePoint G`. -/
@[to_additive TopologicalAddGroup.continuous_onePointAddRight_left
  /-- For fixed `g : G`, `x ↦ onePointAddRight x g` is continuous on `OnePoint G`. -/]
theorem continuous_onePointMulRight_left {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) :
    Continuous (fun x : OnePoint G ↦ onePointMulRight x g) :=
  (onePointMulRightHomeomorph g).continuous.congr fun x ↦ onePointMulRightHomeomorph_apply g x

/-- For fixed `x : OnePoint G`, `g ↦ onePointMulRight x g` is continuous on `G`. -/
@[to_additive TopologicalAddGroup.continuous_onePointAddRight_right
  /-- For fixed `x : OnePoint G`, `g ↦ onePointAddRight x g` is continuous on `G`. -/]
theorem continuous_onePointMulRight_right {G : Type u} [Mul G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (x : OnePoint G) :
    Continuous (fun g : G ↦ onePointMulRight x g) := by
  induction x using OnePoint.rec with
  | infty => simpa using continuous_const
  | coe a =>
    simpa only [onePointMulRight_coe, Function.comp_def] using
      OnePoint.continuous_coe.comp (continuous_const_mul a)

/-- In a weakly locally compact Hausdorff semitopological group `G`, for every continuous function
`φ : C(OnePoint G, ℝ)` and every `ε > 0`, there is a neighborhood `U ∈ 𝓝 (1 : G)` such that
`|φ (onePointMulRight x g) - φ x| < ε` holds uniformly for all `g ∈ U` and all `x : OnePoint G`. -/
@[to_additive TopologicalAddGroup.exists_nhds_zero_abs_sub_onePointAddRight_lt
  /-- In a weakly locally compact Hausdorff semitopological additive group `G`, for every
  continuous function `φ : C(OnePoint G, ℝ)` and every `ε > 0`, there is a neighborhood
  `U ∈ 𝓝 (0 : G)` such that `|φ (onePointAddRight x g) - φ x| < ε` holds uniformly for all
  `g ∈ U` and all `x : OnePoint G`. -/]
theorem exists_nhds_one_abs_sub_onePointMulRight_lt {G : Type u} [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G]
    (φ : C(OnePoint G, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, ∀ x : OnePoint G, |φ (onePointMulRight x g) - φ x| < ε := by
  -- Step 1: Control oscillation of `k ↦ φ (onePointMulRight x k)` on a compact nhd `K₀` of `1`.
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_comp
  let U₀ : Set G := interior K₀
  have h1U₀ : (1 : G) ∈ U₀ := mem_interior_iff_mem_nhds.mpr hK₀_nhds
  let U₀' : Set K₀ := Subtype.val ⁻¹' U₀
  have hOU₀' : IsOpen U₀' := isOpen_interior.preimage continuous_subtype_val
  have hU₀'ne : U₀'.Nonempty := ⟨⟨1, interior_subset h1U₀⟩, h1U₀⟩
  let F : K₀ → OnePoint G → ℝ := fun k x ↦ φ (onePointMulRight x k.1)
  have hFx : ∀ k : K₀, Continuous (F k) :=
    fun k ↦ φ.continuous.comp (continuous_onePointMulRight_left k.1)
  have hFy : ∀ x : OnePoint G, Continuous (fun k : K₀ ↦ F k x) :=
    fun x ↦ φ.continuous.comp ((continuous_onePointMulRight_right x).comp continuous_subtype_val)
  obtain ⟨V', hOV', ⟨g₀, hg₀V'⟩, hV'sub, hV'osc⟩ :=
    TopologicalSpace.exists_nonempty_isOpen_abs_sub_lt_of_separatelyContinuous
      hFx hFy hOU₀' hU₀'ne hε
  rw [isOpen_induced_iff] at hOV'
  obtain ⟨W₀, hOW₀, rfl⟩ := hOV'
  let W : Set G := W₀ ∩ U₀
  have hOW : IsOpen W := hOW₀.inter isOpen_interior
  have hg₀W : g₀.1 ∈ W := ⟨hg₀V', hV'sub hg₀V'⟩
  have hW_osc : ∀ g₁ ∈ W, ∀ g₂ ∈ W, ∀ y : OnePoint G,
      |φ (onePointMulRight y g₁) - φ (onePointMulRight y g₂)| < ε := by
    intro g₁ hg₁ g₂ hg₂ y
    exact hV'osc ⟨g₁, interior_subset hg₁.2⟩ hg₁.1 ⟨g₂, interior_subset hg₂.2⟩ hg₂.1 y
  -- Step 2: Translate `W` back to `1` via `g₀⁻¹` using the right-action law.
  let U : Set G := (g₀.1 * ·) ⁻¹' W
  have hU_open : IsOpen U := hOW.preimage (continuous_const_mul g₀.1)
  have h1U : (1 : G) ∈ U := by simpa [U] using hg₀W
  refine ⟨U, hU_open.mem_nhds h1U, fun u hu x ↦ ?_⟩
  have hguW : g₀.1 * u ∈ W := hu
  let y : OnePoint G := onePointMulRight x g₀.1⁻¹
  have hy_gu : onePointMulRight y (g₀.1 * u) = onePointMulRight x u := by
    simp [y, onePointMulRight_mul]
  have hy_g₀ : onePointMulRight y g₀.1 = x := by
    simp [y]
  simpa only [hy_gu, hy_g₀] using hW_osc (g₀.1 * u) hguW g₀.1 hg₀W y

/-- In a weakly locally compact Hausdorff semitopological group `G`, the extended right action
`onePointMulRight : OnePoint G × G → OnePoint G` is jointly continuous. -/
@[to_additive TopologicalAddGroup.continuous_onePointAddRight
  /-- In a weakly locally compact Hausdorff semitopological additive group `G`, the extended right
  action `onePointAddRight : OnePoint G × G → OnePoint G` is jointly continuous. -/]
theorem continuous_onePointMulRight {G : Type u} [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    Continuous (fun p : OnePoint G × G ↦ onePointMulRight p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, g₀⟩ O hO_nhds
  rw [Filter.mem_map]
  -- Step 1: Separate `onePointMulRight x₀ g₀` from `U_openᶜ` on normal `OnePoint G` via Urysohn.
  obtain ⟨U_open, hUO, hU_isOpen, hx₀g₀_mem⟩ := mem_nhds_iff.mp hO_nhds
  obtain ⟨φ, hφ_zero, hφ_one, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := onePointMulRight x₀ g₀)) hU_isOpen.isClosed_compl
    (disjoint_singleton_left.mpr (notMem_compl_iff.mpr hx₀g₀_mem))
  have hφ_at : φ (onePointMulRight x₀ g₀) = 0 := hφ_zero (mem_singleton _)
  -- Step 2: Combine `1`-equicontinuity of `φ` with continuity in `x` at `g₀`.
  obtain ⟨U₁, hU₁_nhds, hU₁_osc⟩ :=
    exists_nhds_one_abs_sub_onePointMulRight_lt φ (by norm_num : (0 : ℝ) < 1 / 2)
  let Vx : Set (OnePoint G) := {x : OnePoint G | |φ (onePointMulRight x g₀)| < 1 / 2}
  have hVx_open : IsOpen Vx :=
    isOpen_lt (continuous_abs.comp (φ.continuous.comp (continuous_onePointMulRight_left g₀)))
      continuous_const
  have hx₀_Vx : x₀ ∈ Vx := by simp [Vx, hφ_at]
  let Vg : Set G := (Homeomorph.mulLeft g₀) '' U₁
  have hVg_nhds : Vg ∈ 𝓝 g₀ := by
    simpa [Vg] using (Homeomorph.mulLeft g₀).isOpenMap.image_mem_nhds hU₁_nhds
  have hprod_nhds : Vx ×ˢ Vg ∈ 𝓝 (x₀, g₀) := prod_mem_nhds (hVx_open.mem_nhds hx₀_Vx) hVg_nhds
  refine mem_of_superset hprod_nhds ?_
  rintro ⟨x, g⟩ ⟨hxVx, hgVg⟩
  obtain ⟨u, huU₁, rfl⟩ := hgVg
  change onePointMulRight x (g₀ * u) ∈ O
  apply hUO
  by_contra hnotU
  have hφ_val : φ (onePointMulRight x (g₀ * u)) = 1 := hφ_one (mem_compl hnotU)
  have hstep : |φ (onePointMulRight (onePointMulRight x g₀) u) - φ (onePointMulRight x g₀)| <
      1 / 2 := hU₁_osc u huU₁ (onePointMulRight x g₀)
  rw [← onePointMulRight_mul, hφ_val] at hstep
  have hx_lt : |φ (onePointMulRight x g₀)| < 1 / 2 := hxVx
  linarith [abs_lt.mp hstep, abs_lt.mp hx_lt]

end OnePointAction

end TopologicalGroup

/-! ### Ellis's Continuity Theorem -/

section EllisTheorem

universe u

/-- **Ellis's theorem on multiplication (weakly locally compact form)**: in a weakly locally
compact Hausdorff group `G`, separate continuity of multiplication implies joint continuity of
multiplication. -/
@[to_additive
  /-- **Ellis's theorem on addition (weakly locally compact form)**: in a weakly locally compact
  Hausdorff additive group `G`, separate continuity of addition implies joint continuity of
  addition. -/]
theorem ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_⟩
  have hcomp : ((↑) : G → OnePoint G) ∘ (fun p : G × G ↦ p.1 * p.2) =
      fun p : G × G ↦ TopologicalGroup.onePointMulRight (p.1 : OnePoint G) p.2 := by
    ext p
    simp
  rw [hcomp]
  exact TopologicalGroup.continuous_onePointMulRight.comp
    (OnePoint.continuous_coe.prodMap continuous_id)

/-- **Ellis's theorem on multiplication**: every locally compact Hausdorff semitopological group
has jointly continuous multiplication. -/
@[to_additive
  /-- **Ellis's theorem on addition**: every locally compact Hausdorff semitopological additive
  group has jointly continuous addition. -/]
theorem ContinuousMul.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G :=
  ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- Every compact Hausdorff semitopological group has jointly continuous multiplication. -/
@[to_additive
  /-- Every compact Hausdorff semitopological additive group has jointly continuous addition. -/]
theorem ContinuousMul.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G :=
  ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's theorem on inversion (weakly locally compact form)**: in a weakly locally compact
Hausdorff group `G`, separate continuity of multiplication implies continuity of inversion. -/
@[to_additive
  /-- **Ellis's theorem on negation (weakly locally compact form)**: in a weakly locally compact
  Hausdorff additive group `G`, separate continuity of addition implies continuity of negation. -/]
theorem ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G := by
  -- Step 1: Prove continuity of inversion at `1` via an ultrafilter limit in `OnePoint G`.
  have h_inv_one : ContinuousAt (Inv.inv : G → G) (1 : G) := by
    rw [ContinuousAt, inv_one]
    by_contra hnot
    rw [Filter.Tendsto, Filter.le_def] at hnot
    push Not at hnot
    obtain ⟨W, hW_nhds, hW_not⟩ := hnot
    rw [Filter.mem_map] at hW_not
    have hne : Filter.NeBot (𝓝 (1 : G) ⊓ 𝓟 ((Inv.inv : G → G) ⁻¹' W)ᶜ) :=
      Filter.inf_principal_neBot_iff.mpr fun U hU ↦ by
        by_contra hdisj
        apply hW_not
        refine mem_of_superset hU fun g hgU ↦ ?_
        by_contra hgW
        exact Set.not_nonempty_iff_eq_empty.mpr
          (Set.not_nonempty_iff_eq_empty.mp hdisj) ⟨g, hgU, hgW⟩
    let 𝒰 : Ultrafilter G := Ultrafilter.of (𝓝 (1 : G) ⊓ 𝓟 ((Inv.inv : G → G) ⁻¹' W)ᶜ)
    have h𝒰_le : (𝒰 : Filter G) ≤ 𝓝 (1 : G) ⊓ 𝓟 ((Inv.inv : G → G) ⁻¹' W)ᶜ :=
      Ultrafilter.of_le _
    have h𝒰_one : Tendsto (id : G → G) 𝒰 (𝓝 (1 : G)) := h𝒰_le.trans inf_le_left
    have h𝒰_compl : ((Inv.inv : G → G) ⁻¹' W)ᶜ ∈ (𝒰 : Filter G) :=
      h𝒰_le (mem_inf_of_right (mem_principal_self _))
    let invCoe : G → OnePoint G := ((↑) : G → OnePoint G) ∘ (Inv.inv : G → G)
    obtain ⟨z, -, hz⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ
      (𝒰.map invCoe) (le_principal_iff.mpr univ_mem)
    have hz_tendsto : Tendsto invCoe 𝒰 (𝓝 z) := hz
    have hact_tendsto :
        Tendsto (fun g : G ↦ TopologicalGroup.onePointMulRight (invCoe g) g) 𝒰
          (𝓝 (TopologicalGroup.onePointMulRight z (1 : G))) :=
      (TopologicalGroup.continuous_onePointMulRight.continuousAt (x := (z, 1))).tendsto.comp
        (hz_tendsto.prodMk_nhds h𝒰_one)
    have hact_const : (fun g : G ↦ TopologicalGroup.onePointMulRight (invCoe g) g) =
        fun _ ↦ ((1 : G) : OnePoint G) := by
      ext g
      simp [invCoe]
    rw [hact_const, TopologicalGroup.onePointMulRight_one] at hact_tendsto
    have hz_eq : z = ((1 : G) : OnePoint G) :=
      tendsto_nhds_unique hact_tendsto tendsto_const_nhds
    rw [hz_eq] at hz_tendsto
    have h_inv_one' : Tendsto (Inv.inv : G → G) 𝒰 (𝓝 (1 : G)) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hz_tendsto
    have hW_mem : (Inv.inv : G → G) ⁻¹' W ∈ (𝒰 : Filter G) := h_inv_one' hW_nhds
    obtain ⟨g, hgW, hgnotW⟩ := Filter.nonempty_of_mem (inter_mem hW_mem h𝒰_compl)
    exact hgnotW hgW
  -- Step 2: Translate continuity at `1` to arbitrary `a : G` via `x⁻¹ = (a⁻¹ * x)⁻¹ * a⁻¹`.
  refine ⟨continuous_iff_continuousAt.mpr fun a ↦ ?_⟩
  have heq : (Inv.inv : G → G) = (· * a⁻¹) ∘ Inv.inv ∘ (a⁻¹ * ·) := by
    ext x
    simp [mul_assoc]
  rw [heq]
  refine (continuous_mul_const a⁻¹).continuousAt.comp ?_
  refine ContinuousAt.comp ?_ (continuous_const_mul a⁻¹).continuousAt
  simpa only [inv_mul_cancel] using h_inv_one

/-- **Ellis's theorem on inversion**: every locally compact Hausdorff semitopological group has
continuous inversion. -/
@[to_additive
  /-- **Ellis's theorem on negation**: every locally compact Hausdorff semitopological additive
  group has continuous negation. -/]
theorem ContinuousInv.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G :=
  ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- Every compact Hausdorff semitopological group has continuous inversion. -/
@[to_additive
  /-- Every compact Hausdorff semitopological additive group has continuous negation. -/]
theorem ContinuousInv.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G :=
  ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's continuity theorem (weakly locally compact form)**: every weakly locally compact
Hausdorff semitopological group is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem (weakly locally compact additive form)**: every weakly locally
  compact Hausdorff semitopological additive group is a topological additive group. -/]
theorem IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  have _ := ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul G
  have _ := ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul G
  {}

/-- **Ellis's continuity theorem (1957)**: every locally compact Hausdorff group with separately
continuous multiplication is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem (additive form)**: every locally compact Hausdorff additive
  group with separately continuous addition is a topological additive group. -/]
theorem IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's continuity theorem for compact groups**: every compact Hausdorff group with
separately continuous multiplication is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem for compact additive groups**: every compact Hausdorff additive
  group with separately continuous addition is a topological additive group. -/]
theorem IsTopologicalGroup.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

end EllisTheorem

/-! ### Positive and Sharpness Witnesses -/

namespace TopologicalSpace

universe u

/-- Every subset of a type equipped with `TopologicalSpace.cofinite` is compact. -/
theorem isCompact_of_cofinite {X : Type u} (s : Set X) :
    @IsCompact X TopologicalSpace.cofinite s := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hsU ↦ ?_
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hsU hx₀)
    have hfin : (s \ U i₀).Finite :=
      ((hU i₀) ⟨x₀, hi₀⟩).subset fun x hx ↦ hx.2
    have hchoose : ∀ x : X, x ∈ s \ U i₀ → ∃ i : ι, x ∈ U i :=
      fun x hx ↦ mem_iUnion.mp (hsU hx.1)
    choose idx hidx using hchoose
    classical
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun x ↦ idx x.1 (hfin.mem_toFinset.mp x.2)),
      fun x hx ↦ ?_⟩
    simp only [Finset.set_biUnion_insert, mem_union, mem_iUnion, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    by_cases hx0 : x ∈ U i₀
    · exact Or.inl hx0
    · have hxdiff : x ∈ s \ U i₀ := ⟨hx, hx0⟩
      exact Or.inr ⟨idx x hxdiff, ⟨x, hfin.mem_toFinset.mpr hxdiff, rfl⟩, hidx x hxdiff⟩
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅, empty_subset _⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is compact. -/
theorem compactSpace_cofinite (X : Type u) :
    @CompactSpace X TopologicalSpace.cofinite :=
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  ⟨isCompact_of_cofinite univ⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is locally compact. -/
theorem locallyCompactSpace_cofinite (X : Type u) :
    @LocallyCompactSpace X TopologicalSpace.cofinite :=
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  ⟨fun _ n hn ↦ ⟨n, hn, Subset.rfl, isCompact_of_cofinite n⟩⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is a `T₁` space. -/
theorem t1Space_cofinite (X : Type u) :
    @T1Space X TopologicalSpace.cofinite := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  intro _
  simp

/-- An infinite type equipped with `TopologicalSpace.cofinite` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_cofinite (X : Type u) [Infinite X] :
    ¬ @T2Space X TopologicalSpace.cofinite := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  intro ht2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hOU, hOV, hxU, hyV, hdisj⟩ := ht2.t2 hxy
  have hfinU : Uᶜ.Finite := hOU ⟨x, hxU⟩
  have hfinV : Vᶜ.Finite := hOV ⟨y, hyV⟩
  have huniv_fin : (univ : Set X).Finite := by
    have heq : (univ : Set X) = Uᶜ ∪ Vᶜ := by
      rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
    exact heq ▸ hfinU.union hfinV
  exact infinite_univ huniv_fin

/-- By Ellis's continuity theorem, `TopologicalSpace.SorgenfreyLine` is not weakly locally compact:
it is a Hausdorff additive group with continuous addition whose negation is discontinuous. -/
theorem SorgenfreyLine.not_weaklyLocallyCompactSpace :
    ¬ WeaklyLocallyCompactSpace SorgenfreyLine := by
  intro hwlc
  have hneg : ContinuousNeg SorgenfreyLine :=
    ContinuousNeg.of_weaklyLocallyCompact_t2_separatelyContinuousAdd SorgenfreyLine
  exact SorgenfreyLine.not_continuous_neg hneg.continuous_neg

/-- `TopologicalSpace.SorgenfreyLine` is not locally compact. -/
theorem SorgenfreyLine.not_locallyCompactSpace :
    ¬ LocallyCompactSpace SorgenfreyLine :=
  fun _ ↦ SorgenfreyLine.not_weaklyLocallyCompactSpace inferInstance

end TopologicalSpace

namespace TopologicalGroup

section Witnesses

universe u

/-- Concrete positive witness of Ellis's continuity theorem on the nontrivial locally compact
Hausdorff group `Multiplicative ℝ`. -/
theorem isTopologicalGroup_multiplicative_real_ellis :
    Nontrivial (Multiplicative ℝ) ∧ IsTopologicalGroup (Multiplicative ℝ) :=
  ⟨inferInstance, IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul _⟩

/-- Every group equipped with `TopologicalSpace.cofinite` has separately continuous
multiplication. -/
@[to_additive TopologicalAddGroup.separatelyContinuousAdd_cofinite
  /-- Every additive group equipped with `TopologicalSpace.cofinite` has separately continuous
  addition. -/]
theorem separatelyContinuousMul_cofinite (G : Type u) [Group G] :
    @SeparatelyContinuousMul G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  refine { continuous_const_mul := ?_, continuous_mul_const := ?_ }
  · intro a
    refine { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ }
    exact (hOU ⟨a * x, hx⟩).preimage (mul_right_injective a).injOn
  · intro a
    refine { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ }
    exact (hOU ⟨x * a, hx⟩).preimage (mul_left_injective a).injOn

/-- Every group equipped with `TopologicalSpace.cofinite` has continuous inversion. -/
@[to_additive TopologicalAddGroup.continuousNeg_cofinite
  /-- Every additive group equipped with `TopologicalSpace.cofinite` has continuous negation. -/]
theorem continuousInv_cofinite (G : Type u) [Group G] :
    @ContinuousInv G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  refine { continuous_inv := { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ } }
  exact (hOU ⟨x⁻¹, hx⟩).preimage inv_injective.injOn

/-- On any infinite group `G`, `TopologicalSpace.cofinite` fails to have jointly continuous
multiplication, showing that `[T2Space G]` cannot be weakened even to `[T1Space G]` together with
compactness and continuous inversion in Ellis's theorem. -/
@[to_additive TopologicalAddGroup.not_continuousAdd_cofinite
  /-- On any infinite additive group `G`, `TopologicalSpace.cofinite` fails to have jointly
  continuous addition, showing that `[T2Space G]` cannot be weakened even to `[T1Space G]` together
  with compactness and continuous negation in Ellis's theorem. -/]
theorem not_continuousMul_cofinite (G : Type u) [Group G] [Infinite G] :
    ¬ @ContinuousMul G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  have _ : T1Space G := TopologicalSpace.t1Space_cofinite G
  intro hmul
  have hclosed_anti : IsClosed {p : G × G | p.1 * p.2 = 1} :=
    (isClosed_singleton (x := (1 : G))).preimage hmul.continuous_mul
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hmem_compl : (g₀, (1 : G)) ∈ {p : G × G | p.1 * p.2 = 1}ᶜ := by
    simp [hg₀]
  obtain ⟨U, V, hOU, hOV, hg₀U, h1V, hUV⟩ :=
    isOpen_prod_iff.mp hclosed_anti.isOpen_compl g₀ 1 hmem_compl
  have hfinU : Uᶜ.Finite := hOU ⟨g₀, hg₀U⟩
  have hfinVinv : ((Inv.inv : G → G) ⁻¹' V)ᶜ.Finite :=
    (hOV ⟨1, h1V⟩).preimage inv_injective.injOn
  have hinf_inter : (U ∩ (Inv.inv : G → G) ⁻¹' V).Infinite := by
    intro hfin
    have huniv_fin : (univ : Set G).Finite := by
      have heq : (univ : Set G) =
          (U ∩ (Inv.inv : G → G) ⁻¹' V) ∪ (Uᶜ ∪ ((Inv.inv : G → G) ⁻¹' V)ᶜ) := by
        rw [← compl_inter, union_compl_self]
      exact heq ▸ hfin.union (hfinU.union hfinVinv)
    exact infinite_univ huniv_fin
  obtain ⟨x, hxU, hxinvV⟩ := hinf_inter.nonempty
  have hnot_one : x * x⁻¹ ≠ 1 := hUV (mk_mem_prod hxU hxinvV)
  exact hnot_one (mul_inv_cancel x)

/-- On any infinite group `G`, `TopologicalSpace.cofinite` is not a topological group. -/
@[to_additive TopologicalAddGroup.not_isTopologicalAddGroup_cofinite
  /-- On any infinite additive group `G`, `TopologicalSpace.cofinite` is not a topological additive
  group. -/]
theorem not_isTopologicalGroup_cofinite (G : Type u) [Group G] [Infinite G] :
    ¬ @IsTopologicalGroup G TopologicalSpace.cofinite _ :=
  fun h ↦ not_continuousMul_cofinite G h.toContinuousMul

end Witnesses

end TopologicalGroup

namespace TopologicalAddGroup

/-- Concrete sharpness witness for the Hausdorff hypothesis `[T2Space G]` in Ellis's theorem: `ℤ`
with `TopologicalSpace.cofinite` is `T₁`, compact, locally compact, has separately continuous
addition and continuous negation, yet fails to be Hausdorff and fails to have jointly continuous
addition. -/
theorem cofinite_int_ellis_sharpness :
    @T1Space ℤ TopologicalSpace.cofinite ∧
      @CompactSpace ℤ TopologicalSpace.cofinite ∧
      @LocallyCompactSpace ℤ TopologicalSpace.cofinite ∧
      @SeparatelyContinuousAdd ℤ TopologicalSpace.cofinite _ ∧
      @ContinuousNeg ℤ TopologicalSpace.cofinite _ ∧
      ¬ @T2Space ℤ TopologicalSpace.cofinite ∧
      ¬ @ContinuousAdd ℤ TopologicalSpace.cofinite _ ∧
      ¬ @IsTopologicalAddGroup ℤ TopologicalSpace.cofinite _ :=
  ⟨TopologicalSpace.t1Space_cofinite ℤ,
    TopologicalSpace.compactSpace_cofinite ℤ,
    TopologicalSpace.locallyCompactSpace_cofinite ℤ,
    separatelyContinuousAdd_cofinite ℤ,
    continuousNeg_cofinite ℤ,
    TopologicalSpace.not_t2Space_cofinite ℤ,
    not_continuousAdd_cofinite ℤ,
    not_isTopologicalAddGroup_cofinite ℤ⟩

/-- Concrete sharpness witness for the local compactness hypothesis `[LocallyCompactSpace G]` in
Ellis's theorem: `TopologicalSpace.SorgenfreyLine` is a Hausdorff additive group with jointly
continuous (hence separately continuous) addition, yet is not locally compact and has discontinuous
negation. -/
theorem sorgenfreyLine_ellis_sharpness :
    T2Space TopologicalSpace.SorgenfreyLine ∧
      ContinuousAdd TopologicalSpace.SorgenfreyLine ∧
      SeparatelyContinuousAdd TopologicalSpace.SorgenfreyLine ∧
      ¬ LocallyCompactSpace TopologicalSpace.SorgenfreyLine ∧
      ¬ ContinuousNeg TopologicalSpace.SorgenfreyLine ∧
      ¬ IsTopologicalAddGroup TopologicalSpace.SorgenfreyLine :=
  ⟨inferInstance,
    inferInstance,
    inferInstance,
    TopologicalSpace.SorgenfreyLine.not_locallyCompactSpace,
    fun h ↦ TopologicalSpace.SorgenfreyLine.not_continuous_neg h.continuous_neg,
    TopologicalSpace.SorgenfreyLine.not_isTopologicalAddGroup⟩

end TopologicalAddGroup
