module

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Metric Border Rank, Norm Equivalence, and Matrix Rank Stability

This module develops a distance-parameterized extended border rank `Matrix.eBorderRank` and
neighborhood approximation rank `Matrix.eApproxRank` over arbitrary rank functions `eRank : E → ℕ∞`,
proves their order-topological limit, norm-equivalence, and positive-scaling invariance properties,
establishes finite-dimensional Bolzano–Weierstrass sequential compactness, proves lower
semicontinuity of matrix rank via vanishing minor determinants, and derives exact rank stability
for matrices and bipartite coordinate tensors inside `namespace Matrix`.

## Main declarations

* `Matrix.eApproxRank`, `Matrix.eBorderRank`: `ε`-ball infimum rank and `ε ↓ 0` supremum border
  rank for an arbitrary distance `dist : E → E → ℝ` and extended rank function `eRank : E → ℕ∞`.
* `Matrix.tendsto_eApproxRank_nhdsWithin_zero`,
  `Matrix.exists_eApproxRank_eq_eBorderRank_of_lt_top`, `Matrix.eBorderRank_eq_eRank_iff_lsc`:
  monotone stabilization in the `ℕ∞` order topology, eventual exactness when `eBorderRank < ⊤`,
  and equivalence between `eBorderRank = eRank` and sublevel closedness / lower semicontinuity.
* `Matrix.eBorderRank_congr_equiv_norm`, `Matrix.eBorderRank_congr_equiv_seminorm`,
  `Matrix.eBorderRank_smul_of_pos`, `Matrix.eBorderRank_inv_norm_smul`: invariance of border rank
  under linear equivalences of finite-dimensional real normed spaces, definite seminorms, and
  positive scalar normalization.
* `Matrix.exists_subseq_tendsto_of_isClosed_bounded`: finite-dimensional Bolzano–Weierstrass
  extraction on closed bounded sets.
* `Matrix.isClosed_matrix_rank_le`, `Matrix.lowerSemicontinuous_matrix_rank`,
  `Matrix.matrix_eBorderRank_eq_rank`, `Matrix.twoModeMatrixEquiv`,
  `Matrix.eCPRank_bipartite_eq_matrixRank`, `Matrix.eBorderRank_bipartite_eq_rank`,
  `Matrix.rank_bipartitionUnfold_le_eBorderRank`: closedness of bounded-rank matrix loci, absence
  of a matrix border-rank gap, exact equality of bipartite CP rank, matrix rank, and border rank,
  and unfolding rank lower bounds on higher-order border rank.
-/

public section

namespace Matrix

open Filter Topology

/-! ### 1. Distance-parameterized approximate rank and border rank -/

section DistanceBorderRank

variable {E : Type*}

/-- The `ε`-approximate rank of `x : E` with respect to a distance `dist : E → E → ℝ` and
extended rank function `eRank : E → ℕ∞`: the infimum of `eRank y` over all `y` with
`dist y x < ε`. -/
noncomputable def eApproxRank (dist : E → E → ℝ) (eRank : E → ℕ∞) (ε : ℝ) (x : E) : ℕ∞ :=
  ⨅ (y : E) (_ : dist y x < ε), eRank y

/-- Definitional expansion of `Matrix.eApproxRank`. -/
theorem eApproxRank_def (dist : E → E → ℝ) (eRank : E → ℕ∞) (ε : ℝ) (x : E) :
    eApproxRank dist eRank ε x = ⨅ (y : E) (_ : dist y x < ε), eRank y := by rfl

/-- The extended border rank of `x : E` with respect to `dist : E → E → ℝ` and
`eRank : E → ℕ∞`: the supremum over `ε > 0` of `eApproxRank dist eRank ε x`. -/
noncomputable def eBorderRank (dist : E → E → ℝ) (eRank : E → ℕ∞) (x : E) : ℕ∞ :=
  ⨆ (ε : Set.Ioi (0 : ℝ)), eApproxRank dist eRank ε.1 x

/-- Definitional expansion of `Matrix.eBorderRank`. -/
theorem eBorderRank_def (dist : E → E → ℝ) (eRank : E → ℕ∞) (x : E) :
    eBorderRank dist eRank x = ⨆ (ε : Set.Ioi (0 : ℝ)), eApproxRank dist eRank ε.1 x := by rfl

/-- For a constant rank function and `dist x x < ε`, `eApproxRank` equals that constant. -/
@[simp] theorem eApproxRank_const (dist : E → E → ℝ) (c : ℕ∞) {ε : ℝ} {x : E}
    (hx : dist x x < ε) : eApproxRank dist (fun _ ↦ c) ε x = c := by
  rw [eApproxRank_def]
  exact le_antisymm (iInf₂_le x hx) (le_iInf₂ fun _ _ ↦ le_rfl)

/-- For a constant rank function and `dist x x = 0`, `eBorderRank` equals that constant. -/
@[simp] theorem eBorderRank_const (dist : E → E → ℝ) (c : ℕ∞) {x : E}
    (hx : dist x x = 0) : eBorderRank dist (fun _ ↦ c) x = c := by
  rw [eBorderRank_def]
  refine le_antisymm (iSup_le fun ε ↦ by rw [eApproxRank_const dist c (hx.symm ▸ ε.2)]) ?_
  have h1 : eApproxRank dist (fun _ ↦ c) 1 x ≤
      ⨆ (ε : Set.Ioi (0 : ℝ)), eApproxRank dist (fun _ ↦ c) ε.1 x :=
    le_iSup (fun ε : Set.Ioi (0 : ℝ) ↦ eApproxRank dist (fun _ ↦ c) ε.1 x) ⟨1, zero_lt_one⟩
  rwa [eApproxRank_const dist c (hx.symm ▸ zero_lt_one)] at h1

/-- Monotonicity (antitonicity) of `Matrix.eApproxRank` in the radius `ε`. -/
theorem eApproxRank_antitone (dist : E → E → ℝ) (eRank : E → ℕ∞) {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) (x : E) :
    eApproxRank dist eRank ε₂ x ≤ eApproxRank dist eRank ε₁ x := by
  rw [eApproxRank_def, eApproxRank_def]
  exact le_iInf₂ fun y hy ↦ iInf₂_le y (hy.trans_le hle)

/-- The `ε`-approximate rank at `x` is at most `eRank x` whenever `dist x x < ε`. -/
theorem eApproxRank_le_eRank (dist : E → E → ℝ) (eRank : E → ℕ∞) {ε : ℝ} {x : E}
    (hx : dist x x < ε) : eApproxRank dist eRank ε x ≤ eRank x := by
  rw [eApproxRank_def]
  exact iInf₂_le x hx

/-- Border rank is always bounded above by `eRank x` when `dist x x = 0`. -/
theorem eBorderRank_le_eRank (dist : E → E → ℝ) (eRank : E → ℕ∞) {x : E}
    (hx : dist x x = 0) : eBorderRank dist eRank x ≤ eRank x := by
  rw [eBorderRank_def]
  exact iSup_le fun ε ↦ eApproxRank_le_eRank dist eRank (hx.symm ▸ ε.2)

/-- For every `ε > 0`, `eApproxRank dist eRank ε x ≤ eBorderRank dist eRank x`. -/
theorem eApproxRank_le_eBorderRank (dist : E → E → ℝ) (eRank : E → ℕ∞) {ε : ℝ}
    (hε : 0 < ε) (x : E) : eApproxRank dist eRank ε x ≤ eBorderRank dist eRank x := by
  rw [eBorderRank_def]
  exact le_iSup (fun ε' : Set.Ioi (0 : ℝ) ↦ eApproxRank dist eRank ε'.1 x) ⟨ε, hε⟩

/-- Pointwise monotonicity of `Matrix.eBorderRank` in the rank function `eRank`. -/
theorem eBorderRank_mono (dist : E → E → ℝ) {eRank₁ eRank₂ : E → ℕ∞}
    (hle : ∀ y, eRank₁ y ≤ eRank₂ y) (x : E) :
    eBorderRank dist eRank₁ x ≤ eBorderRank dist eRank₂ x := by
  rw [eBorderRank_def, eBorderRank_def]
  refine iSup_mono fun ε ↦ ?_
  rw [eApproxRank_def, eApproxRank_def]
  exact le_iInf₂ fun y hy ↦ (iInf₂_le y hy).trans (hle y)

/-- Finite upper-bound characterization of `Matrix.eApproxRank`: for `r : ℕ`,
`eApproxRank dist eRank ε x ≤ r` if and only if some `y` with `dist y x < ε` has `eRank y ≤ r`. -/
theorem eApproxRank_le_iff_exists (dist : E → E → ℝ) (eRank : E → ℕ∞) (ε : ℝ) (x : E) (r : ℕ) :
    eApproxRank dist eRank ε x ≤ (r : ℕ∞) ↔ ∃ y : E, dist y x < ε ∧ eRank y ≤ (r : ℕ∞) := by
  rw [eApproxRank_def]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hsucc : ((r + 1 : ℕ) : ℕ∞) ≤ ⨅ (y : E) (_ : dist y x < ε), eRank y := by
      refine le_iInf₂ fun y hy ↦ ?_
      have hgt : (r : ℕ∞) < eRank y := hnot y hy
      cases h_ey : eRank y with
      | top => exact le_top
      | coe m =>
        have hm : r < m := by exact_mod_cast h_ey ▸ hgt
        exact_mod_cast Nat.succ_le_of_lt hm
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self r
    exact (lt_of_le_of_lt (hsucc.trans h) hlt).false
  · rintro ⟨y, hy, hr⟩
    exact (iInf₂_le y hy).trans hr

/-- Finite upper-bound characterization of `Matrix.eBorderRank`: for `r : ℕ`,
`eBorderRank dist eRank x ≤ r` if and only if for every `ε > 0`, some `y` with `dist y x < ε` has
`eRank y ≤ r`. -/
theorem eBorderRank_le_iff_forall_exists (dist : E → E → ℝ) (eRank : E → ℕ∞) (x : E) (r : ℕ) :
    eBorderRank dist eRank x ≤ (r : ℕ∞) ↔
      ∀ ε : ℝ, 0 < ε → ∃ y : E, dist y x < ε ∧ eRank y ≤ (r : ℕ∞) := by
  rw [eBorderRank_def, iSup_le_iff]
  constructor
  · intro h ε hε
    exact (eApproxRank_le_iff_exists dist eRank ε x r).mp (h ⟨ε, hε⟩)
  · intro h ε
    exact (eApproxRank_le_iff_exists dist eRank ε.1 x r).mpr (h ε.1 ε.2)

/-- Sequential characterization of finite upper bounds on `Matrix.eBorderRank` in a
`PseudoMetricSpace`: `eBorderRank dist eRank x ≤ r` if and only if some sequence `y k → x`
satisfies `eRank (y k) ≤ r` for all `k`. -/
theorem eBorderRank_le_iff_tendsto [PseudoMetricSpace E] (eRank : E → ℕ∞) (x : E) (r : ℕ) :
    eBorderRank dist eRank x ≤ (r : ℕ∞) ↔
      ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ ∀ k, eRank (y k) ≤ (r : ℕ∞) := by
  rw [eBorderRank_le_iff_forall_exists]
  constructor
  · intro h
    have hex : ∀ k : ℕ, ∃ y : E, dist y x < 1 / ((k : ℝ) + 1) ∧ eRank y ≤ (r : ℕ∞) :=
      fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
    choose y hy_dist hy_rank using hex
    refine ⟨y, ?_, hy_rank⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hy_dist n).trans_le ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans hN.le
  · rintro ⟨y, htend, hy_rank⟩ ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    exact ⟨y N, hN N le_rfl, hy_rank N⟩

/-- When `eBorderRank dist eRank x < ⊤`, the supremum is attained and stabilized: there exists
`ε₀ > 0` such that `eApproxRank dist eRank ε x = eBorderRank dist eRank x` for all
`ε ∈ (0, ε₀]`. -/
theorem exists_eApproxRank_eq_eBorderRank_of_lt_top (dist : E → E → ℝ) (eRank : E → ℕ∞)
    {x : E} (hlt : eBorderRank dist eRank x < ⊤) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀,
      eApproxRank dist eRank ε x = eBorderRank dist eRank x := by
  rw [eBorderRank_def] at hlt ⊢
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨ε₀, hε₀⟩ := ENat.exists_eq_iSup_of_lt_top hlt
  refine ⟨ε₀.1, ε₀.2, fun ε ⟨hε_pos, hε_le⟩ ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_iSup (fun ε' : Set.Ioi (0 : ℝ) ↦ eApproxRank dist eRank ε'.1 x) ⟨ε, hε_pos⟩
  · calc
      ⨆ (ε' : Set.Ioi (0 : ℝ)), eApproxRank dist eRank ε'.1 x
        = eApproxRank dist eRank ε₀.1 x := hε₀.symm
      _ ≤ eApproxRank dist eRank ε x := eApproxRank_antitone dist eRank hε_le x

/-- In the `ℕ∞` order topology, `ε ↦ eApproxRank dist eRank ε x` converges to
`eBorderRank dist eRank x` along `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_eApproxRank_nhdsWithin_zero (dist : E → E → ℝ) (eRank : E → ℕ∞) (x : E) :
    Tendsto (fun ε ↦ eApproxRank dist eRank ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (eBorderRank dist eRank x)) := by
  rcases lt_or_eq_of_le (le_top : eBorderRank dist eRank x ≤ ⊤) with hlt | htop
  · obtain ⟨ε₀, hε₀, heq⟩ := exists_eApproxRank_eq_eBorderRank_of_lt_top dist eRank hlt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    exact (heq ε hε).symm
  · rw [htop, ENat.tendsto_nhds_top_iff_natCast_lt]
    intro n
    have hlt : (n : ℕ∞) < eBorderRank dist eRank x := by
      rw [htop]
      exact WithTop.coe_lt_top n
    rw [eBorderRank_def, lt_iSup_iff] at hlt
    obtain ⟨ε₀, hε₀⟩ := hlt
    filter_upwards [Ioc_mem_nhdsGT ε₀.2] with ε ⟨_, hε_le⟩
    exact hε₀.trans_le (eApproxRank_antitone dist eRank hε_le x)

/-- Topological bridge: if `dist` vanishes on the diagonal and `dist`-balls around `x` refine `𝓝 x`,
then closedness of all finite sublevel sets `{y | eRank y ≤ (r : ℕ∞)}` implies
`eBorderRank dist eRank x = eRank x`. -/
theorem eBorderRank_eq_eRank_of_forall_isClosed [TopologicalSpace E] (dist : E → E → ℝ)
    (hself : ∀ y : E, dist y y = 0)
    (hnhds : ∀ (y : E) {U : Set E}, U ∈ 𝓝 y → ∃ ε > 0, ∀ z : E, dist z y < ε → z ∈ U)
    (eRank : E → ℕ∞) (hclosed : ∀ r : ℕ, IsClosed {y : E | eRank y ≤ (r : ℕ∞)}) (x : E) :
    eBorderRank dist eRank x = eRank x := by
  refine le_antisymm (eBorderRank_le_eRank dist eRank (hself x)) ?_
  by_contra hlt
  push Not at hlt
  have hne_top : eBorderRank dist eRank x ≠ ⊤ := hlt.ne_top
  lift eBorderRank dist eRank x to ℕ using hne_top with a ha
  have hx_open : ({y : E | eRank y ≤ (a : ℕ∞)})ᶜ ∈ 𝓝 x :=
    (hclosed a).isOpen_compl.mem_nhds (not_le.mpr hlt)
  obtain ⟨ε, hε, hball⟩ := hnhds x hx_open
  obtain ⟨y, hy_dist, hy_rank⟩ :=
    (eBorderRank_le_iff_forall_exists dist eRank x a).mp ha.symm.le ε hε
  exact hball y hy_dist hy_rank

/-- Pointwise closure characterization: in a `PseudoMetricSpace`,
`eBorderRank dist eRank x = eRank x` if and only if every finite sublevel set
`{y | eRank y ≤ r}` containing `x` in its closure already contains `x`. -/
theorem eBorderRank_eq_eRank_iff_lsc [PseudoMetricSpace E] (eRank : E → ℕ∞) (x : E) :
    eBorderRank dist eRank x = eRank x ↔
      ∀ r : ℕ, x ∈ closure {y : E | eRank y ≤ (r : ℕ∞)} → eRank x ≤ (r : ℕ∞) := by
  constructor
  · intro heq r hx
    rw [Metric.mem_closure_iff] at hx
    have hle : eBorderRank dist eRank x ≤ (r : ℕ∞) := by
      rw [eBorderRank_le_iff_forall_exists]
      intro ε hε
      obtain ⟨y, hy_mem, hy_dist⟩ := hx ε hε
      exact ⟨y, by simpa [dist_comm] using hy_dist, hy_mem⟩
    rwa [heq] at hle
  · intro hcl
    refine le_antisymm (eBorderRank_le_eRank dist eRank (dist_self x)) ?_
    by_contra hlt
    push Not at hlt
    have hne_top : eBorderRank dist eRank x ≠ ⊤ := hlt.ne_top
    lift eBorderRank dist eRank x to ℕ using hne_top with r hr
    have hx_mem : x ∈ closure {y : E | eRank y ≤ (r : ℕ∞)} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy_dist, hy_rank⟩ :=
        (eBorderRank_le_iff_forall_exists dist eRank x r).mp hr.symm.le ε hε
      exact ⟨y, hy_rank, by simpa [dist_comm] using hy_dist⟩
    exact (not_le_of_gt hlt) (hr ▸ hcl r hx_mem)

/-- Pointwise lower-semicontinuity characterization: in a `PseudoMetricSpace`,
`eBorderRank dist eRank x = eRank x` if and only if `eRank` is lower semicontinuous at `x`. -/
theorem eBorderRank_eq_eRank_iff_lowerSemicontinuousAt [PseudoMetricSpace E]
    (eRank : E → ℕ∞) (x : E) :
    eBorderRank dist eRank x = eRank x ↔ LowerSemicontinuousAt eRank x := by
  constructor
  · intro heq a ha
    have hlt : a < eBorderRank dist eRank x := heq.symm ▸ ha
    rw [eBorderRank_def, lt_iSup_iff] at hlt
    obtain ⟨ε, hε⟩ := hlt
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε.1, ε.2, fun y hy ↦ ?_⟩
    exact hε.trans_le (by rw [eApproxRank_def]; exact iInf₂_le y hy)
  · intro hlsc
    refine le_antisymm (eBorderRank_le_eRank dist eRank (dist_self x)) ?_
    by_contra hlt
    push Not at hlt
    have hne_top : eBorderRank dist eRank x ≠ ⊤ := hlt.ne_top
    have hev := hlsc (eBorderRank dist eRank x) hlt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    lift eBorderRank dist eRank x to ℕ using hne_top with r hr
    have hsucc : ((r + 1 : ℕ) : ℕ∞) ≤ eApproxRank dist eRank ε x := by
      rw [eApproxRank_def]
      refine le_iInf₂ fun y hy ↦ ?_
      have hgt : (r : ℕ∞) < eRank y := hball hy
      cases h_ey : eRank y with
      | top => exact le_top
      | coe m =>
        have hm : r < m := by exact_mod_cast h_ey ▸ hgt
        exact_mod_cast Nat.succ_le_of_lt hm
    have hle := hsucc.trans (eApproxRank_le_eBorderRank dist eRank hε x)
    rw [← hr] at hle
    exact absurd hle (by exact_mod_cast Nat.not_succ_le_self r)

/-- Global closed-sublevel characterization: `eBorderRank dist eRank x = eRank x` for all `x` if and
only if every finite sublevel set `{y | eRank y ≤ (r : ℕ∞)}` is closed. -/
theorem forall_eBorderRank_eq_eRank_iff_isClosed [PseudoMetricSpace E] (eRank : E → ℕ∞) :
    (∀ x : E, eBorderRank dist eRank x = eRank x) ↔
      ∀ r : ℕ, IsClosed {y : E | eRank y ≤ (r : ℕ∞)} := by
  simp_rw [eBorderRank_eq_eRank_iff_lsc, ← closure_subset_iff_isClosed, Set.subset_def,
    Set.mem_ofPred_eq]
  exact forall_comm

/-- Global lower-semicontinuity characterization: `eBorderRank dist eRank x = eRank x` for all `x`
if and only if `eRank` is `LowerSemicontinuous`. -/
theorem forall_eBorderRank_eq_eRank_iff_lowerSemicontinuous [PseudoMetricSpace E]
    (eRank : E → ℕ∞) :
    (∀ x : E, eBorderRank dist eRank x = eRank x) ↔ LowerSemicontinuous eRank := by
  simp_rw [eBorderRank_eq_eRank_iff_lowerSemicontinuousAt, lowerSemicontinuous_iff]

end DistanceBorderRank

/-! ### 2. Norm equivalence and positive scaling invariance -/

section Invariance

/-- Continuity of `f` at `x` with `eRank₂ (f y) ≤ eRank₁ y` yields
`eBorderRank dist eRank₂ (f x) ≤ eBorderRank dist eRank₁ x`. -/
theorem eBorderRank_map_le_of_continuousAt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂} {x : E₁} (hf : ContinuousAt f x)
    (eRank₁ : E₁ → ℕ∞) (eRank₂ : E₂ → ℕ∞) (hle : ∀ y, eRank₂ (f y) ≤ eRank₁ y) :
    eBorderRank dist eRank₂ (f x) ≤ eBorderRank dist eRank₁ x := by
  rw [eBorderRank_def, eBorderRank_def]
  refine iSup_le fun ε₂ ↦ ?_
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.continuousAt_iff.mp hf ε₂.1 ε₂.2
  refine le_iSup_of_le ⟨ε₁, hε₁⟩ ?_
  rw [eApproxRank_def, eApproxRank_def]
  exact le_iInf₂ fun y hy ↦ (iInf₂_le (f y) (hball hy)).trans (hle y)

/-- Border rank is invariant under homeomorphisms of pseudometric spaces when `eRank` is
transported compatibly. -/
theorem eBorderRank_congr_homeomorph {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (e : E₁ ≃ₜ E₂) (eRank₁ : E₁ → ℕ∞) (eRank₂ : E₂ → ℕ∞)
    (he : ∀ y, eRank₂ (e y) = eRank₁ y) (x : E₁) :
    eBorderRank dist eRank₂ (e x) = eBorderRank dist eRank₁ x := by
  refine le_antisymm ?_ ?_
  · exact eBorderRank_map_le_of_continuousAt e.continuous.continuousAt eRank₁ eRank₂
      fun y ↦ (he y).le
  · have he' : ∀ z, eRank₁ (e.symm z) ≤ eRank₂ z := fun z ↦ by
      rw [← he (e.symm z), e.apply_symm_apply]
    have hsymm : ContinuousAt e.symm (e x) := e.symm.continuous.continuousAt
    simpa only [e.symm_apply_apply] using
      eBorderRank_map_le_of_continuousAt hsymm eRank₂ eRank₁ he'

/-- Border rank is invariant under bi-Lipschitz equivalent distance functions `d₁` and `d₂`. -/
theorem eBorderRank_congr_equiv_dist {E : Type*} (d₁ d₂ : E → E → ℝ) (eRank : E → ℕ∞)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁₂ : ∀ x y : E, c₁ * d₁ x y ≤ d₂ x y) (h₂₁ : ∀ x y : E, d₂ x y ≤ c₂ * d₁ x y) (x : E) :
    eBorderRank d₁ eRank x = eBorderRank d₂ eRank x := by
  refine le_antisymm ?_ ?_
  · rw [eBorderRank_def, eBorderRank_def]
    refine iSup_le fun ε₁ ↦ le_iSup_of_le ⟨c₁ * ε₁.1, mul_pos hc₁ ε₁.2⟩ ?_
    rw [eApproxRank_def, eApproxRank_def]
    refine le_iInf₂ fun y hy ↦ iInf₂_le y ?_
    exact (mul_lt_mul_iff_right₀ hc₁).mp ((h₁₂ y x).trans_lt hy)
  · rw [eBorderRank_def, eBorderRank_def]
    refine iSup_le fun ε₂ ↦ le_iSup_of_le ⟨ε₂.1 / c₂, div_pos ε₂.2 hc₂⟩ ?_
    rw [eApproxRank_def, eApproxRank_def]
    refine le_iInf₂ fun y hy ↦ iInf₂_le y ?_
    have hmul : c₂ * d₁ y x < ε₂.1 := (lt_div_iff₀' hc₂).mp hy
    exact (h₂₁ y x).trans_lt hmul

/-- **Norm equivalence invariance**: any `ℝ`-linear equivalence `e : E₁ ≃ₗ[ℝ] E₂` with
`[FiniteDimensional ℝ E₁]` is a homeomorphism and therefore preserves `eBorderRank` under any
compatible norms on `E₁` and `E₂`. -/
theorem eBorderRank_congr_equiv_norm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (eRank₁ : E₁ → ℕ∞) (eRank₂ : E₂ → ℕ∞)
    (he : ∀ y, eRank₂ (e y) = eRank₁ y) (x : E₁) :
    eBorderRank dist eRank₂ (e x) = eBorderRank dist eRank₁ x := by
  have : FiniteDimensional ℝ E₂ := Module.Finite.equiv e
  let h : E₁ ≃ₜ E₂ :=
    { toEquiv := e.toEquiv
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  exact eBorderRank_congr_homeomorph h eRank₁ eRank₂ he x

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih (N (f a)))

private lemma seminorm_biLipschitz_finFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (N : Seminorm ℝ E) (hN : ∀ v : E, N v = 0 → v = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ v : E, c₁ * ‖(Module.finBasis ℝ E).equivFun v‖ ≤ N v ∧
        N v ≤ c₂ * ‖(Module.finBasis ℝ E).equivFun v‖ := by
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let c₂ : ℝ := (∑ i : Fin d, N (b i)) + 1
  have hc₂ : 0 < c₂ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ apply_nonneg N (b i)) zero_lt_one
  have hupper : ∀ y : Fin d → ℝ, N (b.equivFun.symm y) ≤ c₂ * ‖y‖ := fun y ↦ by
    rw [Module.Basis.equivFun_symm_apply]
    refine (seminorm_sum_le N Finset.univ fun i ↦ y i • b i).trans ?_
    have hterm : ∀ i : Fin d, N (y i • b i) ≤ ‖y‖ * N (b i) := fun i ↦ by
      rw [SeminormClass.map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
        (apply_nonneg N (b i))
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)
  have hupper_v : ∀ v : E, N v ≤ c₂ * ‖b.equivFun v‖ := fun v ↦ by
    simpa only [LinearEquiv.symm_apply_apply] using hupper (b.equivFun v)
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let φ : (Fin d → ℝ) → ℝ := fun y ↦ N (b.equivFun.symm y)
    have hcont : Continuous φ := by
      rw [Metric.continuous_iff]
      intro y ε hε
      refine ⟨ε / c₂, div_pos hε hc₂, fun z hz ↦ ?_⟩
      have hdiff : dist (φ z) (φ y) ≤ N (b.equivFun.symm (z - y)) := by
        rw [Real.dist_eq, abs_sub_le_iff]
        refine ⟨?_, ?_⟩
        · have h1 := map_add_le_add N (b.equivFun.symm (z - y)) (b.equivFun.symm y)
          rw [← map_add, sub_add_cancel] at h1
          linarith
        · have h2 := map_add_le_add N (b.equivFun.symm (y - z)) (b.equivFun.symm z)
          rw [← map_add, sub_add_cancel] at h2
          have hneg : N (b.equivFun.symm (y - z)) = N (b.equivFun.symm (z - y)) := by
            rw [← neg_sub z y, map_neg, map_neg_eq_map]
          linarith
      exact hdiff.trans_lt ((hupper (z - y)).trans_lt (by
        simpa [dist_eq_norm] using (lt_div_iff₀' hc₂).mp hz))
    have hS_ne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
      simp [Pi.norm_single]
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hS_ne hcont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy₀_mem
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by simp [h0] at hy₀_norm
    have hφ_pos : 0 < φ y₀ := by
      refine lt_of_le_of_ne (apply_nonneg N _) (fun h0 ↦ hy₀_ne ?_)
      have hv0 : b.equivFun.symm y₀ = 0 := hN _ h0.symm
      exact b.equivFun.symm.injective (hv0.trans (map_zero _).symm)
    refine ⟨φ y₀, hφ_pos, c₂, hc₂, fun v ↦ ⟨?_, hupper_v v⟩⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let y := b.equivFun v
      have hy_ne : y ≠ 0 := fun h0 ↦ hv (b.equivFun.injective (h0.trans (map_zero _).symm))
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hy_sph : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
      have hmin := hy₀_min hy_sph
      change φ y₀ ≤ N (b.equivFun.symm (‖y‖⁻¹ • y)) at hmin
      rw [map_smul, SeminormClass.map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le),
        LinearEquiv.symm_apply_apply] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin hyn.le
      rw [← mul_assoc, mul_inv_cancel₀ hyn.ne', one_mul, mul_comm ‖y‖] at hmul
      exact hmul
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    have hzero : ∀ v : E, ‖b.equivFun v‖ = 0 := fun v ↦ by
      rw [norm_eq_zero]
      ext i
      exact Fin.elim0 (hd0 ▸ i)
    refine ⟨1, zero_lt_one, c₂, hc₂, fun v ↦ ⟨?_, hupper_v v⟩⟩
    rw [hzero v, mul_zero]
    exact apply_nonneg N v

/-- Same-space norm-equivalence corollary: any two definite `ℝ`-seminorms `N₁, N₂ : Seminorm ℝ E` on
a finite-dimensional real vector space induce the same `eBorderRank`. -/
theorem eBorderRank_congr_equiv_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (N₁ N₂ : Seminorm ℝ E)
    (hN₁ : ∀ v : E, N₁ v = 0 → v = 0) (hN₂ : ∀ v : E, N₂ v = 0 → v = 0)
    (eRank : E → ℕ∞) (x : E) :
    eBorderRank (fun u v ↦ N₁ (u - v)) eRank x =
      eBorderRank (fun u v ↦ N₂ (u - v)) eRank x := by
  let b := Module.finBasis ℝ E
  let d₀ : E → E → ℝ := fun u v ↦ ‖b.equivFun (u - v)‖
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := seminorm_biLipschitz_finFun N₁ hN₁
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := seminorm_biLipschitz_finFun N₂ hN₂
  have eq₁ : eBorderRank d₀ eRank x = eBorderRank (fun u v ↦ N₁ (u - v)) eRank x :=
    eBorderRank_congr_equiv_dist d₀ (fun u v ↦ N₁ (u - v)) eRank hc₁ hC₁
      (fun u v ↦ (h₁ (u - v)).1) (fun u v ↦ (h₁ (u - v)).2) x
  have eq₂ : eBorderRank d₀ eRank x = eBorderRank (fun u v ↦ N₂ (u - v)) eRank x :=
    eBorderRank_congr_equiv_dist d₀ (fun u v ↦ N₂ (u - v)) eRank hc₂ hC₂
      (fun u v ↦ (h₂ (u - v)).1) (fun u v ↦ (h₂ (u - v)).2) x
  exact eq₁.symm.trans eq₂

/-- Positive scaling covariance of `Matrix.eApproxRank` in a normed space when `eRank` is
positive-homogeneous of degree `0`. -/
theorem eApproxRank_smul_of_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {eRank : E → ℕ∞} (hscale : ∀ (c : ℝ) (y : E), 0 < c → eRank (c • y) = eRank y)
    {c : ℝ} (hc : 0 < c) (ε : ℝ) (x : E) :
    eApproxRank dist eRank (c * ε) (c • x) = eApproxRank dist eRank ε x := by
  rw [eApproxRank_def, eApproxRank_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    have hy' : dist (c • y) (c • x) < c * ε := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
      exact (mul_lt_mul_iff_right₀ hc).mpr hy
    exact (iInf₂_le (c • y) hy').trans_eq (hscale c y hc)
  · refine le_iInf₂ fun z hz ↦ ?_
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
    have hz' : dist (c⁻¹ • z) x < ε := by
      have hx : x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc.ne' x).symm
      rw [hx, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_inv.le, ← dist_eq_norm]
      exact (inv_mul_lt_iff₀ hc).mpr hz
    exact (iInf₂_le (c⁻¹ • z) hz').trans_eq (hscale c⁻¹ z hc_inv)

/-- **Positive scaling invariance**: if `eRank` is invariant under positive scalar multiplication,
then `eBorderRank dist eRank (c • x) = eBorderRank dist eRank x` for every `c > 0`. -/
theorem eBorderRank_smul_of_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {eRank : E → ℕ∞} (hscale : ∀ (c : ℝ) (y : E), 0 < c → eRank (c • y) = eRank y)
    {c : ℝ} (hc : 0 < c) (x : E) :
    eBorderRank dist eRank (c • x) = eBorderRank dist eRank x := by
  rw [eBorderRank_def, eBorderRank_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ε ↦ le_iSup_of_le ⟨ε.1 / c, div_pos ε.2 hc⟩ ?_
    have h := eApproxRank_smul_of_pos hscale hc (ε.1 / c) x
    rw [mul_div_cancel₀ ε.1 hc.ne'] at h
    exact h.le
  · refine iSup_le fun ε ↦ le_iSup_of_le ⟨c * ε.1, mul_pos hc ε.2⟩ ?_
    exact (eApproxRank_smul_of_pos hscale hc ε.1 x).symm.le

/-- **Unit-sphere normalization invariance**: for `x ≠ 0` and positive-scale-invariant `eRank`,
`eBorderRank dist eRank ((‖x‖⁻¹ : ℝ) • x) = eBorderRank dist eRank x`. -/
theorem eBorderRank_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eRank : E → ℕ∞} (hscale : ∀ (c : ℝ) (y : E), 0 < c → eRank (c • y) = eRank y)
    {x : E} (hx : x ≠ 0) :
    eBorderRank dist eRank ((‖x‖⁻¹ : ℝ) • x) = eBorderRank dist eRank x :=
  eBorderRank_smul_of_pos hscale (inv_pos.mpr (norm_pos_iff.mpr hx)) x

end Invariance

/-! ### 3. Finite-dimensional Bolzano–Weierstrass and matrix/bipartite rank stability -/

section MatrixAndBipartiteRank

/-- **Finite-dimensional Bolzano–Weierstrass theorem**: every sequence in a closed bounded subset
`S` of a finite-dimensional real normed space admits a convergent subsequence whose limit lies in
`S`. -/
theorem exists_subseq_tendsto_of_isClosed_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S) {x : ℕ → E} (hx : ∀ n, x n ∈ S) :
    ∃ s ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 s) := by
  obtain ⟨s, hs_cl, φ, hφ, htend⟩ := tendsto_subseq_of_bounded hbdd hx
  exact ⟨s, hclosed.closure_eq ▸ hs_cl, φ, hφ, htend⟩

/-- Norm-bounded form of finite-dimensional Bolzano–Weierstrass on a closed subset `S`. -/
theorem exists_subseq_tendsto_of_isClosed_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hclosed : IsClosed S)
    {C : ℝ} {x : ℕ → E} (hx : ∀ n, x n ∈ S) (hnorm : ∀ n, ‖x n‖ ≤ C) :
    ∃ s ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 s) := by
  have hS_bdd : IsClosed (S ∩ Metric.closedBall 0 C) := hclosed.inter Metric.isClosed_closedBall
  have hbdd : Bornology.IsBounded (S ∩ Metric.closedBall 0 C) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hx' : ∀ n, x n ∈ S ∩ Metric.closedBall 0 C := fun n ↦ ⟨hx n, by simpa using hnorm n⟩
  obtain ⟨s, hs, φ, hφ, htend⟩ := exists_subseq_tendsto_of_isClosed_bounded hS_bdd hbdd hx'
  exact ⟨s, hs.1, φ, hφ, htend⟩

/-- Over any Hausdorff topological field `𝕜`, the locus `{A : Matrix m n 𝕜 | A.rank ≤ r}` of
matrices of rank at most `r` is closed, being cut out by the vanishing of all `(r + 1) × (r + 1)`
minor determinants. -/
theorem isClosed_matrix_rank_le {m n 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [Finite m] [Fintype n] (r : ℕ) :
    IsClosed {A : Matrix m n 𝕜 | A.rank ≤ r} := by
  have hset : {A : Matrix m n 𝕜 | A.rank ≤ r} =
      ⋂ (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n),
        {A : Matrix m n 𝕜 | (A.submatrix row col).det = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, rank_le_iff_forall_det_submatrix_eq_zero]
  rw [hset]
  refine isClosed_iInter fun row ↦ isClosed_iInter fun col ↦ ?_
  exact isClosed_eq (continuous_id.matrix_submatrix row col).matrix_det continuous_const

/-- Closedness of matrix rank sublevel sets `{A : Matrix m n 𝕜 | (A.rank : ℕ∞) ≤ r}` for
`r : ℕ∞`. -/
theorem isClosed_matrix_cast_rank_le {m n 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [Finite m] [Fintype n] (r : ℕ∞) :
    IsClosed {A : Matrix m n 𝕜 | (A.rank : ℕ∞) ≤ r} := by
  cases r with
  | top => simp
  | coe p =>
    simpa only [Nat.cast_le] using isClosed_matrix_rank_le (m := m) (n := n) (𝕜 := 𝕜) p

/-- Over any Hausdorff topological field `𝕜`, matrix rank `A ↦ (A.rank : ℕ∞)` is lower
semicontinuous. -/
theorem lowerSemicontinuous_matrix_rank {m n 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [Finite m] [Fintype n] :
    LowerSemicontinuous (fun A : Matrix m n 𝕜 ↦ (A.rank : ℕ∞)) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun r ↦
    isClosed_matrix_cast_rank_le (m := m) (n := n) (𝕜 := 𝕜) r

/-- **No matrix border-rank gap (general entrywise-dominating distance)**: for any distance
`d : Matrix m n 𝕜 → Matrix m n 𝕜 → ℝ` vanishing on the diagonal and dominating entrywise
differences up to a positive constant, `eBorderRank d (fun A ↦ (A.rank : ℕ∞)) A = A.rank`. -/
theorem matrix_eBorderRank_eq_rank_of_entrywise {m n 𝕜 : Type*} [NormedField 𝕜] [Finite m]
    [Fintype n] (d : Matrix m n 𝕜 → Matrix m n 𝕜 → ℝ)
    (hself : ∀ A : Matrix m n 𝕜, d A A = 0)
    (hdom : ∃ C > 0, ∀ (A B : Matrix m n 𝕜) (i : m) (j : n), dist (A i j) (B i j) ≤ C * d A B)
    (A : Matrix m n 𝕜) :
    eBorderRank d (fun B : Matrix m n 𝕜 ↦ (B.rank : ℕ∞)) A = (A.rank : ℕ∞) := by
  obtain ⟨C, hC, hle⟩ := hdom
  refine eBorderRank_eq_eRank_of_forall_isClosed d hself (fun B U hU ↦ ?_)
    (fun M : Matrix m n 𝕜 ↦ (M.rank : ℕ∞))
    (fun r ↦ by simpa only [Nat.cast_le] using isClosed_matrix_rank_le (m := m) (n := n) r) A
  have _ : Fintype m := Fintype.ofFinite m
  have hcont : Continuous (Matrix.of : (m → n → 𝕜) → Matrix m n 𝕜) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hpi : Matrix.of ⁻¹' U ∈ 𝓝 (Matrix.of.symm B) :=
    hcont.continuousAt.preimage_mem_nhds hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpi
  refine ⟨δ / C, div_pos hδ hC, fun M hM ↦ ?_⟩
  refine hball (a := Matrix.of.symm M) ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  rw [dist_pi_lt_iff hδ]
  intro j
  exact (hle M B i j).trans_lt ((lt_div_iff₀' hC).mp hM)

section ElementwiseMatrix
open scoped Matrix.Norms.Elementwise

/-- **No matrix border-rank gap (elementwise sup norm)**: over a normed field `𝕜`, the border rank
of `A : Matrix m n 𝕜` under the elementwise sup metric equals `A.rank`. -/
theorem matrix_eBorderRank_eq_rank {m n 𝕜 : Type*} [NormedField 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    eBorderRank dist (fun B : Matrix m n 𝕜 ↦ (B.rank : ℕ∞)) A = (A.rank : ℕ∞) :=
  matrix_eBorderRank_eq_rank_of_entrywise dist dist_self
    ⟨1, zero_lt_one, fun M N i j ↦ by
      rw [one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_apply_le_norm (M - N)⟩ A

end ElementwiseMatrix

section FrobeniusMatrix
open scoped Matrix.Norms.Frobenius

/-- **No matrix border-rank gap (Frobenius norm)**: over a normed field `𝕜`, the border rank of
`A : Matrix m n 𝕜` under the Frobenius metric equals `A.rank`. -/
theorem matrix_eBorderRank_frobenius_eq_rank {m n 𝕜 : Type*} [NormedField 𝕜] [Fintype m]
    [Fintype n] (A : Matrix m n 𝕜) :
    eBorderRank dist (fun B : Matrix m n 𝕜 ↦ (B.rank : ℕ∞)) A = (A.rank : ℕ∞) :=
  matrix_eBorderRank_eq_rank_of_entrywise dist dist_self
    ⟨1, zero_lt_one, fun M N i j ↦ by
      rw [one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_apply_le_frobenius_norm (M - N) i j⟩ A

end FrobeniusMatrix

/-- Canonical `R`-linear equivalence identifying order-`2` coordinate tensors
`((k : Fin 2) → Fin (n k)) → R` with `Fin (n 0) × Fin (n 1)` matrices over `R`. -/
def twoModeMatrixEquiv (R : Type*) [Semiring R] (n : Fin 2 → ℕ) :
    (((k : Fin 2) → Fin (n k)) → R) ≃ₗ[R] Matrix (Fin (n 0)) (Fin (n 1)) R where
  toFun A := Matrix.of fun i j ↦ A (Fin.cons i (Fin.cons j finZeroElim))
  invFun M idx := M (idx 0) (idx 1)
  left_inv A := funext fun idx ↦ congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional expansion of `Matrix.twoModeMatrixEquiv`. -/
theorem twoModeMatrixEquiv_def (R : Type*) [Semiring R] (n : Fin 2 → ℕ) :
    twoModeMatrixEquiv R n =
      { toFun := fun A ↦ Matrix.of fun i j ↦ A (Fin.cons i (Fin.cons j finZeroElim))
        invFun := fun M idx ↦ M (idx 0) (idx 1)
        left_inv := fun A ↦ funext fun idx ↦ congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
        right_inv := fun _ ↦ by ext; rfl
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl } := by rfl

/-- Entrywise evaluation of `Matrix.twoModeMatrixEquiv`. -/
@[simp, grind =] theorem twoModeMatrixEquiv_apply (R : Type*) [Semiring R] (n : Fin 2 → ℕ)
    (A : ((k : Fin 2) → Fin (n k)) → R) (i : Fin (n 0)) (j : Fin (n 1)) :
    twoModeMatrixEquiv R n A i j = A (Fin.cons i (Fin.cons j finZeroElim)) := by rfl

/-- Coordinate evaluation of `(Matrix.twoModeMatrixEquiv R n).symm`. -/
@[simp, grind =] theorem twoModeMatrixEquiv_symm_apply (R : Type*) [Semiring R] (n : Fin 2 → ℕ)
    (M : Matrix (Fin (n 0)) (Fin (n 1)) R) (idx : (k : Fin 2) → Fin (n k)) :
    (twoModeMatrixEquiv R n).symm M idx = M (idx 0) (idx 1) := by rfl

/-- `Matrix.twoModeMatrixEquiv` sends a rank-one `outerProd u` to `vecMulVec (u 0) (u 1)`. -/
@[simp, grind =] theorem twoModeMatrixEquiv_outerProd {R : Type*} [CommSemiring R] (n : Fin 2 → ℕ)
    (u : (k : Fin 2) → Fin (n k) → R) :
    twoModeMatrixEquiv R n (outerProd u) = vecMulVec (u 0) (u 1) := by
  ext i j
  simp [outerProd_apply, vecMulVec_apply, Fin.prod_univ_two]

/-- Over a field `K`, an order-`2` coordinate tensor admits a CP decomposition of length `r` if
and only if its associated matrix has rank at most `r`. -/
theorem isCPDecomp_twoMode_iff_rank_le {K : Type*} [Field K] {n : Fin 2 → ℕ}
    {A : ((k : Fin 2) → Fin (n k)) → K} {r : ℕ} :
    IsCPDecomp A r ↔ (twoModeMatrixEquiv K n A).rank ≤ r := by
  constructor
  · rintro ⟨c, u, rfl⟩
    have hmap : twoModeMatrixEquiv K n (∑ t : Fin r, c t • outerProd (u t)) =
        ∑ t : Fin r, c t • vecMulVec (u t 0) (u t 1) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, twoModeMatrixEquiv_outerProd]
    rw [hmap]
    exact rank_sum_smul_vecMulVec_le c (fun t ↦ u t 0) (fun t ↦ u t 1)
  · intro hrank
    obtain ⟨L, Rmat, hfac⟩ := (rank_le_iff_exists_eq_mul (twoModeMatrixEquiv K n A) r).mp hrank
    let u : Fin r → (k : Fin 2) → Fin (n k) → K := fun t k ↦
      match k with
      | ⟨0, _⟩ => fun i ↦ L i t
      | ⟨1, _⟩ => fun j ↦ Rmat t j
    refine ⟨fun _ ↦ 1, u, (twoModeMatrixEquiv K n).injective ?_⟩
    rw [hfac, map_sum]
    have hsum : ∑ t : Fin r, twoModeMatrixEquiv K n ((1 : K) • outerProd (u t)) =
        ∑ t : Fin r, vecMulVec (fun i ↦ L i t) (fun j ↦ Rmat t j) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [one_smul, twoModeMatrixEquiv_outerProd]; rfl
    rw [hsum]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Over a field `K`, the CP rank of an order-`2` coordinate tensor equals the matrix rank of
`twoModeMatrixEquiv K n A`. -/
theorem cpRank_bipartite_eq_matrixRank {K : Type*} [Field K] {n : Fin 2 → ℕ}
    (A : ((k : Fin 2) → Fin (n k)) → K) :
    cpRank A = (twoModeMatrixEquiv K n A).rank := by
  refine le_antisymm ?_ ?_
  · rw [cpRank_le_iff, isCPDecomp_twoMode_iff_rank_le]
  · exact (isCPDecomp_twoMode_iff_rank_le.mp (isCPDecomp_cpRank A))

/-- Over a field `K`, the extended CP rank of an order-`2` coordinate tensor equals the matrix
rank `(twoModeMatrixEquiv K n A).rank`. -/
theorem eCPRank_bipartite_eq_matrixRank {K : Type*} [Field K] {n : Fin 2 → ℕ}
    (A : ((k : Fin 2) → Fin (n k)) → K) :
    eCPRank A = ((twoModeMatrixEquiv K n A).rank : ℕ∞) := by
  rw [← coe_cpRank_eq_eCPRank, cpRank_bipartite_eq_matrixRank]

/-- **Bipartite tensor border rank stability**: over a normed field `𝕜`, the border rank of an
order-`2` coordinate tensor `A` under the coordinate sup metric equals its matrix rank. -/
theorem eBorderRank_bipartite_eq_rank {𝕜 : Type*} [NormedField 𝕜] {n : Fin 2 → ℕ}
    (A : ((k : Fin 2) → Fin (n k)) → 𝕜) :
    eBorderRank dist (eCPRank (d := 2) (n := n) (R := 𝕜)) A =
      ((twoModeMatrixEquiv 𝕜 n A).rank : ℕ∞) := by
  let e := twoModeMatrixEquiv 𝕜 n
  let dM : Matrix (Fin (n 0)) (Fin (n 1)) 𝕜 → Matrix (Fin (n 0)) (Fin (n 1)) 𝕜 → ℝ :=
    fun M N ↦ dist (e.symm M) (e.symm N)
  have he_rank : ∀ B : ((k : Fin 2) → Fin (n k)) → 𝕜,
      eCPRank B = ((e B).rank : ℕ∞) := fun B ↦ eCPRank_bipartite_eq_matrixRank B
  have htr : eBorderRank dist (eCPRank (d := 2) (n := n) (R := 𝕜)) A =
      eBorderRank dM (fun M ↦ (M.rank : ℕ∞)) (e A) := by
    simp only [eBorderRank_def, eApproxRank_def, he_rank]
    refine iSup_congr fun ε ↦ le_antisymm ?_ ?_
    · refine le_iInf₂ fun M hM ↦ ?_
      have hM' : dist (e.symm M) A < ε.1 := by simpa [dM, e.symm_apply_apply] using hM
      exact (iInf₂_le (e.symm M) hM').trans_eq (by rw [e.apply_symm_apply])
    · refine le_iInf₂ fun B hB ↦ ?_
      have hB' : dM (e B) (e A) < ε.1 := by simpa [dM, e.symm_apply_apply] using hB
      exact iInf₂_le (e B) hB'
  rw [htr]
  refine matrix_eBorderRank_eq_rank_of_entrywise dM (fun M ↦ dist_self _) ⟨1, zero_lt_one, ?_⟩ (e A)
  intro M N i j
  rw [one_mul]
  let idx : (k : Fin 2) → Fin (n k) := Fin.cons i (Fin.cons j finZeroElim)
  change dist (e.symm M idx) (e.symm N idx) ≤ dist (e.symm M) (e.symm N)
  exact dist_le_pi_dist (e.symm M) (e.symm N) idx

/-- For order-`2` coordinate tensors over a normed field, border rank coincides with CP rank. -/
theorem eBorderRank_bipartite_eq_eCPRank {𝕜 : Type*} [NormedField 𝕜] {n : Fin 2 → ℕ}
    (A : ((k : Fin 2) → Fin (n k)) → 𝕜) :
    eBorderRank dist (eCPRank (d := 2) (n := n) (R := 𝕜)) A = eCPRank A :=
  (eBorderRank_bipartite_eq_rank A).trans (eCPRank_bipartite_eq_matrixRank A).symm

/-- Real Frobenius-distance version of bipartite border rank stability: over `ℝ`, the border rank
of an order-`2` coordinate tensor with respect to `frobeniusNorm` equals its matrix rank. -/
theorem eBorderRank_bipartite_frobenius_eq_rank {n : Fin 2 → ℕ}
    (A : ((k : Fin 2) → Fin (n k)) → ℝ) :
    eBorderRank (fun X Y ↦ frobeniusNorm (X - Y)) (eCPRank (d := 2) (n := n) (R := ℝ)) A =
      ((twoModeMatrixEquiv ℝ n A).rank : ℕ∞) := by
  let e := twoModeMatrixEquiv ℝ n
  let dF : Matrix (Fin (n 0)) (Fin (n 1)) ℝ → Matrix (Fin (n 0)) (Fin (n 1)) ℝ → ℝ :=
    fun M N ↦ frobeniusNorm (e.symm M - e.symm N)
  have he_rank : ∀ B : ((k : Fin 2) → Fin (n k)) → ℝ,
      eCPRank B = ((e B).rank : ℕ∞) := fun B ↦ eCPRank_bipartite_eq_matrixRank B
  have htr : eBorderRank (fun X Y ↦ frobeniusNorm (X - Y))
      (eCPRank (d := 2) (n := n) (R := ℝ)) A =
      eBorderRank dF (fun M ↦ (M.rank : ℕ∞)) (e A) := by
    simp only [eBorderRank_def, eApproxRank_def, he_rank]
    refine iSup_congr fun ε ↦ le_antisymm ?_ ?_
    · refine le_iInf₂ fun M hM ↦ ?_
      have hM' : frobeniusNorm (e.symm M - A) < ε.1 := by
        simpa [dF, e.symm_apply_apply] using hM
      exact (iInf₂_le (e.symm M) hM').trans_eq (by rw [e.apply_symm_apply])
    · refine le_iInf₂ fun B hB ↦ ?_
      have hB' : dF (e B) (e A) < ε.1 := by simpa [dF, e.symm_apply_apply] using hB
      exact iInf₂_le (e B) hB'
  rw [htr]
  refine matrix_eBorderRank_eq_rank_of_entrywise dF (fun M ↦ by simp [dF])
    ⟨1, zero_lt_one, ?_⟩ (e A)
  intro M N i j
  rw [one_mul]
  let idx : (k : Fin 2) → Fin (n k) := Fin.cons i (Fin.cons j finZeroElim)
  have hcoord : dist (M i j) (N i j) = |(e.symm M - e.symm N) idx| := by
    dsimp only [e]
    simp [Real.dist_eq, idx]
  dsimp only [dF]
  rw [hcoord, frobeniusNorm_def, frobeniusInner_def]
  have hsq : ((e.symm M - e.symm N) idx) ^ 2 ≤
      ∑ θ : (k : Fin 2) → Fin (n k), (e.symm M - e.symm N) θ * (e.symm M - e.symm N) θ := by
    rw [sq]
    exact Finset.single_le_sum (f := fun θ ↦ (e.symm M - e.symm N) θ * (e.symm M - e.symm N) θ)
      (fun θ _ ↦ mul_self_nonneg _) (Finset.mem_univ idx)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- **Bipartition unfolding lower bound on border rank**: for any order `d` and any bipartition
`p : Fin d → Prop`, `(bipartitionUnfold p A).rank ≤ eBorderRank dist eCPRank A`. -/
theorem rank_bipartitionUnfold_le_eBorderRank {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*}
    [NormedField 𝕜] (p : Fin d → Prop) [DecidablePred p]
    (A : ((j : Fin d) → Fin (n j)) → 𝕜) :
    ((bipartitionUnfold p A).rank : ℕ∞) ≤
      eBorderRank dist (eCPRank (d := d) (n := n) (R := 𝕜)) A := by
  rcases eq_or_ne (eBorderRank dist (eCPRank (d := d) (n := n) (R := 𝕜)) A) ⊤ with htop | hne
  · rw [htop]; exact le_top
  set r := (eBorderRank dist (eCPRank (d := d) (n := n) (R := 𝕜)) A).toNat
  have hr : (r : ℕ∞) = eBorderRank dist (eCPRank (d := d) (n := n) (R := 𝕜)) A :=
    ENat.natCast_toNat hne
  rw [← hr, Nat.cast_le]
  let S : Set (((j : Fin d) → Fin (n j)) → 𝕜) :=
    {B | (bipartitionUnfold p B).rank ≤ r}
  have hcont : Continuous (bipartitionUnfold p (n := n) (R := 𝕜)) := by
    refine continuous_matrix fun i₁ i₂ ↦ ?_
    simp only [bipartitionUnfold_apply]
    exact continuous_apply (fun j : Fin d ↦ (if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩ : Fin (n j)))
  have hclosed : IsClosed S :=
    (isClosed_matrix_rank_le r).preimage hcont
  have hmem : A ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨B, hB_dist, hB_rank⟩ :=
      (eBorderRank_le_iff_forall_exists dist (eCPRank (d := d) (n := n) (R := 𝕜)) A r).mp
        hr.symm.le ε hε
    refine ⟨B, ?_, by simpa [dist_comm] using hB_dist⟩
    change (bipartitionUnfold p B).rank ≤ r
    have hcp : cpRank B ≤ r := by
      rw [← Nat.cast_le (α := ℕ∞), coe_cpRank_eq_eCPRank]
      exact hB_rank
    exact (rank_bipartitionUnfold_le_cpRank p B).trans hcp
  rwa [hclosed.closure_eq] at hmem

end MatrixAndBipartiteRank

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Concrete `2 × 2` equality witness: the bipartite border rank of `Matrix.idTensorFinTwo` equals
`2` (matching its CP rank and matrix rank). -/
theorem eBorderRank_idTensorFinTwo :
    eBorderRank dist (eCPRank (d := 2) (n := ![2, 2]) (R := ℝ)) idTensorFinTwo = 2 := by
  rw [eBorderRank_bipartite_eq_eCPRank, ← coe_cpRank_eq_eCPRank, cpRank_idTensorFinTwo]
  rfl

/-- Concrete gap witness: for the non-lower-semicontinuous rank function
`r x = if x = 0 then 2 else 1` on `ℝ`, the border rank at `0` is strictly less than `r 0`
(`1 < 2`). -/
theorem exists_eBorderRank_lt_eRank :
    ∃ (eRank : ℝ → ℕ∞) (x : ℝ), eBorderRank dist eRank x < eRank x := by
  let eRank : ℝ → ℕ∞ := fun y ↦ if y = 0 then 2 else 1
  refine ⟨eRank, 0, ?_⟩
  have hle : eBorderRank dist eRank 0 ≤ (1 : ℕ∞) := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, eBorderRank_le_iff_forall_exists]
    intro ε hε
    refine ⟨ε / 2, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · have hne : ε / 2 ≠ 0 := (half_pos hε).ne'
      simp [eRank, hne]
  exact hle.trans_lt (by simp [eRank])

end Witnesses

end Matrix
