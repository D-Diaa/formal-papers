/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.WellContained

/-!
# Located and Locally Totally Bounded Subsets of Metric Spaces

For a subset $S$ of a pseudometric space $(X, d)$, Bishop-style *locatedness* (`Metric.IsLocated`)
requires $S$ to be nonempty and the distance function $y \mapsto d(x, y)$ on $S$ to admit a real
greatest lower bound $\mathrm{dist}(x, S) \in \mathbb{R}$ for every $x \in X$. Whenever
`Metric.IsLocated S` holds, the nonemptiness guard for `Metric.infDist` is automatically
satisfied, so `Metric.IsLocated.isGLB_infDist` identifies this infimum with `Metric.infDist x S`,
yielding clean bridges to topological closure (`Metric.IsLocated.mem_closure_iff_infDist_zero`) and
to the metric complement `Metric.metricCompl` (`Metric.IsLocated.mem_metricCompl_iff_infDist_pos`).
Classically, conditional completeness of $\mathbb{R}$ equates locatedness with nonemptiness
(`Metric.isLocated_iff_nonempty`), while the empty set fails locatedness
(`Metric.not_isLocated_empty`, `Metric.not_isLocated_empty_real`).

A subset $S \subseteq X$ is *locally totally bounded* (`Metric.IsLocallyTotallyBounded`, in the
sense of Bishop--Bridges--Vîță) if every bounded subset $B \subseteq S$ is contained in a totally
bounded subset $K \subseteq S$. Classically this is equivalent to requiring every bounded subset
of $S$ to be totally bounded (`Metric.isLocallyTotallyBounded_iff_forall_isBounded_totallyBounded`),
and equivalently to requiring every intersection $S \cap \overline{B}(x, r)$ (or sufficiently large
$S \cap \overline{B}(x, R)$ with $R \ge r$) to be totally bounded. Every subset of a proper
pseudometric space---and in particular every subset of $\mathbb{R}$---is locally totally bounded
(`Metric.isLocallyTotallyBounded_of_properSpace`, `Metric.isLocallyTotallyBounded_real`), and every
nonempty locally totally bounded subset is located (`Metric.IsLocallyTotallyBounded.isLocated`).
Combining `Metric.totallyBounded_iff_exists_finset_approx` with completeness yields compactness and
well-containedness `Metric.IsWellContained` for closed bounded subsets of locally totally bounded
sets, while the closed unit ball in $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses that `Set.univ`
is not locally totally bounded in infinite-dimensional Hilbert sequence space
(`Metric.not_isLocallyTotallyBounded_univ_lp_two`).

All definitions and results in this module are verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.IsLocated`: Bishop-style locatedness of a subset `S : Set X` of a pseudometric space.
- `Metric.IsLocallyTotallyBounded`: local total boundedness of `S : Set X` (every bounded subset
  of `S` is contained in a totally bounded subset of `S`).

## Main results

- `Metric.IsLocated.nonempty`, `Metric.IsLocated.isGLB_infDist`,
  `Metric.isLocated_iff_nonempty`, `Metric.not_isLocated_empty`, `Metric.isLocated_singleton`,
  `Metric.IsLocated.mono`, `Metric.IsLocated.closure`,
  `Metric.IsLocated.mem_closure_iff_infDist_zero`,
  `Metric.IsLocated.mem_metricCompl_iff_infDist_pos`, `Metric.isLocated_Icc`,
  `Metric.isLocated_Ioo`, `Metric.not_isLocated_empty_real`:
  locatedness characterizations, infimal-distance and metric-complement bridges, and real-line
  interval and empty-set witnesses.
- `Metric.isLocallyTotallyBounded_iff_forall_isBounded_totallyBounded`,
  `Metric.IsLocallyTotallyBounded.totallyBounded_of_isBounded`,
  `Metric.IsLocallyTotallyBounded.inter_closedBall`,
  `Metric.isLocallyTotallyBounded_iff_forall_closedBall`,
  `Metric.isLocallyTotallyBounded_iff_exists_ge_closedBall`,
  `Metric.isLocallyTotallyBounded_of_totallyBounded`, `Metric.IsLocallyTotallyBounded.subset`,
  `Metric.IsLocallyTotallyBounded.union`, `Metric.IsLocallyTotallyBounded.closure`,
  `Metric.isLocallyTotallyBounded_closure_iff`:
  bounded-set and closed-ball characterizations and permanence laws for local total boundedness.
- `Metric.totallyBounded_iff_exists_finset_approx`,
  `Metric.IsLocallyTotallyBounded.exists_finset_approx_of_isBounded`:
  finite subset $\varepsilon$-approximation characterizations via
  `Metric.finite_approx_of_totallyBounded`.
- `Metric.isLocallyTotallyBounded_of_properSpace`, `Metric.IsLocallyTotallyBounded.isLocated`,
  `Metric.IsLocallyTotallyBounded.isCompact_of_isClosed_of_isBounded`,
  `Metric.IsLocallyTotallyBounded.isWellContained_of_isClosed_of_isBounded`:
  proper-space and complete-space bridges to compactness, locatedness, and `Metric.IsWellContained`.
- `Metric.IsLocallyTotallyBounded.inter_Icc`, `Metric.isLocallyTotallyBounded_real_iff_Icc`,
  `Metric.isLocallyTotallyBounded_real`, `Metric.not_totallyBounded_closedBall_zero_one_lp_two`,
  `Metric.not_isLocallyTotallyBounded_univ_lp_two`:
  real-line closed-interval characterizations and infinite-dimensional Hilbert sharpness witness in
  $\ell^2(\mathbb{N}, \mathbb{R})$.

## References

- E. Bishop and D. Bridges, *Constructive Analysis*, Springer, 1985,
  `doi:10.1007/978-3-642-61667-9`.
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer, 1993,
  `doi:10.1007/978-94-015-8149-3`.

## Tags

located set, locally totally bounded, metric complement, infimal distance, well-contained
-/

public section

open Bornology Set

namespace Metric

/-! ### Located Subsets of Pseudometric Spaces -/

section Located

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S` of a pseudometric space `X` is *located* if it is nonempty and for every point
`x : X`, the image set `{dist x y | y ∈ S}` admits a greatest lower bound in `ℝ`. -/
def IsLocated (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((fun y : X ↦ dist x y) '' S) d

/-- Equational unfolding of `Metric.IsLocated`. -/
theorem isLocated_def (S : Set X) :
    IsLocated S ↔ S.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((fun y : X ↦ dist x y) '' S) d :=
  Iff.rfl

/-- Characterization of `Metric.IsLocated` by nonemptiness and existence of distance infima. -/
theorem isLocated_iff {S : Set X} :
    IsLocated S ↔ S.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((fun y : X ↦ dist x y) '' S) d :=
  Iff.rfl

/-- A located subset of a pseudometric space is nonempty. -/
theorem IsLocated.nonempty {S : Set X} (hS : IsLocated S) : S.Nonempty :=
  hS.1

/-- For any located subset `S` and any point `x : X`, `Metric.infDist x S` is the greatest lower
bound of `{dist x y | y ∈ S}`. -/
theorem IsLocated.isGLB_infDist {S : Set X} (hS : IsLocated S) (x : X) :
    IsGLB ((fun y : X ↦ dist x y) '' S) (infDist x S) :=
  Metric.isGLB_infDist hS.nonempty

/-- In classical pseudometric spaces, a subset `S` is located if and only if it is nonempty. -/
theorem isLocated_iff_nonempty {S : Set X} : IsLocated S ↔ S.Nonempty :=
  ⟨IsLocated.nonempty, fun hne ↦ ⟨hne, fun x ↦ ⟨infDist x S, Metric.isGLB_infDist hne⟩⟩⟩

/-- The empty subset of a pseudometric space is not located. -/
theorem not_isLocated_empty : ¬ IsLocated (∅ : Set X) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Every singleton `{x}` in a pseudometric space is located. -/
theorem isLocated_singleton (x : X) : IsLocated ({x} : Set X) :=
  ⟨singleton_nonempty x, fun z ↦ ⟨dist z x, by simpa only [image_singleton] using isGLB_singleton⟩⟩

/-- Every superset of a located subset in a classical pseudometric space is located. -/
theorem IsLocated.mono {S T : Set X} (hS : IsLocated S) (hST : S ⊆ T) : IsLocated T :=
  isLocated_iff_nonempty.mpr (hS.nonempty.mono hST)

/-- The topological closure of a located subset is located. -/
theorem IsLocated.closure {S : Set X} (hS : IsLocated S) : IsLocated (closure S) :=
  hS.mono subset_closure

/-- For a located subset `S`, a point lies in `closure S` if and only if `infDist x S = 0`. -/
theorem IsLocated.mem_closure_iff_infDist_zero {S : Set X} (hS : IsLocated S) {x : X} :
    x ∈ _root_.closure S ↔ infDist x S = 0 :=
  Metric.mem_closure_iff_infDist_zero hS.nonempty

/-- For a located subset `S`, a point lies in the metric complement `metricCompl S` if and only if
`0 < infDist x S`. -/
theorem IsLocated.mem_metricCompl_iff_infDist_pos {S : Set X} (hS : IsLocated S) {x : X} :
    x ∈ metricCompl S ↔ 0 < infDist x S :=
  Metric.mem_metricCompl_iff_infDist_pos hS.nonempty

end Located

section LocatedReal

/-- Every nonempty closed bounded interval `Icc a b` (`a ≤ b`) in `ℝ` is located. -/
theorem isLocated_Icc {a b : ℝ} (hab : a ≤ b) : IsLocated (Icc a b) :=
  isLocated_iff_nonempty.mpr (nonempty_Icc.mpr hab)

/-- Every nonempty open bounded interval `Ioo a b` (`a < b`) in `ℝ` is located. -/
theorem isLocated_Ioo {a b : ℝ} (hab : a < b) : IsLocated (Ioo a b) :=
  isLocated_iff_nonempty.mpr (nonempty_Ioo.mpr hab)

/-- Negative witness on `ℝ`: the empty subset `∅ : Set ℝ` is not located. -/
theorem not_isLocated_empty_real : ¬ IsLocated (∅ : Set ℝ) :=
  not_isLocated_empty

end LocatedReal

/-! ### Locally Totally Bounded Subsets and Finite Approximations -/

section LocallyTotallyBounded

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S` of a pseudometric space `X` is *locally totally bounded* if every bounded subset
`B ⊆ S` is contained in a totally bounded subset `K ⊆ S`. -/
def IsLocallyTotallyBounded (S : Set X) : Prop :=
  ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
    ∃ K : Set X, B ⊆ K ∧ K ⊆ S ∧ TotallyBounded K

/-- Equational unfolding of `Metric.IsLocallyTotallyBounded`. -/
theorem isLocallyTotallyBounded_def (S : Set X) :
    IsLocallyTotallyBounded S ↔
      ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
        ∃ K : Set X, B ⊆ K ∧ K ⊆ S ∧ TotallyBounded K :=
  Iff.rfl

/-- Characterization of `Metric.IsLocallyTotallyBounded` by totally bounded supersets inside `S` for
every bounded subset of `S`. -/
theorem isLocallyTotallyBounded_iff {S : Set X} :
    IsLocallyTotallyBounded S ↔
      ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
        ∃ K : Set X, B ⊆ K ∧ K ⊆ S ∧ TotallyBounded K :=
  Iff.rfl

/-- A subset `S` is locally totally bounded if and only if every bounded subset of `S` is itself
totally bounded. -/
theorem isLocallyTotallyBounded_iff_forall_isBounded_totallyBounded {S : Set X} :
    IsLocallyTotallyBounded S ↔ ∀ B : Set X, B ⊆ S → Bornology.IsBounded B → TotallyBounded B :=
  ⟨fun hS B hBS hB ↦ let ⟨_, hBK, _, hK⟩ := hS B hBS hB; hK.subset hBK,
    fun h B hBS hB ↦ ⟨B, Subset.rfl, hBS, h B hBS hB⟩⟩

/-- Every bounded subset of a locally totally bounded set is totally bounded. -/
theorem IsLocallyTotallyBounded.totallyBounded_of_isBounded {S B : Set X}
    (hS : IsLocallyTotallyBounded S) (hBS : B ⊆ S) (hB : Bornology.IsBounded B) :
    TotallyBounded B :=
  isLocallyTotallyBounded_iff_forall_isBounded_totallyBounded.mp hS B hBS hB

/-- If `S` is locally totally bounded, then `S ∩ closedBall x r` is totally bounded for every
center `x : X` and radius `r : ℝ`. -/
theorem IsLocallyTotallyBounded.inter_closedBall {S : Set X} (hS : IsLocallyTotallyBounded S)
    (x : X) (r : ℝ) : TotallyBounded (S ∩ closedBall x r) :=
  hS.totallyBounded_of_isBounded inter_subset_left (isBounded_closedBall.subset inter_subset_right)

/-- A subset `S` is locally totally bounded if and only if `S ∩ closedBall x r` is totally bounded
for all `x : X` and `r : ℝ`. -/
theorem isLocallyTotallyBounded_iff_forall_closedBall {S : Set X} :
    IsLocallyTotallyBounded S ↔ ∀ (x : X) (r : ℝ), TotallyBounded (S ∩ closedBall x r) := by
  refine ⟨fun hS x r ↦ hS.inter_closedBall x r, fun h B hBS hB ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact ⟨∅, Subset.rfl, empty_subset S, totallyBounded_empty⟩
  · obtain ⟨r, hr⟩ := hB.subset_closedBall x
    exact ⟨S ∩ closedBall x r, subset_inter hBS hr, inter_subset_left, h x r⟩

/-- A subset `S` is locally totally bounded if and only if for every `x : X` and `r : ℝ` there
exists `R ≥ r` such that `S ∩ closedBall x R` is totally bounded. -/
theorem isLocallyTotallyBounded_iff_exists_ge_closedBall {S : Set X} :
    IsLocallyTotallyBounded S ↔
      ∀ (x : X) (r : ℝ), ∃ R ≥ r, TotallyBounded (S ∩ closedBall x R) := by
  refine ⟨fun hS x r ↦ ⟨r, le_rfl, hS.inter_closedBall x r⟩, fun h ↦ ?_⟩
  rw [isLocallyTotallyBounded_iff_forall_closedBall]
  intro x r
  obtain ⟨R, hR, htb⟩ := h x r
  exact htb.subset (inter_subset_inter_right S (closedBall_subset_closedBall hR))

/-- Every totally bounded subset of a pseudometric space is locally totally bounded. -/
theorem isLocallyTotallyBounded_of_totallyBounded {S : Set X} (hS : TotallyBounded S) :
    IsLocallyTotallyBounded S :=
  fun _ hBS _ ↦ ⟨S, hBS, Subset.rfl, hS⟩

/-- The empty subset of a pseudometric space is locally totally bounded. -/
theorem isLocallyTotallyBounded_empty : IsLocallyTotallyBounded (∅ : Set X) :=
  isLocallyTotallyBounded_of_totallyBounded totallyBounded_empty

/-- Every singleton `{x}` in a pseudometric space is locally totally bounded. -/
theorem isLocallyTotallyBounded_singleton (x : X) : IsLocallyTotallyBounded ({x} : Set X) :=
  isLocallyTotallyBounded_of_totallyBounded isCompact_singleton.totallyBounded

/-- Any subset of a locally totally bounded set is locally totally bounded. -/
theorem IsLocallyTotallyBounded.subset {S T : Set X} (hT : IsLocallyTotallyBounded T)
    (hST : S ⊆ T) : IsLocallyTotallyBounded S :=
  isLocallyTotallyBounded_iff_forall_isBounded_totallyBounded.mpr
    fun _ hBS hB ↦ hT.totallyBounded_of_isBounded (hBS.trans hST) hB

/-- The union of two locally totally bounded subsets is locally totally bounded. -/
theorem IsLocallyTotallyBounded.union {S T : Set X} (hS : IsLocallyTotallyBounded S)
    (hT : IsLocallyTotallyBounded T) : IsLocallyTotallyBounded (S ∪ T) := by
  rw [isLocallyTotallyBounded_iff_forall_closedBall]
  intro x r
  rw [union_inter_distrib_right]
  exact (hS.inter_closedBall x r).union (hT.inter_closedBall x r)

/-- The topological closure of a locally totally bounded subset is locally totally bounded. -/
theorem IsLocallyTotallyBounded.closure {S : Set X} (hS : IsLocallyTotallyBounded S) :
    IsLocallyTotallyBounded (closure S) := by
  rw [isLocallyTotallyBounded_iff_forall_closedBall]
  intro x r
  refine (hS.inter_closedBall x (r + 1)).closure.subset fun z ⟨hz_cl, hz_ball⟩ ↦ ?_
  rw [Metric.mem_closure_iff] at hz_cl ⊢
  intro ε hε
  obtain ⟨y, hyS, hzy⟩ := hz_cl (min ε 1) (lt_min hε zero_lt_one)
  refine ⟨y, ⟨hyS, mem_closedBall.mpr ?_⟩, hzy.trans_le (min_le_left _ _)⟩
  have hy_lt : dist z y < 1 := hzy.trans_le (min_le_right _ _)
  linarith [dist_triangle y z x, dist_comm y z ▸ hy_lt, mem_closedBall.mp hz_ball]

/-- A subset of a pseudometric space is locally totally bounded if and only if its closure is
locally totally bounded. -/
theorem isLocallyTotallyBounded_closure_iff {S : Set X} :
    IsLocallyTotallyBounded (closure S) ↔ IsLocallyTotallyBounded S :=
  ⟨fun h ↦ h.subset subset_closure, IsLocallyTotallyBounded.closure⟩

/-- Finite subset $\varepsilon$-approximation characterization of total boundedness: a subset `S`
is totally bounded if and only if for every `ε > 0` there is a finite subset `F ⊆ S` whose
open `ε`-balls cover `S`. -/
theorem totallyBounded_iff_exists_finset_approx {S : Set X} :
    TotallyBounded S ↔
      ∀ ε > 0, ∃ F : Finset X, (F : Set X) ⊆ S ∧ ∀ z ∈ S, ∃ ξ ∈ F, dist z ξ < ε := by
  constructor
  · intro hS ε hε
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded hS ε hε
    refine ⟨ht_fin.toFinset, by simpa only [ht_fin.coe_toFinset] using ht_sub, fun z hz ↦ ?_⟩
    obtain ⟨ξ, hξt, hξz⟩ := mem_iUnion₂.mp (ht_cov hz)
    exact ⟨ξ, ht_fin.mem_toFinset.mpr hξt, mem_ball.mp hξz⟩
  · intro h
    refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    obtain ⟨F, _, hF⟩ := h ε hε
    refine ⟨(F : Set X), F.finite_toSet, fun z hz ↦ ?_⟩
    obtain ⟨ξ, hξF, hdist⟩ := hF z hz
    exact mem_iUnion₂.mpr ⟨ξ, hξF, mem_ball.mpr hdist⟩

/-- Every bounded subset `B` of a locally totally bounded set `S` admits a finite `ε`-approximating
subset `F ⊆ B` for every `ε > 0`. -/
theorem IsLocallyTotallyBounded.exists_finset_approx_of_isBounded {S B : Set X}
    (hS : IsLocallyTotallyBounded S) (hBS : B ⊆ S) (hB : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, (F : Set X) ⊆ B ∧ ∀ z ∈ B, ∃ ξ ∈ F, dist z ξ < ε :=
  totallyBounded_iff_exists_finset_approx.mp (hS.totallyBounded_of_isBounded hBS hB) ε hε

/-- In a proper pseudometric space, every subset is locally totally bounded. -/
theorem isLocallyTotallyBounded_of_properSpace [ProperSpace X] (S : Set X) :
    IsLocallyTotallyBounded S := by
  rw [isLocallyTotallyBounded_iff_forall_closedBall]
  intro x r
  exact (isCompact_closedBall x r).totallyBounded.subset inter_subset_right

/-- Every nonempty locally totally bounded subset of a pseudometric space is located. -/
theorem IsLocallyTotallyBounded.isLocated {S : Set X} (hS : IsLocallyTotallyBounded S)
    (hne : S.Nonempty) : IsLocated S := by
  refine ⟨hne, fun x ↦ ?_⟩
  -- Step 1: Approximate `T := S ∩ closedBall x (dist y₀ x)` by finite `1/(n+1)`-nets `F n`.
  obtain ⟨y₀, hy₀⟩ := hne
  let T : Set X := S ∩ closedBall x (dist y₀ x)
  have hT_tb : TotallyBounded T := hS.inter_closedBall x (dist y₀ x)
  have hy₀T : y₀ ∈ T := ⟨hy₀, mem_closedBall.mpr le_rfl⟩
  have happrox : ∀ n : ℕ, ∃ F : Finset X,
      (F : Set X) ⊆ T ∧ ∀ z ∈ T, ∃ ξ ∈ F, dist z ξ < (1 : ℝ) / (n + 1) :=
    fun n ↦ totallyBounded_iff_exists_finset_approx.mp hT_tb (1 / (n + 1)) (by positivity)
  choose F hFT hF_cov using happrox
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := fun n ↦
    let ⟨ξ, hξ, _⟩ := hF_cov n y₀ hy₀T
    ⟨ξ, hξ⟩
  let a : ℕ → ℝ := fun n ↦ (F n).inf' (hF_ne n) (fun ξ ↦ dist x ξ)
  have ha_le : ∀ (n : ℕ) {z : X}, z ∈ T → a n ≤ dist x z + (1 : ℝ) / (n + 1) := by
    intro n z hzT
    obtain ⟨ξ, hξF, hzξ⟩ := hF_cov n z hzT
    have h1 : a n ≤ dist x ξ := Finset.inf'_le (fun u ↦ dist x u) hξF
    linarith [dist_triangle x z ξ, dist_comm z ξ ▸ hzξ]
  have ha_mem : ∀ n : ℕ, ∃ ξ ∈ T, a n = dist x ξ := fun n ↦
    let ⟨ξ, hξF, hξ_eq⟩ := Finset.exists_mem_eq_inf' (hF_ne n) (fun u ↦ dist x u)
    ⟨ξ, hFT n hξF, hξ_eq⟩
  -- Step 2: Show the minimal-distance sequence `a` is Cauchy and extract its limit `L`.
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    have h1_lt : ∀ {k : ℕ}, N ≤ k → (1 : ℝ) / (k + 1 : ℝ) < ε / 2 := fun {k} hk ↦
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨ξm, hξmT, hm_eq⟩ := ha_mem m
    obtain ⟨ξn, hξnT, hn_eq⟩ := ha_mem n
    have hm_le : a n ≤ a m + 1 / (n + 1 : ℝ) := hm_eq ▸ ha_le n hξmT
    have hn_le : a m ≤ a n + 1 / (m + 1 : ℝ) := hn_eq ▸ ha_le m hξnT
    have h1m := h1_lt hm
    have h1n := h1_lt hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 3: Verify `L` is the greatest lower bound of `{dist x y | y ∈ S}`.
  have hL_le : ∀ z ∈ T, L ≤ dist x z := fun z hzT ↦ by
    have htend : Filter.Tendsto (fun n : ℕ ↦ dist x z + (1 : ℝ) / (n + 1))
        Filter.atTop (nhds (dist x z)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := dist x z)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto hL htend (Filter.Eventually.of_forall fun n ↦ ha_le n hzT)
  refine ⟨L, ?_, ?_⟩
  · rintro _ ⟨y, hyS, rfl⟩
    dsimp only
    by_cases hy : dist y x ≤ dist y₀ x
    · exact hL_le y ⟨hyS, mem_closedBall.mpr hy⟩
    · have hlt : dist y₀ x < dist y x := lt_of_not_ge hy
      exact (hL_le y₀ hy₀T).trans (by rw [dist_comm x y₀, dist_comm x y]; exact hlt.le)
  · intro b hb
    refine ge_of_tendsto' hL fun n ↦ ?_
    obtain ⟨ξ, hξT, hξ_eq⟩ := ha_mem n
    exact hξ_eq ▸ hb ⟨ξ, hξT.1, rfl⟩

/-- In a complete pseudometric space, every closed bounded subset of a locally totally bounded set
is compact. -/
theorem IsLocallyTotallyBounded.isCompact_of_isClosed_of_isBounded [CompleteSpace X]
    {S K : Set X} (hS : IsLocallyTotallyBounded S) (hKS : K ⊆ S) (hKc : IsClosed K)
    (hKb : Bornology.IsBounded K) : IsCompact K :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hS.totallyBounded_of_isBounded hKS hKb, hKc.isComplete⟩

/-- In a complete pseudometric space, every closed bounded subset `K` of a locally totally bounded
set `S` whose points lie in `interior U` is well contained in `U`. -/
theorem IsLocallyTotallyBounded.isWellContained_of_isClosed_of_isBounded [CompleteSpace X]
    {S K U : Set X} (hS : IsLocallyTotallyBounded S) (hKS : K ⊆ S) (hKc : IsClosed K)
    (hKb : Bornology.IsBounded K) (hKU : K ⊆ interior U) : IsWellContained K U :=
  (hS.isCompact_of_isClosed_of_isBounded hKS hKc hKb).isWellContained_iff_subset_interior.mpr hKU

end LocallyTotallyBounded

/-! ### Real-Line Characterizations and Infinite-Dimensional Sharpness Witness -/

section LocallyTotallyBoundedReal

/-- For any locally totally bounded subset `S ⊆ ℝ` and any `a, b : ℝ`, the intersection
`S ∩ Icc a b` is totally bounded. -/
theorem IsLocallyTotallyBounded.inter_Icc {S : Set ℝ} (hS : IsLocallyTotallyBounded S)
    (a b : ℝ) : TotallyBounded (S ∩ Icc a b) :=
  hS.totallyBounded_of_isBounded inter_subset_left
    ((Metric.isBounded_Icc a b).subset inter_subset_right)

/-- Real-line closed-interval characterization of `Metric.IsLocallyTotallyBounded`: a subset
`S ⊆ ℝ` is locally totally bounded if and only if for every `a, r : ℝ` there exists `R ≥ r` such
that `S ∩ Icc (a - R) (a + R)` is totally bounded. -/
theorem isLocallyTotallyBounded_real_iff_Icc {S : Set ℝ} :
    IsLocallyTotallyBounded S ↔
      ∀ (a r : ℝ), ∃ R ≥ r, TotallyBounded (S ∩ Set.Icc (a - R) (a + R)) := by
  simpa only [← Real.closedBall_eq_Icc] using
    (isLocallyTotallyBounded_iff_exists_ge_closedBall (S := S))

/-- Every subset of `ℝ` is locally totally bounded. -/
theorem isLocallyTotallyBounded_real (S : Set ℝ) : IsLocallyTotallyBounded S :=
  isLocallyTotallyBounded_of_properSpace S

end LocallyTotallyBoundedReal

section SharpnessWitnesses

/-- In the Hilbert sequence space `ℓ²(ℕ, ℝ)`, the closed unit ball `closedBall 0 1` is not totally
bounded. -/
theorem not_totallyBounded_closedBall_zero_one_lp_two :
    ¬ TotallyBounded (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := fun htb ↦
  not_isCompact_closedBall_zero_one_lp_two
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closedBall.isComplete⟩)

/-- Infinite-dimensional sharpness witness: `Set.univ` in `ℓ²(ℕ, ℝ)` is not locally totally
bounded. -/
theorem not_isLocallyTotallyBounded_univ_lp_two :
    ¬ IsLocallyTotallyBounded (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hltb
  have htb : TotallyBounded (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
    simpa only [univ_inter] using hltb.inter_closedBall 0 1
  exact not_totallyBounded_closedBall_zero_one_lp_two htb

end SharpnessWitnesses

end Metric
