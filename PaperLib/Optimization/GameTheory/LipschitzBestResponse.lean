module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.GameTheory.ConcaveGame
import PaperLib.Optimization.GameTheory.Kakutani
import PaperLib.Topology.MetricSpace.LipschitzPartition
import Mathlib.Analysis.Convex.Combination

/-!
# Lipschitz Approximate Best-Response Selections in Quasiconcave Games

This module establishes quantitative existence of globally Lipschitz $\varepsilon$-approximate
best-response selections for continuous quasiconcave games on compact strategy sets in
finite-dimensional real normed spaces, using standard Lean axioms:

1. **Approximate best-response correspondences** (`GameTheory.epsBestResponseSetOn`): for a
   strategic-form game on feasible strategy sets `S : ∀ i, Set (X i)` with payoffs
   `u : ι → (∀ j, X j) → β` and tolerance `ε`, `epsBestResponseSetOn S u ε i x` collects all
   feasible replies `y ∈ S i` within `ε` of the supremum payoff against profile `x`. At `ε = 0` it
   coincides with `IsBestResponseOn`, simultaneous membership characterizes
   `IsEpsNashEquilibriumOn`, and quasiconcavity in player `i`'s own strategy yields convexity
   (`GameTheory.convex_epsBestResponseSetOn`).
2. **Lipschitz $\varepsilon$-best-response selections**
   (`GameTheory.exists_lipschitz_epsBestResponseOn`): for finite `ι`, finite-dimensional real
   normed strategy spaces `E : ι → Type*`, nonempty compact strategy sets `S`, and player `i`
   whose payoff is `L`-Lipschitz on the $\ell^2$ product `PiLp 2 E` and quasiconcave in player
   `i`'s action, there exists a map `g : (∀ j, E j) → E i` valued in `S i` that selects an
   $\varepsilon$-best response at every feasible profile and is globally Lipschitz on `PiLp 2 E`
   with explicit constant `12 * 4 ^ (2 * m + 2) * diam (S i) * L / ε`, where
   `m = Module.finrank ℝ (PiLp 2 E)`.
3. **Unit-cube and multi-player family specializations**
   (`GameTheory.exists_lipschitz_epsBestResponseOn_pi_unitCube`,
   `GameTheory.exists_forall_lipschitz_epsBestResponseOn`): explicit diameter-free bounds
   involving `Real.sqrt (d i)` when `S i` lies in the unit cube `[0, 1]^{d i}` inside
   `EuclideanSpace ℝ (Fin (d i))`, together with simultaneous multi-player selections with uniform
   coordinatewise and joint $\ell^2$ Lipschitz bounds.
4. **Non-vacuity and sharpness** (`GameTheory.exists_nontrivial_lipschitz_epsBestResponseOn`,
   `GameTheory.not_uniform_lipschitz_epsBestResponse_without_diam`): a concrete nontrivial
   two-player quadratic game on `[0, 1]²` realizing all theorem hypotheses, and a family of
   two-player games on `[0, R] × [-1, 1]` with uniformly `2`-Lipschitz concave payoffs proving
   that no uniform Lipschitz bound independent of `Metric.diam (S i)` exists.

## Main declarations

- `GameTheory.epsBestResponseSetOn`, `GameTheory.epsBestResponseSetOn_def`,
  `GameTheory.mem_epsBestResponseSetOn_iff`, `GameTheory.epsBestResponseSetOn_subset`,
  `GameTheory.epsBestResponseSetOn_mono`,
  `GameTheory.epsBestResponseSetOn_zero_eq_setOf_isBestResponseOn`,
  `GameTheory.isEpsNashEquilibriumOn_iff_forall_mem_epsBestResponseSetOn`,
  `GameTheory.convex_epsBestResponseSetOn`: $\varepsilon$-best-response correspondence, bridge to
  `IsBestResponseOn` and `IsEpsNashEquilibriumOn`, and convexity under quasiconcavity.
- `GameTheory.exists_lipschitz_epsBestResponseOn`: quantitative single-player Lipschitz
  $\varepsilon$-best-response selection theorem on compact strategy sets in `PiLp 2 E`.
- `GameTheory.exists_lipschitz_epsBestResponseOn_pi_unitCube`: specialization to subsets of the
  Euclidean unit cube `[0, 1]^{d i}`.
- `GameTheory.exists_forall_lipschitz_epsBestResponseOn`: simultaneous multi-player Lipschitz
  $\varepsilon$-best-response family with uniform coordinatewise and joint $\ell^2$ Lipschitz
  bounds.
- `GameTheory.exists_nontrivial_lipschitz_epsBestResponseOn`,
  `GameTheory.not_uniform_lipschitz_epsBestResponse_without_diam`: nontrivial realization and
  sharpness showing necessity of the `Metric.diam (S i)` factor.
-/

public section

namespace GameTheory

section EpsBestResponseSet

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- The set of constrained $\varepsilon$-best responses for player `i` against profile `x` on
feasible strategy sets `S`: all `y ∈ S i` such that no unilateral deviation `z ∈ S i` improves
player `i`'s payoff by more than `ε`. -/
def epsBestResponseSetOn [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (i : ι) (x : ∀ j, X j) : Set (X i) :=
  {y ∈ S i | ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y) + ε}

/-- Definitional equality for `GameTheory.epsBestResponseSetOn`. -/
theorem epsBestResponseSetOn_def [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (i : ι) (x : ∀ j, X j) :
    epsBestResponseSetOn S u ε i x =
      {y ∈ S i | ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y) + ε} := by
  rfl

/-- Membership characterization for `GameTheory.epsBestResponseSetOn`. -/
theorem mem_epsBestResponseSetOn_iff [DecidableEq ι] [Add β] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {ε : β} {i : ι} {x : ∀ j, X j} {y : X i} :
    y ∈ epsBestResponseSetOn S u ε i x ↔
      y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y) + ε :=
  Iff.rfl

/-- Every $\varepsilon$-best response for player `i` lies in the feasible set `S i`. -/
theorem epsBestResponseSetOn_subset [DecidableEq ι] [Add β] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {ε : β} {i : ι} {x : ∀ j, X j} :
    epsBestResponseSetOn S u ε i x ⊆ S i :=
  fun _ hy ↦ hy.1

/-- Monotonicity of `GameTheory.epsBestResponseSetOn` in the tolerance `ε`. -/
theorem epsBestResponseSetOn_mono [DecidableEq ι] [Add β] [Preorder β] [AddLeftMono β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {ε₁ ε₂ : β} {i : ι} {x : ∀ j, X j}
    (hε : ε₁ ≤ ε₂) :
    epsBestResponseSetOn S u ε₁ i x ⊆ epsBestResponseSetOn S u ε₂ i x :=
  fun _ hy ↦ ⟨hy.1, fun z hz ↦ (hy.2 z hz).trans (add_le_add_right hε _)⟩

/-- At tolerance `0`, `GameTheory.epsBestResponseSetOn` coincides with the set of exact
constrained best responses `GameTheory.IsBestResponseOn`. -/
theorem epsBestResponseSetOn_zero_eq_setOf_isBestResponseOn [DecidableEq ι] [AddZeroClass β]
    [Preorder β] (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) :
    epsBestResponseSetOn S u 0 i x = {y : X i | IsBestResponseOn S u i x y} := by
  ext y
  simp only [mem_epsBestResponseSetOn_iff, add_zero, Set.mem_ofPred_eq, isBestResponseOn_iff]

/-- A strategy profile `x` is a constrained $\varepsilon$-Nash equilibrium on `S` if and only if
each player's coordinate `x i` belongs to `epsBestResponseSetOn S u ε i x`. -/
theorem isEpsNashEquilibriumOn_iff_forall_mem_epsBestResponseSetOn [DecidableEq ι] [Add β]
    [Preorder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {ε : β} {x : ∀ j, X j} :
    IsEpsNashEquilibriumOn S u ε x ↔ ∀ i, x i ∈ epsBestResponseSetOn S u ε i x := by
  simp only [isEpsNashEquilibriumOn_iff, mem_epsBestResponseSetOn_iff, Function.update_eq_self,
    forall_and]

/-- Convexity of the $\varepsilon$-best-response set when player `i`'s unilateral payoff is
quasiconcave on `S i`. -/
theorem convex_epsBestResponseSetOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {i : ι} [AddCommMonoid (X i)] [SMul ℝ (X i)]
    {x : ∀ j, X j} (hqc : QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    Convex ℝ (epsBestResponseSetOn S u ε i x) := by
  have heq : epsBestResponseSetOn S u ε i x =
      S i ∩ ⋂ z ∈ S i,
        {y ∈ S i | u i (Function.update x i z) - ε ≤ u i (Function.update x i y)} := by
    ext y
    simp only [mem_epsBestResponseSetOn_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, fun z hz ↦ ⟨hy, sub_le_iff_le_add.mpr (h z hz)⟩⟩,
      fun ⟨hy, h⟩ ↦ ⟨hy, fun z hz ↦ sub_le_iff_le_add.mp (h z hz).2⟩⟩
  rw [heq]
  exact hqc.convex.inter (convex_iInter₂ fun z _ ↦ hqc (u i (Function.update x i z) - ε))

end EpsBestResponseSet

section LipschitzSelection

private lemma dist_toLp_update_le {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, NormedAddCommGroup (E j)] (x y : ∀ j, E j) (i : ι) (z : E i) :
    dist (WithLp.toLp 2 (Function.update x i z)) (WithLp.toLp 2 (Function.update y i z)) ≤
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, dist_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · simp only [Function.update_of_ne hj, le_refl]

private lemma dist_toLp_update_self {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, NormedAddCommGroup (E j)] (x : ∀ j, E j) (i : ι) (y z : E i) :
    dist (WithLp.toLp 2 (Function.update x i y)) (WithLp.toLp 2 (Function.update x i z)) =
      dist y z := by
  rw [PiLp.dist_eq_of_L2]
  have hsum : (∑ j : ι,
      dist (WithLp.toLp 2 (Function.update x i y) j)
        (WithLp.toLp 2 (Function.update x i z) j) ^ 2) = dist y z ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self]
    · intro j _ hj
      simp only [Function.update_of_ne hj, dist_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum, Real.sqrt_sq dist_nonneg]

private lemma mem_pi_update {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    {S : ∀ j, Set (E j)} {x : ∀ j, E j} (hx : x ∈ Set.pi Set.univ S) {i : ι} {y : E i}
    (hy : y ∈ S i) : Function.update x i y ∈ Set.pi Set.univ S := by
  intro j _
  by_cases hj : j = i
  · subst hj
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hj] using hx j (Set.mem_univ j)

private lemma continuousOn_unilateral_of_lip {ι : Type*} {E : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ j, NormedAddCommGroup (E j)] {S : ∀ j, Set (E j)}
    {u : ι → (∀ j, E j) → ℝ} {i : ι} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u i x - u i y| ≤ L * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    {x : ∀ j, E j} (hx : x ∈ Set.pi Set.univ S) :
    ContinuousOn (fun y ↦ u i (Function.update x i y)) (S i) := by
  have hlipOn :
      LipschitzOnWith (Real.toNNReal L) (fun y ↦ u i (Function.update x i y)) (S i) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal L hL]
    have h := hlip _ (mem_pi_update hx hy) _ (mem_pi_update hx hz)
    rwa [dist_toLp_update_self] at h
  exact hlipOn.continuousOn

private lemma convex_strategy_of_quasiconcave {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ j, AddCommMonoid (E j)] [∀ j, SMul ℝ (E j)] {S : ∀ j, Set (E j)}
    {u : ι → (∀ j, E j) → ℝ} {i : ι} (hS_ne : ∀ j, (S j).Nonempty)
    (hqc : ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    Convex ℝ (S i) := by
  let x₀ : ∀ j, E j := fun j ↦ (hS_ne j).some
  have hx₀ : x₀ ∈ Set.pi Set.univ S := fun j _ ↦ (hS_ne j).some_mem
  exact (hqc x₀ hx₀).convex

private lemma finrank_piLp_euclidean {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Module.finrank ℝ (PiLp 2 (fun j : ι ↦ EuclideanSpace ℝ (Fin (d j)))) = ∑ j : ι, d j := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ j : ι, EuclideanSpace ℝ (Fin (d j)))).finrank_eq,
    Module.finrank_pi_fintype ℝ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact finrank_euclideanSpace_fin

private lemma diam_subset_unitCube_le {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T ⊆ {x | ∀ r : Fin n, x r ∈ Set.Icc (0 : ℝ) 1}) :
    Metric.diam T ≤ Real.sqrt n := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ r : Fin n, dist (x r) (y r) ^ 2
      ≤ ∑ _r : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hxr := hT hx r
        have hyr := hT hy r
        rw [Real.dist_eq]
        have habs : |x r - y r| ≤ 1 := abs_le.mpr ⟨by linarith [hxr.1, hyr.2],
          by linarith [hxr.2, hyr.1]⟩
        nlinarith [abs_nonneg (x r - y r)]
    _ = (n : ℝ) := by simp

/-- **Quantitative Lipschitz $\varepsilon$-best-response selection**: for a finite player set `ι`,
finite-dimensional real normed strategy spaces `E : ι → Type*`, nonempty compact sets `S`, and
player `i` whose payoff `u i` is `L`-Lipschitz on the $\ell^2$ product `PiLp 2 E` and
quasiconcave in player `i`'s own action, there exists a globally Lipschitz map
`g : (∀ j, E j) → E i` taking values in `S i`, selecting an $\varepsilon$-best response at every
feasible profile, and satisfying the explicit Lipschitz bound
`12 * 4 ^ (2 * m + 2) * diam (S i) * L / ε` with `m = Module.finrank ℝ (PiLp 2 E)`. -/
theorem exists_lipschitz_epsBestResponseOn {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] {S : ∀ j, Set (E j)} {u : ι → (∀ j, E j) → ℝ}
    {i : ι} {L ε : ℝ} (hS_ne : ∀ j, (S j).Nonempty) (hS_comp : ∀ j, IsCompact (S j))
    (hL : 0 ≤ L) (hε : 0 < ε)
    (hlip : ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u i x - u i y| ≤ L * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    (hqc : ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    ∃ g : (∀ j, E j) → E i,
      (∀ c, g c ∈ S i) ∧
      (∀ c ∈ Set.pi Set.univ S, g c ∈ epsBestResponseSetOn S u ε i c) ∧
      (∀ c c' : ∀ j, E j,
        dist (g c) (g c') ≤
          (12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) *
            Metric.diam (S i) * L / ε) *
            dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) := by
  classical
  rcases hL.eq_or_lt with rfl | hL_pos
  · obtain ⟨x₀, hx₀⟩ := hS_ne i
    refine ⟨fun _ ↦ x₀, fun _ ↦ hx₀, fun c hc ↦ ?_, fun c c' ↦ ?_⟩
    · refine ⟨hx₀, fun z hz ↦ ?_⟩
      have h0 := hlip _ (mem_pi_update hc hz) _ (mem_pi_update hc hx₀)
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
      linarith
    · simp only [dist_self, mul_zero, zero_div, zero_mul, le_refl]
  · let m : ℕ := Module.finrank ℝ (PiLp 2 E)
    let Kset : Set (PiLp 2 E) := piLpStrategySet S
    have hK_comp : IsCompact Kset := isCompact_piLpStrategySet hS_comp
    have hK_ne : Kset.Nonempty := nonempty_piLpStrategySet hS_ne
    have hS_conv : Convex ℝ (S i) := convex_strategy_of_quasiconcave hS_ne hqc
    let ε₁ : ℝ := ε / (6 * L)
    have hε₁ : 0 < ε₁ := by positivity
    have h2ε₁ : 0 < 2 * ε₁ := by positivity
    obtain ⟨K, z, _hz_inj, hz_mem, hz_sep, hz_cov, hK_pos⟩ :=
      Metric.exists_indexed_isSeparatedBy_net_of_isCompact hK_comp h2ε₁
    have hK_pos' : 0 < K := hK_pos hK_ne
    have hbr_ne : ∀ k : Fin K,
        (argmaxOn (S i) (fun (p : PiLp 2 E) y ↦ u i (Function.update (WithLp.ofLp p) i y))
          (z k)).Nonempty := by
      intro k
      have hzk : WithLp.ofLp (z k) ∈ Set.pi Set.univ S := fun j _ ↦ hz_mem k j
      exact nonempty_argmaxOn (hS_ne i) (hS_comp i)
        (continuousOn_unilateral_of_lip hL_pos.le hlip hzk)
    let x : Fin K → E i := fun k ↦ (hbr_ne k).some
    have hx_mem : ∀ k : Fin K, x k ∈ S i := fun k ↦ ((hbr_ne k).some_mem).1
    have hx_max : ∀ (k : Fin K) (y : E i), y ∈ S i →
        u i (Function.update (WithLp.ofLp (z k)) i y) ≤
          u i (Function.update (WithLp.ofLp (z k)) i (x k)) :=
      fun k y hy ↦ ((hbr_ne k).some_mem).2 y hy
    let k₀ : Fin K := ⟨0, hK_pos'⟩
    let x₀ : E i := x k₀
    have hx₀_mem : x₀ ∈ S i := hx_mem k₀
    let β : Fin K → PiLp 2 E → ℝ := fun k p ↦ Metric.tentPartitionWeight z ε₁ k p
    let g : (∀ j, E j) → E i := fun c ↦
      x₀ + ∑ k : Fin K, β k (WithLp.toLp 2 c) • (x k - x₀)
    have hg_eq_sum_of_sum_one : ∀ (p : PiLp 2 E),
        ∑ k : Fin K, β k p = 1 →
        x₀ + ∑ k : Fin K, β k p • (x k - x₀) = ∑ k : Fin K, β k p • x k := by
      intro p hsum
      have hsub : ∑ k : Fin K, β k p • (x k - x₀) =
          (∑ k : Fin K, β k p • x k) - (∑ k : Fin K, β k p) • x₀ := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsub, hsum, one_smul, add_sub_cancel]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro c
      let p : PiLp 2 E := WithLp.toLp 2 c
      have hsum_le : ∑ k : Fin K, β k p ≤ 1 := Metric.sum_tentPartitionWeight_le_one z hε₁ p
      have hrew : g c = (1 - ∑ k : Fin K, β k p) • x₀ + ∑ k : Fin K, β k p • x k := by
        change x₀ + ∑ k : Fin K, β k p • (x k - x₀) = _
        have hsub : ∑ k : Fin K, β k p • (x k - x₀) =
            (∑ k : Fin K, β k p • x k) - (∑ k : Fin K, β k p) • x₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        rw [hsub, sub_smul, one_smul]
        abel
      rw [hrew]
      by_cases hsum0 : ∑ k : Fin K, β k p = 0
      · have hβ0 : ∀ k : Fin K, β k p = 0 := fun k ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            Metric.tentPartitionWeight_nonneg z hε₁ j p).mp hsum0 k (Finset.mem_univ k)
        simp only [hβ0, Finset.sum_const_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact hx₀_mem
      · have hsum_pos : 0 < ∑ k : Fin K, β k p := lt_of_le_of_ne
          (Finset.sum_nonneg fun k _ ↦ Metric.tentPartitionWeight_nonneg z hε₁ k p)
          (Ne.symm hsum0)
        let s : ℝ := ∑ k : Fin K, β k p
        let y_avg : E i := ∑ k : Fin K, (β k p / s) • x k
        have hy_avg : y_avg ∈ S i := by
          refine hS_conv.sum_mem
            (fun k _ ↦ div_nonneg (Metric.tentPartitionWeight_nonneg z hε₁ k p) hsum_pos.le)
            ?_ (fun k _ ↦ hx_mem k)
          rw [← Finset.sum_div, div_self hsum_pos.ne']
        have hmul : s • y_avg = ∑ k : Fin K, β k p • x k := by
          simp only [y_avg, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          exact mul_div_cancel₀ (β k p) hsum_pos.ne'
        rw [← hmul]
        exact hS_conv hx₀_mem hy_avg (sub_nonneg.mpr hsum_le) hsum_pos.le (sub_add_cancel 1 s)
    · intro c hc
      let p : PiLp 2 E := WithLp.toLp 2 c
      have hp_mem : p ∈ Kset := fun j ↦ hc j (Set.mem_univ j)
      have hp_cov : ∃ k' : Fin K, p ∈ Metric.ball (z k') (2 * ε₁) :=
        Set.mem_iUnion.mp (hz_cov hp_mem)
      have hsum1 : ∑ k : Fin K, β k p = 1 :=
        Metric.sum_tentPartitionWeight_eq_one hε₁ hp_cov
      have hg_sum : g c = ∑ k : Fin K, β k p • x k := hg_eq_sum_of_sum_one p hsum1
      let Spos : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ 0 < β k p
      have hzero_out : ∀ k : Fin K, k ∉ Spos → β k p = 0 := by
        intro k hk
        have hng : ¬ 0 < β k p := fun hpos ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩)
        exact le_antisymm (le_of_not_gt hng) (Metric.tentPartitionWeight_nonneg z hε₁ k p)
      have hsum_pos : ∑ k ∈ Spos, β k p = 1 := by
        rw [← hsum1]
        exact Finset.sum_subset (Finset.subset_univ Spos) fun k _ hk ↦ hzero_out k hk
      have hg_Spos : g c = ∑ k ∈ Spos, β k p • x k := by
        rw [hg_sum]
        refine (Finset.sum_subset (Finset.subset_univ Spos) fun k _ hk ↦ ?_).symm
        rw [hzero_out k hk, zero_smul]
      have hx_br : ∀ k ∈ Spos, x k ∈ epsBestResponseSetOn S u ε i c := by
        intro k hk
        have hβ_pos : 0 < β k p := (Finset.mem_filter.mp hk).2
        have hdist_lt : dist p (z k) < 3 * ε₁ :=
          Metric.mem_ball.mp ((Metric.tentPartitionWeight_pos_iff z hε₁ k p).mp hβ_pos)
        have hzk : WithLp.ofLp (z k) ∈ Set.pi Set.univ S := fun j _ ↦ hz_mem k j
        refine ⟨hx_mem k, fun y hy ↦ ?_⟩
        have h1 : |u i (Function.update c i y) -
            u i (Function.update (WithLp.ofLp (z k)) i y)| ≤ ε / 2 := by
          calc
            |u i (Function.update c i y) -
                u i (Function.update (WithLp.ofLp (z k)) i y)|
              ≤ L * dist (WithLp.toLp 2 (Function.update c i y))
                  (WithLp.toLp 2 (Function.update (WithLp.ofLp (z k)) i y)) :=
                hlip _ (mem_pi_update hc hy) _ (mem_pi_update hzk hy)
            _ ≤ L * dist p (z k) := mul_le_mul_of_nonneg_left
                (by simpa only [p, WithLp.toLp_ofLp] using
                  dist_toLp_update_le c (WithLp.ofLp (z k)) i y) hL_pos.le
            _ ≤ L * (3 * ε₁) := mul_le_mul_of_nonneg_left hdist_lt.le hL_pos.le
            _ = ε / 2 := by dsimp only [ε₁]; field_simp; ring
        have h2 : u i (Function.update (WithLp.ofLp (z k)) i y) ≤
            u i (Function.update (WithLp.ofLp (z k)) i (x k)) := hx_max k y hy
        have h3 : |u i (Function.update (WithLp.ofLp (z k)) i (x k)) -
            u i (Function.update c i (x k))| ≤ ε / 2 := by
          calc
            |u i (Function.update (WithLp.ofLp (z k)) i (x k)) -
                u i (Function.update c i (x k))|
              ≤ L * dist (WithLp.toLp 2 (Function.update (WithLp.ofLp (z k)) i (x k)))
                  (WithLp.toLp 2 (Function.update c i (x k))) :=
                hlip _ (mem_pi_update hzk (hx_mem k)) _ (mem_pi_update hc (hx_mem k))
            _ ≤ L * dist (z k) p := mul_le_mul_of_nonneg_left
                (by simpa only [p, WithLp.toLp_ofLp] using
                  dist_toLp_update_le (WithLp.ofLp (z k)) c i (x k)) hL_pos.le
            _ = L * dist p (z k) := by rw [dist_comm]
            _ ≤ L * (3 * ε₁) := mul_le_mul_of_nonneg_left hdist_lt.le hL_pos.le
            _ = ε / 2 := by dsimp only [ε₁]; field_simp; ring
        linarith [(abs_le.mp h1).2, (abs_le.mp h3).2]
      rw [hg_Spos]
      exact (convex_epsBestResponseSetOn (hqc c hc)).sum_mem
        (fun k _ ↦ Metric.tentPartitionWeight_nonneg z hε₁ k p) hsum_pos hx_br
    · intro c c'
      let p : PiLp 2 E := WithLp.toLp 2 c
      let p' : PiLp 2 E := WithLp.toLp 2 c'
      let Sp : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ 0 < β k p
      let Sp' : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ 0 < β k p'
      let Spp' : Finset (Fin K) := Sp ∪ Sp'
      have hSp_card : Sp.card ≤ 4 ^ m :=
        Metric.card_filter_tentPartitionWeight_pos_le hε₁ hz_sep p
      have hSp'_card : Sp'.card ≤ 4 ^ m :=
        Metric.card_filter_tentPartitionWeight_pos_le hε₁ hz_sep p'
      have hSpp'_card : (Spp'.card : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
        exact_mod_cast (Finset.card_union_le Sp Sp').trans (by omega)
      have hdiff : g c - g c' = ∑ k ∈ Spp', (β k p - β k p') • (x k - x₀) := by
        have hsub : g c - g c' = ∑ k : Fin K, (β k p - β k p') • (x k - x₀) := by
          change (x₀ + ∑ k : Fin K, β k p • (x k - x₀)) -
              (x₀ + ∑ k : Fin K, β k p' • (x k - x₀)) = _
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
        rw [hsub]
        refine (Finset.sum_subset (Finset.subset_univ Spp') fun k _ hk ↦ ?_).symm
        have hkp : ¬ 0 < β k p := fun hpos ↦
          hk (Finset.mem_union_left Sp' (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩))
        have hkp' : ¬ 0 < β k p' := fun hpos ↦
          hk (Finset.mem_union_right Sp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩))
        have hβp : β k p = 0 :=
          le_antisymm (le_of_not_gt hkp) (Metric.tentPartitionWeight_nonneg z hε₁ k p)
        have hβp' : β k p' = 0 :=
          le_antisymm (le_of_not_gt hkp') (Metric.tentPartitionWeight_nonneg z hε₁ k p')
        rw [hβp, hβp', sub_self, zero_smul]
      have hβ_lip : ∀ k : Fin K, |β k p - β k p'| ≤ ((4 : ℝ) ^ (m + 2) / ε₁) * dist p p' := by
        intro k
        have hlip_k := Metric.lipschitzWith_tentPartitionWeight hε₁ hz_sep k
        have hdist := hlip_k.dist_le_mul p p'
        have hnn : 0 ≤ (4 : ℝ) ^ (m + 2) / ε₁ := by positivity
        simpa only [β, m, Real.dist_eq, Real.coe_toNNReal _ hnn] using hdist
      have hx_diam : ∀ k : Fin K, ‖x k - x₀‖ ≤ Metric.diam (S i) := fun k ↦ by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (hS_comp i).isBounded (hx_mem k) hx₀_mem
      have hterm : ∀ k ∈ Spp',
          ‖(β k p - β k p') • (x k - x₀)‖ ≤
            ((4 : ℝ) ^ (m + 2) / ε₁) * Metric.diam (S i) * dist p p' := by
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |β k p - β k p'| * ‖x k - x₀‖ ≤
            (((4 : ℝ) ^ (m + 2) / ε₁) * dist p p') * Metric.diam (S i) :=
          mul_le_mul (hβ_lip k) (hx_diam k) (norm_nonneg _) (by positivity)
        linarith
      calc
        dist (g c) (g c') = ‖g c - g c'‖ := dist_eq_norm _ _
        _ = ‖∑ k ∈ Spp', (β k p - β k p') • (x k - x₀)‖ := by rw [hdiff]
        _ ≤ ∑ k ∈ Spp', ‖(β k p - β k p') • (x k - x₀)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Spp', (((4 : ℝ) ^ (m + 2) / ε₁) * Metric.diam (S i) * dist p p') :=
            Finset.sum_le_sum hterm
        _ = (Spp'.card : ℝ) * (((4 : ℝ) ^ (m + 2) / ε₁) * Metric.diam (S i) * dist p p') := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (4 : ℝ) ^ m) * (((4 : ℝ) ^ (m + 2) / ε₁) * Metric.diam (S i) * dist p p') := by
            refine mul_le_mul_of_nonneg_right hSpp'_card ?_
            have hD : 0 ≤ Metric.diam (S i) := Metric.diam_nonneg
            positivity
        _ = (12 * (4 : ℝ) ^ (2 * m + 2) * Metric.diam (S i) * L / ε) * dist p p' := by
            dsimp only [ε₁]
            have hpow : (4 : ℝ) ^ m * (4 : ℝ) ^ (m + 2) = (4 : ℝ) ^ (2 * m + 2) := by
              rw [← pow_add]
              congr 1
              omega
            have hεne : ε ≠ 0 := hε.ne'
            have hLne : L ≠ 0 := hL_pos.ne'
            calc
              2 * (4 : ℝ) ^ m * ((4 : ℝ) ^ (m + 2) / (ε / (6 * L)) *
                  Metric.diam (S i) * dist p p')
                = 12 * ((4 : ℝ) ^ m * (4 : ℝ) ^ (m + 2)) *
                    Metric.diam (S i) * L / ε * dist p p' := by
                    field_simp
                    ring
              _ = 12 * (4 : ℝ) ^ (2 * m + 2) * Metric.diam (S i) * L / ε * dist p p' := by
                    rw [hpow]

/-- Unit-cube specialization of `GameTheory.exists_lipschitz_epsBestResponseOn`: when each player
`j` plays in `EuclideanSpace ℝ (Fin (d j))` and player `i`'s compact set `S i` lies inside the
unit cube `[0, 1]^{d i}`, there exists a globally Lipschitz $\varepsilon$-best-response selection
whose Lipschitz constant depends only on the dimensions `d`, `L`, and `ε`. -/
theorem exists_lipschitz_epsBestResponseOn_pi_unitCube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {S : ∀ j, Set (EuclideanSpace ℝ (Fin (d j)))}
    {u : ι → (∀ j, EuclideanSpace ℝ (Fin (d j))) → ℝ} {i : ι} {L ε : ℝ}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_comp : ∀ j, IsCompact (S j))
    (hS_cube : S i ⊆ {x | ∀ r : Fin (d i), x r ∈ Set.Icc (0 : ℝ) 1})
    (hL : 0 ≤ L) (hε : 0 < ε)
    (hlip : ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u i x - u i y| ≤ L * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    (hqc : ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    ∃ g : (∀ j, EuclideanSpace ℝ (Fin (d j))) → EuclideanSpace ℝ (Fin (d i)),
      (∀ c, g c ∈ S i) ∧
      (∀ c ∈ Set.pi Set.univ S, g c ∈ epsBestResponseSetOn S u ε i c) ∧
      (∀ c c' : ∀ j, EuclideanSpace ℝ (Fin (d j)),
        dist (g c) (g c') ≤
          (12 * (4 : ℝ) ^ (2 * (∑ j : ι, d j) + 2) * Real.sqrt (d i) * L / ε) *
            dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) := by
  obtain ⟨g, hg_mem, hg_br, hg_lip⟩ :=
    exists_lipschitz_epsBestResponseOn hS_ne hS_comp hL hε hlip hqc
  refine ⟨g, hg_mem, hg_br, fun c c' ↦ ?_⟩
  have hdiam : Metric.diam (S i) ≤ Real.sqrt (d i) := diam_subset_unitCube_le hS_cube
  have hfin : Module.finrank ℝ (PiLp 2 (fun j : ι ↦ EuclideanSpace ℝ (Fin (d j)))) =
      ∑ j : ι, d j := finrank_piLp_euclidean d
  have hle : 12 * (4 : ℝ) ^ (2 * (∑ j : ι, d j) + 2) * Metric.diam (S i) * L / ε ≤
      12 * (4 : ℝ) ^ (2 * (∑ j : ι, d j) + 2) * Real.sqrt (d i) * L / ε := by
    gcongr
  calc
    dist (g c) (g c')
      ≤ (12 * (4 : ℝ) ^ (2 * (∑ j : ι, d j) + 2) * Metric.diam (S i) * L / ε) *
          dist (WithLp.toLp 2 c) (WithLp.toLp 2 c') := by
        simpa only [hfin] using hg_lip c c'
    _ ≤ (12 * (4 : ℝ) ^ (2 * (∑ j : ι, d j) + 2) * Real.sqrt (d i) * L / ε) *
          dist (WithLp.toLp 2 c) (WithLp.toLp 2 c') :=
        mul_le_mul_of_nonneg_right hle dist_nonneg

/-- Simultaneous multi-player Lipschitz $\varepsilon$-best-response family: given a uniform
diameter upper bound `D` on all players' strategy sets `S i`, every player `i` admits a globally
Lipschitz $\varepsilon$-best-response selection `g i` with uniform coordinatewise Lipschitz
constant `12 * 4 ^ (2 * m + 2) * D * L / ε`, and the assembled joint map `c ↦ (g i c)_i` is
globally Lipschitz on `PiLp 2 E` with constant scaled by `Real.sqrt (Fintype.card ι)`. -/
theorem exists_forall_lipschitz_epsBestResponseOn {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] {S : ∀ j, Set (E j)} {u : ι → (∀ j, E j) → ℝ}
    {D L ε : ℝ} (hS_ne : ∀ j, (S j).Nonempty) (hS_comp : ∀ j, IsCompact (S j))
    (hS_diam : ∀ j, Metric.diam (S j) ≤ D) (hL : 0 ≤ L) (hε : 0 < ε)
    (hlip : ∀ i, ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u i x - u i y| ≤ L * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    (hqc : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    ∃ g : ∀ i, (∀ j, E j) → E i,
      (∀ i c, g i c ∈ S i) ∧
      (∀ i, ∀ c ∈ Set.pi Set.univ S, g i c ∈ epsBestResponseSetOn S u ε i c) ∧
      (∀ i c c',
        dist (g i c) (g i c') ≤
          (12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) * D * L / ε) *
            dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) ∧
      (∀ c c',
        dist (WithLp.toLp 2 (fun i ↦ g i c)) (WithLp.toLp 2 (fun i ↦ g i c')) ≤
          (Real.sqrt (Fintype.card ι) *
            (12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) * D * L / ε)) *
            dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) := by
  have hall : ∀ i : ι, ∃ gi : (∀ j, E j) → E i,
      (∀ c, gi c ∈ S i) ∧
      (∀ c ∈ Set.pi Set.univ S, gi c ∈ epsBestResponseSetOn S u ε i c) ∧
      (∀ c c' : ∀ j, E j,
        dist (gi c) (gi c') ≤
          (12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) *
            Metric.diam (S i) * L / ε) *
            dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) :=
    fun i ↦ exists_lipschitz_epsBestResponseOn hS_ne hS_comp hL hε (hlip i) (hqc i)
  choose g hg_mem hg_br hg_lip using hall
  let C : ℝ := 12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) * D * L / ε
  have hg_lip_unif : ∀ i c c',
      dist (g i c) (g i c') ≤ C * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c') := by
    intro i c c'
    have hle : 12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 E) + 2) *
        Metric.diam (S i) * L / ε ≤ C := by
      dsimp only [C]
      have hDi : Metric.diam (S i) ≤ D := hS_diam i
      gcongr
    exact (hg_lip i c c').trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  refine ⟨g, hg_mem, hg_br, hg_lip_unif, fun c c' ↦ ?_⟩
  by_cases hι : IsEmpty ι
  · rw [PiLp.dist_eq_of_L2]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, le_refl]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg.trans (hS_diam i₀)
    have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
    rw [PiLp.dist_eq_of_L2]
    calc
      Real.sqrt (∑ i : ι,
          dist (WithLp.toLp 2 (fun j ↦ g j c) i) (WithLp.toLp 2 (fun j ↦ g j c') i) ^ 2)
        ≤ Real.sqrt (∑ _i : ι, (C * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          exact pow_le_pow_left₀ dist_nonneg (hg_lip_unif i c c') 2
      _ = Real.sqrt ((Fintype.card ι : ℝ) *
            (C * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.sqrt (Fintype.card ι) * (C * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (mul_nonneg hC_nonneg dist_nonneg)]
      _ = (Real.sqrt (Fintype.card ι) * C) * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c') := by
          ring

end LipschitzSelection

section Witnesses

private lemma abs_sub_le_dist_toLp_fin2 (x y : Fin 2 → ℝ) (i : Fin 2) :
    |x i - y i| ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 x - WithLp.toLp 2 y) i
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs] using h

private lemma concaveOn_neg_half_sq_sub (a : ℝ) {C : Set ℝ} (hC : Convex ℝ C) :
    ConcaveOn ℝ C (fun y : ℝ ↦ -(1 / 2) * (y - a) ^ 2) := by
  refine ⟨hC, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [sq_nonneg (x - y), mul_nonneg hs ht]

/-- Non-vacuity witness: a concrete nontrivial two-player quadratic coordination game on
`[0, 1] × [0, 1]` satisfying every hypothesis of `GameTheory.exists_lipschitz_epsBestResponseOn`
with `L = 2` and `ε = 1 / 4`, together with a globally Lipschitz $\varepsilon$-best-response
selection. -/
theorem exists_nontrivial_lipschitz_epsBestResponseOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n) (L ε : ℝ),
      Nontrivial (Fin n) ∧ (∀ j, Nontrivial ↥(S j)) ∧ (∀ j, (S j).Nonempty) ∧
      (∀ j, IsCompact (S j)) ∧ 0 < L ∧ 0 < ε ∧
      (∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
        |u i x - u i y| ≤ L * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)) ∧
      (∀ x ∈ Set.pi Set.univ S,
        QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) ∧
      (∃ g : (Fin n → ℝ) → ℝ,
        (∀ c, g c ∈ S i) ∧
        (∀ c ∈ Set.pi Set.univ S, g c ∈ epsBestResponseSetOn S u ε i c) ∧
        (∀ c c' : Fin n → ℝ,
          dist (g c) (g c') ≤
            (12 * (4 : ℝ) ^ (2 * Module.finrank ℝ (PiLp 2 (fun _ : Fin n ↦ ℝ)) + 2) *
              Metric.diam (S i) * L / ε) *
              dist (WithLp.toLp 2 c) (WithLp.toLp 2 c'))) := by
  let S : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ -(1 / 2) * (x i - x (1 - i)) ^ 2
  have hS_ne : ∀ j : Fin 2, (S j).Nonempty := fun _ ↦ ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
  have hS_comp : ∀ j : Fin 2, IsCompact (S j) := fun _ ↦ isCompact_Icc
  have hS_nt : ∀ j : Fin 2, Nontrivial ↥(S j) := fun _ ↦
    ⟨⟨⟨0, ⟨le_refl 0, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_refl 1⟩⟩,
      fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩⟩
  have hlip : ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u 0 x - u 0 y| ≤ 2 * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    intro x hx y hy
    have hx0 := hx 0 (Set.mem_univ 0); have hx1 := hx 1 (Set.mem_univ 1)
    have hy0 := hy 0 (Set.mem_univ 0); have hy1 := hy 1 (Set.mem_univ 1)
    have heq : u 0 x - u 0 y =
        -(1 / 2) * ((x 0 - x 1) + (y 0 - y 1)) * ((x 0 - y 0) - (x 1 - y 1)) := by
      dsimp only [u]; rw [show (1 : Fin 2) - 0 = 1 from rfl]; ring
    have hsum_le : |(x 0 - x 1) + (y 0 - y 1)| ≤ 2 := abs_le.mpr
      ⟨by linarith [hx0.1, hx1.2, hy0.1, hy1.2], by linarith [hx0.2, hx1.1, hy0.2, hy1.1]⟩
    have hdiff_le : |(x 0 - y 0) - (x 1 - y 1)| ≤
        2 * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
      linarith [abs_sub (x 0 - y 0) (x 1 - y 1),
        abs_sub_le_dist_toLp_fin2 x y 0, abs_sub_le_dist_toLp_fin2 x y 1]
    rw [heq, abs_mul, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hmul : (1 / 2) * |(x 0 - x 1) + (y 0 - y 1)| ≤ 1 := by linarith
    calc
      (1 / 2) * |(x 0 - x 1) + (y 0 - y 1)| * |(x 0 - y 0) - (x 1 - y 1)|
        ≤ 1 * |(x 0 - y 0) - (x 1 - y 1)| :=
          mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ ≤ 2 * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by linarith
  have hqc : ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S 0) (fun y ↦ u 0 (Function.update x 0 y)) := by
    intro x _
    have hfun : (fun y : ℝ ↦ u 0 (Function.update x 0 y)) =
        fun y : ℝ ↦ -(1 / 2) * (y - x 1) ^ 2 := by
      ext y
      dsimp only [u]
      rw [show (1 : Fin 2) - 0 = 1 from rfl, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [hfun]
    exact (concaveOn_neg_half_sq_sub (x 1) (convex_Icc (0 : ℝ) 1)).quasiconcaveOn
  have hg := exists_lipschitz_epsBestResponseOn hS_ne hS_comp (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hlip hqc
  exact ⟨2, S, u, 0, 2, 1 / 4, inferInstance, hS_nt, hS_ne, hS_comp, by norm_num, by norm_num,
    hlip, hqc, hg⟩

/-- Sharpness witness: for fixed ambient dimension `2`, fixed Lipschitz constant `L = 2`, and
fixed tolerance `ε = 1 / 4`, no Lipschitz constant `C` independent of `Metric.diam (S 0)` bounds
an $\varepsilon$-best-response selection across all compact convex concave two-player games. -/
theorem not_uniform_lipschitz_epsBestResponse_without_diam :
    ¬ ∃ C : ℝ, ∀ (S : Fin 2 → Set ℝ) (u : Fin 2 → (Fin 2 → ℝ) → ℝ),
      (∀ j, (S j).Nonempty) → (∀ j, IsCompact (S j)) → (∀ j, Convex ℝ (S j)) →
      (∀ i, ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
        |u i x - u i y| ≤ 2 * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)) →
      (∀ i, ∀ x ∈ Set.pi Set.univ S,
        QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) →
      ∃ g : (Fin 2 → ℝ) → ℝ,
        (∀ c ∈ Set.pi Set.univ S, g c ∈ epsBestResponseSetOn S u (1 / 4) 0 c) ∧
        (∀ c ∈ Set.pi Set.univ S, ∀ c' ∈ Set.pi Set.univ S,
          dist (g c) (g c') ≤ C * dist (WithLp.toLp 2 c) (WithLp.toLp 2 c')) := by
  rintro ⟨C, hC⟩
  let R : ℝ := max 1 (4 * C + 4)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRC : 4 * C + 4 ≤ R := le_max_right _ _
  let S : Fin 2 → Set ℝ := fun j ↦ if j = 0 then Set.Icc (0 : ℝ) R else Set.Icc (-1 : ℝ) 1
  let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ if i = 0 then (x 0 / R) * x 1 else 0
  have hS_ne : ∀ j : Fin 2, (S j).Nonempty := fun j ↦ by
    fin_cases j
    · exact ⟨0, by simp [S, hR_pos.le]⟩
    · exact ⟨0, by simp [S]⟩
  have hS_comp : ∀ j : Fin 2, IsCompact (S j) := fun j ↦ by
    fin_cases j <;> simp [S, isCompact_Icc]
  have hS_conv : ∀ j : Fin 2, Convex ℝ (S j) := fun j ↦ by
    fin_cases j <;> simp [S, convex_Icc]
  have hlip : ∀ i, ∀ x ∈ Set.pi Set.univ S, ∀ y ∈ Set.pi Set.univ S,
      |u i x - u i y| ≤ 2 * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    intro i x hx y hy
    fin_cases i
    · change |u 0 x - u 0 y| ≤ _
      have hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [S] using hx 1 (Set.mem_univ 1)
      have hy0 : y 0 ∈ Set.Icc (0 : ℝ) R := by simpa [S] using hy 0 (Set.mem_univ 0)
      have heq : u 0 x - u 0 y =
          ((x 0 - y 0) / R) * x 1 + (y 0 / R) * (x 1 - y 1) := by
        simp only [u, ↓reduceIte]; ring
      have hx1_abs : |x 1| ≤ 1 := abs_le.mpr ⟨hx1.1, hx1.2⟩
      have hy0_div : |y 0 / R| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hy0.1 hR_pos.le)]
        exact (div_le_one hR_pos).mpr hy0.2
      have hterm1 : |((x 0 - y 0) / R) * x 1| ≤ |x 0 - y 0| := by
        rw [abs_mul, abs_div, abs_of_pos hR_pos]
        exact (mul_le_mul_of_nonneg_left hx1_abs
          (div_nonneg (abs_nonneg _) hR_pos.le)).trans
          (by rw [mul_one]; exact div_le_self (abs_nonneg _) hR1)
      have hterm2 : |(y 0 / R) * (x 1 - y 1)| ≤ |x 1 - y 1| := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hy0_div (abs_nonneg _)).trans (by rw [one_mul])
      rw [heq]
      linarith [abs_add_le (((x 0 - y 0) / R) * x 1) ((y 0 / R) * (x 1 - y 1)),
        abs_sub_le_dist_toLp_fin2 x y 0, abs_sub_le_dist_toLp_fin2 x y 1]
    · change |u 1 x - u 1 y| ≤ _
      simp only [u, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, sub_self, abs_zero]
      positivity
  have hqc : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y)) := by
    intro i x _
    fin_cases i
    · change QuasiconcaveOn ℝ (S 0) (fun y ↦ u 0 (Function.update x 0 y))
      exact ConcaveOn.quasiconcaveOn ⟨hS_conv 0, fun a _ b _ s t _ _ _ ↦ by
        simp only [u, ↓reduceIte, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
        ring_nf; exact le_refl _⟩
    · change QuasiconcaveOn ℝ (S 1) (fun y ↦ u 1 (Function.update x 1 y))
      exact ConcaveOn.quasiconcaveOn ⟨hS_conv 1, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [u, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, smul_eq_mul,
          mul_zero, add_zero, le_refl]⟩
  obtain ⟨g, hg_br, hg_lip⟩ := hC S u hS_ne hS_comp hS_conv hlip hqc
  let cPlus : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  let cMinus : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -1
  have hcPlus : cPlus ∈ Set.pi Set.univ S := fun j _ ↦ by
    fin_cases j <;> simp [S, cPlus, hR_pos.le]
  have hcMinus : cMinus ∈ Set.pi Set.univ S := fun j _ ↦ by
    fin_cases j <;> simp [S, cMinus, hR_pos.le]
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hbrPlus := (hg_br cPlus hcPlus).2 R (by simp [S, hR_pos.le])
  simp only [u, ↓reduceIte, Function.update_self, Function.update_of_ne hne10, cPlus,
    hne10, mul_one, div_self hR_pos.ne'] at hbrPlus
  have hbrMinus := (hg_br cMinus hcMinus).2 0 (by simp [S, hR_pos.le])
  simp only [u, ↓reduceIte, Function.update_self, Function.update_of_ne hne10, cMinus,
    hne10, zero_div, zero_mul] at hbrMinus
  have hgPlus_ge : (3 / 4 : ℝ) * R ≤ g cPlus := (le_div_iff₀ hR_pos).mp (by linarith)
  have hgMinus_le : g cMinus ≤ (1 / 4 : ℝ) * R := (div_le_iff₀ hR_pos).mp (by linarith)
  have hdist_c : dist (WithLp.toLp 2 cPlus) (WithLp.toLp 2 cMinus) = 2 := by
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    simp only [cPlus, cMinus, ↓reduceIte, hne10, dist_self, Real.dist_eq]
    rw [show (0 : ℝ) ^ 2 + |(1 : ℝ) - -1| ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdist_g : R / 2 ≤ dist (g cPlus) (g cMinus) := by
    rw [Real.dist_eq]
    exact (by linarith : R / 2 ≤ g cPlus - g cMinus).trans (le_abs_self _)
  have hlip_inst := hg_lip cPlus hcPlus cMinus hcMinus
  rw [hdist_c] at hlip_inst
  linarith

end Witnesses

end GameTheory
