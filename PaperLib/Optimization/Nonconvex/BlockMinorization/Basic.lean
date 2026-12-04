module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Block Minorization-Maximization Framework

Reusable optimization infrastructure for cyclic Block Minorization-Maximization (BMM) over
product constraint sets `Set.univ.pi X` in topological, metric, and real normed spaces.

## Main definitions

- `PaperLib.Optimization.IsBlockMinorizer`: block surrogate family satisfying joint continuity on
  `X i ×ˢ Set.univ.pi X`, exact touching `g i (x i) x = f x` on `Set.univ.pi X`, and blockwise
  minorization `g i y x ≤ f (Function.update x i y)`.
- `PaperLib.Optimization.IsRegularBlockMinorizer`: regular block minorizer on real normed spaces
  whose block surrogates match the one-sided directional derivatives of `f` along all feasible ray
  directions.
- `PaperLib.Optimization.bmmPartialCycle`: partial cyclic BMM sweep updating blocks
  `0, 1, ..., min k m - 1` sequentially starting from `x`.
- `PaperLib.Optimization.bmmCycle`: full cyclic BMM sweep across all `m` blocks.
- `PaperLib.Optimization.bmmIter`: outer BMM iterate sequence `k ↦ (bmmCycle update)^[k] x₀`.

## Main results

- `PaperLib.Optimization.IsBlockMinorizer.continuousOn_obj`: continuity of `f` on `Set.univ.pi X`
  induced by any block minorizer.
- `PaperLib.Optimization.IsRegularBlockMinorizer.of_hasFDerivWithinAt` and
  `PaperLib.Optimization.IsRegularBlockMinorizer.hasFDerivAt_eq_of_mem_interior`: equivalence with
  matching within-set Fréchet derivatives and partial Fréchet derivative equality on interiors.
- `PaperLib.Optimization.exists_isMaxOn_surrogate` and
  `PaperLib.Optimization.exists_bmm_update_of_compact`: subproblem maximizer attainment and
  existence of feasible block-maximizing update rules on compact blocks.
- `PaperLib.Optimization.bmmPartialCycle_mem`, `PaperLib.Optimization.bmmCycle_mem`,
  `PaperLib.Optimization.bmmIter_mem`, `PaperLib.Optimization.le_obj_bmmPartialCycle_succ`,
  `PaperLib.Optimization.monotone_obj_bmmPartialCycle`,
  `PaperLib.Optimization.le_obj_bmmPartialCycle`, `PaperLib.Optimization.le_obj_bmmCycle`, and
  `PaperLib.Optimization.monotone_obj_bmmIter`: feasibility preservation and monotonic objective
  ascent along inner and outer BMM sweeps.
- `PaperLib.Optimization.isCompact_levelSet_of_isCompact`,
  `PaperLib.Optimization.exists_mapClusterPt_bmmIter_of_compact_levelSet`,
  `PaperLib.Optimization.exists_mapClusterPt_bmmIter`,
  `PaperLib.Optimization.tendsto_obj_bmmIter_of_mapClusterPt`,
  `PaperLib.Optimization.tendsto_obj_bmmIter_eq_iSup`, and
  `PaperLib.Optimization.tendsto_obj_bmmPartialCycle_of_mapClusterPt`: cluster-point existence
  and convergence of outer and inner objective values to `f xInf = ⨆ t, f (bmmIter update x₀ t)`.

## References

- D. R. Hunter and K. Lange, *A Tutorial on MM Algorithms*, The American Statistician **58** (2004),
  no. 1, 30–37, DOI `10.1198/0003130042836`.
- M. Razaviyayn, M. Hong, and Z.-Q. Luo, *A Unified Convergence Analysis of Block Successive
  Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization **23** (2013),
  no. 2, 1126–1153, DOI `10.1137/120891009`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section BlockMinorizerDef

/-! ### Block minorizers, regularity, and induced objective continuity -/

/-- A family of block surrogate functions `g i : E i → (∀ j, E j) → ℝ` is a block minorizer
of `f : (∀ j, E j) → ℝ` on the product set `Set.univ.pi X` if each `g i` is jointly continuous
on `X i ×ˢ Set.univ.pi X`, touches `f` at `g i (x i) x = f x` for all `x ∈ Set.univ.pi X`, and
minorizes `f` along block `i`: `g i y x ≤ f (Function.update x i y)` for all `x ∈ Set.univ.pi X`
and `y ∈ X i`. -/
@[mk_iff]
structure IsBlockMinorizer {m : ℕ} {E : Fin m → Type*} [∀ i, TopologicalSpace (E i)]
    (X : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (g : ∀ i, E i → (∀ j, E j) → ℝ) : Prop where
  /-- Joint continuity of each block surrogate `g i` on `X i ×ˢ Set.univ.pi X`. -/
  continuousOn : ∀ i, ContinuousOn (fun p : E i × (∀ j, E j) ↦ g i p.1 p.2)
    (X i ×ˢ Set.univ.pi X)
  /-- Exact value matching `g i (x i) x = f x` on `Set.univ.pi X`. -/
  touch : ∀ i, ∀ x ∈ Set.univ.pi X, g i (x i) x = f x
  /-- Blockwise minorization `g i y x ≤ f (Function.update x i y)` on `X i ×ˢ Set.univ.pi X`. -/
  minorize : ∀ i, ∀ x ∈ Set.univ.pi X, ∀ y ∈ X i, g i y x ≤ f (Function.update x i y)

/-- Unfolding equivalence for `PaperLib.Optimization.IsBlockMinorizer`. -/
theorem isBlockMinorizer_def {m : ℕ} {E : Fin m → Type*} [∀ i, TopologicalSpace (E i)]
    (X : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (g : ∀ i, E i → (∀ j, E j) → ℝ) :
    IsBlockMinorizer X f g ↔
      (∀ i, ContinuousOn (fun p : E i × (∀ j, E j) ↦ g i p.1 p.2) (X i ×ˢ Set.univ.pi X)) ∧
      (∀ i, ∀ x ∈ Set.univ.pi X, g i (x i) x = f x) ∧
      (∀ i, ∀ x ∈ Set.univ.pi X, ∀ y ∈ X i, g i y x ≤ f (Function.update x i y)) :=
  isBlockMinorizer_iff X f g

/-- Any objective admitting a block minorizer on `Set.univ.pi X` is continuous on
`Set.univ.pi X`. -/
theorem IsBlockMinorizer.continuousOn_obj {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g) :
    ContinuousOn f (Set.univ.pi X) := by
  cases m with
  | zero =>
    intro x hx
    have hsub : Subsingleton (∀ j : Fin 0, E j) := ⟨fun a b ↦ funext fun j ↦ j.elim0⟩
    have hset : Set.univ.pi X = {x} :=
      Subset.antisymm (fun y _ ↦ Subsingleton.elim y x) (singleton_subset_iff.mpr hx)
    rw [ContinuousWithinAt, hset, nhdsWithin_singleton]
    exact tendsto_pure_nhds f x
  | succ k =>
    let i₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    have hcomp : ContinuousOn (fun x : ∀ j, E j ↦ g i₀ (x i₀) x) (Set.univ.pi X) :=
      (hbm.continuousOn i₀).comp ((continuous_apply i₀).prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hx i₀ trivial, hx⟩
    exact hcomp.congr fun x hx ↦ (hbm.touch i₀ x hx).symm

/-- A regular block minorizer on real normed spaces is a block minorizer `IsBlockMinorizer X f g`
whose block surrogates match the one-sided directional derivatives of `f` along all feasible
ray directions `x i + t • d ∈ X i` (`t → 0⁺`). -/
@[mk_iff]
structure IsRegularBlockMinorizer {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (X : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (g : ∀ i, E i → (∀ j, E j) → ℝ) : Prop extends IsBlockMinorizer X f g where
  /-- One-sided directional derivative matching along feasible ray directions. -/
  directionalDeriv_eq : ∀ i, ∀ x ∈ Set.univ.pi X, ∀ d : E i,
    (∀ᶠ t : ℝ in 𝓝[>] 0, x i + t • d ∈ X i) →
    ∃ L : ℝ,
      Tendsto (fun t : ℝ ↦ (g i (x i + t • d) x - g i (x i) x) / t) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t : ℝ ↦ (f (Function.update x i (x i + t • d)) - f x) / t)
        (𝓝[>] 0) (𝓝 L)

/-- Unfolding equivalence for `PaperLib.Optimization.IsRegularBlockMinorizer`. -/
theorem isRegularBlockMinorizer_def {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (X : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (g : ∀ i, E i → (∀ j, E j) → ℝ) :
    IsRegularBlockMinorizer X f g ↔
      IsBlockMinorizer X f g ∧
      (∀ i, ∀ x ∈ Set.univ.pi X, ∀ d : E i,
        (∀ᶠ t : ℝ in 𝓝[>] 0, x i + t • d ∈ X i) →
        ∃ L : ℝ,
          Tendsto (fun t : ℝ ↦ (g i (x i + t • d) x - g i (x i) x) / t) (𝓝[>] 0) (𝓝 L) ∧
          Tendsto (fun t : ℝ ↦ (f (Function.update x i (x i + t • d)) - f x) / t)
            (𝓝[>] 0) (𝓝 L)) :=
  isRegularBlockMinorizer_iff X f g

private lemma tendsto_ray_slope_of_hasFDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {h : E → ℝ} {x₀ : E}
    {h' : E →L[ℝ] ℝ} (hh' : HasFDerivWithinAt h h' S x₀) {d : E}
    (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • d ∈ S) :
    Tendsto (fun t : ℝ ↦ (h (x₀ + t • d) - h x₀) / t) (𝓝[>] 0) (𝓝 (h' d)) := by
  have h0 : Tendsto (fun t : ℝ ↦ t • d) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_smul] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := d)))
  have hxv : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] 0) (𝓝[S] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add h0, hray⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hd0 : d = 0
  · subst hd0
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [hε]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hε' : 0 < ε / (2 * ‖d‖) := by positivity
    filter_upwards [self_mem_nhdsWithin, hxv.eventually (hh'.isLittleO.bound hε')] with t ht hbound
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [Real.dist_eq]
    have hsub : (h (x₀ + t • d) - h x₀) / t - h' d =
        (h (x₀ + t • d) - h x₀ - h' (t • d)) / t := by
      rw [map_smul, smul_eq_mul]
      field_simp [ht_pos.ne']
    rw [hsub, abs_div, abs_of_pos ht_pos]
    have hb : |h (x₀ + t • d) - h x₀ - h' (t • d)| ≤ ε / (2 * ‖d‖) * (t * ‖d‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] using hbound
    have hdiv : ε / (2 * ‖d‖) * (t * ‖d‖) / t = ε / 2 := by
      field_simp [ht_pos.ne', hd_pos.ne']
    exact (div_le_div_of_nonneg_right hb ht_pos.le).trans_lt (by linarith)

private lemma hasFDerivAt_update {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (x : ∀ j, E j) (i : Fin m) :
    HasFDerivAt (fun y : E i ↦ Function.update x i y)
      (ContinuousLinearMap.single ℝ E i) (x i) := by
  rw [hasFDerivAt_iff_isLittleO]
  have hzero : ∀ y : E i,
      Function.update x i y - Function.update x i (x i) -
        ContinuousLinearMap.single ℝ E i (y - x i) = 0 := by
    intro y
    ext j
    by_cases hji : j = i
    · subst hji; simp [ContinuousLinearMap.single_apply]
    · simp [ContinuousLinearMap.single_apply, hji]
  simp_rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- A block minorizer whose objective `f` and block surrogates `y ↦ g i y x` admit matching
within-set Fréchet derivatives at every feasible point `x ∈ Set.univ.pi X` is a regular block
minorizer. -/
theorem IsRegularBlockMinorizer.of_hasFDerivWithinAt {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    (hderiv : ∀ x ∈ Set.univ.pi X, ∃ f' : (∀ i, E i) →L[ℝ] ℝ,
      HasFDerivWithinAt f f' (Set.univ.pi X) x ∧
      ∀ i, HasFDerivWithinAt (fun y ↦ g i y x)
        (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (x i)) :
    IsRegularBlockMinorizer X f g where
  toIsBlockMinorizer := hbm
  directionalDeriv_eq i x hx d hray := by
    obtain ⟨f', hf', hg'⟩ := hderiv x hx
    refine ⟨f' (Pi.single i d), ?_, ?_⟩
    · simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using
        tendsto_ray_slope_of_hasFDerivWithinAt (hg' i) hray
    · have hsingle : HasFDerivWithinAt (fun y ↦ f (Function.update x i y))
          (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (x i) := by
        have hupd : HasFDerivWithinAt (fun y : E i ↦ Function.update x i y)
            (ContinuousLinearMap.single ℝ E i) (X i) (x i) :=
          (hasFDerivAt_update x i).hasFDerivWithinAt
        have hmaps : MapsTo (fun y : E i ↦ Function.update x i y) (X i) (Set.univ.pi X) := by
          intro y hy j _
          dsimp only
          by_cases hji : j = i
          · subst hji; simpa using hy
          · rw [Function.update_of_ne hji]; exact hx j trivial
        have hf'_at : HasFDerivWithinAt f f' (Set.univ.pi X) (Function.update x i (x i)) := by
          rwa [Function.update_eq_self]
        exact hf'_at.comp (x i) hupd hmaps
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using
        tendsto_ray_slope_of_hasFDerivWithinAt hsingle hray

/-- When `x i ∈ interior (X i)` and both `f` and `y ↦ g i y x` admit Fréchet derivatives at `x`
and `x i`, regularity implies exact partial Fréchet derivative matching
`D_{y_i} g_i(x_i, x) = D_{x_i} f(x)`. -/
theorem IsRegularBlockMinorizer.hasFDerivAt_eq_of_mem_interior {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hreg : IsRegularBlockMinorizer X f g) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi X)
    (i : Fin m) (hint : x i ∈ interior (X i))
    {f' : (∀ i, E i) →L[ℝ] ℝ} (hf' : HasFDerivAt f f' x)
    {gi' : E i →L[ℝ] ℝ} (hgi' : HasFDerivAt (fun y ↦ g i y x) gi' (x i)) :
    gi' = f'.comp (ContinuousLinearMap.single ℝ E i) := by
  ext d
  have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, x i + t • d ∈ X i := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x i + t • d) 0 :=
      ((continuous_const : Continuous fun _ : ℝ ↦ x i).add
        ((continuous_id (X := ℝ)).smul
          (continuous_const : Continuous fun _ : ℝ ↦ d))).continuousAt
    have hnhds : X i ∈ 𝓝 (x i + (0 : ℝ) • d) := by
      simpa using mem_interior_iff_mem_nhds.mp hint
    exact nhdsWithin_le_nhds (hcont hnhds)
  obtain ⟨L, hLg, hLf⟩ := hreg.directionalDeriv_eq i x hx d hray
  have hg_lim : Tendsto (fun t : ℝ ↦ (g i (x i + t • d) x - g i (x i) x) / t)
      (𝓝[>] 0) (𝓝 (gi' d)) :=
    tendsto_ray_slope_of_hasFDerivWithinAt hgi'.hasFDerivWithinAt hray
  have hsingle : HasFDerivAt (fun y : E i ↦ f (Function.update x i y))
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (x i) := by
    have hf'_at : HasFDerivAt f f' (Function.update x i (x i)) := by
      rwa [Function.update_eq_self]
    exact hf'_at.comp (x i) (hasFDerivAt_update x i)
  have hf_lim : Tendsto (fun t : ℝ ↦ (f (Function.update x i (x i + t • d)) - f x) / t)
      (𝓝[>] 0) (𝓝 (f' (Pi.single i d))) := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using
      tendsto_ray_slope_of_hasFDerivWithinAt hsingle.hasFDerivWithinAt hray
  exact (tendsto_nhds_unique hg_lim hLg).trans (tendsto_nhds_unique hLf hf_lim)

end BlockMinorizerDef

section CyclicUpdates

/-! ### Cyclic block updates, subproblem attainment, feasibility, and objective monotonicity -/

/-- Partial cyclic BMM sweep updating blocks `0, 1, ..., min k m - 1` sequentially starting
from `x`. For `k ≥ m`, all `m` blocks have been updated and further steps leave the point
unchanged. -/
@[expose] def bmmPartialCycle {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) : ℕ → (∀ j, E j) → (∀ j, E j)
  | 0, x => x
  | k + 1, x =>
    let prev := bmmPartialCycle update k x
    if hk : k < m then
      Function.update prev ⟨k, hk⟩ (update ⟨k, hk⟩ prev)
    else
      prev

/-- Pattern-matching defining formula for `PaperLib.Optimization.bmmPartialCycle`. -/
theorem bmmPartialCycle_def {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (k : ℕ) (x : ∀ j, E j) :
    bmmPartialCycle update k x =
      match k with
      | 0 => x
      | r + 1 =>
        let prev := bmmPartialCycle update r x
        if hr : r < m then
          Function.update prev ⟨r, hr⟩ (update ⟨r, hr⟩ prev)
        else
          prev := by
  cases k <;> rfl

/-- Zero-step partial BMM cycle returns the input point `x`. -/
@[simp, grind =]
theorem bmmPartialCycle_zero {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) :
    bmmPartialCycle update 0 x = x := rfl

/-- Step recurrence for `PaperLib.Optimization.bmmPartialCycle`. -/
theorem bmmPartialCycle_succ {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (k : ℕ) (x : ∀ j, E j) :
    bmmPartialCycle update (k + 1) x =
      if hk : k < m then
        Function.update (bmmPartialCycle update k x) ⟨k, hk⟩
          (update ⟨k, hk⟩ (bmmPartialCycle update k x))
      else
        bmmPartialCycle update k x := rfl

/-- Step recurrence for `PaperLib.Optimization.bmmPartialCycle` when `k < m`. -/
theorem bmmPartialCycle_succ_of_lt {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) {k : ℕ} (hk : k < m) (x : ∀ j, E j) :
    bmmPartialCycle update (k + 1) x =
      Function.update (bmmPartialCycle update k x) ⟨k, hk⟩
        (update ⟨k, hk⟩ (bmmPartialCycle update k x)) := by
  rw [bmmPartialCycle_succ]
  by_cases h : k < m
  · simp [h]
  · exact absurd hk h

/-- Step recurrence for `PaperLib.Optimization.bmmPartialCycle` once `m ≤ k`. -/
theorem bmmPartialCycle_succ_of_le {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) {k : ℕ} (hk : m ≤ k) (x : ∀ j, E j) :
    bmmPartialCycle update (k + 1) x = bmmPartialCycle update k x := by
  rw [bmmPartialCycle_succ]
  by_cases h : k < m
  · exact absurd h (Nat.not_lt.mpr hk)
  · simp [h]

/-- Full cyclic BMM sweep across all `m` blocks `0, 1, ..., m - 1` starting from `x`. -/
@[expose] def bmmCycle {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) : ∀ j, E j :=
  bmmPartialCycle update m x

/-- Defining formula for `PaperLib.Optimization.bmmCycle`. -/
theorem bmmCycle_def {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) :
    bmmCycle update x = bmmPartialCycle update m x := rfl

/-- Outer BMM iterate sequence `k ↦ (bmmCycle update)^[k] x₀` starting from `x₀`. -/
@[expose] def bmmIter {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x₀ : ∀ j, E j) : ℕ → (∀ j, E j)
  | 0 => x₀
  | k + 1 => bmmCycle update (bmmIter update x₀ k)

/-- Pattern-matching defining formula for `PaperLib.Optimization.bmmIter`. -/
theorem bmmIter_def {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x₀ : ∀ j, E j) (k : ℕ) :
    bmmIter update x₀ k =
      match k with
      | 0 => x₀
      | r + 1 => bmmCycle update (bmmIter update x₀ r) := by
  cases k <;> rfl

/-- Initial outer iterate `bmmIter update x₀ 0 = x₀`. -/
@[simp, grind =]
theorem bmmIter_zero {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x₀ : ∀ j, E j) :
    bmmIter update x₀ 0 = x₀ := rfl

/-- Outer iteration recurrence `bmmIter update x₀ (k + 1) = bmmCycle update (bmmIter update x₀ k)`.
-/
@[simp, grind =]
theorem bmmIter_succ {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x₀ : ∀ j, E j) (k : ℕ) :
    bmmIter update x₀ (k + 1) = bmmCycle update (bmmIter update x₀ k) := rfl

/-- Coordinates `j` with `k ≤ j.1` are untouched after `k` steps of `bmmPartialCycle`. -/
theorem bmmPartialCycle_apply_of_le {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) {k : ℕ} {j : Fin m}
    (hkj : k ≤ j.1) :
    bmmPartialCycle update k x j = x j := by
  induction k with
  | zero => rfl
  | succ r ih =>
    have hrm : r < m := lt_of_lt_of_le (Nat.lt_succ_self r) (hkj.trans j.isLt.le)
    have hne : (⟨r, hrm⟩ : Fin m) ≠ j := Fin.ne_of_lt hkj
    rw [bmmPartialCycle_succ_of_lt update hrm x, Function.update_of_ne hne.symm]
    exact ih (Nat.le_of_succ_le hkj)

/-- Once `m ≤ k`, `bmmPartialCycle update k x` equals the full cycle `bmmCycle update x`. -/
theorem bmmPartialCycle_eq_of_le {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) {k : ℕ} (hmk : m ≤ k) :
    bmmPartialCycle update k x = bmmCycle update x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, bmmPartialCycle_succ_of_le update (Nat.le_add_right m r) x,
      ih (Nat.le_add_right m r)]

private theorem bmmPartialCycle_apply_eq_of_lt_of_le {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) {k r : ℕ} {j : Fin m}
    (hjk : j.1 < k) (hkr : k ≤ r) :
    bmmPartialCycle update r x j = bmmPartialCycle update k x j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction d with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc]
    by_cases hlt : k + s < m
    · have h1 : j.1 < k + s := lt_of_lt_of_le hjk (Nat.le_add_right k s)
      have hne : (⟨k + s, hlt⟩ : Fin m) ≠ j := Fin.ne_of_gt h1
      rw [bmmPartialCycle_succ_of_lt update hlt x, Function.update_of_ne hne.symm,
        ih (Nat.le_add_right k s)]
    · rw [bmmPartialCycle_succ_of_le update (Nat.not_lt.mp hlt) x, ih (Nat.le_add_right k s)]

/-- Coordinates `j` with `j.1 < k` have already reached their full-cycle value
`bmmCycle update x j` at step `k`. -/
theorem bmmPartialCycle_apply_of_lt {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) {k : ℕ} {j : Fin m}
    (hjk : j.1 < k) :
    bmmPartialCycle update k x j = bmmCycle update x j := by
  have h1 : bmmPartialCycle update (max k m) x j = bmmPartialCycle update k x j :=
    bmmPartialCycle_apply_eq_of_lt_of_le update x hjk (le_max_left k m)
  have h2 : bmmPartialCycle update (max k m) x = bmmCycle update x :=
    bmmPartialCycle_eq_of_le update x (le_max_right k m)
  rw [← h1, h2]

/-- Every coordinate of `bmmPartialCycle update k x` equals either the initial coordinate `x j` or
the full-cycle coordinate `bmmCycle update x j`. -/
theorem bmmPartialCycle_apply_eq_or {m : ℕ} {E : Fin m → Type*}
    (update : ∀ i : Fin m, (∀ j, E j) → E i) (x : ∀ j, E j) (k : ℕ) (j : Fin m) :
    bmmPartialCycle update k x j = x j ∨
      bmmPartialCycle update k x j = bmmCycle update x j := by
  rcases le_or_gt k j.1 with hle | hlt
  · exact Or.inl (bmmPartialCycle_apply_of_le update x hle)
  · exact Or.inr (bmmPartialCycle_apply_of_lt update x hlt)

/-- Any continuous function on a nonempty compact set attains a global maximum on that set. -/
theorem exists_isMaxOn_surrogate {α : Type*} [TopologicalSpace α] {S : Set α}
    (hcomp : IsCompact S) (hne : S.Nonempty) {h : α → ℝ} (hcont : ContinuousOn h S) :
    ∃ y ∈ S, IsMaxOn h S y :=
  hcomp.exists_isMaxOn hne hcont

/-- When each constraint block `X i` is nonempty and compact and `g` is a block minorizer for `f`,
there exists a feasible block-maximizing BMM update rule. -/
theorem exists_bmm_update_of_compact {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)}
    (hne : ∀ i, (X i).Nonempty) (hcomp : ∀ i, IsCompact (X i))
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hbm : IsBlockMinorizer X f g) :
    ∃ update : ∀ i : Fin m, (∀ j, E j) → E i,
      ∀ i, ∀ z ∈ Set.univ.pi X,
        update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z) := by
  classical
  have hex : ∀ i : Fin m, ∀ z : ∀ j, E j, ∃ y : E i,
      z ∈ Set.univ.pi X → y ∈ X i ∧ IsMaxOn (fun y' ↦ g i y' z) (X i) y := by
    intro i z
    by_cases hz : z ∈ Set.univ.pi X
    · have hcont : ContinuousOn (fun y' ↦ g i y' z) (X i) :=
        (hbm.continuousOn i).comp (continuous_id.prodMk continuous_const).continuousOn
          fun y' hy' ↦ ⟨hy', hz⟩
      obtain ⟨y, hy, hmax⟩ := exists_isMaxOn_surrogate (hcomp i) (hne i) hcont
      exact ⟨y, fun _ ↦ ⟨hy, hmax⟩⟩
    · obtain ⟨y, _⟩ := hne i
      exact ⟨y, fun h ↦ absurd h hz⟩
  exact ⟨fun i z ↦ Classical.choose (hex i z), fun i z hz ↦ Classical.choose_spec (hex i z) hz⟩

/-- Partial BMM sweeps preserve membership in `Set.univ.pi X`. -/
theorem bmmPartialCycle_mem {m : ℕ} {E : Fin m → Type*} {X : ∀ i, Set (E i)}
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X, update i z ∈ X i)
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) (k : ℕ) :
    bmmPartialCycle update k x ∈ Set.univ.pi X := by
  induction k with
  | zero => exact hx
  | succ r ih =>
    by_cases hr : r < m
    · rw [bmmPartialCycle_succ_of_lt update hr x]
      intro j _
      by_cases hj : j = ⟨r, hr⟩
      · subst hj
        rw [Function.update_self]
        exact hupd ⟨r, hr⟩ (bmmPartialCycle update r x) ih
      · rw [Function.update_of_ne hj]
        exact ih j trivial
    · rw [bmmPartialCycle_succ_of_le update (Nat.not_lt.mp hr) x]
      exact ih

/-- Full BMM cycles preserve membership in `Set.univ.pi X`. -/
theorem bmmCycle_mem {m : ℕ} {E : Fin m → Type*} {X : ∀ i, Set (E i)}
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X, update i z ∈ X i)
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) :
    bmmCycle update x ∈ Set.univ.pi X :=
  bmmPartialCycle_mem hupd hx m

/-- All BMM outer iterates remain in `Set.univ.pi X` when `x₀ ∈ Set.univ.pi X`. -/
theorem bmmIter_mem {m : ℕ} {E : Fin m → Type*} {X : ∀ i, Set (E i)}
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X, update i z ∈ X i)
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X) (k : ℕ) :
    bmmIter update x₀ k ∈ Set.univ.pi X := by
  induction k with
  | zero => exact hx₀
  | succ r ih => exact bmmCycle_mem hupd ih

/-- Single block-update step in `bmmPartialCycle` never decreases the objective `f`. -/
theorem le_obj_bmmPartialCycle_succ {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) (k : ℕ) :
    f (bmmPartialCycle update k x) ≤ f (bmmPartialCycle update (k + 1) x) := by
  by_cases hk : k < m
  · let prev := bmmPartialCycle update k x
    let i : Fin m := ⟨k, hk⟩
    have hprev : prev ∈ Set.univ.pi X :=
      bmmPartialCycle_mem (fun j z hz ↦ (hupd j z hz).1) hx k
    rw [bmmPartialCycle_succ_of_lt update hk x]
    calc
      f prev = g i (prev i) prev := (hbm.touch i prev hprev).symm
      _ ≤ g i (update i prev) prev := (hupd i prev hprev).2 (hprev i trivial)
      _ ≤ f (Function.update prev i (update i prev)) :=
        hbm.minorize i prev hprev (update i prev) (hupd i prev hprev).1
  · rw [bmmPartialCycle_succ_of_le update (Nat.not_lt.mp hk) x]

/-- Objective values along a partial BMM sweep are monotone in the step count `k`. -/
theorem monotone_obj_bmmPartialCycle {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) :
    Monotone (fun k ↦ f (bmmPartialCycle update k x)) :=
  monotone_nat_of_le_succ fun k ↦ le_obj_bmmPartialCycle_succ hbm hupd hx k

/-- Every partial BMM sweep improves or maintains the objective value `f x`. -/
theorem le_obj_bmmPartialCycle {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) (k : ℕ) :
    f x ≤ f (bmmPartialCycle update k x) :=
  monotone_obj_bmmPartialCycle hbm hupd hx (Nat.zero_le k)

/-- A full BMM cycle improves or maintains the objective value `f x`. -/
theorem le_obj_bmmCycle {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x : ∀ j, E j} (hx : x ∈ Set.univ.pi X) :
    f x ≤ f (bmmCycle update x) :=
  le_obj_bmmPartialCycle hbm hupd hx m

/-- Objective values along BMM outer iterates are monotone in the iteration index `k`. -/
theorem monotone_obj_bmmIter {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X) :
    Monotone (fun k ↦ f (bmmIter update x₀ k)) :=
  monotone_nat_of_le_succ fun k ↦
    le_obj_bmmCycle hbm hupd (bmmIter_mem (fun i z hz ↦ (hupd i z hz).1) hx₀ k)

end CyclicUpdates

section ClusterAndObjectiveConvergence

/-! ### Cluster points and convergence of objective values -/

private theorem mapClusterPt_comp_continuousOn {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {F : α → β} {S : Set α}
    (hcont : ContinuousOn F S) {x : α} (hx : x ∈ S) {u : ℕ → α}
    (hu : ∀ n, u n ∈ S) (hcl : MapClusterPt x atTop u) :
    MapClusterPt (F x) atTop (F ∘ u) := by
  have hle : map u atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun n ↦ hu n))
  have h1 : 𝓝[S] x ⊓ map u atTop = 𝓝 x ⊓ map u atTop := by
    rw [nhdsWithin, inf_assoc, inf_of_le_right hle]
  have hne : (𝓝[S] x ⊓ map u atTop).NeBot := h1 ▸ hcl.neBot
  have hle' : map F (𝓝[S] x ⊓ map u atTop) ≤ 𝓝 (F x) ⊓ map (F ∘ u) atTop :=
    le_inf ((hcont x hx).tendsto.comp inf_le_left)
      (by rw [← Filter.map_map]; exact map_mono inf_le_right)
  exact neBot_of_le hle'

private theorem tendsto_of_monotone_of_mapClusterPt {a : ℕ → ℝ} {L : ℝ}
    (ha : Monotone a) (hcl : MapClusterPt L atTop a) :
    Tendsto a atTop (𝓝 L) := by
  have hle : ∀ k, a k ≤ L := fun k ↦
    isClosed_Ici.mem_of_mapClusterPt hcl (eventually_atTop.mpr ⟨k, fun _ hn ↦ ha hn⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds L hε)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hN
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [ha hn, hN.1], by linarith [hle n, hε]⟩

/-- When each constraint block `X i` is compact in a Hausdorff space and `f` admits a block
minorizer on `Set.univ.pi X`, the upper level set `{x ∈ Set.univ.pi X | f x₀ ≤ f x}` is compact.
-/
theorem isCompact_levelSet_of_isCompact {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] {X : ∀ i, Set (E i)}
    (hcomp : ∀ i, IsCompact (X i)) {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g) (x₀ : ∀ i, E i) :
    IsCompact {x ∈ Set.univ.pi X | f x₀ ≤ f x} := by
  have hpi : IsCompact (Set.univ.pi X) := isCompact_univ_pi hcomp
  have hclosed : IsClosed (Set.univ.pi X ∩ f ⁻¹' Set.Ici (f x₀)) :=
    hbm.continuousOn_obj.preimage_isClosed_of_isClosed
      (isClosed_set_pi fun i _ ↦ (hcomp i).isClosed) isClosed_Ici
  exact hpi.of_isClosed_subset (t := Set.univ.pi X ∩ f ⁻¹' Set.Ici (f x₀))
    hclosed inter_subset_left

/-- When the upper level set `{x ∈ Set.univ.pi X | f x₀ ≤ f x}` is compact and `x₀ ∈ Set.univ.pi X`,
the BMM outer iterate sequence admits at least one cluster point `xInf ∈ Set.univ.pi X`. -/
theorem exists_mapClusterPt_bmmIter_of_compact_levelSet {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi X)
    (hlevel : IsCompact {x ∈ Set.univ.pi X | f x₀ ≤ f x}) :
    ∃ xInf ∈ Set.univ.pi X, MapClusterPt xInf atTop (bmmIter update x₀) := by
  have hmem : ∀ t, bmmIter update x₀ t ∈ {x ∈ Set.univ.pi X | f x₀ ≤ f x} := fun t ↦
    ⟨bmmIter_mem (fun i z hz ↦ (hupd i z hz).1) hx₀ t,
      monotone_obj_bmmIter hbm hupd hx₀ (Nat.zero_le t)⟩
  have hfreq : ∃ᶠ t : ℕ in (atTop : Filter ℕ),
      bmmIter update x₀ t ∈ {x ∈ Set.univ.pi X | f x₀ ≤ f x} :=
    Frequently.of_forall hmem
  obtain ⟨xInf, hxInf, hcl⟩ := hlevel.exists_mapClusterPt_of_frequently hfreq
  exact ⟨xInf, hxInf.1, hcl⟩

/-- When each constraint block `X i` is compact and `x₀ ∈ Set.univ.pi X`, the BMM outer iterate
sequence admits at least one cluster point `xInf ∈ Set.univ.pi X`. -/
theorem exists_mapClusterPt_bmmIter {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)}
    (hcomp : ∀ i, IsCompact (X i))
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X, update i z ∈ X i)
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi X) :
    ∃ xInf ∈ Set.univ.pi X, MapClusterPt xInf atTop (bmmIter update x₀) :=
  (isCompact_univ_pi hcomp).exists_mapClusterPt_of_frequently
    (Frequently.of_forall (bmmIter_mem hupd hx₀))

/-- At any feasible cluster point `xInf ∈ Set.univ.pi X` of `bmmIter update x₀`, the entire
monotone sequence of objective values `k ↦ f (bmmIter update x₀ k)` converges to `f xInf`. -/
theorem tendsto_obj_bmmIter_of_mapClusterPt {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ i, E i} (hxInf_mem : xInf ∈ Set.univ.pi X)
    (hxInf : MapClusterPt xInf atTop (bmmIter update x₀)) :
    Tendsto (fun k ↦ f (bmmIter update x₀ k)) atTop (𝓝 (f xInf)) :=
  tendsto_of_monotone_of_mapClusterPt (monotone_obj_bmmIter hbm hupd hx₀)
    (mapClusterPt_comp_continuousOn hbm.continuousOn_obj hxInf_mem
      (bmmIter_mem (fun i z hz ↦ (hupd i z hz).1) hx₀) hxInf)

/-- At any feasible cluster point `xInf ∈ Set.univ.pi X` of `bmmIter update x₀`, the limit value
`f xInf` equals the supremum `⨆ t, f (bmmIter update x₀ t)`. -/
theorem tendsto_obj_bmmIter_eq_iSup {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ i, E i} (hxInf_mem : xInf ∈ Set.univ.pi X)
    (hxInf : MapClusterPt xInf atTop (bmmIter update x₀)) :
    f xInf = ⨆ t : ℕ, f (bmmIter update x₀ t) := by
  have ha : Monotone (fun t ↦ f (bmmIter update x₀ t)) := monotone_obj_bmmIter hbm hupd hx₀
  have hlim : Tendsto (fun t ↦ f (bmmIter update x₀ t)) atTop (𝓝 (f xInf)) :=
    tendsto_obj_bmmIter_of_mapClusterPt hbm hupd hx₀ hxInf_mem hxInf
  have hcl : MapClusterPt (f xInf) atTop (fun t ↦ f (bmmIter update x₀ t)) :=
    mapClusterPt_comp_continuousOn hbm.continuousOn_obj hxInf_mem
      (bmmIter_mem (fun i z hz ↦ (hupd i z hz).1) hx₀) hxInf
  have hbdd : BddAbove (range fun t ↦ f (bmmIter update x₀ t)) := by
    refine ⟨f xInf, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact isClosed_Ici.mem_of_mapClusterPt hcl (eventually_atTop.mpr ⟨t, fun _ hn ↦ ha hn⟩)
  exact tendsto_nhds_unique hlim (tendsto_atTop_ciSup ha hbdd)

/-- At any feasible cluster point `xInf ∈ Set.univ.pi X` of `bmmIter update x₀` and any inner step
`k : ℕ`, the inner-sweep objective sequence `t ↦ f (bmmPartialCycle update k (bmmIter update x₀ t))`
converges to `f xInf`. -/
theorem tendsto_obj_bmmPartialCycle_of_mapClusterPt {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} (hbm : IsBlockMinorizer X f g)
    {update : ∀ i : Fin m, (∀ j, E j) → E i}
    (hupd : ∀ i, ∀ z ∈ Set.univ.pi X,
      update i z ∈ X i ∧ IsMaxOn (fun y ↦ g i y z) (X i) (update i z))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ i, E i} (hxInf_mem : xInf ∈ Set.univ.pi X)
    (hxInf : MapClusterPt xInf atTop (bmmIter update x₀)) (k : ℕ) :
    Tendsto (fun t ↦ f (bmmPartialCycle update k (bmmIter update x₀ t))) atTop (𝓝 (f xInf)) := by
  have hlim : Tendsto (fun t ↦ f (bmmIter update x₀ t)) atTop (𝓝 (f xInf)) :=
    tendsto_obj_bmmIter_of_mapClusterPt hbm hupd hx₀ hxInf_mem hxInf
  have hsucc : Tendsto (fun t ↦ f (bmmIter update x₀ (t + 1))) atTop (𝓝 (f xInf)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hupd_mem : ∀ i, ∀ z ∈ Set.univ.pi X, update i z ∈ X i :=
    fun i z hz ↦ (hupd i z hz).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hsucc
    (fun t ↦ le_obj_bmmPartialCycle hbm hupd (bmmIter_mem hupd_mem hx₀ t) k) fun t ↦ ?_
  rw [bmmIter_succ]
  rcases le_total k m with hkm | hmk
  · exact monotone_obj_bmmPartialCycle hbm hupd (bmmIter_mem hupd_mem hx₀ t) hkm
  · rw [bmmPartialCycle_eq_of_le update (bmmIter update x₀ t) hmk]

end ClusterAndObjectiveConvergence

end PaperLib.Optimization
