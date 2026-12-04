module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometrically Stretched One-Dimensional Grids and Stretching Ratio Existence

This module develops the exact algebra and geometry of geometrically stretched one-dimensional
finite-difference and finite-volume grids:

1. **Grid geometry and self-similarity**: cell widths `geomGridSpacing`, geometric ratio sums
   `geomRatioSum`, cumulative grid lengths `geomGridLength`, primary nodes `geomGridNode`,
   midpoint-staggered nodes `geomStaggeredNode`, strict monotonicity, self-similarity under index
   translation, the nonuniform midpoint offset identity showing that staggered-node midpoints do
   not coincide with primary nodes whenever `r ≠ 1`, and Mulder's ceiling cell-count formula.
2. **Exact stretching ratio**: strict monotonicity of `geomRatioSum` on `[0, ∞)` for `2 ≤ n`,
   the necessary domain bound `n * dx < L` for `1 < r`, and existence and uniqueness of the exact
   stretching ratio `r* > 1` satisfying `geomGridLength dx r* n = L`.

## Main declarations

* `NumericalAnalysis.geomGridSpacing`, `NumericalAnalysis.geomRatioSum`,
  `NumericalAnalysis.geomGridLength`, `NumericalAnalysis.geomGridNode`,
  `NumericalAnalysis.geomStaggeredNode`: geometric grid spacings, ratio sums, cumulative lengths,
  primary nodes, and midpoint-staggered nodes.
* `NumericalAnalysis.geomGridLength_eq_div`, `NumericalAnalysis.geomGridNode_sub_self`,
  `NumericalAnalysis.geomGridNode_strictMono`, `NumericalAnalysis.geomGridNode_add_sub`,
  `NumericalAnalysis.geomStaggeredNode_add_sub`, `NumericalAnalysis.geomStaggeredNode_eq`,
  `NumericalAnalysis.geomStaggeredNode_succ_sub`,
  `NumericalAnalysis.midpoint_geomStaggered_sub_geomGridNode`,
  `NumericalAnalysis.midpoint_geomStaggered_ne_geomGridNode`,
  `NumericalAnalysis.geomGridLength_ceil_mulder`: closed-form length, strict monotonicity,
  self-similarity, staggered-midpoint inconsistency, and Mulder's ceiling cell-count bounds.
* `NumericalAnalysis.strictMonoOn_geomRatioSum`,
  `NumericalAnalysis.lt_of_geomGridLength_eq`,
  `NumericalAnalysis.existsUnique_geomStretchRatio`: existence and uniqueness of the stretching
  ratio `r* > 1`.
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Geometric Grid Nodes, Spacings, Total Length, and Midpoint Staggering -/

section GeometricGrid

/-- Width `dx * r ^ k` of the `k`-th cell on a geometrically stretched 1D grid with initial cell
width `dx` and stretching ratio `r`. -/
def geomGridSpacing (dx r : ℝ) (k : ℕ) : ℝ := dx * r ^ k

/-- Definitional unfolding of `NumericalAnalysis.geomGridSpacing`. -/
theorem geomGridSpacing_def (dx r : ℝ) (k : ℕ) : geomGridSpacing dx r k = dx * r ^ k := rfl

@[simp, grind =]
theorem geomGridSpacing_zero (dx r : ℝ) : geomGridSpacing dx r 0 = dx := by
  simp [geomGridSpacing_def]

@[simp, grind =]
theorem geomGridSpacing_succ (dx r : ℝ) (k : ℕ) :
    geomGridSpacing dx r (k + 1) = geomGridSpacing dx r k * r := by
  simp [geomGridSpacing_def, pow_succ, mul_assoc]

/-- Positivity of every geometric grid cell width when `0 < dx` and `0 < r`. -/
theorem geomGridSpacing_pos {dx r : ℝ} (hdx : 0 < dx) (hr : 0 < r) (k : ℕ) :
    0 < geomGridSpacing dx r k := by
  rw [geomGridSpacing_def]
  exact mul_pos hdx (pow_pos hr k)

/-- Geometric ratio sum `∑ j ∈ Finset.range n, r ^ j` for `n` cells with stretching ratio `r`. -/
def geomRatioSum (n : ℕ) (r : ℝ) : ℝ := ∑ j ∈ Finset.range n, r ^ j

/-- Definitional unfolding of `NumericalAnalysis.geomRatioSum`. -/
theorem geomRatioSum_def (n : ℕ) (r : ℝ) : geomRatioSum n r = ∑ j ∈ Finset.range n, r ^ j := rfl

@[simp, grind =]
theorem geomRatioSum_zero (r : ℝ) : geomRatioSum 0 r = 0 := by simp [geomRatioSum_def]

@[simp, grind =]
theorem geomRatioSum_succ (n : ℕ) (r : ℝ) :
    geomRatioSum (n + 1) r = geomRatioSum n r + r ^ n := by
  simp [geomRatioSum_def, Finset.sum_range_succ]

@[simp, grind =]
theorem geomRatioSum_one (n : ℕ) : geomRatioSum n 1 = n := by simp [geomRatioSum_def]

/-- Telescoping product identity `geomRatioSum n r * (r - 1) = r ^ n - 1`. -/
theorem geomRatioSum_mul_sub_one (n : ℕ) (r : ℝ) : geomRatioSum n r * (r - 1) = r ^ n - 1 := by
  rw [geomRatioSum_def, geom_sum_mul]

/-- Closed-form ratio sum `geomRatioSum n r = (r ^ n - 1) / (r - 1)` for `r ≠ 1`. -/
theorem geomRatioSum_eq_div (n : ℕ) {r : ℝ} (hr : r ≠ 1) :
    geomRatioSum n r = (r ^ n - 1) / (r - 1) := by
  rw [geomRatioSum_def, geom_sum_eq hr]

/-- Additive self-similarity of `geomRatioSum`:
`geomRatioSum (i + j) r = geomRatioSum i r + r ^ i * geomRatioSum j r`. -/
theorem geomRatioSum_add (i j : ℕ) (r : ℝ) :
    geomRatioSum (i + j) r = geomRatioSum i r + r ^ i * geomRatioSum j r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, geomRatioSum_succ, ih, geomRatioSum_succ, mul_add, pow_add]
    ring

/-- Lower bound `1 ≤ geomRatioSum n r` for `1 ≤ n` and `0 ≤ r`. -/
theorem one_le_geomRatioSum {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) :
    1 ≤ geomRatioSum n r := by
  rw [geomRatioSum_def]
  have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simpa using Finset.single_le_sum (f := fun j ↦ r ^ j) (fun j _ ↦ pow_nonneg hr j) h0

/-- Positivity of `geomRatioSum n r` for `1 ≤ n` and `0 ≤ r`. -/
theorem geomRatioSum_pos {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) : 0 < geomRatioSum n r :=
  lt_of_lt_of_le zero_lt_one (one_le_geomRatioSum hn hr)

/-- Total length `dx * geomRatioSum n r` of the first `n` cells on a geometric grid with initial
width `dx` and stretching ratio `r`. -/
def geomGridLength (dx r : ℝ) (n : ℕ) : ℝ := dx * geomRatioSum n r

/-- Definitional unfolding of `NumericalAnalysis.geomGridLength`. -/
theorem geomGridLength_def (dx r : ℝ) (n : ℕ) :
    geomGridLength dx r n = dx * geomRatioSum n r := rfl

@[simp, grind =]
theorem geomGridLength_zero (dx r : ℝ) : geomGridLength dx r 0 = 0 := by simp [geomGridLength_def]

@[simp, grind =]
theorem geomGridLength_succ (dx r : ℝ) (n : ℕ) :
    geomGridLength dx r (n + 1) = geomGridLength dx r n + geomGridSpacing dx r n := by
  simp [geomGridLength_def, geomGridSpacing_def, mul_add]

@[simp, grind =]
theorem geomGridLength_ratio_one (dx : ℝ) (n : ℕ) : geomGridLength dx 1 n = dx * n := by
  simp [geomGridLength_def]

/-- Closed-form cumulative grid length `geomGridLength dx r n = dx * ((r ^ n - 1) / (r - 1))` for
`r ≠ 1`. -/
theorem geomGridLength_eq_div (dx : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    geomGridLength dx r n = dx * ((r ^ n - 1) / (r - 1)) := by
  rw [geomGridLength_def, geomRatioSum_eq_div n hr]

/-- Additive self-similarity of cumulative grid length:
`geomGridLength dx r (i + j) = geomGridLength dx r i + r ^ i * geomGridLength dx r j`. -/
theorem geomGridLength_add (dx r : ℝ) (i j : ℕ) :
    geomGridLength dx r (i + j) = geomGridLength dx r i + r ^ i * geomGridLength dx r j := by
  rw [geomGridLength_def, geomGridLength_def, geomGridLength_def, geomRatioSum_add]
  ring

/-- Positivity of cumulative grid length when `0 < dx`, `0 ≤ r`, and `1 ≤ n`. -/
theorem geomGridLength_pos {dx r : ℝ} {n : ℕ} (hdx : 0 < dx) (hr : 0 ≤ r) (hn : 1 ≤ n) :
    0 < geomGridLength dx r n := by
  rw [geomGridLength_def]
  exact mul_pos hdx (geomRatioSum_pos hn hr)

/-- Primary node `x₀ + geomGridLength dx r k` at index `k` of a geometrically stretched 1D grid
starting at `x₀` with initial cell width `dx` and stretching ratio `r`. -/
def geomGridNode (x₀ dx r : ℝ) (k : ℕ) : ℝ := x₀ + geomGridLength dx r k

/-- Definitional unfolding of `NumericalAnalysis.geomGridNode`. -/
theorem geomGridNode_def (x₀ dx r : ℝ) (k : ℕ) :
    geomGridNode x₀ dx r k = x₀ + geomGridLength dx r k := rfl

@[simp, grind =]
theorem geomGridNode_zero (x₀ dx r : ℝ) : geomGridNode x₀ dx r 0 = x₀ := by simp [geomGridNode_def]

@[simp, grind =]
theorem geomGridNode_succ (x₀ dx r : ℝ) (k : ℕ) :
    geomGridNode x₀ dx r (k + 1) = geomGridNode x₀ dx r k + geomGridSpacing dx r k := by
  simp [geomGridNode_def, add_assoc]

/-- Displacement of the `n`-th primary node from the origin `x₀` equals `geomGridLength dx r n`. -/
theorem geomGridNode_sub_self (x₀ dx r : ℝ) (n : ℕ) :
    geomGridNode x₀ dx r n - x₀ = geomGridLength dx r n := by
  simp [geomGridNode_def]

/-- Strict monotonicity of the primary geometric grid nodes when `0 < dx` and `0 < r`. -/
theorem geomGridNode_strictMono {x₀ dx r : ℝ} (hdx : 0 < dx) (hr : 0 < r) :
    StrictMono (geomGridNode x₀ dx r) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [geomGridNode_succ]
  linarith [geomGridSpacing_pos hdx hr k]

/-- Self-similarity of primary geometric grid nodes under index shift:
`x_{i + j} - x_i = r ^ i * geomGridLength dx r j`. -/
theorem geomGridNode_add_sub (x₀ dx r : ℝ) (i j : ℕ) :
    geomGridNode x₀ dx r (i + j) - geomGridNode x₀ dx r i = r ^ i * geomGridLength dx r j := by
  rw [geomGridNode_def, geomGridNode_def, geomGridLength_add]
  ring

/-- Midpoint-staggered node `(x_k + x_{k+1}) / 2` centered in cell `k` of a geometric grid. -/
noncomputable def geomStaggeredNode (x₀ dx r : ℝ) (k : ℕ) : ℝ :=
  (geomGridNode x₀ dx r k + geomGridNode x₀ dx r (k + 1)) / 2

/-- Definitional unfolding of `NumericalAnalysis.geomStaggeredNode`. -/
theorem geomStaggeredNode_def (x₀ dx r : ℝ) (k : ℕ) :
    geomStaggeredNode x₀ dx r k = (geomGridNode x₀ dx r k + geomGridNode x₀ dx r (k + 1)) / 2 :=
  rfl

/-- Explicit offset of the `k`-th staggered node from the `k`-th primary node:
`x_{k + 1/2} = x_k + dx * r ^ k / 2`. -/
theorem geomStaggeredNode_eq (x₀ dx r : ℝ) (k : ℕ) :
    geomStaggeredNode x₀ dx r k = geomGridNode x₀ dx r k + dx * r ^ k / 2 := by
  rw [geomStaggeredNode_def, geomGridNode_succ, geomGridSpacing_def]
  ring

/-- Self-similarity of midpoint-staggered nodes under index shift:
`x_{i + j + 1/2} - x_i = r ^ i * geomStaggeredNode 0 dx r j`. -/
theorem geomStaggeredNode_add_sub (x₀ dx r : ℝ) (i j : ℕ) :
    geomStaggeredNode x₀ dx r (i + j) - geomGridNode x₀ dx r i =
      r ^ i * geomStaggeredNode 0 dx r j := by
  rw [geomStaggeredNode_eq, geomStaggeredNode_eq, geomGridNode_def 0, zero_add]
  have h1 := geomGridNode_add_sub x₀ dx r i j
  rw [pow_add]
  linarith

/-- Spacing between consecutive midpoint-staggered nodes:
`x_{k + 3/2} - x_{k + 1/2} = dx * r ^ k * (1 + r) / 2`. -/
theorem geomStaggeredNode_succ_sub (x₀ dx r : ℝ) (k : ℕ) :
    geomStaggeredNode x₀ dx r (k + 1) - geomStaggeredNode x₀ dx r k =
      dx * r ^ k * (1 + r) / 2 := by
  rw [geomStaggeredNode_eq, geomStaggeredNode_eq, geomGridNode_succ, geomGridSpacing_def, pow_succ]
  ring

/-- Midpoint offset between the average of two adjacent staggered nodes and the shared primary node:
`(x_{k + 1/2} + x_{k + 3/2}) / 2 - x_{k + 1} = dx * r ^ k * (r - 1) / 4`. -/
theorem midpoint_geomStaggered_sub_geomGridNode (x₀ dx r : ℝ) (k : ℕ) :
    (geomStaggeredNode x₀ dx r k + geomStaggeredNode x₀ dx r (k + 1)) / 2 -
      geomGridNode x₀ dx r (k + 1) = dx * r ^ k * (r - 1) / 4 := by
  rw [geomStaggeredNode_eq, geomStaggeredNode_eq, geomGridNode_succ, geomGridSpacing_def, pow_succ]
  ring

/-- Nonuniform midpoint inconsistency: whenever `dx ≠ 0`, `r ≠ 0`, and `r ≠ 1`, the midpoint of
two consecutive staggered nodes does not coincide with the intervening primary node `x_{k+1}`. -/
theorem midpoint_geomStaggered_ne_geomGridNode {x₀ dx r : ℝ}
    (hdx : dx ≠ 0) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (k : ℕ) :
    (geomStaggeredNode x₀ dx r k + geomStaggeredNode x₀ dx r (k + 1)) / 2 ≠
      geomGridNode x₀ dx r (k + 1) := by
  intro heq
  have hsub := sub_eq_zero.mpr heq
  rw [midpoint_geomStaggered_sub_geomGridNode] at hsub
  have hnum : dx * r ^ k * (r - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdx (pow_ne_zero k hr0)) (sub_ne_zero.mpr hr1)
  exact div_ne_zero hnum (by norm_num) hsub

/-- Mulder's ceiling cell-count formula: for `0 < dx`, `0 < L`, and `1 < r`, setting
`n = ⌈log(1 + (L / dx)(r - 1)) / log r⌉` gives the smallest cell count whose total geometric grid
length covers `L`: `L ≤ geomGridLength dx r n`, while `geomGridLength dx r (n - 1) < L` whenever
`1 ≤ n`. -/
theorem geomGridLength_ceil_mulder {dx L r : ℝ} (hdx : 0 < dx) (hL : 0 < L) (hr : 1 < r) :
    let n := Nat.ceil (Real.log (1 + L / dx * (r - 1)) / Real.log r)
    L ≤ geomGridLength dx r n ∧ (1 ≤ n → geomGridLength dx r (n - 1) < L) := by
  intro n
  have hr1 : r ≠ 1 := ne_of_gt hr
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hsub : 0 < r - 1 := sub_pos.mpr hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have harg : 0 < 1 + L / dx * (r - 1) := by positivity
  refine ⟨?_, ?_⟩
  · have hlog : Real.log (1 + L / dx * (r - 1)) ≤ Real.log (r ^ n) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlogr).mp (Nat.le_ceil _)
    have hpow := (Real.log_le_log_iff harg (pow_pos hr0 n)).mp hlog
    rw [geomGridLength_eq_div dx hr1 n]
    have h2 : L / dx ≤ (r ^ n - 1) / (r - 1) := (le_div_iff₀ hsub).mpr (by linarith)
    simpa [mul_div_cancel₀ _ (ne_of_gt hdx)] using mul_le_mul_of_nonneg_left h2 hdx.le
  · intro hn
    have hlt_real : ((n - 1 : ℕ) : ℝ) < Real.log (1 + L / dx * (r - 1)) / Real.log r :=
      Nat.lt_ceil.mp (by dsimp only [n]; omega)
    have hlog : Real.log (r ^ (n - 1)) < Real.log (1 + L / dx * (r - 1)) := by
      rw [Real.log_pow]
      exact (lt_div_iff₀ hlogr).mp hlt_real
    have hpow := (Real.log_lt_log_iff (pow_pos hr0 (n - 1)) harg).mp hlog
    rw [geomGridLength_eq_div dx hr1 (n - 1)]
    have h2 : (r ^ (n - 1) - 1) / (r - 1) < L / dx := (div_lt_iff₀ hsub).mpr (by linarith)
    simpa [mul_div_cancel₀ _ (ne_of_gt hdx)] using mul_lt_mul_of_pos_left h2 hdx

end GeometricGrid

/-! ### 2. Existence and Uniqueness of the Exact Stretching Ratio -/

section StretchRatioUniqueness

/-- Strict monotonicity of `geomRatioSum n` on `[0, ∞)` whenever `2 ≤ n`. -/
theorem strictMonoOn_geomRatioSum {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (geomRatioSum n) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [geomRatioSum_def, geomRatioSum_def]
  refine Finset.sum_lt_sum (fun j _ ↦ pow_le_pow_left₀ ha hab.le j) ?_
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simpa using hab

/-- Necessary domain length condition: if `2 ≤ n`, `0 < dx`, and `1 < r`, then a geometric grid
of length `L = geomGridLength dx r n` strictly exceeds the uniform length `n * dx`. -/
theorem lt_of_geomGridLength_eq {n : ℕ} {dx r L : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hr : 1 < r) (hL : geomGridLength dx r n = L) :
    (n : ℝ) * dx < L := by
  have hsum : (n : ℝ) < geomRatioSum n r := by
    have hlt := strictMonoOn_geomRatioSum hn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hr
    simpa [geomRatioSum_one] using hlt
  have hmul : dx * (n : ℝ) < dx * geomRatioSum n r := mul_lt_mul_of_pos_left hsum hdx
  rw [← geomGridLength_def, hL] at hmul
  linarith

/-- Existence and uniqueness of the exact geometric stretching ratio `r* > 1` achieving total
length `L` over `n ≥ 2` cells with initial width `dx > 0` whenever `n * dx < L`. -/
theorem existsUnique_geomStretchRatio {n : ℕ} {dx L : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : (n : ℝ) * dx < L) :
    ∃! r : ℝ, 1 < r ∧ geomGridLength dx r n = L := by
  set R : ℝ := max 2 (L / dx)
  have h2R : (2 : ℝ) ≤ R := le_max_left 2 (L / dx)
  have h1R : (1 : ℝ) ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hcont : Continuous (fun r ↦ geomGridLength dx r n) := by
    have heq : (fun r ↦ geomGridLength dx r n) = fun r ↦ dx * ∑ j ∈ Finset.range n, r ^ j := by
      ext r; rw [geomGridLength_def, geomRatioSum_def]
    rw [heq]; fun_prop
  have hf1 : geomGridLength dx 1 n < L := by rw [geomGridLength_ratio_one]; linarith
  have hfR : L ≤ geomGridLength dx R n := by
    have hRle : R ≤ geomRatioSum n R := by
      rw [geomRatioSum_def]
      simpa using Finset.single_le_sum (f := fun j ↦ R ^ j) (fun j _ ↦ pow_nonneg hR0 j)
        (Finset.mem_range.mpr (by omega : 1 < n))
    have hmul : dx * (L / dx) ≤ dx * geomRatioSum n R :=
      mul_le_mul_of_nonneg_left (le_trans (le_max_right 2 (L / dx)) hRle) hdx.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hdx), ← geomGridLength_def] at hmul
  obtain ⟨r, hrIcc, hrEq⟩ :=
    intermediate_value_Icc h1R hcont.continuousOn (⟨hf1.le, hfR⟩ : L ∈ Set.Icc _ _)
  dsimp only at hrEq
  have hr_gt : 1 < r := by
    rcases eq_or_lt_of_le hrIcc.1 with h1 | h1
    · exfalso; rw [← h1] at hrEq; linarith
    · exact h1
  refine ⟨r, ⟨hr_gt, hrEq⟩, ?_⟩
  rintro r' ⟨hr'_gt, hr'_eq⟩
  have hsum_eq : geomRatioSum n r' = geomRatioSum n r := by
    have hlen : dx * geomRatioSum n r' = dx * geomRatioSum n r := by
      rw [← geomGridLength_def, ← geomGridLength_def, hr'_eq, hrEq]
    exact mul_left_cancel₀ (ne_of_gt hdx) hlen
  exact (strictMonoOn_geomRatioSum hn).injOn
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hsum_eq

end StretchRatioUniqueness

end NumericalAnalysis
