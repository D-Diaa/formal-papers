module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Totally Unimodular Binary Equality Polyhedra and Threshold Functions

Foundational relaxation and piecewise-linear threshold infrastructure for multiparametric robust
combinatorial optimization:

1. **Totally unimodular binary equality polyhedra (`PaperLib.Optimization.binaryEqFeasible`,
   `PaperLib.Optimization.boxEqRelaxation`)**: binary equality feasible sets
   `{x ∈ {0, 1}^n | A x = b}` and their `[0, 1]^n` linear relaxations
   `{x ∈ [0, 1]^n | A x = b}` for integer matrices `A : Matrix m n ℤ` and integer right-hand
   sides `b : m → ℤ`. When `A` is totally unimodular over finite `m` and `n`, every extreme point
   of `boxEqRelaxation A b` (and every extreme point of any optimal face of `boxEqRelaxation A b`)
   lies in `binaryEqFeasible A b`, linear minimization over `boxEqRelaxation A b` attains its
   minimum at a binary extreme point, and the LP relaxation infimum equals the binary infimum.
   A concrete `1 × 2` totally unimodular sharpness theorem shows that non-extreme optimal
   solutions of `boxEqRelaxation A b` need not be binary.
2. **Piecewise-linear convex threshold functions (`PaperLib.Optimization.thresholdPiecewise`)**:
   continuous functions `π ↦ γ * π + ∑ j, u j * max 0 (v j - π)` arising from dualizing unit-box
   budgeted uncertainty sets, their global convexity on `ℝ` and `[0, ∞)` for `u ≥ 0`, exact
   piecewise affine representation and monotonicity of slopes on ordered breakpoints
   `v : Fin q → ℝ`, discrete minimum attainment over `{(0 : ℝ)} ∪ Set.range v` on `[0, ∞)` for
   `0 ≤ γ`, a private `Fin 2` corner witness, and a concrete `Fin 2` non-convexity result for
   negative weights.

## Main definitions

- `PaperLib.Optimization.binaryEqFeasible`, `PaperLib.Optimization.boxEqRelaxation`: binary equality
  feasible set `{x ∈ {0, 1}^n | A x = b}` and its `[0, 1]^n` LP relaxation.
- `PaperLib.Optimization.thresholdPiecewise`: piecewise-linear threshold function
  `π ↦ γ * π + ∑ j, u j * max 0 (v j - π)`.

## Main results

- **Binary equality feasible sets and box relaxations**:
  `PaperLib.Optimization.binaryEqFeasible_def`, `PaperLib.Optimization.mem_binaryEqFeasible_iff`,
  `PaperLib.Optimization.finite_binaryEqFeasible`, `PaperLib.Optimization.boxEqRelaxation_def`,
  `PaperLib.Optimization.mem_boxEqRelaxation_iff`,
  `PaperLib.Optimization.binaryEqFeasible_subset_boxEqRelaxation`,
  `PaperLib.Optimization.convex_boxEqRelaxation`, `PaperLib.Optimization.isClosed_boxEqRelaxation`,
  `PaperLib.Optimization.isCompact_boxEqRelaxation`,
  `PaperLib.Optimization.isBounded_boxEqRelaxation`.
- **Totally unimodular exactness and sharpness**:
  `PaperLib.Optimization.IsTotallyUnimodular.extremePoints_boxEqRelaxation_subset_binaryEqFeasible`,
  `PaperLib.Optimization.IsTotallyUnimodular.extremePoints_optimalFace_subset_binaryEqFeasible`,
  `PaperLib.Optimization.IsTotallyUnimodular.exists_mem_extremePoints_boxEqRelaxation_isLeast`,
  `PaperLib.Optimization.IsTotallyUnimodular.binaryEqFeasible_nonempty_iff`,
  `PaperLib.Optimization.IsTotallyUnimodular.sInf_boxEqRelaxation_eq_binaryEqFeasible`,
  `PaperLib.Optimization.IsTotallyUnimodular.exists_binary_optimal_of_boxEqRelaxation`,
  `PaperLib.Optimization.exists_nonbinary_optimal_boxEqRelaxation_fin2`.
- **Piecewise-linear threshold functions**:
  `PaperLib.Optimization.thresholdPiecewise_def`, `PaperLib.Optimization.thresholdPiecewise_apply`,
  `PaperLib.Optimization.continuous_thresholdPiecewise`,
  `PaperLib.Optimization.convexOn_thresholdPiecewise`,
  `PaperLib.Optimization.convexOn_Ici_thresholdPiecewise`,
  `PaperLib.Optimization.strictMono_cons_zero`,
  `PaperLib.Optimization.thresholdPiecewise_eq_piece`,
  `PaperLib.Optimization.thresholdPiecewise_eq_tail`,
  `PaperLib.Optimization.thresholdPiecewise_slope_mono`,
  `PaperLib.Optimization.thresholdPiecewise_slope_strictMono`,
  `PaperLib.Optimization.exists_mem_zero_union_range_isLeast_thresholdPiecewise`,
  `PaperLib.Optimization.not_convexOn_thresholdPiecewise_neg_weight_fin2`.

## References

- George L. Nemhauser and Laurence A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, `DOI: 10.1002/9781118627372`.
- Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Springer, 2014, `DOI: 10.1007/978-3-319-11008-0`.
- Alejandro Crema, *The multiparametric 0–1-integer linear programming problem: A unified
  approach*, European Journal of Operational Research, 2002, `DOI: 10.1016/s0377-2217(01)00163-1`.
- J. P. Evans and Ralph E. Steuer, *A revised simplex method for linear multiple objective
  programs*, Mathematical Programming, 1973, `DOI: 10.1007/bf01580111`.
- Tomasz Radzik, *Fractional Combinatorial Optimization*, in *Handbook of Combinatorial
  Optimization*, Springer, 1998, `DOI: 10.1007/978-1-4613-0303-9_6`.
-/

public section

open scoped Matrix
open Optimization (IsBinary isBinary_iff)

namespace PaperLib.Optimization

/-! ### Binary equality polyhedra and box relaxations -/

section BinaryEqPolyhedra

/-- Binary equality feasible set `{x : n → ℝ | (∀ j, IsBinary (x j)) ∧ A *ᵥ x = b}`
associated with an integer matrix `A : Matrix m n ℤ` and integer right-hand side `b : m → ℤ`. -/
def binaryEqFeasible {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) : Set (n → ℝ) :=
  {x | (∀ j, IsBinary (x j)) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ)}

/-- Definitional equality for `binaryEqFeasible`. -/
lemma binaryEqFeasible_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    binaryEqFeasible A b =
      {x | (∀ j, IsBinary (x j)) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ)} := by
  rfl

/-- Membership characterization for `binaryEqFeasible`. -/
@[grind =]
lemma mem_binaryEqFeasible_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {b : m → ℤ}
    {x : n → ℝ} :
    x ∈ binaryEqFeasible A b ↔
      (∀ j, IsBinary (x j)) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ) :=
  Iff.rfl

/-- Every binary equality feasible set over a finite variable type `n` is finite. -/
theorem finite_binaryEqFeasible {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    (binaryEqFeasible A b).Finite := by
  have hsub : binaryEqFeasible A b ⊆ Set.pi Set.univ fun _ : n ↦ ({1, 0} : Set ℝ) := by
    rintro x hx j -
    rw [mem_binaryEqFeasible_iff] at hx
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using
      (isBinary_iff (x j)).mp (hx.1 j)
  exact (Set.Finite.pi fun _ : n ↦ (Set.finite_singleton (0 : ℝ)).insert 1).subset hsub

/-- Unit-box LP relaxation `{x : n → ℝ | (∀ j, x j ∈ [0, 1]) ∧ A *ᵥ x = b}` of the binary
equality feasible set `binaryEqFeasible A b`. -/
def boxEqRelaxation {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) : Set (n → ℝ) :=
  {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ)}

/-- Definitional equality for `boxEqRelaxation`. -/
lemma boxEqRelaxation_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    boxEqRelaxation A b =
      {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ)} := by
  rfl

/-- Membership characterization for `boxEqRelaxation`. -/
@[grind =]
lemma mem_boxEqRelaxation_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {b : m → ℤ}
    {x : n → ℝ} :
    x ∈ boxEqRelaxation A b ↔
      (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (b i : ℝ) :=
  Iff.rfl

/-- Every binary equality feasible point belongs to the unit-box relaxation `boxEqRelaxation`. -/
theorem binaryEqFeasible_subset_boxEqRelaxation {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    binaryEqFeasible A b ⊆ boxEqRelaxation A b :=
  fun _ ⟨hb, hAx⟩ ↦ ⟨fun j ↦ (hb j).mem_Icc, hAx⟩

private lemma boxEqRelaxation_eq_box_inter {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    boxEqRelaxation A b =
      {x : n → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun i ↦ (b i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b i : ℝ))} := by
  ext x
  rw [mem_boxEqRelaxation_iff, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Int.cast_zero, Int.cast_one, Set.mem_Icc]
  constructor
  · rintro ⟨hbox, hAx⟩
    refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, ?_, ?_⟩ <;>
      intro i <;> rw [congrFun hAx i]
  · rintro ⟨h0, h1, hlo, hhi⟩
    exact ⟨fun j ↦ ⟨h0 j, h1 j⟩, funext fun i ↦ le_antisymm (hhi i) (hlo i)⟩

/-- The unit-box equality relaxation `boxEqRelaxation A b` is convex. -/
theorem convex_boxEqRelaxation {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    Convex ℝ (boxEqRelaxation A b) := by
  intro x hx y hy a b' ha hb hab
  rw [mem_boxEqRelaxation_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 j).1, (hy.1 j).1], by nlinarith [(hx.1 j).2, (hy.1 j).2]⟩
  · ext i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, congrFun hx.2 i, congrFun hy.2 i]
    linear_combination (b i : ℝ) * hab

/-- The unit-box equality relaxation `boxEqRelaxation A b` is closed in `n → ℝ`. -/
theorem isClosed_boxEqRelaxation {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    IsClosed (boxEqRelaxation A b) := by
  have heq : boxEqRelaxation A b =
      (⋂ j : n, {x : n → ℝ | 0 ≤ x j ∧ x j ≤ 1}) ∩
        ⋂ i : m, {x : n → ℝ | (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = (b i : ℝ)} := by
    ext x
    simp [mem_boxEqRelaxation_iff, funext_iff]
  rw [heq]
  refine (isClosed_iInter fun j ↦ ?_).inter (isClosed_iInter fun i ↦ ?_)
  · exact (isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (continuous_apply j) continuous_const)
  · have hcont : Continuous (fun x : n → ℝ ↦ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j)
    exact isClosed_eq hcont continuous_const

/-- The unit-box equality relaxation `boxEqRelaxation A b` is compact in `n → ℝ`. -/
theorem isCompact_boxEqRelaxation {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    IsCompact (boxEqRelaxation A b) :=
  (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_boxEqRelaxation A b) fun _ hx j _ ↦ hx.1 j

/-- The unit-box equality relaxation `boxEqRelaxation A b` is bounded in `n → ℝ`. -/
theorem isBounded_boxEqRelaxation {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    Bornology.IsBounded (boxEqRelaxation A b) :=
  (isCompact_boxEqRelaxation A b).isBounded

end BinaryEqPolyhedra

/-! ### Totally unimodular exactness and sharpness -/

section TotallyUnimodularRelaxation

private noncomputable def dotContinuousLinearMap {n : Type*} [Fintype n] (c : n → ℝ) :
    (n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    { toFun := fun x ↦ c ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add c x y
      map_smul' := fun r x ↦ dotProduct_smul r c x }
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))

namespace IsTotallyUnimodular

/-- **Hoffman–Kruskal extreme-point binarity**: if `A : Matrix m n ℤ` is totally unimodular over
finite `m` and `n`, then every extreme point of `boxEqRelaxation A b` is binary and hence lies in
`binaryEqFeasible A b`. -/
theorem extremePoints_boxEqRelaxation_subset_binaryEqFeasible
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    Set.extremePoints ℝ (boxEqRelaxation A b) ⊆ binaryEqFeasible A b := by
  intro x hx
  have hx_box : x ∈ boxEqRelaxation A b := extremePoints_subset hx
  have hx_int : x ∈ intPoints n := by
    rw [boxEqRelaxation_eq_box_inter] at hx
    exact hA.extremePoints_box_inter_subset_intPoints 0 1 b b hx
  rw [mem_binaryEqFeasible_iff]
  refine ⟨fun j ↦ ?_, (mem_boxEqRelaxation_iff.mp hx_box).2⟩
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx_int j
  obtain ⟨h0, h1⟩ := (mem_boxEqRelaxation_iff.mp hx_box).1 j
  rw [← hz] at h0 h1
  have hz0 : 0 ≤ z := by exact_mod_cast h0
  have hz1 : z ≤ 1 := by exact_mod_cast h1
  have hbin : z = 0 ∨ z = 1 := by omega
  rw [isBinary_iff, ← hz]
  rcases hbin with rfl | rfl <;> simp

/-- Every extreme point of the optimal face of `boxEqRelaxation A b` for a linear objective `c`
is an extreme point of `boxEqRelaxation A b` and hence belongs to `binaryEqFeasible A b` when `A`
is totally unimodular. -/
theorem extremePoints_optimalFace_subset_binaryEqFeasible
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) (c : n → ℝ) :
    Set.extremePoints ℝ
        {x ∈ boxEqRelaxation A b | ∀ y ∈ boxEqRelaxation A b, c ⬝ᵥ x ≤ c ⬝ᵥ y} ⊆
      binaryEqFeasible A b := by
  let F : Set (n → ℝ) := {x ∈ boxEqRelaxation A b | ∀ y ∈ boxEqRelaxation A b, c ⬝ᵥ x ≤ c ⬝ᵥ y}
  have hF_exp : IsExposed ℝ (boxEqRelaxation A b) F := by
    intro _
    refine ⟨-(dotContinuousLinearMap c), ?_⟩
    ext x
    simp only [F, Set.mem_ofPred_eq, neg_apply, neg_le_neg_iff]
    rfl
  exact (hF_exp.isExtreme.extremePoints_subset_extremePoints).trans
    (IsTotallyUnimodular.extremePoints_boxEqRelaxation_subset_binaryEqFeasible hA b)

/-- **Exact linear minimization over totally unimodular box relaxations**: whenever `A` is totally
unimodular over finite `m` and `n` and `boxEqRelaxation A b` is nonempty, every linear objective
`c ⬝ᵥ ·` attains its minimum over `boxEqRelaxation A b` at an extreme point `x*`, which lies in
`binaryEqFeasible A b`. -/
theorem exists_mem_extremePoints_boxEqRelaxation_isLeast
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} (hne : (boxEqRelaxation A b).Nonempty)
    (c : n → ℝ) :
    ∃ xStar ∈ Set.extremePoints ℝ (boxEqRelaxation A b),
      IsLeast ((c ⬝ᵥ ·) '' boxEqRelaxation A b) (c ⬝ᵥ xStar) ∧
        xStar ∈ binaryEqFeasible A b := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_boxEqRelaxation A b).exists_isMinOn hne
      (dotContinuousLinearMap c).continuous.continuousOn
  let F : Set (n → ℝ) := {x ∈ boxEqRelaxation A b | ∀ y ∈ boxEqRelaxation A b, c ⬝ᵥ x ≤ c ⬝ᵥ y}
  have hF_exp : IsExposed ℝ (boxEqRelaxation A b) F := fun _ ↦
    ⟨-(dotContinuousLinearMap c), by
      ext x
      simp only [F, Set.mem_ofPred_eq, neg_apply, neg_le_neg_iff]
      rfl⟩
  have hF_compact : IsCompact F := hF_exp.isCompact (isCompact_boxEqRelaxation A b)
  obtain ⟨xStar, hxStar_extF⟩ :=
    hF_compact.extremePoints_nonempty ⟨x₀, hx₀_mem, fun y hy ↦ hx₀_min hy⟩
  have hxStar_F : xStar ∈ F := extremePoints_subset hxStar_extF
  have hxStar_ext : xStar ∈ Set.extremePoints ℝ (boxEqRelaxation A b) :=
    hF_exp.isExtreme.extremePoints_subset_extremePoints hxStar_extF
  refine ⟨xStar, hxStar_ext, ⟨⟨xStar, hxStar_F.1, rfl⟩, ?_⟩,
    IsTotallyUnimodular.extremePoints_boxEqRelaxation_subset_binaryEqFeasible hA b hxStar_ext⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hxStar_F.2 y hy

/-- For totally unimodular `A : Matrix m n ℤ` over finite `m` and `n`, the binary feasible set
`binaryEqFeasible A b` is nonempty if and only if its LP relaxation `boxEqRelaxation A b` is
nonempty. -/
theorem binaryEqFeasible_nonempty_iff
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    (binaryEqFeasible A b).Nonempty ↔ (boxEqRelaxation A b).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, binaryEqFeasible_subset_boxEqRelaxation A b hx⟩, fun hne ↦ by
    obtain ⟨xStar, -, -, hxStar⟩ :=
      IsTotallyUnimodular.exists_mem_extremePoints_boxEqRelaxation_isLeast hA hne 0
    exact ⟨xStar, hxStar⟩⟩

/-- **Objective-value exactness of the totally unimodular LP relaxation**: when `A` is totally
unimodular over finite `m` and `n` and `boxEqRelaxation A b` is nonempty, the infimum of `c ⬝ᵥ ·`
over `boxEqRelaxation A b` equals its infimum over `binaryEqFeasible A b`. -/
theorem sInf_boxEqRelaxation_eq_binaryEqFeasible
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} (hne : (boxEqRelaxation A b).Nonempty)
    (c : n → ℝ) :
    sInf ((c ⬝ᵥ ·) '' boxEqRelaxation A b) = sInf ((c ⬝ᵥ ·) '' binaryEqFeasible A b) := by
  obtain ⟨xStar, _, hleast_box, hxStar_bin⟩ :=
    IsTotallyUnimodular.exists_mem_extremePoints_boxEqRelaxation_isLeast hA hne c
  have hleast_bin : IsLeast ((c ⬝ᵥ ·) '' binaryEqFeasible A b) (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, hxStar_bin, rfl⟩, by
      rintro _ ⟨x, hx, rfl⟩
      exact hleast_box.2 ⟨x, binaryEqFeasible_subset_boxEqRelaxation A b hx, rfl⟩⟩
  rw [hleast_box.csInf_eq, hleast_bin.csInf_eq]

/-- **Binary optimal recovery from an LP relaxation optimum**: if `A` is totally unimodular over
finite `m` and `n` and `xBar ∈ boxEqRelaxation A b` minimizes `c ⬝ᵥ ·` over `boxEqRelaxation A b`,
there exists a binary feasible point `xStar ∈ binaryEqFeasible A b` achieving the same objective
value `c ⬝ᵥ xStar = c ⬝ᵥ xBar` and minimizing `c ⬝ᵥ ·` over `binaryEqFeasible A b`. -/
theorem exists_binary_optimal_of_boxEqRelaxation
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {c : n → ℝ} {xBar : n → ℝ}
    (hxBar : xBar ∈ boxEqRelaxation A b)
    (hopt : ∀ x ∈ boxEqRelaxation A b, c ⬝ᵥ xBar ≤ c ⬝ᵥ x) :
    ∃ xStar ∈ binaryEqFeasible A b,
      c ⬝ᵥ xStar = c ⬝ᵥ xBar ∧
        IsLeast ((c ⬝ᵥ ·) '' binaryEqFeasible A b) (c ⬝ᵥ xStar) := by
  obtain ⟨xStar, _, hleast_box, hxStar_bin⟩ :=
    IsTotallyUnimodular.exists_mem_extremePoints_boxEqRelaxation_isLeast hA ⟨xBar, hxBar⟩ c
  have hval : c ⬝ᵥ xStar = c ⬝ᵥ xBar :=
    le_antisymm (hleast_box.2 ⟨xBar, hxBar, rfl⟩)
      (hopt xStar (binaryEqFeasible_subset_boxEqRelaxation A b hxStar_bin))
  refine ⟨xStar, hxStar_bin, hval, ⟨xStar, hxStar_bin, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hleast_box.2 ⟨x, binaryEqFeasible_subset_boxEqRelaxation A b hx, rfl⟩

end IsTotallyUnimodular

/-- **Sharpness witness on `Fin 2`**: even when `A` is totally unimodular (`A = [1, 1]`, `b = 1`,
`c = (1, 1)`), a non-extreme optimal solution `(1 / 2, 1 / 2)` of `boxEqRelaxation A b` need not
belong to `binaryEqFeasible A b`. -/
theorem exists_nonbinary_optimal_boxEqRelaxation_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℤ := fun _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    A.IsTotallyUnimodular ∧
      x ∈ boxEqRelaxation A b ∧
      IsLeast ((c ⬝ᵥ ·) '' boxEqRelaxation A b) (c ⬝ᵥ x) ∧
      x ∉ binaryEqFeasible A b := by
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℤ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hA : A.IsTotallyUnimodular := by
    rw [Matrix.isTotallyUnimodular_iff]
    intro k f g
    rcases k with _ | _ | k
    · refine ⟨1, ?_⟩
      simp [Matrix.det_isEmpty]
    · refine ⟨1, ?_⟩
      simp [A]
    · refine ⟨0, ?_⟩
      symm
      refine Matrix.det_zero_of_row_eq (Fin.zero_ne_one (n := k)) ?_
      ext j
      simp [A, Fin.eq_zero (f 0), Fin.eq_zero (f 1)]
  have hx_box : x ∈ boxEqRelaxation A b := by
    rw [mem_boxEqRelaxation_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, funext fun i ↦ ?_⟩
    fin_cases i
    simp [A, b, x, Matrix.mulVec, dotProduct]
  have hleast : IsLeast ((c ⬝ᵥ ·) '' boxEqRelaxation A b) (c ⬝ᵥ x) := by
    refine ⟨⟨x, hx_box, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy0 := congrFun (mem_boxEqRelaxation_iff.mp hy).2 0
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_one,
      one_mul, Fin.sum_univ_two] at hy0
    simp only [c, x, dotProduct, Fin.sum_univ_two, one_mul]
    linarith
  have hx_not_bin : x ∉ binaryEqFeasible A b := by
    intro hbin
    have h0 := (isBinary_iff (x 0)).mp ((mem_binaryEqFeasible_iff.mp hbin).1 0)
    norm_num [x] at h0
  exact ⟨hA, hx_box, hleast, hx_not_bin⟩

end TotallyUnimodularRelaxation

/-! ### Piecewise-linear convex threshold functions -/

section ThresholdPiecewise

/-- Piecewise-linear threshold function `π ↦ γ * π + ∑ j, u j * max 0 (v j - π)` over a finite
index type `ι`. -/
def thresholdPiecewise {ι : Type*} [Fintype ι] (γ : ℝ) (u v : ι → ℝ) (π : ℝ) : ℝ :=
  γ * π + ∑ j, u j * max 0 (v j - π)

/-- Definitional equality for `thresholdPiecewise`. -/
lemma thresholdPiecewise_def {ι : Type*} [Fintype ι] (γ : ℝ) (u v : ι → ℝ) :
    thresholdPiecewise γ u v = fun π ↦ γ * π + ∑ j, u j * max 0 (v j - π) := by
  rfl

/-- Evaluation formula for `thresholdPiecewise`. -/
@[grind =]
lemma thresholdPiecewise_apply {ι : Type*} [Fintype ι] (γ : ℝ) (u v : ι → ℝ) (π : ℝ) :
    thresholdPiecewise γ u v π = γ * π + ∑ j, u j * max 0 (v j - π) := by
  rfl

/-- `thresholdPiecewise γ u v` is continuous on `ℝ`. -/
theorem continuous_thresholdPiecewise {ι : Type*} [Fintype ι] (γ : ℝ) (u v : ι → ℝ) :
    Continuous (thresholdPiecewise γ u v) := by
  rw [thresholdPiecewise_def]
  refine (continuous_const.mul continuous_id).add (continuous_finsetSum Finset.univ fun _ _ ↦ ?_)
  exact continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))

/-- `thresholdPiecewise γ u v` is convex on `ℝ` whenever all weights `u j` are nonnegative. -/
theorem convexOn_thresholdPiecewise {ι : Type*} [Fintype ι] (γ : ℝ) {u : ι → ℝ}
    (hu : ∀ j, 0 ≤ u j) (v : ι → ℝ) :
    ConvexOn ℝ Set.univ (thresholdPiecewise γ u v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [thresholdPiecewise_apply, smul_eq_mul]
  have hterm (j : ι) :
      u j * max 0 (v j - (a * x + b * y)) ≤
        a * (u j * max 0 (v j - x)) + b * (u j * max 0 (v j - y)) := by
    have hmax : max 0 (v j - (a * x + b * y)) ≤
        a * max 0 (v j - x) + b * max 0 (v j - y) := by
      refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
        (mul_nonneg hb (le_max_left _ _))) ?_
      have h1 : a * (v j - x) ≤ a * max 0 (v j - x) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ha
      have h2 : b * (v j - y) ≤ b * max 0 (v j - y) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hb
      linarith [show v j - (a * x + b * y) = a * (v j - x) + b * (v j - y) by
        calc v j - (a * x + b * y) = (a + b) * v j - (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (v j - x) + b * (v j - y) := by ring]
    calc u j * max 0 (v j - (a * x + b * y))
        ≤ u j * (a * max 0 (v j - x) + b * max 0 (v j - y)) :=
          mul_le_mul_of_nonneg_left hmax (hu j)
      _ = a * (u j * max 0 (v j - x)) + b * (u j * max 0 (v j - y)) := by ring
  calc γ * (a * x + b * y) + ∑ j : ι, u j * max 0 (v j - (a * x + b * y))
      ≤ γ * (a * x + b * y) +
          ∑ j : ι, (a * (u j * max 0 (v j - x)) + b * (u j * max 0 (v j - y))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = a * (γ * x + ∑ j : ι, u j * max 0 (v j - x)) +
          b * (γ * y + ∑ j : ι, u j * max 0 (v j - y)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- `thresholdPiecewise γ u v` is convex on `[0, ∞)` whenever all weights `u j` are
nonnegative. -/
theorem convexOn_Ici_thresholdPiecewise {ι : Type*} [Fintype ι] (γ : ℝ) {u : ι → ℝ}
    (hu : ∀ j, 0 ≤ u j) (v : ι → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (thresholdPiecewise γ u v) :=
  (convexOn_thresholdPiecewise γ hu v).subset (Set.subset_univ _) (convex_Ici 0)

/-- Prepending `0` to a strictly increasing positive vector `v : Fin q → ℝ` produces a strictly
increasing breakpoint sequence `Fin.cons 0 v : Fin (q + 1) → ℝ`. -/
theorem strictMono_cons_zero {q : ℕ} {v : Fin q → ℝ} (hv_pos : ∀ j, 0 < v j)
    (hv : StrictMono v) :
    StrictMono (Fin.cons (0 : ℝ) v) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · exact absurd hab (lt_irrefl 0)
  · simpa using hv_pos b'
  · exact absurd hab (Fin.succ_pos a').not_gt
  · simpa using hv (Fin.succ_lt_succ_iff.mp hab)

/-- **Piecewise affine representation on `[v_{k-1}, v_k]`** (with `v_{-1} = 0`, encoded via
`Fin.cons 0 v k.castSucc`): for monotone `v : Fin q → ℝ`, on the `k`-th breakpoint interval
`thresholdPiecewise γ u v π` agrees with the affine function
`(∑ j ∈ Finset.Ici k, u j * v j) + (γ - ∑ j ∈ Finset.Ici k, u j) * π`. -/
theorem thresholdPiecewise_eq_piece {q : ℕ} (γ : ℝ) (u v : Fin q → ℝ)
    (hv : Monotone v) (k : Fin q) {π : ℝ}
    (hlo : (Fin.cons (0 : ℝ) v : Fin (q + 1) → ℝ) k.castSucc ≤ π) (hhi : π ≤ v k) :
    thresholdPiecewise γ u v π =
      (∑ j ∈ Finset.Ici k, u j * v j) + (γ - ∑ j ∈ Finset.Ici k, u j) * π := by
  rw [thresholdPiecewise_apply]
  have hsum : ∑ j : Fin q, u j * max 0 (v j - π) =
      ∑ j ∈ Finset.Ici k, u j * (v j - π) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin q ↦ k ≤ j)]
    have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ k ≤ j), u j * max 0 (v j - π) =
        ∑ j ∈ Finset.Ici k, u j * (v j - π) := by
      have hfil : Finset.univ.filter (fun j : Fin q ↦ k ≤ j) = Finset.Ici k := by
        ext j; simp
      rw [hfil]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : π ≤ v j := hhi.trans (hv (Finset.mem_Ici.mp hj))
      rw [max_eq_right (sub_nonneg.mpr hle)]
    have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ ¬ k ≤ j),
        u j * max 0 (v j - π) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hkpos : 0 < (k : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hjk
      let k' : Fin q := ⟨(k : ℕ) - 1, (Nat.sub_lt hkpos Nat.one_pos).trans k.isLt⟩
      have hcs : k.castSucc = k'.succ := by
        ext
        simp [k', Nat.sub_add_cancel hkpos]
      have hjk' : j ≤ k' := Fin.le_def.mpr (Nat.le_sub_one_of_lt hjk)
      have hvj : v j ≤ π := by
        calc v j ≤ v k' := hv hjk'
          _ = (Fin.cons (0 : ℝ) v : Fin (q + 1) → ℝ) k.castSucc := by rw [hcs, Fin.cons_succ]
          _ ≤ π := hlo
      rw [max_eq_left (sub_nonpos.mpr hvj), mul_zero]
    rw [hleft, hright, add_zero]
  rw [hsum]
  have hsplit : ∑ j ∈ Finset.Ici k, u j * (v j - π) =
      (∑ j ∈ Finset.Ici k, u j * v j) - (∑ j ∈ Finset.Ici k, u j) * π := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsplit]
  ring

/-- **Tail representation above the largest breakpoint**: for monotone `v : Fin q → ℝ`, whenever
`π` is at least `Fin.cons 0 v (Fin.last q)` (which equals `v (Fin.last n)` for `q = n + 1` and
`0` for `q = 0`), `thresholdPiecewise γ u v π = γ * π`. -/
theorem thresholdPiecewise_eq_tail {q : ℕ} (γ : ℝ) (u v : Fin q → ℝ)
    (hv : Monotone v) {π : ℝ} (hpi : (Fin.cons (0 : ℝ) v : Fin (q + 1) → ℝ) (Fin.last q) ≤ π) :
    thresholdPiecewise γ u v π = γ * π := by
  rw [thresholdPiecewise_apply]
  have hzero : ∑ j : Fin q, u j * max 0 (v j - π) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases q with _ | n
    · exact j.elim0
    · have hle_last : j ≤ Fin.last n := Fin.le_last j
      have hlast : (Fin.cons (0 : ℝ) v : Fin (n + 2) → ℝ) (Fin.last (n + 1)) =
          v (Fin.last n) := by
        rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ]
      have hvj : v j ≤ π := (hv hle_last).trans (hlast ▸ hpi)
      rw [max_eq_left (sub_nonpos.mpr hvj), mul_zero]
  rw [hzero, add_zero]

/-- Monotonicity of successive piece slopes `k ↦ γ - ∑_{j ≥ k} u j` when `∀ j, 0 ≤ u j`. -/
theorem thresholdPiecewise_slope_mono {q : ℕ} (γ : ℝ) {u : Fin q → ℝ} (hu : ∀ j, 0 ≤ u j) :
    Monotone (fun k : Fin (q + 1) ↦
      γ - ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (k : ℕ) ≤ j), u j) := by
  intro a b hab
  dsimp only
  refine sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hu j) γ
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (Fin.le_def.mp hab).trans hj

/-- Strict monotonicity of successive piece slopes `k ↦ γ - ∑_{j ≥ k} u j` when `∀ j, 0 < u j`. -/
theorem thresholdPiecewise_slope_strictMono {q : ℕ} (γ : ℝ) {u : Fin q → ℝ}
    (hu : ∀ j, 0 < u j) :
    StrictMono (fun k : Fin (q + 1) ↦
      γ - ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (k : ℕ) ≤ j), u j) := by
  intro a b hab
  dsimp only
  refine sub_lt_sub_left ?_ γ
  let j₀ : Fin q := ⟨(a : ℕ), lt_of_lt_of_le (Fin.lt_def.mp hab) (Nat.le_of_lt_succ b.isLt)⟩
  refine Finset.sum_lt_sum_of_subset ?_ (i := j₀) ?_ ?_ (hu j₀) fun j _ _ ↦ (hu j).le
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (Fin.lt_def.mp hab).le.trans hj
  · simp [j₀]
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, j₀] using Fin.lt_def.mp hab

/-- **Discrete minimum attainment on `[0, ∞)`**: for any finite index type `ι`, `0 ≤ γ`, and
arbitrary `u v : ι → ℝ`, `thresholdPiecewise γ u v` attains its minimum over `Set.Ici 0` at a
nonnegative point `π* ∈ {(0 : ℝ)} ∪ Set.range v`. -/
theorem exists_mem_zero_union_range_isLeast_thresholdPiecewise
    {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) (u v : ι → ℝ) :
    ∃ πStar ∈ ({(0 : ℝ)} ∪ Set.range v),
      0 ≤ πStar ∧
        IsLeast (thresholdPiecewise γ u v '' Set.Ici 0) (thresholdPiecewise γ u v πStar) := by
  classical
  let S : Finset ℝ := insert 0 (Finset.univ.image v |>.filter (0 ≤ ·))
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hS_mem : ∀ s ∈ S, 0 ≤ s ∧ s ∈ ({(0 : ℝ)} ∪ Set.range v) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs_img
    · exact ⟨le_rfl, Or.inl rfl⟩
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hs_img).1 with ⟨j, _, rfl⟩
      exact ⟨(Finset.mem_filter.mp hs_img).2, Or.inr ⟨j, rfl⟩⟩
  let M : ℝ := S.max' ⟨0, hS0⟩
  have hM_mem : M ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  have hM_nonneg : 0 ≤ M := (hS_mem M hM_mem).1
  have htail : ∀ {π : ℝ}, M ≤ π → thresholdPiecewise γ u v π = γ * π := by
    intro π hpi
    rw [thresholdPiecewise_apply]
    have hzero : ∑ j : ι, u j * max 0 (v j - π) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hvj : v j ≤ π := by
        rcases le_total 0 (v j) with hv0 | hv0
        · have hvS : v j ∈ S :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem v (Finset.mem_univ j), hv0⟩)
          exact (S.le_max' (v j) hvS).trans hpi
        · exact hv0.trans (hM_nonneg.trans hpi)
      rw [max_eq_left (sub_nonpos.mpr hvj), mul_zero]
    rw [hzero, add_zero]
  obtain ⟨π₀, hπ₀_Icc, hπ₀_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_isMinOn
      ⟨0, le_rfl, hM_nonneg⟩ (continuous_thresholdPiecewise γ u v).continuousOn
  have hπ₀_global : ∀ π ∈ Set.Ici (0 : ℝ),
      thresholdPiecewise γ u v π₀ ≤ thresholdPiecewise γ u v π := by
    intro π hpi
    rcases le_total π M with hle | hge
    · exact hπ₀_min ⟨hpi, hle⟩
    · calc thresholdPiecewise γ u v π₀
          ≤ thresholdPiecewise γ u v M := hπ₀_min ⟨hM_nonneg, le_rfl⟩
        _ = γ * M := htail le_rfl
        _ ≤ γ * π := mul_le_mul_of_nonneg_left hge hγ
        _ = thresholdPiecewise γ u v π := (htail hge).symm
  by_cases hπ₀_S : π₀ ∈ S
  · exact ⟨π₀, (hS_mem π₀ hπ₀_S).2, (hS_mem π₀ hπ₀_S).1,
      ⟨π₀, (hS_mem π₀ hπ₀_S).1, rfl⟩, by rintro _ ⟨π, hpi, rfl⟩; exact hπ₀_global π hpi⟩
  · have hπ₀_pos : 0 < π₀ :=
      lt_of_le_of_ne hπ₀_Icc.1 (fun h ↦ hπ₀_S (h ▸ hS0))
    have hπ₀_lt : π₀ < M :=
      lt_of_le_of_ne hπ₀_Icc.2 (fun h ↦ hπ₀_S (h ▸ hM_mem))
    let S_lo : Finset ℝ := S.filter (· < π₀)
    let S_hi : Finset ℝ := S.filter (π₀ < ·)
    have hlo_ne : S_lo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hS0, hπ₀_pos⟩⟩
    have hhi_ne : S_hi.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hM_mem, hπ₀_lt⟩⟩
    let a : ℝ := S_lo.max' hlo_ne
    let b : ℝ := S_hi.min' hhi_ne
    have ha_mem : a ∈ S_lo := Finset.max'_mem S_lo hlo_ne
    have hb_mem : b ∈ S_hi := Finset.min'_mem S_hi hhi_ne
    have ha_S : a ∈ S := (Finset.mem_filter.mp ha_mem).1
    have hb_S : b ∈ S := (Finset.mem_filter.mp hb_mem).1
    have ha_lt : a < π₀ := (Finset.mem_filter.mp ha_mem).2
    have hb_gt : π₀ < b := (Finset.mem_filter.mp hb_mem).2
    have ha_nonneg : 0 ≤ a := (hS_mem a ha_S).1
    have hb_nonneg : 0 ≤ b := (hS_mem b hb_S).1
    let J : Finset ι := Finset.univ.filter fun j ↦ b ≤ v j
    have hgap : ∀ j : ι, j ∉ J → v j ≤ a := by
      intro j hjJ
      have hlt_b : v j < b := lt_of_not_ge fun hbv ↦
        hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbv⟩)
      rcases lt_or_ge (v j) 0 with hv0 | hv0
      · exact hv0.le.trans ha_nonneg
      · have hvS : v j ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem v (Finset.mem_univ j), hv0⟩)
        have hv_ne : v j ≠ π₀ := fun h ↦ hπ₀_S (h ▸ hvS)
        rcases lt_or_gt_of_ne hv_ne with hlt | hgt
        · exact S_lo.le_max' (v j) (Finset.mem_filter.mpr ⟨hvS, hlt⟩)
        · exact absurd (S_hi.min'_le (v j) (Finset.mem_filter.mpr ⟨hvS, hgt⟩)) hlt_b.not_ge
    have haffine : ∀ {π : ℝ}, a ≤ π → π ≤ b →
        thresholdPiecewise γ u v π =
          (∑ j ∈ J, u j * v j) + (γ - ∑ j ∈ J, u j) * π := by
      intro π hpa hpb
      rw [thresholdPiecewise_apply]
      have hsum : ∑ j : ι, u j * max 0 (v j - π) = ∑ j ∈ J, u j * (v j - π) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ b ≤ v j)]
        have h1 : ∑ j ∈ J, u j * max 0 (v j - π) = ∑ j ∈ J, u j * (v j - π) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hle : π ≤ v j := hpb.trans (Finset.mem_filter.mp hj).2
            rw [max_eq_right (sub_nonneg.mpr hle)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ b ≤ v j),
            u j * max 0 (v j - π) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj_not : j ∉ J := fun h ↦
              (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
            have hvj : v j ≤ π := (hgap j hj_not).trans hpa
            rw [max_eq_left (sub_nonpos.mpr hvj), mul_zero]
        change (∑ j ∈ J, u j * max 0 (v j - π)) +
            (∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ b ≤ v j), u j * max 0 (v j - π)) =
          ∑ j ∈ J, u j * (v j - π)
        rw [h1, h2, add_zero]
      have hsplit : ∑ j ∈ J, u j * (v j - π) =
          (∑ j ∈ J, u j * v j) - (∑ j ∈ J, u j) * π := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hsum, hsplit]
      ring
    let m : ℝ := γ - ∑ j ∈ J, u j
    rcases le_total 0 m with hm | hm
    · have hfa : thresholdPiecewise γ u v a ≤ thresholdPiecewise γ u v π₀ := by
        rw [haffine le_rfl (ha_lt.trans hb_gt).le, haffine ha_lt.le hb_gt.le]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha_lt.le hm)
      exact ⟨a, (hS_mem a ha_S).2, ha_nonneg, ⟨a, ha_nonneg, rfl⟩, by
        rintro _ ⟨π, hpi, rfl⟩; exact hfa.trans (hπ₀_global π hpi)⟩
    · have hfb : thresholdPiecewise γ u v b ≤ thresholdPiecewise γ u v π₀ := by
        rw [haffine (ha_lt.trans hb_gt).le le_rfl, haffine ha_lt.le hb_gt.le]
        exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hb_gt.le hm)
      exact ⟨b, (hS_mem b hb_S).2, hb_nonneg, ⟨b, hb_nonneg, rfl⟩, by
        rintro _ ⟨π, hpi, rfl⟩; exact hfb.trans (hπ₀_global π hpi)⟩

/-! ### Concrete `Fin 2` witnesses for threshold functions -/

/-- Positive witness on `Fin 2`: for `γ = 3 / 2`, `u = ![1, 1]`, and `v = ![1, 3]`,
`thresholdPiecewise γ u v` is convex on `ℝ`, attains its global minimum `7 / 2` over `[0, ∞)` at the
interior breakpoint `π = 1`, and exhibits strict Jensen convexity corners at both `v 0 = 1` and
`v 1 = 3`. -/
private theorem thresholdPiecewise_fin2_corner_witness :
    let γ : ℝ := 3 / 2
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, 3]
    ConvexOn ℝ Set.univ (thresholdPiecewise γ u v) ∧
      IsLeast (thresholdPiecewise γ u v '' Set.Ici 0) (thresholdPiecewise γ u v 1) ∧
      thresholdPiecewise γ u v 1 <
        (1 / 2 : ℝ) * thresholdPiecewise γ u v 0 + (1 / 2 : ℝ) * thresholdPiecewise γ u v 2 ∧
      thresholdPiecewise γ u v 3 <
        (1 / 2 : ℝ) * thresholdPiecewise γ u v 2 + (1 / 2 : ℝ) * thresholdPiecewise γ u v 4 := by
  let γ : ℝ := 3 / 2
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, 3]
  have hconv : ConvexOn ℝ Set.univ (thresholdPiecewise γ u v) :=
    convexOn_thresholdPiecewise γ (fun j ↦ by fin_cases j <;> norm_num [u]) v
  have hmin : IsLeast (thresholdPiecewise γ u v '' Set.Ici 0) (thresholdPiecewise γ u v 1) := by
    refine ⟨⟨1, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨π, _, rfl⟩
    have hrhs : thresholdPiecewise γ u v 1 = 7 / 2 := by
      simp only [thresholdPiecewise_apply, Fin.sum_univ_two, γ, u, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hrhs]
    simp only [thresholdPiecewise_apply, Fin.sum_univ_two, γ, u, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases le_total π 1 with h1 | h1
    · linarith [le_max_right (0 : ℝ) (1 - π), le_max_right (0 : ℝ) (3 - π)]
    · linarith [le_max_left (0 : ℝ) (1 - π), le_max_right (0 : ℝ) (3 - π)]
  have hcorner1 : thresholdPiecewise γ u v 1 <
      (1 / 2 : ℝ) * thresholdPiecewise γ u v 0 + (1 / 2 : ℝ) * thresholdPiecewise γ u v 2 := by
    simp only [thresholdPiecewise_apply, Fin.sum_univ_two, γ, u, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hcorner3 : thresholdPiecewise γ u v 3 <
      (1 / 2 : ℝ) * thresholdPiecewise γ u v 2 + (1 / 2 : ℝ) * thresholdPiecewise γ u v 4 := by
    simp only [thresholdPiecewise_apply, Fin.sum_univ_two, γ, u, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨hconv, hmin, hcorner1, hcorner3⟩

/-- Negative sharpness witness on `Fin 2`: when weights `u` are negative (`u = ![-1, -1]`),
`thresholdPiecewise 1 u ![1, 3]` fails convexity even on `[0, ∞)`, since the midpoint Jensen
inequality reverses at `(0, 2) ↦ 1`. -/
theorem not_convexOn_thresholdPiecewise_neg_weight_fin2 :
    ¬ ConvexOn ℝ (Set.Ici 0) (thresholdPiecewise 1 ![-1, -1] ![1, 3]) := by
  intro hconv
  have hjensen := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (2 : ℝ) ∈ Set.Ici 0 from by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, thresholdPiecewise_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hjensen
  norm_num at hjensen

end ThresholdPiecewise

end PaperLib.Optimization
