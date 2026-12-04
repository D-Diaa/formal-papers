module

public import PaperLib.Optimization.LinearProgramming.ExtremePointSupport
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import TauCeti.Analysis.Convex.Recession.Basic
public import TauCeti.Geometry.Convex.Cone.Face.Generation
import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Extreme Points, Extreme Rays, and Point-and-Ray Representation of Standard-Form Polyhedra

This module establishes the polyhedral and basic-feasible-solution theory for standard-form linear
programming feasible sets $P(A, b) = \{x \in K^n : A x = b,\; x \ge 0\}$ and unrestricted-variable
inequality dual polyhedra $Z(A, c) = \{y \in K^m : A^\top y = c,\; y \ge 0\}$ over linearly ordered
fields:

1. **Feasible and recession sets**: `primalPolyhedron`, `primalRecessionSet`,
   `unrestrictedIneqDualFeasibleSet`, and `unrestrictedIneqDualRecessionSet`, together with
   convexity, equivalence over `ℝ` (`primalPolyhedron_eq_primalFeasibleSet`), and
   `Set.recessionCone` identification (`recessionCone_primalPolyhedron_eq`,
   `recessionCone_unrestrictedIneqDualFeasibleSet_eq`).
2. **Basic feasible solutions and finiteness of extreme points**: characterization of extreme points
   by column (resp. row) linear independence over `Function.support`
   (`mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support`,
   `mem_extremePoints_unrestrictedIneqDualFeasibleSet_iff_linearIndepOn_support`), injectivity of
   the support map, finiteness, and `2 ^ |n|` / `2 ^ |m|` cardinality bounds
   (`injOn_support_extremePoints_primalPolyhedron`, `finite_extremePoints_primalPolyhedron`,
   `ncard_extremePoints_primalPolyhedron_le`,
   `injOn_support_extremePoints_unrestrictedIneqDualFeasibleSet`,
   `finite_extremePoints_unrestrictedIneqDualFeasibleSet`,
   `ncard_extremePoints_unrestrictedIneqDualFeasibleSet_le`).
3. **Minkowski–Weyl point-and-ray decomposition, Farkas ray feasibility, and extreme-point
   attainment**: cone homogenization yielding finite extreme-ray generators and exact decomposition
   $P(A, b) = \mathrm{conv}(\mathrm{ext}\,P(A, b)) + \mathrm{rec}(A)$
   (`exists_finset_extremeRays_primalRecessionSet`, `exists_finset_primalRecessionSet_decomp`,
   `primalPolyhedron_eq_convexHull_extremePoints_add_recession`,
   `extremePoints_primalPolyhedron_nonempty_of_nonempty`), standard-form extreme-point attainment
   (`exists_mem_extremePoints_isPrimalOptimal_of_bddBelow`), Farkas dual-ray primal feasibility
   (`exists_isUnrestrictedIneqPrimalFeasible_iff_forall_recession_nonpos`), and unrestricted-dual
   extreme-point attainment (`exists_mem_extremePoints_isUnrestrictedIneqDualOptimal_of_feasible`,
   `sInf_unrestrictedIneqPrimalObj_eq_sup_extremePoints`,
   `sSup_unrestrictedIneqDualObj_eq_sup_extremePoints`).
4. **Sharpness and unbounded polyhedron examples**: an unbounded `Fin 2` polyhedron with unique
   extreme point and nontrivial recession ray (`exists_unbounded_primalPolyhedron_witness_fin2`)
   and failure of dual optimality under a positive recession inner product
   (`exists_not_isUnrestrictedIneqDualOptimal_of_pos_recession_fin2`).

## Main declarations

- `LinearProgramming.primalPolyhedron`, `LinearProgramming.primalPolyhedron_eq_primalFeasibleSet`,
  `LinearProgramming.primalRecessionSet`, `LinearProgramming.unrestrictedIneqDualFeasibleSet`,
  `LinearProgramming.unrestrictedIneqDualRecessionSet`.
- `LinearProgramming.convex_primalPolyhedron`,
  `LinearProgramming.recessionCone_primalPolyhedron_eq`,
  `LinearProgramming.convex_unrestrictedIneqDualFeasibleSet`,
  `LinearProgramming.recessionCone_unrestrictedIneqDualFeasibleSet_eq`.
- `LinearProgramming.mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support`,
  `LinearProgramming.mem_extremePoints_unrestrictedIneqDualFeasibleSet_iff_linearIndepOn_support`,
  `LinearProgramming.injOn_support_extremePoints_primalPolyhedron`,
  `LinearProgramming.finite_extremePoints_primalPolyhedron`,
  `LinearProgramming.ncard_extremePoints_primalPolyhedron_le`,
  `LinearProgramming.injOn_support_extremePoints_unrestrictedIneqDualFeasibleSet`,
  `LinearProgramming.finite_extremePoints_unrestrictedIneqDualFeasibleSet`,
  `LinearProgramming.ncard_extremePoints_unrestrictedIneqDualFeasibleSet_le`.
- `LinearProgramming.exists_finset_extremeRays_primalRecessionSet`,
  `LinearProgramming.exists_finset_primalRecessionSet_decomp`,
  `LinearProgramming.primalPolyhedron_eq_convexHull_extremePoints_add_recession`,
  `LinearProgramming.extremePoints_primalPolyhedron_nonempty_of_nonempty`,
  `LinearProgramming.exists_mem_extremePoints_isPrimalOptimal_of_bddBelow`,
  `LinearProgramming.exists_isUnrestrictedIneqPrimalFeasible_iff_forall_recession_nonpos`,
  `LinearProgramming.exists_mem_extremePoints_isUnrestrictedIneqDualOptimal_of_feasible`,
  `LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sup_extremePoints`,
  `LinearProgramming.sSup_unrestrictedIneqDualObj_eq_sup_extremePoints`.
- `LinearProgramming.exists_unbounded_primalPolyhedron_witness_fin2`,
  `LinearProgramming.exists_not_isUnrestrictedIneqDualOptimal_of_pos_recession_fin2`.
-/

public section

open Matrix
open scoped BigOperators Pointwise

namespace LinearProgramming

section FeasibleAndRecessionSets

variable {m n R : Type*} [CommSemiring R] [PartialOrder R]

/-- Standard-form primal feasible polyhedron $\{x \in R^n : A x = b,\; x \ge 0\}$. -/
def primalPolyhedron [Fintype n] (A : Matrix m n R) (b : m → R) : Set (n → R) :=
  {x | IsPrimalFeasible A b x}

lemma primalPolyhedron_def [Fintype n] (A : Matrix m n R) (b : m → R) :
    primalPolyhedron A b = {x | IsPrimalFeasible A b x} := by
  ext x; rfl

@[simp, grind =]
lemma mem_primalPolyhedron_iff [Fintype n] {A : Matrix m n R} {b : m → R} {x : n → R} :
    x ∈ primalPolyhedron A b ↔ IsPrimalFeasible A b x := by
  rfl

/-- Over `ℝ`, `primalPolyhedron` coincides with `ExtremePointSupport.primalFeasibleSet`. -/
theorem primalPolyhedron_eq_primalFeasibleSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    primalPolyhedron A b = primalFeasibleSet A b := by
  ext x
  rw [mem_primalPolyhedron_iff, mem_primalFeasibleSet_iff]

/-- Standard-form recession cone carrier $\{r \in R^n : A r = 0,\; r \ge 0\}$. -/
def primalRecessionSet [Fintype n] (A : Matrix m n R) : Set (n → R) :=
  {r | A *ᵥ r = 0 ∧ ∀ j, 0 ≤ r j}

lemma primalRecessionSet_def [Fintype n] (A : Matrix m n R) :
    primalRecessionSet A = {r | A *ᵥ r = 0 ∧ ∀ j, 0 ≤ r j} := by
  ext r; rfl

@[simp, grind =]
lemma mem_primalRecessionSet_iff [Fintype n] {A : Matrix m n R} {r : n → R} :
    r ∈ primalRecessionSet A ↔ A *ᵥ r = 0 ∧ ∀ j, 0 ≤ r j := by
  rfl

theorem primalRecessionSet_eq_primalPolyhedron_zero [Fintype n] (A : Matrix m n R) :
    primalRecessionSet A = primalPolyhedron A 0 := by
  ext r
  simp

/-- Unrestricted-variable inequality dual feasible polyhedron
$\{y \in R^m : A^\top y = c,\; y \ge 0\}$. -/
def unrestrictedIneqDualFeasibleSet [Fintype m] (A : Matrix m n R) (c : n → R) : Set (m → R) :=
  {y | IsUnrestrictedIneqDualFeasible A c y}

lemma unrestrictedIneqDualFeasibleSet_def [Fintype m] (A : Matrix m n R) (c : n → R) :
    unrestrictedIneqDualFeasibleSet A c = {y | IsUnrestrictedIneqDualFeasible A c y} := by
  ext y; rfl

@[simp, grind =]
lemma mem_unrestrictedIneqDualFeasibleSet_iff [Fintype m]
    {A : Matrix m n R} {c : n → R} {y : m → R} :
    y ∈ unrestrictedIneqDualFeasibleSet A c ↔ IsUnrestrictedIneqDualFeasible A c y := by
  rfl

theorem unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose
    [Fintype m] (A : Matrix m n R) (c : n → R) :
    unrestrictedIneqDualFeasibleSet A c = primalPolyhedron Aᵀ c := by
  ext y
  simp

/-- Unrestricted-variable inequality dual recession cone carrier
$\{r \in R^m : A^\top r = 0,\; r \ge 0\}$. -/
def unrestrictedIneqDualRecessionSet [Fintype m] (A : Matrix m n R) : Set (m → R) :=
  {r | Aᵀ *ᵥ r = 0 ∧ ∀ i, 0 ≤ r i}

lemma unrestrictedIneqDualRecessionSet_def [Fintype m] (A : Matrix m n R) :
    unrestrictedIneqDualRecessionSet A = {r | Aᵀ *ᵥ r = 0 ∧ ∀ i, 0 ≤ r i} := by
  ext r; rfl

@[simp, grind =]
lemma mem_unrestrictedIneqDualRecessionSet_iff [Fintype m]
    {A : Matrix m n R} {r : m → R} :
    r ∈ unrestrictedIneqDualRecessionSet A ↔ Aᵀ *ᵥ r = 0 ∧ ∀ i, 0 ≤ r i := by
  rfl

theorem unrestrictedIneqDualRecessionSet_eq_primalRecessionSet_transpose
    [Fintype m] (A : Matrix m n R) :
    unrestrictedIneqDualRecessionSet A = primalRecessionSet Aᵀ := by
  ext r
  simp

/-- Convexity of the standard-form primal feasible polyhedron. -/
theorem convex_primalPolyhedron [Fintype n] [IsOrderedRing R]
    (A : Matrix m n R) (b : m → R) :
    Convex R (primalPolyhedron A b) := by
  intro x hx y hy α β hα hβ hαβ
  rw [mem_primalPolyhedron_iff] at hx hy ⊢
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg hα (hx.nonneg j)) (mul_nonneg hβ (hy.nonneg j))⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, hx.mulVec_eq, hy.mulVec_eq, ← add_smul, hαβ, one_smul]

/-- Convexity of the unrestricted-inequality dual feasible polyhedron. -/
theorem convex_unrestrictedIneqDualFeasibleSet [Fintype m] [IsOrderedRing R]
    (A : Matrix m n R) (c : n → R) :
    Convex R (unrestrictedIneqDualFeasibleSet A c) := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose]
  exact convex_primalPolyhedron Aᵀ c

omit [PartialOrder R] in
private lemma mulVec_eq_sum_col [Fintype n] (A : Matrix m n R) (w : n → R) :
    A *ᵥ w = ∑ j : n, w j • A.col j := by
  ext i
  simp [mulVec, dotProduct, mul_comm]

omit [PartialOrder R] in
private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec [Fintype m] [Fintype n]
    (A : Matrix m n R) (x : n → R) (r : m → R) :
    (A *ᵥ x) ⬝ᵥ r = x ⬝ᵥ (Aᵀ *ᵥ r) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FeasibleAndRecessionSets

section RecessionAndSupport

variable {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The recession cone of a nonempty standard-form feasible set equals `primalRecessionSet`. -/
theorem recessionCone_primalPolyhedron_eq [Fintype n] {A : Matrix m n K} {b : m → K}
    (hne : (primalPolyhedron A b).Nonempty) :
    (Set.recessionCone K (primalPolyhedron A b) : Set (n → K)) = primalRecessionSet A := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀F : IsPrimalFeasible A b x₀ := mem_primalPolyhedron_iff.mp hx₀
  ext r
  rw [SetLike.mem_coe, Set.mem_recessionCone, mem_primalRecessionSet_iff]
  constructor
  · intro hr
    have h1 : IsPrimalFeasible A b (x₀ + (1 : K) • r) :=
      mem_primalPolyhedron_iff.mp (hr x₀ hx₀ 1 zero_le_one)
    have hAr : A *ᵥ r = 0 := by
      funext i
      have hi := congr_fun h1.mulVec_eq i
      rw [one_smul, mulVec_add, hx₀F.mulVec_eq] at hi
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    refine ⟨hAr, fun j ↦ ?_⟩
    by_contra hj
    push Not at hj
    have hneg : 0 < -r j := neg_pos.mpr hj
    let t : K := x₀ j / (-r j) + 1
    have ht : 0 ≤ t := add_nonneg (div_nonneg (hx₀F.nonneg j) hneg.le) zero_le_one
    have hmem := (mem_primalPolyhedron_iff.mp (hr x₀ hx₀ t ht)).nonneg j
    have hval : (x₀ + t • r) j = r j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      have hmul : x₀ j / -r j * r j = -x₀ j := by
        have h1' : x₀ j / -r j * (-r j) = x₀ j := div_mul_cancel₀ (x₀ j) hneg.ne'
        linarith
      linarith
    linarith
  · rintro ⟨hAr, hr0⟩ x hx t ht
    have hxF : IsPrimalFeasible A b x := mem_primalPolyhedron_iff.mp hx
    rw [mem_primalPolyhedron_iff]
    refine ⟨?_, fun j ↦ add_nonneg (hxF.nonneg j) (mul_nonneg ht (hr0 j))⟩
    rw [mulVec_add, mulVec_smul, hxF.mulVec_eq, hAr, smul_zero, add_zero]

/-- The recession cone of a nonempty unrestricted-inequality dual feasible set equals
`unrestrictedIneqDualRecessionSet`. -/
theorem recessionCone_unrestrictedIneqDualFeasibleSet_eq [Fintype m] {A : Matrix m n K} {c : n → K}
    (hne : (unrestrictedIneqDualFeasibleSet A c).Nonempty) :
    (Set.recessionCone K (unrestrictedIneqDualFeasibleSet A c) : Set (m → K)) =
      unrestrictedIneqDualRecessionSet A := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose,
    unrestrictedIneqDualRecessionSet_eq_primalRecessionSet_transpose]
  exact recessionCone_primalPolyhedron_eq
    (unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose A c ▸ hne)

/-- A vector $x$ is an extreme point of `primalPolyhedron A b` iff $x$ is feasible and the columns
of $A$ indexed by `Function.support x` are linearly independent. -/
theorem mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support [Fintype n]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    x ∈ (primalPolyhedron A b).extremePoints K ↔
      IsPrimalFeasible A b x ∧ LinearIndepOn K A.col (Function.support x) := by
  classical
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hx, hext⟩
    have hxF : IsPrimalFeasible A b x := mem_primalPolyhedron_iff.mp hx
    refine ⟨hxF, ?_⟩
    rw [linearIndepOn_iff']
    intro s g hgs hsum
    by_contra hnotz
    push Not at hnotz
    obtain ⟨j₀, hj₀s, hj₀ne⟩ := hnotz
    let w : n → K := fun j ↦ if j ∈ s then g j else 0
    have hw_supp : ∀ j, w j ≠ 0 → j ∈ Function.support x := by
      intro j hwj
      have hjs : j ∈ s := by by_contra hns; simp [w, hns] at hwj
      exact hgs hjs
    have hAw : A *ᵥ w = 0 := by
      rw [mulVec_eq_sum_col]
      have hsplit : (∑ j : n, w j • A.col j) = ∑ j ∈ s, g j • A.col j := by
        simp only [w, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsplit, hsum]
    let J : Finset n := Finset.univ.filter (fun j ↦ w j ≠ 0)
    have hJne : J.Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, hj₀s, hj₀ne]⟩⟩
    have hpos_ratio : ∀ j ∈ J, 0 < x j / (2 * |w j|) := by
      intro j hj
      have hwj : w j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hxj_ne : x j ≠ 0 := hw_supp j hwj
      have hxj_pos : 0 < x j := lt_of_le_of_ne (hxF.nonneg j) hxj_ne.symm
      exact div_pos hxj_pos (mul_pos two_pos (abs_pos.mpr hwj))
    let ε : K := J.inf' hJne (fun j ↦ x j / (2 * |w j|))
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hJne).mpr hpos_ratio
    have hε_bound : ∀ j, ε * |w j| ≤ x j := by
      intro j
      by_cases hwj : w j = 0
      · simp [hwj, hxF.nonneg j]
      · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
        have hle : ε ≤ x j / (2 * |w j|) := Finset.inf'_le _ hjJ
        have hwabs : 0 < 2 * |w j| := mul_pos two_pos (abs_pos.mpr hwj)
        have hmul : ε * (2 * |w j|) ≤ x j := (le_div_iff₀ hwabs).mp hle
        have hnonneg : 0 ≤ ε * |w j| := mul_nonneg hε_pos.le (abs_nonneg _)
        linarith
    have hplus : x + ε • w ∈ primalPolyhedron A b := by
      rw [mem_primalPolyhedron_iff]
      refine ⟨by rw [mulVec_add, mulVec_smul, hxF.mulVec_eq, hAw, smul_zero, add_zero], fun j ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : -(ε * |w j|) ≤ ε * w j := by
        have := neg_abs_le (w j)
        nlinarith [hε_pos]
      linarith [hε_bound j]
    have hminus : x - ε • w ∈ primalPolyhedron A b := by
      rw [mem_primalPolyhedron_iff]
      refine ⟨by rw [mulVec_sub, mulVec_smul, hxF.mulVec_eq, hAw, smul_zero, sub_zero], fun j ↦ ?_⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ε * w j ≤ ε * |w j| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      linarith [hε_bound j]
    have hseg : x ∈ openSegment K (x - ε • w) (x + ε • w) := by
      refine ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, add_halves 1, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq : x - ε • w = x := (hext (x - ε • w) hminus (x + ε • w) hplus hseg).1
    have hw0 : w j₀ = 0 := by
      have hsub := congr_fun (sub_eq_self.mp heq) j₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hsub
      exact hsub.resolve_left hε_pos.ne'
    simp only [w, hj₀s, ↓reduceIte] at hw0
    exact hj₀ne hw0
  · rintro ⟨hx, hli⟩
    refine ⟨mem_primalPolyhedron_iff.mpr hx, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
    have hy₁F : IsPrimalFeasible A b y₁ := mem_primalPolyhedron_iff.mp hy₁
    have hy₂F : IsPrimalFeasible A b y₂ := mem_primalPolyhedron_iff.mp hy₂
    obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
    have hsupp : Function.support (y₁ - x) ⊆ Function.support x := by
      intro j hj
      by_contra hnot
      rw [Function.notMem_support] at hnot
      have hxj := congr_fun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hnot] at hxj
      have hy10 : y₁ j = 0 := by
        nlinarith [hy₁F.nonneg j, hy₂F.nonneg j]
      exact hj (by simp [hy10, hnot])
    let s : Finset n := (Function.support x).toFinset
    have hdiff_zero : ∀ j ∉ s, (y₁ - x) j = 0 := by
      intro j hjs
      by_contra hne
      exact hjs (Set.mem_toFinset.mpr (hsupp hne))
    have hsum_zero : ∑ j ∈ s, (y₁ - x) j • A.col j = 0 := by
      have hAw : A *ᵥ (y₁ - x) = 0 := by
        rw [mulVec_sub, hy₁F.mulVec_eq, hx.mulVec_eq, sub_self]
      rw [mulVec_eq_sum_col] at hAw
      rw [Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by simp [hdiff_zero j hjs]), hAw]
    have hcoeff := linearIndepOn_iff'.mp hli s (y₁ - x)
      (fun j hj ↦ Set.mem_toFinset.mp hj) hsum_zero
    have hy1x : y₁ = x := by
      ext j
      by_cases hjs : j ∈ s
      · exact sub_eq_zero.mp (hcoeff j hjs)
      · exact sub_eq_zero.mp (hdiff_zero j hjs)
    refine ⟨hy1x, ?_⟩
    ext j
    have hj := congr_fun hcomb j
    simp only [hy1x, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hmul : β * (y₂ j - x j) = 0 := by
      linear_combination hj - hαβ * x j
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ.ne')

/-- A vector $y$ is an extreme point of `unrestrictedIneqDualFeasibleSet A c` iff $y$ is dual
feasible and the rows of $A$ indexed by `Function.support y` are linearly independent. -/
theorem mem_extremePoints_unrestrictedIneqDualFeasibleSet_iff_linearIndepOn_support [Fintype m]
    {A : Matrix m n K} {c : n → K} {y : m → K} :
    y ∈ (unrestrictedIneqDualFeasibleSet A c).extremePoints K ↔
      IsUnrestrictedIneqDualFeasible A c y ∧ LinearIndepOn K A.row (Function.support y) := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose,
    isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose]
  exact mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support

/-- Distinct extreme points of `primalPolyhedron A b` have distinct supports. -/
theorem injOn_support_extremePoints_primalPolyhedron [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    Set.InjOn Function.support ((primalPolyhedron A b).extremePoints K) := by
  classical
  intro x₁ hx₁ x₂ hx₂ hsupp
  obtain ⟨hfeas₁, hli₁⟩ := mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support.mp hx₁
  obtain ⟨hfeas₂, -⟩ := mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support.mp hx₂
  let s : Finset n := (Function.support x₁).toFinset
  have hzero_out : ∀ j ∉ s, (x₁ - x₂) j = 0 := by
    intro j hjs
    have hx10 : x₁ j = 0 := by
      by_contra hne
      exact hjs (Set.mem_toFinset.mpr hne)
    have hx20 : x₂ j = 0 := by
      by_contra hne
      have : j ∈ Function.support x₁ := hsupp.symm ▸ hne
      exact hjs (Set.mem_toFinset.mpr this)
    simp [hx10, hx20]
  have hsum : ∑ j ∈ s, (x₁ - x₂) j • A.col j = 0 := by
    have hAw : A *ᵥ (x₁ - x₂) = 0 := by
      rw [mulVec_sub, hfeas₁.mulVec_eq, hfeas₂.mulVec_eq, sub_self]
    rw [mulVec_eq_sum_col] at hAw
    rw [Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by simp [hzero_out j hjs]), hAw]
  have hcoeff := linearIndepOn_iff'.mp hli₁ s (x₁ - x₂)
    (fun j hj ↦ Set.mem_toFinset.mp hj) hsum
  ext j
  by_cases hjs : j ∈ s
  · exact sub_eq_zero.mp (hcoeff j hjs)
  · exact sub_eq_zero.mp (hzero_out j hjs)

/-- Finiteness of the extreme-point set of `primalPolyhedron A b`. -/
theorem finite_extremePoints_primalPolyhedron [Fintype n] (A : Matrix m n K) (b : m → K) :
    ((primalPolyhedron A b).extremePoints K).Finite :=
  Set.Finite.of_finite_image (f := Function.support) (Set.toFinite _)
    (injOn_support_extremePoints_primalPolyhedron A b)

/-- Upper bound `≤ 2 ^ |n|` on the number of extreme points of `primalPolyhedron A b`. -/
theorem ncard_extremePoints_primalPolyhedron_le [Fintype n] (A : Matrix m n K) (b : m → K) :
    ((primalPolyhedron A b).extremePoints K).ncard ≤ 2 ^ Fintype.card n := by
  have huniv : (Set.univ : Set (Set n)) = Set.powerset (Set.univ : Set n) := by
    ext s; simp
  calc
    ((primalPolyhedron A b).extremePoints K).ncard
        ≤ (Set.univ : Set (Set n)).ncard :=
          Set.ncard_le_ncard_of_injOn Function.support (fun _ _ ↦ Set.mem_univ _)
            (injOn_support_extremePoints_primalPolyhedron A b)
    _ = 2 ^ Fintype.card n := by
        rw [huniv, Set.ncard_powerset, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Distinct extreme points of `unrestrictedIneqDualFeasibleSet A c` have distinct supports. -/
theorem injOn_support_extremePoints_unrestrictedIneqDualFeasibleSet [Fintype m]
    (A : Matrix m n K) (c : n → K) :
    Set.InjOn Function.support ((unrestrictedIneqDualFeasibleSet A c).extremePoints K) := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose]
  exact injOn_support_extremePoints_primalPolyhedron Aᵀ c

/-- Finiteness of the extreme-point set of `unrestrictedIneqDualFeasibleSet A c`. -/
theorem finite_extremePoints_unrestrictedIneqDualFeasibleSet [Fintype m]
    (A : Matrix m n K) (c : n → K) :
    ((unrestrictedIneqDualFeasibleSet A c).extremePoints K).Finite := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose]
  exact finite_extremePoints_primalPolyhedron Aᵀ c

/-- Upper bound `≤ 2 ^ |m|` on the number of extreme points of
`unrestrictedIneqDualFeasibleSet A c`. -/
theorem ncard_extremePoints_unrestrictedIneqDualFeasibleSet_le [Fintype m]
    (A : Matrix m n K) (c : n → K) :
    ((unrestrictedIneqDualFeasibleSet A c).extremePoints K).ncard ≤ 2 ^ Fintype.card m := by
  rw [unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose]
  exact ncard_extremePoints_primalPolyhedron_le Aᵀ c

end RecessionAndSupport

section MinkowskiWeylAndAttainment

variable {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def homDualFunctional [Fintype n] (A : Matrix m n K) (b : m → K) :
    ((n ⊕ Unit) ⊕ (m ⊕ m)) → Module.Dual K ((n → K) × K)
  | Sum.inl (Sum.inl j) => (LinearMap.proj j).comp (LinearMap.fst K (n → K) K)
  | Sum.inl (Sum.inr _) => LinearMap.snd K (n → K) K
  | Sum.inr (Sum.inl i) =>
      (LinearMap.proj i).comp ((Matrix.mulVecLin A).comp (LinearMap.fst K (n → K) K)) -
        b i • LinearMap.snd K (n → K) K
  | Sum.inr (Sum.inr i) =>
      b i • LinearMap.snd K (n → K) K -
        (LinearMap.proj i).comp ((Matrix.mulVecLin A).comp (LinearMap.fst K (n → K) K))

private def homCone [Fintype n] (A : Matrix m n K) (b : m → K) :
    PointedCone K ((n → K) × K) :=
  PointedCone.dual (LinearMap.id : Module.Dual K ((n → K) × K) →ₗ[K] _)
    (Set.range (homDualFunctional A b))

private lemma mem_homCone_iff [Fintype n] {A : Matrix m n K} {b : m → K}
    {p : (n → K) × K} :
    p ∈ homCone A b ↔ A *ᵥ p.1 = p.2 • b ∧ (∀ j, 0 ≤ p.1 j) ∧ 0 ≤ p.2 := by
  simp only [homCone, PointedCone.mem_dual, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, LinearMap.id_apply]
  constructor
  · intro h
    refine ⟨?_, fun j ↦ h (Sum.inl (Sum.inl j)), h (Sum.inl (Sum.inr ()))⟩
    ext i
    have h1 := h (Sum.inr (Sum.inl i))
    have h2 := h (Sum.inr (Sum.inr i))
    simp only [homDualFunctional, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      mulVecLin_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      smul_eq_mul, Pi.smul_apply] at h1 h2 ⊢
    linarith
  · rintro ⟨hA, hx, ht⟩ idx
    rcases idx with (j | _) | (i | i)
    · exact hx j
    · exact ht
    · have hi := congr_fun hA i
      simp only [homDualFunctional, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, mulVecLin_apply, LinearMap.fst_apply, LinearMap.smul_apply,
        LinearMap.snd_apply, smul_eq_mul, Pi.smul_apply] at hi ⊢
      linarith
    · have hi := congr_fun hA i
      simp only [homDualFunctional, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, mulVecLin_apply, LinearMap.fst_apply, LinearMap.smul_apply,
        LinearMap.snd_apply, smul_eq_mul, Pi.smul_apply] at hi ⊢
      linarith

private lemma homCone_fg [Finite m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    (homCone A b).FG := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have hdual : (homCone A b).DualFG (LinearMap.id : Module.Dual K ((n → K) × K) →ₗ[K] _) :=
    ⟨Finset.univ.image (homDualFunctional A b), by simp [homCone]⟩
  exact PointedCone.DualFG.fg hdual

private lemma homCone_salient [Fintype n] (A : Matrix m n K) (b : m → K) :
    ((homCone A b : PointedCone K ((n → K) × K)) : ConvexCone K ((n → K) × K)).Salient := by
  intro p hp hp0 hneg
  change p ∈ homCone A b at hp
  change -p ∈ homCone A b at hneg
  rw [mem_homCone_iff] at hp hneg
  apply hp0
  refine Prod.ext ?_ ?_
  · ext j
    exact le_antisymm (neg_nonneg.mp (hneg.2.1 j)) (hp.2.1 j)
  · exact le_antisymm (neg_nonneg.mp hneg.2.2) hp.2.2

/-- Finite extreme-ray generation of `primalRecessionSet A` and exact point-and-ray Minkowski–Weyl
decomposition of `primalPolyhedron A b`. -/
theorem exists_finset_primalRecessionSet_decomp [Finite m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    ∃ R₀ : Finset (n → K),
      (∀ r ∈ R₀, r ≠ 0 ∧ r ∈ primalRecessionSet A ∧
        (K ∙₊ r).IsFaceOf (PointedCone.hull K (R₀ : Set (n → K)))) ∧
      (PointedCone.hull K (R₀ : Set (n → K)) : Set (n → K)) = primalRecessionSet A ∧
      primalPolyhedron A b =
        convexHull K ((primalPolyhedron A b).extremePoints K) + primalRecessionSet A := by
  classical
  obtain ⟨G, hGhull, hGface⟩ :=
    PointedCone.FG.exists_finset_hull_eq_isFaceOf (homCone_fg A b) (homCone_salient A b)
  have hGnonneg : ∀ z ∈ G, 0 ≤ z.2 := by
    intro z hz
    have hzmem : z ∈ homCone A b := hGhull ▸ PointedCone.subset_hull hz
    exact (mem_homCone_iff.mp hzmem).2.2
  let S₀ : Finset (n → K) := G.positiveSliceGenerators
  let R₀ : Finset (n → K) := G.zeroSliceGenerators
  have hcomap :
      (homCone A b).comap (LinearMap.inl K (n → K) K) = PointedCone.hull K (R₀ : Set (n → K)) := by
    have h := Finset.comap_inl_hull_eq_hull_zeroSliceGenerators G hGnonneg
    rwa [hGhull] at h
  have hslice0 :
      (PointedCone.hull K (R₀ : Set (n → K)) : Set (n → K)) = primalRecessionSet A := by
    rw [← hcomap]
    ext r
    change (r, (0 : K)) ∈ homCone A b ↔ r ∈ primalRecessionSet A
    rw [mem_homCone_iff, mem_primalRecessionSet_iff]
    simp
  have hP : {x : n → K | (x, (1 : K)) ∈ homCone A b} = primalPolyhedron A b := by
    ext x
    change (x, (1 : K)) ∈ homCone A b ↔ x ∈ primalPolyhedron A b
    rw [mem_homCone_iff, mem_primalPolyhedron_iff, isPrimalFeasible_iff]
    simp
  have hslice1 :
      primalPolyhedron A b =
        convexHull K (S₀ : Set (n → K)) + primalRecessionSet A := by
    have h1 := Finset.setOf_prod_one_mem_hull_eq_convexHull_add G hGnonneg
    rw [hGhull] at h1
    rw [← hP, h1, hslice0]
  have hR₀_props : ∀ r ∈ R₀, r ≠ 0 ∧ r ∈ primalRecessionSet A ∧
      (K ∙₊ r).IsFaceOf (PointedCone.hull K (R₀ : Set (n → K))) := by
    intro r hr
    obtain ⟨z, hzG, hz2, rfl⟩ := Finset.mem_zeroSliceGenerators.mp hr
    have hzne : z ≠ 0 := (hGface z hzG).1
    have hz1ne : z.1 ≠ 0 := by
      intro h0
      exact hzne (Prod.ext h0 hz2)
    have hrmem : z.1 ∈ primalRecessionSet A := by
      rw [← hslice0]
      exact PointedCone.subset_hull hr
    have hzface :
        ((K ∙₊ z).comap (LinearMap.inl K (n → K) K)).IsFaceOf
          ((homCone A b).comap (LinearMap.inl K (n → K) K)) :=
      (hGface z hzG).2.comap (LinearMap.inl K (n → K) K)
    have hray_comap : (K ∙₊ z).comap (LinearMap.inl K (n → K) K) = K ∙₊ z.1 := by
      ext u
      simp only [PointedCone.mem_comap, LinearMap.inl_apply, PointedCone.mem_hull_singleton]
      constructor
      · rintro ⟨t, ht, htz⟩
        exact ⟨t, ht, congr_arg Prod.fst htz⟩
      · rintro ⟨t, ht, htu⟩
        refine ⟨t, ht, Prod.ext htu ?_⟩
        simp [hz2]
    rw [hray_comap, hcomap] at hzface
    exact ⟨hz1ne, hrmem, hzface⟩
  have hS₀_sub_ext : (S₀ : Set (n → K)) ⊆ (primalPolyhedron A b).extremePoints K := by
    intro x hx
    obtain ⟨z, hzG, hzpos, rfl⟩ := Finset.mem_positiveSliceGenerators.mp hx
    have hface := (hGface z hzG).2
    have hext := PointedCone.IsFaceOf.isExtreme_slice hface 1
    have hray : {u : n → K | (u, (1 : K)) ∈ (K ∙₊ z)} = {z.2⁻¹ • z.1} := by
      ext u
      simp only [Set.mem_ofPred_eq, PointedCone.mem_hull_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, -, htz⟩
        have ht1 : t * z.2 = 1 := by simpa using congr_arg Prod.snd htz
        have htu : t • z.1 = u := by simpa using congr_arg Prod.fst htz
        have ht_eq : t = z.2⁻¹ := eq_inv_of_mul_eq_one_left ht1
        rw [← htu, ht_eq]
      · rintro rfl
        refine ⟨z.2⁻¹, inv_nonneg.mpr hzpos.le, ?_⟩
        ext <;> simp [hzpos.ne']
    rw [hP, hray, isExtreme_singleton] at hext
    exact hext
  have hext_sub_S₀ : (primalPolyhedron A b).extremePoints K ⊆ (S₀ : Set (n → K)) := by
    intro e he
    rw [mem_extremePoints] at he
    obtain ⟨heP, heExt⟩ := he
    rw [hslice1] at heP
    obtain ⟨q, hq, r, hr, hqr⟩ := Set.mem_add.mp heP
    have hqP : q ∈ primalPolyhedron A b := by
      rw [hslice1]
      exact ⟨q, hq, 0, mem_primalRecessionSet_iff.mpr ⟨mulVec_zero A, fun _ ↦ le_refl 0⟩,
        add_zero q⟩
    have hqF : IsPrimalFeasible A b q := mem_primalPolyhedron_iff.mp hqP
    obtain ⟨hrA, hr0⟩ := mem_primalRecessionSet_iff.mp hr
    have hr_eq_zero : r = 0 := by
      by_contra hrne
      have hq2r : q + (2 : K) • r ∈ primalPolyhedron A b := by
        rw [mem_primalPolyhedron_iff]
        refine ⟨?_, fun j ↦ add_nonneg (hqF.nonneg j) (mul_nonneg zero_le_two (hr0 j))⟩
        rw [mulVec_add, mulVec_smul, hqF.mulVec_eq, hrA, smul_zero, add_zero]
      have hseg : e ∈ openSegment K q (q + (2 : K) • r) := by
        refine ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, add_halves 1, ?_⟩
        rw [← hqr]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hqe : q = e := (heExt q hqP (q + (2 : K) • r) hq2r hseg).1
      have hr0' : r = 0 := by
        ext j
        have hj := congr_fun hqr j
        have hqej := congr_fun hqe j
        simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
        linarith
      exact hrne hr0'
    subst hr_eq_zero
    rw [add_zero] at hqr
    subst hqr
    have he_conv : q ∈ (convexHull K (S₀ : Set (n → K))).extremePoints K := by
      rw [mem_extremePoints]
      refine ⟨hq, fun y₁ hy₁ y₂ hy₂ hseg ↦ heExt y₁ ?_ y₂ ?_ hseg⟩
      · exact convexHull_min (hS₀_sub_ext.trans extremePoints_subset)
          (convex_primalPolyhedron A b) hy₁
      · exact convexHull_min (hS₀_sub_ext.trans extremePoints_subset)
          (convex_primalPolyhedron A b) hy₂
    exact extremePoints_convexHull_subset he_conv
  have hS₀_eq : (S₀ : Set (n → K)) = (primalPolyhedron A b).extremePoints K :=
    Set.Subset.antisymm hS₀_sub_ext hext_sub_S₀
  refine ⟨R₀, hR₀_props, hslice0, ?_⟩
  rwa [hS₀_eq] at hslice1

/-- Finite extreme-ray generation of `primalRecessionSet A` (independent of any right-hand side
$b$). -/
theorem exists_finset_extremeRays_primalRecessionSet [Finite m] [Fintype n]
    (A : Matrix m n K) :
    ∃ R₀ : Finset (n → K),
      (∀ r ∈ R₀, r ≠ 0 ∧ r ∈ primalRecessionSet A ∧
        (K ∙₊ r).IsFaceOf (PointedCone.hull K (R₀ : Set (n → K)))) ∧
      (PointedCone.hull K (R₀ : Set (n → K)) : Set (n → K)) = primalRecessionSet A := by
  obtain ⟨R₀, hR₀, hspan, -⟩ := exists_finset_primalRecessionSet_decomp A 0
  exact ⟨R₀, hR₀, hspan⟩

/-- Point-and-ray Minkowski–Weyl identity for `primalPolyhedron A b`. -/
theorem primalPolyhedron_eq_convexHull_extremePoints_add_recession [Finite m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    primalPolyhedron A b =
      convexHull K ((primalPolyhedron A b).extremePoints K) + primalRecessionSet A :=
  (exists_finset_primalRecessionSet_decomp A b).choose_spec.2.2

/-- Every nonempty standard-form feasible polyhedron admits at least one extreme point. -/
theorem extremePoints_primalPolyhedron_nonempty_of_nonempty [Finite m] [Fintype n]
    {A : Matrix m n K} {b : m → K} (hne : (primalPolyhedron A b).Nonempty) :
    ((primalPolyhedron A b).extremePoints K).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdecomp := primalPolyhedron_eq_convexHull_extremePoints_add_recession A b
  rw [hemp, convexHull_empty, Set.empty_add] at hdecomp
  exact hne.ne_empty hdecomp

/-- Standard-form extreme-point attainment: if `primalPolyhedron A b` is nonempty and the primal
objective is bounded below on it, an extreme point attains `IsPrimalOptimal A b c`. -/
theorem exists_mem_extremePoints_isPrimalOptimal_of_bddBelow [Finite m] [Fintype n]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : (primalPolyhedron A b).Nonempty)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' primalPolyhedron A b)) :
    ∃ x ∈ (primalPolyhedron A b).extremePoints K, IsPrimalOptimal A b c x := by
  classical
  obtain ⟨L, hL⟩ := hbdd
  have ⟨x₀, hx₀⟩ := hfeas
  have hx₀F : IsPrimalFeasible A b x₀ := mem_primalPolyhedron_iff.mp hx₀
  have hrec_nonneg : ∀ r ∈ primalRecessionSet A, 0 ≤ c ⬝ᵥ r := by
    intro r hr
    obtain ⟨hrA, hr0⟩ := mem_primalRecessionSet_iff.mp hr
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -(c ⬝ᵥ r) := neg_pos.mpr hneg
    let t : K := max 0 ((c ⬝ᵥ x₀ - L) / (-(c ⬝ᵥ r)) + 1)
    have ht : 0 ≤ t := le_max_left _ _
    have hmem : x₀ + t • r ∈ primalPolyhedron A b := by
      rw [mem_primalPolyhedron_iff]
      refine ⟨by rw [mulVec_add, mulVec_smul, hx₀F.mulVec_eq, hrA, smul_zero, add_zero],
        fun j ↦ add_nonneg (hx₀F.nonneg j) (mul_nonneg ht (hr0 j))⟩
    have hL_le : L ≤ c ⬝ᵥ (x₀ + t • r) := hL ⟨x₀ + t • r, hmem, rfl⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hL_le
    have ht_ge : (c ⬝ᵥ x₀ - L) / (-(c ⬝ᵥ r)) + 1 ≤ t := le_max_right _ _
    have hmul : c ⬝ᵥ x₀ - L + (-(c ⬝ᵥ r)) ≤ t * (-(c ⬝ᵥ r)) := by
      have h1 := mul_le_mul_of_nonneg_right ht_ge hpos.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at h1
    linarith
  have hfin := finite_extremePoints_primalPolyhedron A b
  let S : Finset (n → K) := hfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨e, he⟩ := extremePoints_primalPolyhedron_nonempty_of_nonempty hfeas
    exact ⟨e, hfin.mem_toFinset.mpr he⟩
  obtain ⟨xStar, hxStarS, hxStarMin⟩ := S.exists_min_image (c ⬝ᵥ ·) hSne
  have hxStarExt : xStar ∈ (primalPolyhedron A b).extremePoints K :=
    hfin.mem_toFinset.mp hxStarS
  refine ⟨xStar, hxStarExt, mem_primalPolyhedron_iff.mp hxStarExt.1, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ primalPolyhedron A b := mem_primalPolyhedron_iff.mpr hx
  rw [primalPolyhedron_eq_convexHull_extremePoints_add_recession] at hx_mem
  obtain ⟨q, hq, r, hr, rfl⟩ := Set.mem_add.mp hx_mem
  have hq_ge : c ⬝ᵥ xStar ≤ c ⬝ᵥ q := by
    have hsub : convexHull K ((primalPolyhedron A b).extremePoints K) ⊆
        {u : n → K | c ⬝ᵥ xStar ≤ c ⬝ᵥ u} := by
      refine convexHull_min (fun u hu ↦ hxStarMin u (hfin.mem_toFinset.mpr hu)) ?_
      intro u₁ hu₁ u₂ hu₂ α β hα hβ hαβ
      simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : α * (c ⬝ᵥ xStar) + β * (c ⬝ᵥ xStar) = c ⬝ᵥ xStar := by
        rw [← add_mul, hαβ, one_mul]
      nlinarith
    exact hsub hq
  rw [dotProduct_add]
  linarith [hrec_nonneg r hr]

/-- Farkas dual-ray characterization of unrestricted-variable inequality primal feasibility:
$\exists x,\; A x \ge d$ holds if and only if $\langle d, r \rangle \le 0$ for every dual recession
ray $r \in \mathrm{rec}_{\mathrm{dual}}(A)$. -/
theorem exists_isUnrestrictedIneqPrimalFeasible_iff_forall_recession_nonpos
    [Fintype m] [Fintype n] (A : Matrix m n K) (d : m → K) :
    (∃ x : n → K, IsUnrestrictedIneqPrimalFeasible A d x) ↔
      ∀ r ∈ unrestrictedIneqDualRecessionSet A, d ⬝ᵥ r ≤ 0 := by
  classical
  let B : Matrix ((n ⊕ n) ⊕ m) m K :=
    Matrix.fromRows (Matrix.fromRows Aᵀ (-Aᵀ)) (-1 : Matrix m m K)
  have hFarkas := Matrix.farkas_homogeneous B d
  constructor
  · rintro ⟨x, hx⟩ r hr
    obtain ⟨hAr, hr0⟩ := mem_unrestrictedIneqDualRecessionSet_iff.mp hr
    have hle : d ⬝ᵥ r ≤ (A *ᵥ x) ⬝ᵥ r :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx.le_mulVec i) (hr0 i)
    have hAxr : (A *ᵥ x) ⬝ᵥ r = 0 := by
      rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec, hAr, dotProduct_zero]
    linarith
  · intro hrec
    have hrhs : ∀ r : m → K, B *ᵥ r ≤ 0 → d ⬝ᵥ r ≤ 0 := by
      intro r hBr
      refine hrec r (mem_unrestrictedIneqDualRecessionSet_iff.mpr ⟨?_, fun i ↦ ?_⟩)
      · funext j
        have h1 : (B *ᵥ r) (Sum.inl (Sum.inl j)) ≤ 0 := hBr (Sum.inl (Sum.inl j))
        have h2 : (B *ᵥ r) (Sum.inl (Sum.inr j)) ≤ 0 := hBr (Sum.inl (Sum.inr j))
        simp only [B, fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, neg_mulVec,
          Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
        linarith
      · have h3 : (B *ᵥ r) (Sum.inr i) ≤ 0 := hBr (Sum.inr i)
        simp only [B, fromRows_mulVec, Sum.elim_inr, neg_mulVec, one_mulVec,
          Pi.neg_apply] at h3
        linarith
    obtain ⟨u, hu0, hBu⟩ := hFarkas.mpr hrhs
    let xPlus : n → K := fun j ↦ u (Sum.inl (Sum.inl j))
    let xMinus : n → K := fun j ↦ u (Sum.inl (Sum.inr j))
    let slack : m → K := fun i ↦ u (Sum.inr i)
    have hu_eq : u = Sum.elim (Sum.elim xPlus xMinus) slack := by
      funext idx
      rcases idx with (j | j) | i <;> rfl
    have hBu_decomp : Bᵀ *ᵥ u = A *ᵥ (xPlus - xMinus) - slack := by
      rw [hu_eq, fromRows_transpose_mulVec, fromRows_transpose_mulVec]
      simp only [transpose_transpose, transpose_neg, transpose_one, neg_mulVec, one_mulVec,
        mulVec_sub]
      abel
    refine ⟨xPlus - xMinus, fun i ↦ ?_⟩
    have hi : (A *ᵥ (xPlus - xMinus) - slack) i = d i := by
      rw [← hBu_decomp, hBu]
    have hslack : 0 ≤ slack i := hu0 (Sum.inr i)
    simp only [Pi.sub_apply] at hi
    linarith

/-- Unrestricted-dual extreme-point attainment: if `unrestrictedIneqDualFeasibleSet A c` is nonempty
and the primal inequality system $A x \ge d$ is feasible, an extreme point of
`unrestrictedIneqDualFeasibleSet A c` attains `IsUnrestrictedIneqDualOptimal A d c`. -/
theorem exists_mem_extremePoints_isUnrestrictedIneqDualOptimal_of_feasible
    [Fintype m] [Fintype n] {A : Matrix m n K} {d : m → K} {c : n → K}
    (hD : (unrestrictedIneqDualFeasibleSet A c).Nonempty)
    (hP : ∃ x : n → K, IsUnrestrictedIneqPrimalFeasible A d x) :
    ∃ y ∈ (unrestrictedIneqDualFeasibleSet A c).extremePoints K,
      IsUnrestrictedIneqDualOptimal A d c y := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hD' : (primalPolyhedron Aᵀ c).Nonempty :=
    unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose A c ▸ hD
  have hbdd : BddBelow (((-d) ⬝ᵥ ·) '' primalPolyhedron Aᵀ c) := by
    refine ⟨-(c ⬝ᵥ x₀), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyD : IsUnrestrictedIneqDualFeasible A c y :=
      isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mpr
        (mem_primalPolyhedron_iff.mp hy)
    have hwd := unrestrictedIneq_weak_duality hx₀ hyD
    dsimp only
    rw [neg_dotProduct]
    linarith
  obtain ⟨y, hyExt, hyOpt⟩ := exists_mem_extremePoints_isPrimalOptimal_of_bddBelow hD' hbdd
  refine ⟨y, unrestrictedIneqDualFeasibleSet_eq_primalPolyhedron_transpose A c ▸ hyExt,
    isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mpr hyOpt.isPrimalFeasible,
    fun y' hy' ↦ ?_⟩
  have hle :=
    hyOpt.le_dotProduct (isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mp hy')
  rw [neg_dotProduct, neg_dotProduct] at hle
  linarith

/-- Real optimal-value identity expressing $\inf \{c^\top x : A x \ge d\}$ and
$\sup \{d^\top y : A^\top y = c,\; y \ge 0\}$ as the finite maximum over the extreme points of
`unrestrictedIneqDualFeasibleSet A c`. -/
theorem sInf_unrestrictedIneqPrimalObj_eq_sup_extremePoints [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {d : m → ℝ} {c : n → ℝ}
    (hP : ∃ x : n → ℝ, IsUnrestrictedIneqPrimalFeasible A d x)
    {S : Finset (m → ℝ)}
    (hS : (S : Set (m → ℝ)) = (unrestrictedIneqDualFeasibleSet A c).extremePoints ℝ)
    (hSne : S.Nonempty) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsUnrestrictedIneqPrimalFeasible A d x}) =
      S.sup' hSne (d ⬝ᵥ ·) := by
  have hD : (unrestrictedIneqDualFeasibleSet A c).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀_ext : s₀ ∈ (unrestrictedIneqDualFeasibleSet A c).extremePoints ℝ := by
      rw [← hS]; exact hs₀
    exact ⟨s₀, hs₀_ext.1⟩
  have hD_ex : ∃ y : m → ℝ, IsUnrestrictedIneqDualFeasible A c y := by
    obtain ⟨y₀, hy₀⟩ := hD
    exact ⟨y₀, mem_unrestrictedIneqDualFeasibleSet_iff.mp hy₀⟩
  obtain ⟨yStar, hyStarExt, hyStarOpt⟩ :=
    exists_mem_extremePoints_isUnrestrictedIneqDualOptimal_of_feasible hD hP
  have hyStarS : yStar ∈ S := by
    have : yStar ∈ (S : Set (m → ℝ)) := by rwa [hS]
    exact Finset.mem_coe.mp this
  rw [sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible hP hD_ex,
    ← hyStarOpt.dotProduct_eq_sSup]
  refine le_antisymm (Finset.le_sup' (d ⬝ᵥ ·) hyStarS) ?_
  rw [Finset.sup'_le_iff]
  intro s hs
  have hs_ext : s ∈ (unrestrictedIneqDualFeasibleSet A c).extremePoints ℝ := by
    rw [← hS]; exact hs
  exact hyStarOpt.dotProduct_le (mem_unrestrictedIneqDualFeasibleSet_iff.mp hs_ext.1)

/-- Real dual optimal-value identity expressing $\sup \{d^\top y : A^\top y = c,\; y \ge 0\}$ as
the finite maximum over the extreme points of `unrestrictedIneqDualFeasibleSet A c`. -/
theorem sSup_unrestrictedIneqDualObj_eq_sup_extremePoints [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {d : m → ℝ} {c : n → ℝ}
    (hP : ∃ x : n → ℝ, IsUnrestrictedIneqPrimalFeasible A d x)
    {S : Finset (m → ℝ)}
    (hS : (S : Set (m → ℝ)) = (unrestrictedIneqDualFeasibleSet A c).extremePoints ℝ)
    (hSne : S.Nonempty) :
    sSup ((d ⬝ᵥ ·) '' {y : m → ℝ | IsUnrestrictedIneqDualFeasible A c y}) =
      S.sup' hSne (d ⬝ᵥ ·) := by
  have ⟨s₀, hs₀⟩ := hSne
  have hs₀_ext : s₀ ∈ (unrestrictedIneqDualFeasibleSet A c).extremePoints ℝ := by
    rw [← hS]; exact hs₀
  have hD_ex : ∃ y : m → ℝ, IsUnrestrictedIneqDualFeasible A c y :=
    ⟨s₀, mem_unrestrictedIneqDualFeasibleSet_iff.mp hs₀_ext.1⟩
  rw [← sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible hP hD_ex]
  exact sInf_unrestrictedIneqPrimalObj_eq_sup_extremePoints hP hS hSne

end MinkowskiWeylAndAttainment

section SharpnessExamples

/-- Unbounded polyhedron example on `Fin 2 → ℝ`: for $A = [1 \;\; {-1}]$ and $b = (1)$, the set
`primalPolyhedron A b` has unique extreme point `(1, 0)` and `(1, 1)` as a nonzero recession
ray. -/
theorem exists_unbounded_primalPolyhedron_witness_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    (primalPolyhedron A b).extremePoints ℝ = {(![1, 0] : Fin 2 → ℝ)} ∧
      (![1, 1] : Fin 2 → ℝ) ∈ primalRecessionSet A ∧
      (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
  intro A b
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [Set.mem_singleton_iff, mem_extremePoints_primalPolyhedron_iff_linearIndepOn_support]
    constructor
    · rintro ⟨⟨hAx, hx0⟩, hli⟩
      have hrow : x 0 + -x 1 = 1 := by
        have := congr_fun hAx 0
        simpa [A, b, mulVec, dotProduct, Fin.sum_univ_two] using this
      have hx1_zero : x 1 = 0 := by
        by_contra hx1ne
        have hx0ne : x 0 ≠ 0 := by linarith [hx0 1]
        have hcol : (1 : ℝ) • A.col 0 + (1 : ℝ) • A.col 1 = 0 := by
          funext i; fin_cases i; simp [A, Function.swap]
        have hsum : ∑ j ∈ ({0, 1} : Finset (Fin 2)), (1 : ℝ) • A.col j = 0 := by
          rw [Finset.sum_pair (by decide)]
          exact hcol
        have hc := linearIndepOn_iff'.mp hli {0, 1} (fun _ ↦ 1)
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hx0ne
            · exact hx1ne) hsum
        have hzero1 := hc 0 (by simp)
        norm_num at hzero1
      have hx0_one : x 0 = 1 := by linarith
      ext j; fin_cases j <;> simp [hx0_one, hx1_zero]
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · funext i; fin_cases i
        simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
      · intro j; fin_cases j <;> norm_num
      · have hsupp : Function.support (![1, 0] : Fin 2 → ℝ) = {(0 : Fin 2)} := by
          ext j; fin_cases j <;> simp
        rw [hsupp, linearIndepOn_singleton_iff]
        intro h0
        have := congr_fun h0 0
        simp [A] at this
  · rw [mem_primalRecessionSet_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num⟩
    funext i; fin_cases i
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := congr_fun h 0
    norm_num at this

/-- Sharpness of the dual-ray condition: if $r \in \mathrm{rec}_{\mathrm{dual}}(A)$ satisfies
$d^\top r > 0$ on a nonempty dual polyhedron, no dual optimal solution exists and the primal
inequality system is infeasible. -/
theorem exists_not_isUnrestrictedIneqDualOptimal_of_pos_recession_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (d : Fin 2 → ℝ) (c : Fin 1 → ℝ),
      (unrestrictedIneqDualFeasibleSet A c).Nonempty ∧
      (∃ r ∈ unrestrictedIneqDualRecessionSet A, 0 < d ⬝ᵥ r) ∧
      (¬ ∃ y, IsUnrestrictedIneqDualOptimal A d c y) ∧
      (¬ ∃ x, IsUnrestrictedIneqPrimalFeasible A d x) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let d : Fin 2 → ℝ := ![1, 0]
  let c : Fin 1 → ℝ := ![1]
  refine ⟨A, d, c, ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 0], mem_unrestrictedIneqDualFeasibleSet_iff.mpr
      ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩⟩
    funext j; fin_cases j
    simp [A, c, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![1, 1], mem_unrestrictedIneqDualRecessionSet_iff.mpr
      ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩, ?_⟩
    · funext j; fin_cases j
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [d, dotProduct, Fin.sum_univ_two]
  · rintro ⟨y, hy⟩
    let r : Fin 2 → ℝ := ![1, 1]
    have hyr : IsUnrestrictedIneqDualFeasible A c (y + r) := by
      refine ⟨?_, fun i ↦ add_nonneg (hy.isUnrestrictedIneqDualFeasible.nonneg i)
        (by fin_cases i <;> norm_num [r])⟩
      have hrEq : Aᵀ *ᵥ r = 0 := by
        funext j; fin_cases j
        simp [A, r, mulVec, dotProduct, Fin.sum_univ_two]
      rw [mulVec_add, hy.isUnrestrictedIneqDualFeasible.transpose_mulVec_eq, hrEq, add_zero]
    have hle := hy.dotProduct_le hyr
    have hdr : d ⬝ᵥ (y + r) = d ⬝ᵥ y + 1 := by
      simp [d, r, dotProduct, Fin.sum_univ_two]
    linarith
  · intro hP
    have hrec := (exists_isUnrestrictedIneqPrimalFeasible_iff_forall_recession_nonpos A d).mp hP
    have hr : (![1, 1] : Fin 2 → ℝ) ∈ unrestrictedIneqDualRecessionSet A := by
      rw [mem_unrestrictedIneqDualRecessionSet_iff]
      refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩
      funext j; fin_cases j
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    have hle := hrec ![1, 1] hr
    have hd1 : d ⬝ᵥ (![1, 1] : Fin 2 → ℝ) = 1 := by
      simp [d, dotProduct, Fin.sum_univ_two]
    linarith

end SharpnessExamples

end LinearProgramming
