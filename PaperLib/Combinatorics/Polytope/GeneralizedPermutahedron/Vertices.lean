module

public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Basic
public import PaperLib.Optimization.Combinatorial.Greedy

import PaperLib.Geometry.Convex.PolyhedralFan.Basic

/-!
# Fujishige–Tomizawa Greedy Vertices and Support-Function Linearity

Greedy vertex construction, feasibility, linear-programming optimality over Weyl chambers,
extreme-point and convex-hull characterization, chamber-wise support-function linearity, and the
converse supermodularity criterion for supermodular base polyhedra `basePolyhedron z`:

- **Greedy vectors and subset indicators (`greedyVertex`, `indicatorVec`)**:
  For an enumeration `σ : Fin n ≃ V` with prefix chain `chainPrefix σ` (reused from
  `PaperLib.Optimization.Combinatorial.Greedy`), the Fujishige–Tomizawa greedy vector
  `greedyVertex σ z ∈ EuclideanSpace ℝ V` has `(σ k)`-coordinate
  `z (chainPrefix σ k.succ) - z (chainPrefix σ k.castSucc)`, telescopes over every prefix
  `chainPrefix σ k`, bridges to `_root_.greedyVec` under negation, and satisfies linearity in `z`.
  Subset indicator vectors `indicatorVec S ∈ EuclideanSpace ℝ V` relate the repaired ray generators
  `braidRayGen σ k` directly to `-indicatorVec (chainPrefix σ ⟨k.val + 1, _⟩)`.
- **Feasibility, nonemptiness, and polytopality**:
  For normalized supermodular `z` (`z ∅ = 0`, `IsSupermodular z`), `greedyVertex σ z` lies in
  `basePolyhedron z`, so `basePolyhedron z` is a nonempty convex polytope and bundles into a
  `ConvexBody (EuclideanSpace ℝ V)` (`basePolyhedronBody`).
- **Ray pairing, Weyl-chamber LP optimality, and subset minima**:
  Each repaired ray generator pairs with `greedyVertex σ z` via
  `⟪braidRayGen σ k, greedyVertex σ z⟫ = -z (chainPrefix σ ⟨k.val + 1, _⟩)`. For every
  `y ∈ weylChamber σ`, `greedyVertex σ z` maximizes `v ↦ ⟪y, v⟫` over `basePolyhedron z` with the
  explicit telescoping support-function formula, yielding
  `weylChamber σ ⊆ Convex.normalCone (basePolyhedron z) {greedyVertex σ z}`,
  `IsGeneralizedPermutahedron (basePolyhedron z)`, the `ConvexBody.innerSupportFun` identity, and
  `IsLeast ((fun v ↦ ∑ e ∈ S, v e) '' basePolyhedron z) (z S)` for every `S : Finset V`.
- **Extreme points and convex-hull reconstruction**:
  Every `greedyVertex σ z` is an extreme point of `basePolyhedron z`, the base polyhedron equals
  `convexHull ℝ (Set.range fun σ : Fin (Fintype.card V) ≃ V ↦ greedyVertex σ z)`, and
  `v ∈ (basePolyhedron z).extremePoints ℝ ↔ ∃ σ, v = greedyVertex σ z`.
- **Chamber-wise support linearity and converse greedy criterion**:
  `(basePolyhedronBody h0 hz).innerSupportFun` is additive on every closed Weyl chamber
  `weylChamber σ` and satisfies `innerSupportFun (-indicatorVec S) = -z S`. Conversely, if
  `z ∅ = 0` and `greedyVertex σ z ∈ basePolyhedron z` for all `σ`, then `IsSupermodular z`.

## Main declarations

- `PaperLib.GeneralizedPermutahedron.indicatorVec`,
  `PaperLib.GeneralizedPermutahedron.braidRayGen_eq_neg_indicatorVec`,
  `PaperLib.GeneralizedPermutahedron.exists_equiv_chainPrefix_eq`,
  `PaperLib.GeneralizedPermutahedron.exists_equiv_chainPrefix_pair_eq`.
- `PaperLib.GeneralizedPermutahedron.greedyVertex`,
  `PaperLib.GeneralizedPermutahedron.greedyVertex_apply_sigma`,
  `PaperLib.GeneralizedPermutahedron.greedyVertex_add`,
  `PaperLib.GeneralizedPermutahedron.greedyVertex_smul`,
  `PaperLib.GeneralizedPermutahedron.sum_chainPrefix_greedyVertex`,
  `PaperLib.GeneralizedPermutahedron.sum_univ_greedyVertex`.
- `PaperLib.GeneralizedPermutahedron.greedyVertex_mem_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.nonempty_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.isPolytope_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedronBody`.
- `PaperLib.GeneralizedPermutahedron.inner_braidRayGen_greedyVertex`,
  `PaperLib.GeneralizedPermutahedron.inner_greedyVertex_eq`,
  `PaperLib.GeneralizedPermutahedron.inner_le_inner_greedyVertex_of_mem_weylChamber`,
  `PaperLib.GeneralizedPermutahedron.weylChamber_subset_normalCone_greedyVertex`,
  `PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.isGreatest_inner_basePolyhedron_of_mem_weylChamber`,
  `PaperLib.GeneralizedPermutahedron.innerSupportFun_basePolyhedron_of_mem_weylChamber`,
  `PaperLib.GeneralizedPermutahedron.isLeast_sum_basePolyhedron`.
- `PaperLib.GeneralizedPermutahedron.greedyVertex_mem_extremePoints`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_eq_convexHull_greedyVertex`,
  `PaperLib.GeneralizedPermutahedron.mem_extremePoints_basePolyhedron_iff`.
- `PaperLib.GeneralizedPermutahedron.innerSupportFun_basePolyhedron_add_of_mem_weylChamber`,
  `PaperLib.GeneralizedPermutahedron.innerSupportFun_basePolyhedron_neg_indicatorVec`,
  `PaperLib.GeneralizedPermutahedron.isSupermodular_of_forall_greedyVertex_mem`,
  `PaperLib.GeneralizedPermutahedron.isSupermodular_iff_forall_greedyVertex_mem`.

## References

- J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*, Combinatorial
  Optimization - Eureka, You Shrink! (2003), DOI: 10.1007/3-540-36478-1_2
- S. Fujishige, *Submodular Functions and Optimization*, Elsevier (2005),
  DOI: 10.1016/s0167-5060(05)x8001-3
- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  DOI: 10.1093/imrn/rnn153
- M. Aguiar and F. Ardila, *Hopf Monoids and Generalized Permutahedra*, Mem. Amer. Math. Soc.
  (2023), DOI: 10.1090/memo/1437
-/

public section

open Set Finset
open scoped RealInnerProductSpace

namespace PaperLib.GeneralizedPermutahedron

/-! ### 1. Indicator vectors, prefix-chain bijections, and Fujishige–Tomizawa greedy vectors -/

section IndicatorAndPrefixes

/-- The `{0, 1}`-indicator vector `1_S ∈ EuclideanSpace ℝ V` of a finite subset `S : Finset V`. -/
@[expose] noncomputable def indicatorVec {V : Type*} (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (Set.indicator (S : Set V) fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.indicatorVec`. -/
theorem indicatorVec_def {V : Type*} (S : Finset V) :
    indicatorVec S = WithLp.toLp 2 (Set.indicator (S : Set V) fun _ ↦ (1 : ℝ)) := rfl

/-- Coordinatewise evaluation of `indicatorVec S` at a member `e ∈ S`. -/
@[simp, grind =]
theorem indicatorVec_apply_of_mem {V : Type*} {S : Finset V} {e : V} (he : e ∈ S) :
    indicatorVec S e = 1 :=
  Set.indicator_of_mem (Finset.mem_coe.mpr he) (fun _ ↦ (1 : ℝ))

/-- Coordinatewise evaluation of `indicatorVec S` outside `S`. -/
@[simp, grind =]
theorem indicatorVec_apply_of_notMem {V : Type*} {S : Finset V} {e : V} (he : e ∉ S) :
    indicatorVec S e = 0 :=
  Set.indicator_of_notMem (Finset.mem_coe.not.mpr he) (fun _ ↦ (1 : ℝ))

/-- Explicit `if`-evaluation of `indicatorVec S` under `[DecidableEq V]`. -/
theorem indicatorVec_apply {V : Type*} [DecidableEq V] (S : Finset V) (e : V) :
    indicatorVec S e = if e ∈ S then 1 else 0 := by
  by_cases he : e ∈ S <;> simp [he]

/-- The indicator vector of the empty set is `0`. -/
@[simp]
theorem indicatorVec_empty {V : Type*} : indicatorVec (∅ : Finset V) = 0 := by
  ext e; simp

/-- On a finite ground set, the indicator vector of `Finset.univ` is `allOnes V`. -/
@[simp]
theorem indicatorVec_univ {V : Type*} [Fintype V] :
    indicatorVec (Finset.univ : Finset V) = allOnes V := by
  ext e; simp

/-- Inner product of `indicatorVec S` on the left with any vector equals the subset sum over `S`. -/
@[simp]
theorem inner_indicatorVec_left {V : Type*} [Fintype V] (S : Finset V)
    (v : EuclideanSpace ℝ V) :
    ⟪indicatorVec S, v⟫ = ∑ e ∈ S, v e := by
  classical
  simp only [PiLp.inner_apply, Real.inner_apply, indicatorVec_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Inner product of any vector with `indicatorVec S` on the right equals the subset sum over `S`.
-/
@[simp]
theorem inner_indicatorVec_right {V : Type*} [Fintype V] (v : EuclideanSpace ℝ V)
    (S : Finset V) :
    ⟪v, indicatorVec S⟫ = ∑ e ∈ S, v e := by
  rw [real_inner_comm, inner_indicatorVec_left]

/-- Each repaired ray generator `braidRayGen σ k` equals `-indicatorVec (chainPrefix σ ⟨k + 1, _⟩)`.
-/
theorem braidRayGen_eq_neg_indicatorVec {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) :
    braidRayGen σ k =
      -indicatorVec (chainPrefix σ
        ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) := by
  classical
  ext v
  simp only [braidRayGen_apply, PiLp.neg_apply, indicatorVec_apply, mem_chainPrefix_iff,
    Nat.lt_succ_iff]
  split_ifs <;> norm_num

/-- For every prefix `chainPrefix σ k`, the negated indicator `-indicatorVec (chainPrefix σ k)` lies
in the closed Weyl chamber `weylChamber σ`. -/
theorem neg_indicatorVec_chainPrefix_mem_weylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V)
    (k : Fin (n + 1)) :
    -indicatorVec (chainPrefix σ k) ∈ weylChamber σ := by
  classical
  intro i j hij
  simp only [Function.comp_apply, PiLp.neg_apply, indicatorVec_apply, mem_chainPrefix_iff,
    Equiv.symm_apply_apply]
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj) hi
  · exact le_rfl

/-- For every finite subset `S : Finset V`, there is an enumeration `σ : Fin (Fintype.card V) ≃ V`
having `S` as its `S.card`-th prefix `chainPrefix σ ⟨S.card, hk⟩`. -/
theorem exists_equiv_chainPrefix_eq {V : Type*} [Fintype V] (S : Finset V) :
    ∃ (σ : Fin (Fintype.card V) ≃ V) (hk : S.card < Fintype.card V + 1),
      chainPrefix σ ⟨S.card, hk⟩ = S := by
  classical
  let w : V → ℕ := fun e ↦ if e ∈ S then 1 else 0
  obtain ⟨σ, hw⟩ := exists_equiv_antitone w
  obtain ⟨hk, hpref⟩ := chainPrefix_eq_of_gt σ w hw S fun x hx y hy ↦ by
    simp [w, hx, hy]
  exact ⟨σ, hk, hpref⟩

/-- For any nested pair `S₁ ⊆ S₂` in `Finset V`, there is an enumeration
`σ : Fin (Fintype.card V) ≃ V` realizing both `S₁` and `S₂` as prefixes of `chainPrefix σ`. -/
theorem exists_equiv_chainPrefix_pair_eq {V : Type*} [Fintype V] {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) :
    ∃ (σ : Fin (Fintype.card V) ≃ V) (hk₁ : S₁.card < Fintype.card V + 1)
      (hk₂ : S₂.card < Fintype.card V + 1),
      chainPrefix σ ⟨S₁.card, hk₁⟩ = S₁ ∧ chainPrefix σ ⟨S₂.card, hk₂⟩ = S₂ := by
  classical
  let w : V → ℕ := fun e ↦ (if e ∈ S₁ then 1 else 0) + (if e ∈ S₂ then 1 else 0)
  obtain ⟨σ, hw⟩ := exists_equiv_antitone w
  obtain ⟨hk₁, hpref₁⟩ := chainPrefix_eq_of_gt σ w hw S₁ fun x hx y hy ↦ by
    have hx₂ : x ∈ S₂ := hS hx
    by_cases hy₂ : y ∈ S₂ <;> simp [w, hx, hx₂, hy, hy₂]
  obtain ⟨hk₂, hpref₂⟩ := chainPrefix_eq_of_gt σ w hw S₂ fun x hx y hy ↦ by
    have hy₁ : y ∉ S₁ := fun h ↦ hy (hS h)
    by_cases hx₁ : x ∈ S₁ <;> simp [w, hx, hx₁, hy, hy₁]
  exact ⟨σ, hk₁, hk₂, hpref₁, hpref₂⟩

end IndicatorAndPrefixes

section GreedyVertex

/-- The **Fujishige–Tomizawa greedy vector** `w^{(σ, z)} ∈ EuclideanSpace ℝ V` associated with an
enumeration `σ : Fin n ≃ V` and a set function `z : Finset V → ℝ`, defined at coordinate `σ k` by
`z (chainPrefix σ k.succ) - z (chainPrefix σ k.castSucc)`. -/
@[expose] def greedyVertex {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v : V ↦
    z (chainPrefix σ (σ.symm v).succ) - z (chainPrefix σ (σ.symm v).castSucc))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.greedyVertex`. -/
theorem greedyVertex_def {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ) :
    greedyVertex σ z =
      WithLp.toLp 2 (fun v : V ↦
        z (chainPrefix σ (σ.symm v).succ) - z (chainPrefix σ (σ.symm v).castSucc)) := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.greedyVertex`. -/
@[grind =]
theorem greedyVertex_apply {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ) (v : V) :
    greedyVertex σ z v =
      z (chainPrefix σ (σ.symm v).succ) - z (chainPrefix σ (σ.symm v).castSucc) := rfl

/-- Evaluation of `greedyVertex σ z` at coordinate `σ k`. -/
@[simp, grind =]
theorem greedyVertex_apply_sigma {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ)
    (k : Fin n) :
    greedyVertex σ z (σ k) = z (chainPrefix σ k.succ) - z (chainPrefix σ k.castSucc) := by
  rw [greedyVertex_apply, Equiv.symm_apply_apply]

/-- Along `σ`, `greedyVertex σ z (σ k)` equals `marginalReturn z (σ k) (chainPrefix σ k.castSucc)`.
-/
theorem greedyVertex_apply_sigma_eq_marginalReturn {V : Type*} [DecidableEq V] {n : ℕ}
    (σ : Fin n ≃ V) (z : Finset V → ℝ) (k : Fin n) :
    greedyVertex σ z (σ k) = marginalReturn z (σ k) (chainPrefix σ k.castSucc) := by
  rw [greedyVertex_apply_sigma, marginalReturn_def, chainPrefix_succ]

/-- Coordinate bridge between `greedyVertex σ z` and `_root_.greedyVec z σ`. -/
theorem ofLp_greedyVertex_eq_greedyVec {V : Type*} [DecidableEq V] {n : ℕ} (σ : Fin n ≃ V)
    (z : Finset V → ℝ) :
    (greedyVertex σ z).ofLp = greedyVec z σ := by
  ext v
  obtain ⟨k, rfl⟩ := σ.surjective v
  exact (greedyVertex_apply_sigma σ z k).trans (greedyVec_sigma z σ k).symm

/-- Negation bridge between `greedyVertex σ z` and `_root_.greedyVec (fun S ↦ -z S) σ`. -/
theorem neg_ofLp_greedyVertex_eq_greedyVec_neg {V : Type*} [DecidableEq V] {n : ℕ}
    (σ : Fin n ≃ V) (z : Finset V → ℝ) :
    -(greedyVertex σ z).ofLp = greedyVec (fun S ↦ -z S) σ := by
  ext v
  obtain ⟨k, rfl⟩ := σ.surjective v
  change -(greedyVertex σ z (σ k)) = greedyVec (fun S ↦ -z S) σ (σ k)
  rw [greedyVertex_apply_sigma, greedyVec_sigma]
  ring

/-- The greedy vector of the zero set function is `0`. -/
@[simp]
theorem greedyVertex_zero {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    greedyVertex σ (0 : Finset V → ℝ) = 0 := by
  ext v
  simp [greedyVertex_apply]

/-- The greedy vector of any constant set function is `0`. -/
@[simp]
theorem greedyVertex_const {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (c : ℝ) :
    greedyVertex σ (fun _ : Finset V ↦ c) = 0 := by
  ext v
  simp [greedyVertex_apply]

/-- Additivity of `greedyVertex σ` in the set function `z`. -/
@[simp]
theorem greedyVertex_add {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z₁ z₂ : Finset V → ℝ) :
    greedyVertex σ (z₁ + z₂) = greedyVertex σ z₁ + greedyVertex σ z₂ := by
  ext v
  simp only [PiLp.add_apply, greedyVertex_apply, Pi.add_apply]
  ring

/-- Negation equivariance of `greedyVertex σ` in the set function `z`. -/
@[simp]
theorem greedyVertex_neg {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ) :
    greedyVertex σ (-z) = -greedyVertex σ z := by
  ext v
  simp only [PiLp.neg_apply, greedyVertex_apply, Pi.neg_apply]
  ring

/-- Subtraction equivariance of `greedyVertex σ` in the set function `z`. -/
@[simp]
theorem greedyVertex_sub {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z₁ z₂ : Finset V → ℝ) :
    greedyVertex σ (z₁ - z₂) = greedyVertex σ z₁ - greedyVertex σ z₂ := by
  ext v
  simp only [PiLp.sub_apply, greedyVertex_apply, Pi.sub_apply]
  ring

/-- Scalar-multiplication equivariance of `greedyVertex σ` in the set function `z`. -/
@[simp]
theorem greedyVertex_smul {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (c : ℝ) (z : Finset V → ℝ) :
    greedyVertex σ (c • z) = c • greedyVertex σ z := by
  ext v
  simp only [PiLp.smul_apply, smul_eq_mul, greedyVertex_apply, Pi.smul_apply]
  ring

/-- Shifting a set function by an additive constant leaves `greedyVertex σ z` unchanged. -/
theorem greedyVertex_sub_const {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (z : Finset V → ℝ) (c : ℝ) :
    greedyVertex σ (fun S ↦ z S - c) = greedyVertex σ z := by
  ext v
  simp only [greedyVertex_apply]
  ring

/-- Prefix telescoping for `greedyVertex σ z` without normalization:
`∑ e ∈ chainPrefix σ k, greedyVertex σ z e = z (chainPrefix σ k) - z ∅`. -/
theorem sum_chainPrefix_greedyVertex_eq_sub {V : Type*} {n : ℕ} (σ : Fin n ≃ V)
    (z : Finset V → ℝ) (k : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ k, greedyVertex σ z e = z (chainPrefix σ k) - z ∅ := by
  classical
  have hcongr : ∑ e ∈ chainPrefix σ k, greedyVertex σ z e =
      ∑ e ∈ chainPrefix σ k, greedyVec z σ e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact congrFun (ofLp_greedyVertex_eq_greedyVec σ z) e
  rw [hcongr, sum_greedyVec_chainPrefix]

/-- Prefix telescoping for `greedyVertex σ z` when `z ∅ = 0`:
`∑ e ∈ chainPrefix σ k, greedyVertex σ z e = z (chainPrefix σ k)`. -/
theorem sum_chainPrefix_greedyVertex {V : Type*} {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (k : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ k, greedyVertex σ z e = z (chainPrefix σ k) := by
  rw [sum_chainPrefix_greedyVertex_eq_sub, h0, sub_zero]

/-- Total coordinate sum of `greedyVertex σ z` equals `z Finset.univ - z ∅`. -/
theorem sum_univ_greedyVertex_eq_sub {V : Type*} [Fintype V] {n : ℕ} (σ : Fin n ≃ V)
    (z : Finset V → ℝ) :
    ∑ e : V, greedyVertex σ z e = z Finset.univ - z ∅ := by
  rw [← chainPrefix_last σ, sum_chainPrefix_greedyVertex_eq_sub]

/-- Total coordinate sum of `greedyVertex σ z` equals `z Finset.univ` when `z ∅ = 0`. -/
theorem sum_univ_greedyVertex {V : Type*} [Fintype V] {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ}
    (h0 : z ∅ = 0) :
    ∑ e : V, greedyVertex σ z e = z Finset.univ := by
  rw [sum_univ_greedyVertex_eq_sub, h0, sub_zero]

end GreedyVertex

/-! ### 2. Feasibility, nonemptiness, polytopality, and `ConvexBody` bundling -/

section Feasibility

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Greedy feasibility**: for any normalized supermodular set function `z : Finset V → ℝ`
(`z ∅ = 0`, `IsSupermodular z`), every greedy vector `greedyVertex σ z` lies in
`basePolyhedron z`. -/
theorem greedyVertex_mem_basePolyhedron {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    greedyVertex σ z ∈ basePolyhedron z := by
  rw [mem_basePolyhedron_iff_neg_mem_submodular_basePolyhedron,
    neg_ofLp_greedyVertex_eq_greedyVec_neg]
  exact _root_.greedyVec_mem_basePolyhedron (by simp [h0]) hz.neg σ

/-- The base polyhedron `basePolyhedron z` of a normalized supermodular set function is nonempty. -/
theorem nonempty_basePolyhedron {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    (basePolyhedron z).Nonempty :=
  ⟨greedyVertex (Fintype.equivFin V).symm z, greedyVertex_mem_basePolyhedron _ h0 hz⟩

/-- The base polyhedron `basePolyhedron z` of a normalized supermodular set function is a convex
polytope. -/
theorem isPolytope_basePolyhedron {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    Convex.IsPolytope (basePolyhedron z) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨nonempty_basePolyhedron h0 hz, isCompact_basePolyhedron z,
      isConvexPolyhedron_basePolyhedron z⟩).2

/-- The base polyhedron `basePolyhedron z` of a normalized supermodular set function bundled as a
`ConvexBody (EuclideanSpace ℝ V)`. -/
@[expose] def basePolyhedronBody {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    ConvexBody (EuclideanSpace ℝ V) where
  carrier := basePolyhedron z
  convex' := convex_basePolyhedron z
  isCompact' := isCompact_basePolyhedron z
  nonempty' := nonempty_basePolyhedron h0 hz

/-- Definitional unfolding of the carrier of
`PaperLib.GeneralizedPermutahedron.basePolyhedronBody`. -/
theorem basePolyhedronBody_def {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    (basePolyhedronBody h0 hz).carrier = basePolyhedron z := rfl

/-- Underlying set of `basePolyhedronBody h0 hz`. -/
@[simp, norm_cast]
theorem coe_basePolyhedronBody {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    (basePolyhedronBody h0 hz : Set (EuclideanSpace ℝ V)) = basePolyhedron z := rfl

/-- Membership characterization for `basePolyhedronBody h0 hz`. -/
@[simp, grind =]
theorem mem_basePolyhedronBody_iff {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z)
    {v : EuclideanSpace ℝ V} :
    v ∈ basePolyhedronBody h0 hz ↔ v ∈ basePolyhedron z := Iff.rfl

end Feasibility

/-! ### 3. Ray pairing, Weyl-chamber LP optimality, support function, and subset minima -/

section Optimality

variable {V : Type*} [Fintype V]

/-- Inner product of any repaired ray generator `braidRayGen σ k` with an arbitrary vector `v`
equals the negated prefix sum over `chainPrefix σ ⟨k.val + 1, _⟩`. -/
theorem inner_braidRayGen_eq_neg_sum_chainPrefix {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1))
    (v : EuclideanSpace ℝ V) :
    ⟪braidRayGen σ k, v⟫ =
      -∑ e ∈ chainPrefix σ ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩, v e := by
  rw [braidRayGen_eq_neg_indicatorVec, inner_neg_left, inner_indicatorVec_left]

/-- **Ray pairing**: for `z ∅ = 0`, pairing the repaired ray generator `braidRayGen σ k` with the
greedy vector `greedyVertex σ z` yields `-z (chainPrefix σ ⟨k.val + 1, _⟩)`. -/
theorem inner_braidRayGen_greedyVertex {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (k : Fin (n - 1)) :
    ⟪braidRayGen σ k, greedyVertex σ z⟫ =
      -z (chainPrefix σ ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) := by
  rw [inner_braidRayGen_eq_neg_sum_chainPrefix, sum_chainPrefix_greedyVertex σ h0]

/-- Telescoping inner-product expansion along an ordering `σ : Fin (m + 1) ≃ V`:
`⟪y, v⟫ = -∑ k, (y (σ k.succ) - y (σ k.castSucc)) * ∑ e ∈ chainPrefix σ k.castSucc.succ, v e +
y (σ (Fin.last m)) * ∑ e, v e`. -/
theorem inner_eq_neg_sum_chainPrefix {m : ℕ} (σ : Fin (m + 1) ≃ V) (y v : EuclideanSpace ℝ V) :
    ⟪y, v⟫ =
      -(∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) *
        ∑ e ∈ chainPrefix σ k.castSucc.succ, v e) +
      y (σ (Fin.last m)) * ∑ e : V, v e := by
  conv_lhs => rw [eq_sum_braidRayGen_add_smul_allOnes σ y]
  rw [inner_add_left, sum_inner, real_inner_smul_left, inner_allOnes_left]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, inner_braidRayGen_eq_neg_sum_chainPrefix σ k v, mul_neg]
  rfl

/-- Explicit telescoping formula for `⟪y, greedyVertex σ z⟫` when `z ∅ = 0` and
`σ : Fin (m + 1) ≃ V`. -/
theorem inner_greedyVertex_eq {m : ℕ} (σ : Fin (m + 1) ≃ V) {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (y : EuclideanSpace ℝ V) :
    ⟪y, greedyVertex σ z⟫ =
      -(∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) * z (chainPrefix σ k.castSucc.succ)) +
      y (σ (Fin.last m)) * z Finset.univ := by
  rw [inner_eq_neg_sum_chainPrefix σ y (greedyVertex σ z), sum_univ_greedyVertex σ h0]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_chainPrefix_greedyVertex σ h0]

/-- **Weyl-chamber LP optimality**: for any set function `z` with `z ∅ = 0`, any direction
`y ∈ weylChamber σ`, and any point `v ∈ basePolyhedron z`, `⟪y, v⟫ ≤ ⟪y, greedyVertex σ z⟫`. -/
theorem inner_le_inner_greedyVertex_of_mem_weylChamber {n : ℕ} {σ : Fin n ≃ V} {z : Finset V → ℝ}
    (h0 : z ∅ = 0) {y : EuclideanSpace ℝ V} (hy : y ∈ weylChamber σ) {v : EuclideanSpace ℝ V}
    (hv : v ∈ basePolyhedron z) :
    ⟪y, v⟫ ≤ ⟪y, greedyVertex σ z⟫ := by
  cases n with
  | zero =>
    have hV : IsEmpty V := σ.symm.isEmpty
    simp [PiLp.inner_apply]
  | succ m =>
    rw [inner_eq_neg_sum_chainPrefix σ y v, inner_greedyVertex_eq σ h0 y,
      (mem_basePolyhedron_iff.mp hv).1]
    refine add_le_add (neg_le_neg (Finset.sum_le_sum fun k _ ↦ ?_)) le_rfl
    exact mul_le_mul_of_nonneg_left ((mem_basePolyhedron_iff.mp hv).2 _)
      (sub_nonneg.mpr ((mem_weylChamber_iff.mp hy) (Fin.castSucc_le_succ k)))

end Optimality

section OptimalitySupermodular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For normalized supermodular `z`, every closed Weyl chamber `weylChamber σ` is contained in the
normal cone of `basePolyhedron z` at `{greedyVertex σ z}`. -/
theorem weylChamber_subset_normalCone_greedyVertex {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    weylChamber σ ⊆ Convex.normalCone (basePolyhedron z) {greedyVertex σ z} := by
  intro y hy
  rw [Convex.mem_normalCone_iff_forall
    (Set.singleton_subset_iff.mpr (greedyVertex_mem_basePolyhedron σ h0 hz))]
  rintro _ rfl v hv
  rw [real_inner_comm y v, real_inner_comm y (greedyVertex σ z)]
  exact inner_le_inner_greedyVertex_of_mem_weylChamber h0 hy hv

/-- Every normalized supermodular set function `z : Finset V → ℝ` defines a generalized
permutahedron `basePolyhedron z`. -/
theorem isGeneralizedPermutahedron_basePolyhedron {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) :
    IsGeneralizedPermutahedron (basePolyhedron z) :=
  ⟨isPolytope_basePolyhedron h0 hz, nonempty_basePolyhedron h0 hz, fun σ ↦
    ⟨greedyVertex σ z, greedyVertex_mem_basePolyhedron σ h0 hz,
      weylChamber_subset_normalCone_greedyVertex σ h0 hz⟩⟩

/-- For normalized supermodular `z` and `y ∈ weylChamber σ`, `⟪y, greedyVertex σ z⟫` is the
greatest value of `v ↦ ⟪y, v⟫` on `basePolyhedron z`. -/
theorem isGreatest_inner_basePolyhedron_of_mem_weylChamber {n : ℕ} {σ : Fin n ≃ V}
    {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) {y : EuclideanSpace ℝ V}
    (hy : y ∈ weylChamber σ) :
    IsGreatest ((fun v : EuclideanSpace ℝ V ↦ ⟪y, v⟫) '' basePolyhedron z)
      ⟪y, greedyVertex σ z⟫ :=
  ⟨⟨greedyVertex σ z, greedyVertex_mem_basePolyhedron σ h0 hz, rfl⟩, by
    rintro _ ⟨v, hv, rfl⟩
    exact inner_le_inner_greedyVertex_of_mem_weylChamber h0 hy hv⟩

/-- Support-function evaluation of `basePolyhedronBody h0 hz` on any closed Weyl chamber
`weylChamber σ`: `(basePolyhedronBody h0 hz).innerSupportFun y = ⟪y, greedyVertex σ z⟫`. -/
theorem innerSupportFun_basePolyhedron_of_mem_weylChamber {n : ℕ} {σ : Fin n ≃ V}
    {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) {y : EuclideanSpace ℝ V}
    (hy : y ∈ weylChamber σ) :
    (basePolyhedronBody h0 hz).innerSupportFun y = ⟪y, greedyVertex σ z⟫ :=
  (basePolyhedronBody h0 hz).innerSupportFun_eq_inner_of_mem_normalCone
    (weylChamber_subset_normalCone_greedyVertex σ h0 hz hy) rfl

/-- Explicit telescoping formula for `(basePolyhedronBody h0 hz).innerSupportFun y` when
`y ∈ weylChamber σ` (`σ : Fin (m + 1) ≃ V`). -/
theorem innerSupportFun_basePolyhedron_eq_of_mem_weylChamber {m : ℕ} {σ : Fin (m + 1) ≃ V}
    {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) {y : EuclideanSpace ℝ V}
    (hy : y ∈ weylChamber σ) :
    (basePolyhedronBody h0 hz).innerSupportFun y =
      -(∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) * z (chainPrefix σ k.castSucc.succ)) +
      y (σ (Fin.last m)) * z Finset.univ := by
  rw [innerSupportFun_basePolyhedron_of_mem_weylChamber h0 hz hy, inner_greedyVertex_eq σ h0 y]

/-- Every subset-sum inequality defining `basePolyhedron z` is tight for normalized supermodular
`z`: `z S` is the least value of `v ↦ ∑ e ∈ S, v e` over `basePolyhedron z`. -/
theorem isLeast_sum_basePolyhedron {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z)
    (S : Finset V) :
    IsLeast ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) '' basePolyhedron z) (z S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hk, hpref⟩ := exists_equiv_chainPrefix_eq S
    refine ⟨greedyVertex σ z, greedyVertex_mem_basePolyhedron σ h0 hz, ?_⟩
    dsimp only
    rw [← hpref, sum_chainPrefix_greedyVertex σ h0]
  · rintro _ ⟨v, hv, rfl⟩
    exact (mem_basePolyhedron_iff.mp hv).2 S

end OptimalitySupermodular

/-! ### 4. Extreme points and convex-hull reconstruction -/

section ExtremePoints

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every Fujishige–Tomizawa greedy vector `greedyVertex σ z` is an extreme point of
`basePolyhedron z` when `z` is normalized and supermodular. -/
theorem greedyVertex_mem_extremePoints {n : ℕ} (σ : Fin n ≃ V) {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    greedyVertex σ z ∈ (basePolyhedron z).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨greedyVertex_mem_basePolyhedron σ h0 hz, ?_⟩
  intro a ha b hb hseg
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hseg
  have hpref (k : Fin (n + 1)) :
      ∑ e ∈ chainPrefix σ k, a e = z (chainPrefix σ k) := by
    have hw : ∑ e ∈ chainPrefix σ k, greedyVertex σ z e = z (chainPrefix σ k) :=
      sum_chainPrefix_greedyVertex σ h0 k
    have ha_ge : z (chainPrefix σ k) ≤ ∑ e ∈ chainPrefix σ k, a e :=
      (mem_basePolyhedron_iff.mp ha).2 _
    have hb_ge : z (chainPrefix σ k) ≤ ∑ e ∈ chainPrefix σ k, b e :=
      (mem_basePolyhedron_iff.mp hb).2 _
    have hlin : ∑ e ∈ chainPrefix σ k, greedyVertex σ z e =
        t₁ * ∑ e ∈ chainPrefix σ k, a e + t₂ * ∑ e ∈ chainPrefix σ k, b e := by
      rw [← hcomb]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hmul_b : t₂ * z (chainPrefix σ k) ≤ t₂ * ∑ e ∈ chainPrefix σ k, b e :=
      mul_le_mul_of_nonneg_left hb_ge ht₂.le
    by_contra hne
    have hlt : z (chainPrefix σ k) < ∑ e ∈ chainPrefix σ k, a e :=
      lt_of_le_of_ne ha_ge (Ne.symm hne)
    have hmul_a : t₁ * z (chainPrefix σ k) < t₁ * ∑ e ∈ chainPrefix σ k, a e :=
      mul_lt_mul_of_pos_left hlt ht₁
    have htot : t₁ * z (chainPrefix σ k) + t₂ * z (chainPrefix σ k) = z (chainPrefix σ k) := by
      rw [← add_mul, hsum, one_mul]
    linarith
  ext v
  obtain ⟨k, rfl⟩ := σ.surjective v
  have hsucc := hpref k.succ
  have hcast := hpref k.castSucc
  conv_lhs at hsucc => rw [chainPrefix_succ]
  rw [Finset.sum_insert (notMem_chainPrefix_castSucc σ k), hcast] at hsucc
  rw [greedyVertex_apply_sigma]
  linarith

/-- **Convex-hull reconstruction**: for any normalized supermodular set function `z : Finset V → ℝ`,
`basePolyhedron z` equals the convex hull of its greedy vectors `greedyVertex σ z`. -/
theorem basePolyhedron_eq_convexHull_greedyVertex {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) :
    basePolyhedron z =
      convexHull ℝ (Set.range fun σ : Fin (Fintype.card V) ≃ V ↦ greedyVertex σ z) := by
  classical
  let Q : Set (EuclideanSpace ℝ V) :=
    convexHull ℝ (Set.range fun σ : Fin (Fintype.card V) ≃ V ↦ greedyVertex σ z)
  have hQpoly : Convex.IsPolytope Q := by
    refine ⟨Finset.univ.image (fun σ : Fin (Fintype.card V) ≃ V ↦ greedyVertex σ z), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hQsub : Q ⊆ basePolyhedron z :=
    convexHull_min (by rintro _ ⟨σ, rfl⟩; exact greedyVertex_mem_basePolyhedron σ h0 hz)
      (convex_basePolyhedron z)
  have hQne : Q.Nonempty :=
    ⟨greedyVertex (Fintype.equivFin V).symm z,
      subset_convexHull ℝ _ ⟨(Fintype.equivFin V).symm, rfl⟩⟩
  let KQ : ConvexBody (EuclideanSpace ℝ V) :=
    { carrier := Q
      convex' := hQpoly.convex
      isCompact' := hQpoly.isCompact
      nonempty' := hQne }
  let KG : ConvexBody (EuclideanSpace ℝ V) := basePolyhedronBody h0 hz
  have hle : KG ≤ KQ := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    let y : EuclideanSpace ℝ V := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).symm f
    have hf : f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) y := by
      simp [y]
    rw [hf, ← KG.innerSupportFun_eq_supportFun_toDual y,
      ← KQ.innerSupportFun_eq_supportFun_toDual y]
    obtain ⟨σ, hσ⟩ := exists_equiv_monotone (fun e : V ↦ y e)
    have hy : y ∈ weylChamber σ := hσ
    rw [innerSupportFun_basePolyhedron_of_mem_weylChamber h0 hz hy, real_inner_comm]
    exact KQ.inner_le_innerSupportFun y (subset_convexHull ℝ _ ⟨σ, rfl⟩)
  exact Subset.antisymm hle hQsub

/-- **Extreme-point characterization**: for normalized supermodular `z`, the extreme points of
`basePolyhedron z` are precisely the Fujishige–Tomizawa greedy vectors `greedyVertex σ z`. -/
theorem mem_extremePoints_basePolyhedron_iff {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) {v : EuclideanSpace ℝ V} :
    v ∈ (basePolyhedron z).extremePoints ℝ ↔
      ∃ σ : Fin (Fintype.card V) ≃ V, v = greedyVertex σ z := by
  refine ⟨fun hv ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ greedyVertex_mem_extremePoints σ h0 hz⟩
  rw [basePolyhedron_eq_convexHull_greedyVertex h0 hz] at hv
  obtain ⟨σ, hσ⟩ := extremePoints_convexHull_subset hv
  exact ⟨σ, hσ.symm⟩

/-- Set-equality form of `mem_extremePoints_basePolyhedron_iff`. -/
theorem extremePoints_basePolyhedron_eq_range_greedyVertex {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) :
    (basePolyhedron z).extremePoints ℝ =
      Set.range fun σ : Fin (Fintype.card V) ≃ V ↦ greedyVertex σ z := by
  ext v
  simp only [mem_extremePoints_basePolyhedron_iff h0 hz, Set.mem_range, eq_comm]

end ExtremePoints

/-! ### 5. Support-function chamber linearity and converse greedy criterion -/

section ChamberLinearityAndConverse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Chamber-wise additivity**: on every closed Weyl chamber `weylChamber σ`, the support
function of `basePolyhedronBody h0 hz` is additive. -/
theorem innerSupportFun_basePolyhedron_add_of_mem_weylChamber {n : ℕ} {σ : Fin n ≃ V}
    {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z) {y₁ y₂ : EuclideanSpace ℝ V}
    (hy₁ : y₁ ∈ weylChamber σ) (hy₂ : y₂ ∈ weylChamber σ) :
    (basePolyhedronBody h0 hz).innerSupportFun (y₁ + y₂) =
      (basePolyhedronBody h0 hz).innerSupportFun y₁ +
        (basePolyhedronBody h0 hz).innerSupportFun y₂ :=
  (basePolyhedronBody h0 hz).innerSupportFun_add_of_mem_normalCone
    (Set.singleton_nonempty (greedyVertex σ z))
    (weylChamber_subset_normalCone_greedyVertex σ h0 hz hy₁)
    (weylChamber_subset_normalCone_greedyVertex σ h0 hz hy₂)

/-- Evaluating the support function of `basePolyhedronBody h0 hz` at `-indicatorVec S` recovers
`-z S` for every subset `S : Finset V`. -/
theorem innerSupportFun_basePolyhedron_neg_indicatorVec {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) (S : Finset V) :
    (basePolyhedronBody h0 hz).innerSupportFun (-indicatorVec S) = -z S := by
  obtain ⟨σ, hk, hpref⟩ := exists_equiv_chainPrefix_eq S
  have hy : -indicatorVec S ∈ weylChamber σ := by
    rw [← hpref]
    exact neg_indicatorVec_chainPrefix_mem_weylChamber σ ⟨S.card, hk⟩
  rw [innerSupportFun_basePolyhedron_of_mem_weylChamber h0 hz hy, inner_neg_left,
    inner_indicatorVec_left, ← hpref, sum_chainPrefix_greedyVertex σ h0]

/-- **Converse greedy criterion**: if a normalized set function `z : Finset V → ℝ` (`z ∅ = 0`)
satisfies `greedyVertex σ z ∈ basePolyhedron z` for every enumeration
`σ : Fin (Fintype.card V) ≃ V`, then `z` is supermodular. -/
theorem isSupermodular_of_forall_greedyVertex_mem {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hmem : ∀ σ : Fin (Fintype.card V) ≃ V, greedyVertex σ z ∈ basePolyhedron z) :
    IsSupermodular z := by
  intro S T
  obtain ⟨σ, hkI, hkU, hI, hU⟩ :=
    exists_equiv_chainPrefix_pair_eq
      (Finset.inter_subset_left.trans Finset.subset_union_left : S ∩ T ⊆ S ∪ T)
  have hw := mem_basePolyhedron_iff.mp (hmem σ)
  have hS : z S ≤ ∑ e ∈ S, greedyVertex σ z e := hw.2 S
  have hT : z T ≤ ∑ e ∈ T, greedyVertex σ z e := hw.2 T
  have hmod : (∑ e ∈ S, greedyVertex σ z e) + (∑ e ∈ T, greedyVertex σ z e) =
      (∑ e ∈ S ∪ T, greedyVertex σ z e) + (∑ e ∈ S ∩ T, greedyVertex σ z e) :=
    (Finset.sum_union_inter (f := fun e ↦ greedyVertex σ z e)).symm
  have hSU : ∑ e ∈ S ∪ T, greedyVertex σ z e = z (S ∪ T) := by
    rw [← hU, sum_chainPrefix_greedyVertex σ h0]
  have hSI : ∑ e ∈ S ∩ T, greedyVertex σ z e = z (S ∩ T) := by
    rw [← hI, sum_chainPrefix_greedyVertex σ h0]
  change z S + z T ≤ z (S ∪ T) + z (S ∩ T)
  linarith

/-- Equivalence characterization: a normalized set function `z : Finset V → ℝ` (`z ∅ = 0`) is
supermodular if and only if `greedyVertex σ z ∈ basePolyhedron z` for every enumeration
`σ : Fin (Fintype.card V) ≃ V`. -/
theorem isSupermodular_iff_forall_greedyVertex_mem {z : Finset V → ℝ} (h0 : z ∅ = 0) :
    IsSupermodular z ↔
      ∀ σ : Fin (Fintype.card V) ≃ V, greedyVertex σ z ∈ basePolyhedron z :=
  ⟨fun hz σ ↦ greedyVertex_mem_basePolyhedron σ h0 hz,
    isSupermodular_of_forall_greedyVertex_mem h0⟩

end ChamberLinearityAndConverse

end PaperLib.GeneralizedPermutahedron
