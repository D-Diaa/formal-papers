module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Base Norm Spaces, Abstract State Spaces, and Markov Operators

This module develops the theory of abstract state spaces (base-norm ordered Banach spaces) and
Markov operators and projections acting on them. Canonical strong abstract state space instances on
`ℝ`, `PiLp 1`, and `MeasureTheory.Lp ℝ 1 μ` live in
`PaperLib.Analysis.Normed.BaseNormSpace.Instances`.

Given a real normed partially ordered space `X` and a continuous linear functional `f : X →L[ℝ] ℝ`,
the *base state set* is `baseStateSet f = {x : X | 0 ≤ x ∧ f x = 1}` and its symmetric convex
hull is `baseUnitBall f = convexHull ℝ (baseStateSet f ∪ -baseStateSet f)`. The pair `(X, f)` is
an *abstract state space* (`IsAbstractStateSpace f`) when `{x | 0 ≤ x}` is norm-closed,
`f x = ‖x‖` on `{x | 0 ≤ x}`, and `Metric.ball 0 1 ⊆ baseUnitBall f ⊆ Metric.closedBall 0 1`; it
is a *strong abstract state space* (`IsStrongAbstractStateSpace f`) when moreover
`baseUnitBall f = Metric.closedBall 0 1`.

## Main definitions

- `PaperLib.BaseNormSpace.baseStateSet`, `PaperLib.BaseNormSpace.baseUnitBall`: base state set
  $\mathcal{K}$ and base unit ball $U = \mathrm{conv}(\mathcal{K} \cup (-\mathcal{K}))$.
- `PaperLib.BaseNormSpace.IsAbstractStateSpace`,
  `PaperLib.BaseNormSpace.IsStrongAbstractStateSpace`: canonical typeclasses parametrizing abstract
  state spaces and strong abstract state spaces by the base functional `f : X →L[ℝ] ℝ`.
- `PaperLib.BaseNormSpace.IsMarkovOp`, `PaperLib.BaseNormSpace.IsMarkovProjection`: Markov
  operators and Markov projections.

## Main results

- `PaperLib.BaseNormSpace.baseUnitBall_eq_sub_nonneg`,
  `PaperLib.BaseNormSpace.exists_sub_nonneg_norm_add_lt`,
  `PaperLib.BaseNormSpace.isGeneratingCone`, `PaperLib.BaseNormSpace.hasALNorm`,
  `PaperLib.BaseNormSpace.isNormalCone`, `PaperLib.BaseNormSpace.opNorm_baseFunctional_eq_one`,
  `PaperLib.BaseNormSpace.norm_eq_sInf_baseUnitBall`,
  `PaperLib.BaseNormSpace.opNorm_eq_sSup_baseStateSet`: geometric, order, norm, and operator-norm
  calculus.
- `PaperLib.BaseNormSpace.isMarkovOp_iff_comp_eq`,
  `PaperLib.BaseNormSpace.IsMarkovOp.opNorm_eq_one`,
  `PaperLib.BaseNormSpace.isMarkovProjection_smulRight`,
  `PaperLib.BaseNormSpace.integral_nonneg_of_isAbstractStateSpace`: Markov operator
  characterizations, unit operator norm, rank-one projections `f.smulRight y₀`, and Bochner
  integral preservation.

## References

- E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer, 1971,
  DOI `10.1007/978-3-642-65009-3`.
- A. J. Ellis, *The Duality of Partially Ordered Normed Linear Spaces*, J. London Math. Soc.
  s1-39 (1964), 730–744, DOI `10.1112/jlms/s1-39.1.730`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., GTM 233, Springer, 2016,
  DOI `10.1007/978-3-319-31557-7`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 1981,
  DOI `10.1007/0-387-32792-4`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace PaperLib.BaseNormSpace

/-! ### Base State Set, Base Unit Ball, and Abstract State Spaces -/

section CoreDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]

/-- The base state set `{x : X | 0 ≤ x ∧ f x = 1}` associated with a continuous linear functional
`f : X →L[ℝ] ℝ`. -/
@[expose] def baseStateSet (f : X →L[ℝ] ℝ) : Set X :=
  {x : X | 0 ≤ x ∧ f x = 1}

/-- Equational unfolding of `baseStateSet`. -/
theorem baseStateSet_def (f : X →L[ℝ] ℝ) :
    baseStateSet f = {x : X | 0 ≤ x ∧ f x = 1} := rfl

/-- Membership characterization for `baseStateSet`. -/
@[simp, grind =]
theorem mem_baseStateSet_iff {f : X →L[ℝ] ℝ} {x : X} :
    x ∈ baseStateSet f ↔ 0 ≤ x ∧ f x = 1 := Iff.rfl

/-- The symmetric convex hull `convexHull ℝ (baseStateSet f ∪ -baseStateSet f)` generating the
base-norm unit ball. -/
@[expose] def baseUnitBall (f : X →L[ℝ] ℝ) : Set X :=
  convexHull ℝ (baseStateSet f ∪ -baseStateSet f)

/-- Equational unfolding of `baseUnitBall`. -/
theorem baseUnitBall_def (f : X →L[ℝ] ℝ) :
    baseUnitBall f = convexHull ℝ (baseStateSet f ∪ -baseStateSet f) := rfl

/-- Convexity of the base unit ball `baseUnitBall f`. -/
theorem convex_baseUnitBall (f : X →L[ℝ] ℝ) : Convex ℝ (baseUnitBall f) :=
  convex_convexHull ℝ _

/-- Convexity of the base state set `baseStateSet f`. -/
theorem convex_baseStateSet [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (f : X →L[ℝ] ℝ) :
    Convex ℝ (baseStateSet f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

end CoreDefs

/-- An *abstract state space* (base-norm ordered Banach space property) consists of a real normed
partially ordered space `X` and a continuous linear functional `f : X →L[ℝ] ℝ` whose positive cone
is norm-closed, where `f x = ‖x‖` on `{x : X | 0 ≤ x}`, and where `baseUnitBall f` lies between
the open and closed unit balls of `X`. -/
class IsAbstractStateSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (f : X →L[ℝ] ℝ) : Prop where
  /-- The positive cone `{x : X | 0 ≤ x}` is norm-closed. -/
  isClosed_nonneg : IsClosed {x : X | 0 ≤ x}
  /-- The base functional agrees with the norm on the positive cone. -/
  apply_eq_norm_of_nonneg : ∀ ⦃x : X⦄, 0 ≤ x → f x = ‖x‖
  /-- The open unit ball is contained in `baseUnitBall f`. -/
  ball_subset_baseUnitBall : ball (0 : X) 1 ⊆ baseUnitBall f
  /-- `baseUnitBall f` is contained in the closed unit ball. -/
  baseUnitBall_subset_closedBall : baseUnitBall f ⊆ closedBall (0 : X) 1

/-- Logical equivalence unfolding `IsAbstractStateSpace`. -/
theorem isAbstractStateSpace_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (f : X →L[ℝ] ℝ) :
    IsAbstractStateSpace f ↔
      IsClosed {x : X | 0 ≤ x} ∧
      (∀ ⦃x : X⦄, 0 ≤ x → f x = ‖x‖) ∧
      ball (0 : X) 1 ⊆ baseUnitBall f ∧
      baseUnitBall f ⊆ closedBall (0 : X) 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A *strong abstract state space* is an abstract state space whose base unit ball
`baseUnitBall f` coincides with the closed unit ball `Metric.closedBall 0 1` (radial compactness).
-/
class IsStrongAbstractStateSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (f : X →L[ℝ] ℝ) : Prop extends IsAbstractStateSpace f where
  /-- The closed unit ball is contained in `baseUnitBall f`. -/
  closedBall_subset_baseUnitBall : closedBall (0 : X) 1 ⊆ baseUnitBall f

/-- Logical equivalence unfolding `IsStrongAbstractStateSpace`. -/
theorem isStrongAbstractStateSpace_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (f : X →L[ℝ] ℝ) :
    IsStrongAbstractStateSpace f ↔
      IsAbstractStateSpace f ∧ closedBall (0 : X) 1 ⊆ baseUnitBall f :=
  ⟨fun h ↦ ⟨h.toIsAbstractStateSpace, h.closedBall_subset_baseUnitBall⟩,
    fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-! ### Geometric, Order, and Norm Properties of Abstract State Spaces -/

private lemma mem_baseUnitBall_of_sub_nonneg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] [PosSMulMono ℝ X] {f : X →L[ℝ] ℝ}
    (hf_eq : ∀ ⦃w : X⦄, 0 ≤ w → f w = ‖w‖) {y z : X} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : f y + f z = 1) : y - z ∈ baseUnitBall f := by
  have hfy : 0 ≤ f y := hf_eq hy ▸ norm_nonneg y
  have hfz : 0 ≤ f z := hf_eq hz ▸ norm_nonneg z
  rcases hfy.eq_or_lt with hfy0 | hfypos
  · have hy0 : y = 0 := by rw [← norm_eq_zero, ← hf_eq hy, ← hfy0]
    have hfz1 : f z = 1 := by linarith
    have hzK : -z ∈ -baseStateSet f := Set.neg_mem_neg.mpr ⟨hz, hfz1⟩
    rw [hy0, zero_sub]
    exact subset_convexHull ℝ _ (Or.inr hzK)
  · rcases hfz.eq_or_lt with hfz0 | hfzpos
    · have hz0 : z = 0 := by rw [← norm_eq_zero, ← hf_eq hz, ← hfz0]
      have hfy1 : f y = 1 := by linarith
      rw [hz0, sub_zero]
      exact subset_convexHull ℝ _ (Or.inl ⟨hy, hfy1⟩)
    · let u : X := (f y)⁻¹ • y
      let v : X := (f z)⁻¹ • z
      have huK : u ∈ baseStateSet f :=
        ⟨smul_nonneg (inv_nonneg.mpr hfy) hy,
          by simp only [u, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hfypos.ne'⟩
      have hvK : -v ∈ -baseStateSet f := Set.neg_mem_neg.mpr
        ⟨smul_nonneg (inv_nonneg.mpr hfz) hz,
          by simp only [v, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hfzpos.ne'⟩
      have heq : f y • u + f z • (-v) = y - z := by
        dsimp only [u, v]
        rw [smul_neg, smul_smul, mul_inv_cancel₀ hfypos.ne', one_smul,
          smul_smul, mul_inv_cancel₀ hfzpos.ne', one_smul, sub_eq_add_neg]
      rw [← heq]
      exact convex_baseUnitBall f (subset_convexHull ℝ _ (Or.inl huK))
        (subset_convexHull ℝ _ (Or.inr hvK)) hfy hfz hsum

section AbstractStateSpaceAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]

/-- Norm-closedness of the positive cone `{x : X | 0 ≤ x}` in an abstract state space. -/
theorem isClosed_nonneg (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] : IsClosed {x : X | 0 ≤ x} :=
  IsAbstractStateSpace.isClosed_nonneg (f := f)

/-- Every ordered abstract state space carries `OrderClosedTopology X`. -/
theorem orderClosedTopology (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] [IsOrderedAddMonoid X] :
    OrderClosedTopology X :=
  orderClosedTopology_iff_isClosed_nonneg.mpr (isClosed_nonneg f)

/-- On an abstract state space, `f x = ‖x‖` for every `0 ≤ x`. -/
theorem apply_eq_norm_of_nonneg {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {x : X} (hx : 0 ≤ x) :
    f x = ‖x‖ :=
  IsAbstractStateSpace.apply_eq_norm_of_nonneg hx

/-- On an abstract state space, `‖x‖ = f x` for every `0 ≤ x`. -/
theorem norm_eq_apply_of_nonneg {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {x : X} (hx : 0 ≤ x) :
    ‖x‖ = f x :=
  (apply_eq_norm_of_nonneg hx).symm

/-- Nonnegativity of `f x` for `0 ≤ x` in an abstract state space. -/
theorem apply_nonneg_of_nonneg {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {x : X} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rw [apply_eq_norm_of_nonneg hx]
  exact norm_nonneg x

/-- Strict positivity of `f` on the positive cone: `0 ≤ x` and `f x = 0` imply `x = 0`. -/
theorem eq_zero_of_nonneg_of_apply_eq_zero {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {x : X}
    (hx : 0 ≤ x) (hfx : f x = 0) : x = 0 := by
  rw [apply_eq_norm_of_nonneg hx, norm_eq_zero] at hfx
  exact hfx

/-- Inclusion of the open unit ball `Metric.ball 0 1` in `baseUnitBall f`. -/
theorem ball_subset_baseUnitBall {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] :
    ball (0 : X) 1 ⊆ baseUnitBall f :=
  IsAbstractStateSpace.ball_subset_baseUnitBall

/-- Inclusion of `baseUnitBall f` in the closed unit ball `Metric.closedBall 0 1`. -/
theorem baseUnitBall_subset_closedBall {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] :
    baseUnitBall f ⊆ closedBall (0 : X) 1 :=
  IsAbstractStateSpace.baseUnitBall_subset_closedBall

/-- Zero belongs to `baseUnitBall f` in every abstract state space. -/
theorem zero_mem_baseUnitBall {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] : (0 : X) ∈ baseUnitBall f :=
  ball_subset_baseUnitBall (mem_ball_self zero_lt_one)

/-- Every abstract state space has a nonempty base state set. -/
theorem nonempty_baseStateSet {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] :
    (baseStateSet f).Nonempty := by
  by_contra hK
  rw [not_nonempty_iff_eq_empty] at hK
  have h0 := zero_mem_baseUnitBall (f := f)
  rw [baseUnitBall_def, hK, neg_empty, union_empty, convexHull_empty] at h0
  exact notMem_empty _ h0

/-- Every abstract state space is nontrivial. -/
theorem nontrivial (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] : Nontrivial X := by
  obtain ⟨u, hu⟩ := nonempty_baseStateSet (f := f)
  refine ⟨⟨u, 0, fun h ↦ ?_⟩⟩
  have h1 : f u = 1 := hu.2
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Every element of `baseStateSet f` has norm `1`. -/
theorem norm_eq_one_of_mem_baseStateSet {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {u : X}
    (hu : u ∈ baseStateSet f) : ‖u‖ = 1 := by
  rw [norm_eq_apply_of_nonneg (f := f) hu.1, hu.2]

/-- Every element of `baseUnitBall f` has norm at most `1`. -/
theorem norm_le_one_of_mem_baseUnitBall {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {x : X}
    (hx : x ∈ baseUnitBall f) : ‖x‖ ≤ 1 := by
  have hx' := baseUnitBall_subset_closedBall hx
  rwa [mem_closedBall_zero_iff] at hx'

/-- Closedness of the base state set `baseStateSet f`. -/
theorem isClosed_baseStateSet (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] :
    IsClosed (baseStateSet f) := by
  have heq : baseStateSet f = {x : X | 0 ≤ x} ∩ f ⁻¹' ({1} : Set ℝ) := rfl
  rw [heq]
  exact (isClosed_nonneg f).inter (isClosed_singleton.preimage f.continuous)

/-- Characterization of the base unit ball as normalized differences of positive elements:
`baseUnitBall f = {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ f y + f z = 1 ∧ x = y - z}`. -/
theorem baseUnitBall_eq_sub_nonneg {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    baseUnitBall f =
      {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ f y + f z = 1 ∧ x = y - z} := by
  let S : Set X := {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ f y + f z = 1 ∧ x = y - z}
  have hS_conv : Convex ℝ S := by
    rintro x₁ ⟨y₁, z₁, hy₁, hz₁, hf₁, rfl⟩ x₂ ⟨y₂, z₂, hy₂, hz₂, hf₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, a • z₁ + b • z₂,
      add_nonneg (smul_nonneg ha hy₁) (smul_nonneg hb hy₂),
      add_nonneg (smul_nonneg ha hz₁) (smul_nonneg hb hz₂), ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      calc a * f y₁ + b * f y₂ + (a * f z₁ + b * f z₂)
          = a * (f y₁ + f z₁) + b * (f y₂ + f z₂) := by ring
        _ = 1 := by rw [hf₁, hf₂]; linarith
    · rw [smul_sub, smul_sub]
      abel
  have hsub1 : baseStateSet f ∪ -baseStateSet f ⊆ S := by
    rintro x (hx | hx)
    · exact ⟨x, 0, hx.1, le_rfl, by rw [map_zero, add_zero, hx.2], (sub_zero x).symm⟩
    · rw [Set.mem_neg] at hx
      exact ⟨0, -x, le_rfl, hx.1, by rw [map_zero, zero_add, hx.2],
        ((zero_sub (-x)).trans (neg_neg x)).symm⟩
  refine Subset.antisymm (convexHull_min hsub1 hS_conv) ?_
  rintro x ⟨y, z, hy, hz, hfyz, rfl⟩
  exact mem_baseUnitBall_of_sub_nonneg (fun w hw ↦ apply_eq_norm_of_nonneg (f := f) hw) hy hz hfyz

/-- Symmetry of `baseUnitBall f`: `-x ∈ baseUnitBall f ↔ x ∈ baseUnitBall f`. -/
@[simp]
theorem neg_mem_baseUnitBall_iff {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {x : X} :
    -x ∈ baseUnitBall f ↔ x ∈ baseUnitBall f := by
  have hmem (u : X) (hu : u ∈ baseUnitBall f) : -u ∈ baseUnitBall f := by
    rw [baseUnitBall_eq_sub_nonneg] at hu ⊢
    obtain ⟨y, z, hy, hz, hsum, rfl⟩ := hu
    exact ⟨z, y, hz, hy, add_comm (f y) (f z) ▸ hsum, neg_sub y z⟩
  exact ⟨fun h ↦ neg_neg x ▸ hmem (-x) h, hmem x⟩

/-- Approximate optimal positive decomposition: for every `x : X` and `ε > 0`, `x = y - z` with
`0 ≤ y`, `0 ≤ z`, and `‖y‖ + ‖z‖ < ‖x‖ + ε`. -/
theorem exists_sub_nonneg_norm_add_lt (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z ∧ ‖y‖ + ‖z‖ < ‖x‖ + ε := by
  let t : ℝ := ‖x‖ + ε / 2
  have ht : 0 < t := by positivity [norm_nonneg x]
  have hxt : ‖x‖ < t := by dsimp [t]; linarith
  have hball : t⁻¹ • x ∈ ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_lt_iff₀ ht, mul_one]
    exact hxt
  have hmem := ball_subset_baseUnitBall (f := f) hball
  rw [baseUnitBall_eq_sub_nonneg] at hmem
  obtain ⟨y₀, z₀, hy₀, hz₀, hf0, heq0⟩ := hmem
  refine ⟨t • y₀, t • z₀, smul_nonneg ht.le hy₀, smul_nonneg ht.le hz₀, ?_, ?_⟩
  · rw [← smul_sub, ← heq0, smul_inv_smul₀ ht.ne']
  · rw [norm_eq_apply_of_nonneg (f := f) (smul_nonneg ht.le hy₀),
      norm_eq_apply_of_nonneg (f := f) (smul_nonneg ht.le hz₀), map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← mul_add, hf0, mul_one]
    dsimp [t]
    linarith

/-- Every abstract state space has a generating positive cone (`X = X_+ - X_+`). -/
theorem isGeneratingCone (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] : IsGeneratingCone X :=
  fun x ↦ let ⟨y, z, hy, hz, hxy, _⟩ := exists_sub_nonneg_norm_add_lt f x zero_lt_one
    ⟨y, z, hy, hz, hxy⟩

/-- Every abstract state space carries an abstract `L`-norm: `‖x + y‖ = ‖x‖ + ‖y‖` for
`0 ≤ x, y`. -/
theorem hasALNorm (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] [IsOrderedAddMonoid X] : HasALNorm X :=
  ⟨fun x y hx hy ↦ by
    rw [norm_eq_apply_of_nonneg (f := f) (add_nonneg hx hy), map_add,
      norm_eq_apply_of_nonneg (f := f) hx, norm_eq_apply_of_nonneg (f := f) hy]⟩

/-- Norm additivity on the positive cone of an abstract state space. -/
theorem norm_add_eq_of_nonneg (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] [IsOrderedAddMonoid X]
    {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x + y‖ = ‖x‖ + ‖y‖ :=
  (hasALNorm f).norm_add_eq_add hx hy

/-- Every abstract state space has a normal cone with constant `1`: `0 ≤ x ≤ y → ‖x‖ ≤ ‖y‖`. -/
theorem norm_le_norm_of_nonneg_of_le (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] {x y : X} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  have hsub : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hy : 0 ≤ y := hx.trans hxy
  rw [norm_eq_apply_of_nonneg (f := f) hx, norm_eq_apply_of_nonneg (f := f) hy,
    ← sub_nonneg, ← map_sub]
  exact apply_nonneg_of_nonneg (f := f) hsub

/-- Every ordered abstract state space carries `IsNormalCone X`. -/
theorem isNormalCone (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] [IsOrderedAddMonoid X] :
    IsNormalCone X :=
  ⟨1, zero_lt_one, fun _ _ hx hxy ↦ by
    simpa only [one_mul] using norm_le_norm_of_nonneg_of_le f hx hxy⟩

/-- The base functional `f` has operator norm `1` on an abstract state space. -/
theorem opNorm_baseFunctional_eq_one {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] : ‖f‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, z, hy, hz, rfl, hyz⟩ := exists_sub_nonneg_norm_add_lt f x hε
    rw [map_sub, ← norm_eq_apply_of_nonneg (f := f) hy, ← norm_eq_apply_of_nonneg (f := f) hz]
    exact (abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg z],
      by linarith [norm_nonneg y]⟩).trans hyz.le
  · obtain ⟨u, hu⟩ := nonempty_baseStateSet (f := f)
    have h1 := f.le_opNorm u
    rw [Real.norm_eq_abs, hu.2, abs_one, norm_eq_one_of_mem_baseStateSet hu, mul_one] at h1
    exact h1

/-- Minkowski gauge identity: on an abstract state space,
`‖x‖ = sInf {r : ℝ | 0 ≤ r ∧ x ∈ r • baseUnitBall f}` for every `x : X`. -/
theorem norm_eq_sInf_baseUnitBall (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f] (x : X) :
    ‖x‖ = sInf {r : ℝ | 0 ≤ r ∧ x ∈ r • baseUnitBall f} := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ x ∈ r • baseUnitBall f}
  have hS_ne : S.Nonempty := by
    refine ⟨‖x‖ + 1, by positivity, (‖x‖ + 1)⁻¹ • x, ?_, ?_⟩
    · refine ball_subset_baseUnitBall ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (‖x‖ + 1)⁻¹), inv_mul_lt_iff₀ (by positivity),
        mul_one]
      linarith
    · simp [(by positivity : (‖x‖ + 1 : ℝ) ≠ 0)]
  have hS_lb : ∀ r ∈ S, ‖x‖ ≤ r := by
    rintro r ⟨hr0, u, hu, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 (norm_le_one_of_mem_baseUnitBall hu)
  refine le_antisymm (le_csInf hS_ne hS_lb) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by positivity, (‖x‖ + ε)⁻¹ • x, ?_, ?_⟩
  · refine ball_subset_baseUnitBall ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (‖x‖ + ε)⁻¹), inv_mul_lt_iff₀ (by positivity),
      mul_one]
    linarith
  · simp [(by positivity : (‖x‖ + ε : ℝ) ≠ 0)]

/-- Operator norm realization on the base state set: if `‖A u‖ ≤ C` for every `u ∈ baseStateSet f`
with `0 ≤ C`, then `‖A‖ ≤ C`. -/
theorem opNorm_le_of_forall_mem_baseStateSet {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u ∈ baseStateSet f, ‖A u‖ ≤ C) :
    ‖A‖ ≤ C := by
  have hconv : Convex ℝ {z : X | ‖A z‖ ≤ C} := by
    intro x hx y hy a b ha hb hab
    change ‖A (a • x + b • y)‖ ≤ C
    rw [map_add, map_smul, map_smul]
    calc ‖a • A x + b • A y‖ ≤ ‖a • A x‖ + ‖b • A y‖ := norm_add_le _ _
      _ = a * ‖A x‖ + b * ‖A y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = C := by calc a * C + b * C = (a + b) * C := by ring
        _ = C := by rw [hab, one_mul]
  have hsubU : baseUnitBall f ⊆ {z : X | ‖A z‖ ≤ C} := by
    refine convexHull_min ?_ hconv
    rintro z (hz | hz)
    · exact hbound z hz
    · rw [Set.mem_neg] at hz
      rw [Set.mem_ofPred_eq, ← norm_neg, ← map_neg]
      exact hbound (-z) hz
  refine ContinuousLinearMap.opNorm_le_bound A hC fun x ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := ‖x‖ + ε / (C + 1)
  have hdiv : 0 < ε / (C + 1) := by positivity
  have hrpos : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg x) hdiv
  have hrx : r⁻¹ • x ∈ ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
      inv_mul_lt_iff₀ hrpos, mul_one]
    dsimp [r]
    linarith
  have hnorm_rx : ‖A (r⁻¹ • x)‖ ≤ C := hsubU (ball_subset_baseUnitBall hrx)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
    inv_mul_le_iff₀ hrpos, mul_comm] at hnorm_rx
  calc ‖A x‖ ≤ C * r := hnorm_rx
    _ = C * ‖x‖ + C * (ε / (C + 1)) := by dsimp [r]; ring
    _ ≤ C * ‖x‖ + ε := by
      gcongr
      rw [mul_div_assoc', mul_comm, div_le_iff₀ (by positivity)]
      nlinarith

/-- On an abstract state space, the operator norm of every continuous linear operator
`A : X →L[ℝ] Y` equals the supremum of `‖A u‖` over `u ∈ baseStateSet f`. -/
theorem opNorm_eq_sSup_baseStateSet {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) :
    ‖A‖ = sSup {r : ℝ | ∃ u ∈ baseStateSet f, r = ‖A u‖} := by
  let S : Set ℝ := {r : ℝ | ∃ u ∈ baseStateSet f, r = ‖A u‖}
  obtain ⟨u₀, hu₀⟩ := nonempty_baseStateSet (f := f)
  have hS_ne : S.Nonempty := ⟨‖A u₀‖, u₀, hu₀, rfl⟩
  have hS_ub : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro r ⟨u, hu, rfl⟩
    exact (A.le_opNorm u).trans_eq (by rw [norm_eq_one_of_mem_baseStateSet hu, mul_one])
  have hM0 : 0 ≤ sSup S := (norm_nonneg (A u₀)).trans (le_csSup ⟨‖A‖, hS_ub⟩ ⟨u₀, hu₀, rfl⟩)
  exact le_antisymm
    (opNorm_le_of_forall_mem_baseStateSet (f := f) hM0 fun u hu ↦
      le_csSup ⟨‖A‖, hS_ub⟩ ⟨u, hu, rfl⟩)
    (csSup_le hS_ne hS_ub)

/-- Bochner integral positivity on abstract state spaces. -/
theorem integral_nonneg_of_isAbstractStateSpace (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → X}
    (hφ : 0 ≤ᵐ[μ] φ) : 0 ≤ ∫ a, φ a ∂μ := by
  let _ : SMulPosMono ℝ X :=
    ⟨fun x hx a₁ a₂ ha ↦ by
      rw [← sub_nonneg, ← sub_smul]
      exact smul_nonneg (sub_nonneg.mpr ha) hx⟩
  let _ : IsOrderedModule ℝ X := {}
  let _ : ClosedIciTopology X :=
    ⟨fun a ↦ by
      have heq : Ici a = (fun x : X ↦ x - a) ⁻¹' {y : X | 0 ≤ y} := by
        ext x
        simp [sub_nonneg]
      rw [heq]
      exact (isClosed_nonneg f).preimage (continuous_sub_right a)⟩
  exact MeasureTheory.integral_nonneg_of_ae hφ

/-- Strong-abstract-state-space exact unit ball equality
`baseUnitBall f = Metric.closedBall 0 1`. -/
theorem baseUnitBall_eq_closedBall (f : X →L[ℝ] ℝ) [IsStrongAbstractStateSpace f] :
    baseUnitBall f = closedBall (0 : X) 1 :=
  Subset.antisymm baseUnitBall_subset_closedBall
    IsStrongAbstractStateSpace.closedBall_subset_baseUnitBall

/-- On a strong abstract state space, every element `x : X` admits an exact norm-additive positive
decomposition `x = y - z` with `0 ≤ y`, `0 ≤ z`, and `‖y‖ + ‖z‖ = ‖x‖`. -/
theorem exists_sub_nonneg_norm_add_eq (f : X →L[ℝ] ℝ) [IsStrongAbstractStateSpace f]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (x : X) :
    ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z ∧ ‖y‖ + ‖z‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, 0, le_rfl, le_rfl, by simp [hx], by simp [hx]⟩
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ‖x‖⁻¹ • x ∈ baseUnitBall f := by
      rw [baseUnitBall_eq_closedBall f, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    rw [baseUnitBall_eq_sub_nonneg] at hmem
    obtain ⟨y₀, z₀, hy₀, hz₀, hf0, heq0⟩ := hmem
    refine ⟨‖x‖ • y₀, ‖x‖ • z₀, smul_nonneg hnorm_pos.le hy₀, smul_nonneg hnorm_pos.le hz₀,
      ?_, ?_⟩
    · rw [← smul_sub, ← heq0, smul_inv_smul₀ hnorm_pos.ne']
    · rw [norm_eq_apply_of_nonneg (f := f) (smul_nonneg hnorm_pos.le hy₀),
        norm_eq_apply_of_nonneg (f := f) (smul_nonneg hnorm_pos.le hz₀),
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add, hf0, mul_one]

end AbstractStateSpaceAPI

/-! ### Markov Operators and Markov Projections -/

section MarkovOperators

/-- A continuous linear operator `T : X →L[ℝ] X` on an ordered real normed space with base
functional `f : X →L[ℝ] ℝ` is a *Markov operator* if it is positive and maps `baseStateSet f`
into itself. -/
@[expose] def IsMarkovOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (T : X →L[ℝ] X) : Prop :=
  IsPositiveLinearMap T ∧ MapsTo T (baseStateSet f) (baseStateSet f)

/-- Equational unfolding of `IsMarkovOp`. -/
theorem isMarkovOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (T : X →L[ℝ] X) :
    IsMarkovOp f T = (IsPositiveLinearMap T ∧ MapsTo T (baseStateSet f) (baseStateSet f)) := rfl

/-- Logical equivalence unfolding `IsMarkovOp`. -/
theorem isMarkovOp_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (T : X →L[ℝ] X) :
    IsMarkovOp f T ↔ IsPositiveLinearMap T ∧ MapsTo T (baseStateSet f) (baseStateSet f) :=
  Iff.rfl

/-- A *Markov projection* is an idempotent Markov operator (`IsMarkovOp f P ∧ P * P = P`). -/
@[expose] def IsMarkovProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (P : X →L[ℝ] X) : Prop :=
  IsMarkovOp f P ∧ P * P = P

/-- Equational unfolding of `IsMarkovProjection`. -/
theorem isMarkovProjection_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (P : X →L[ℝ] X) :
    IsMarkovProjection f P = (IsMarkovOp f P ∧ P * P = P) := rfl

/-- Logical equivalence unfolding `IsMarkovProjection`. -/
theorem isMarkovProjection_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (f : X →L[ℝ] ℝ) (P : X →L[ℝ] X) :
    IsMarkovProjection f P ↔ IsMarkovOp f P ∧ P * P = P := Iff.rfl

section MarkovBasicAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
  {f : X →L[ℝ] ℝ}

/-- Every Markov operator is a positive linear map. -/
theorem IsMarkovOp.isPositiveLinearMap {T : X →L[ℝ] X} (hT : IsMarkovOp f T) :
    IsPositiveLinearMap T := hT.1

/-- Every Markov operator maps `baseStateSet f` into itself. -/
theorem IsMarkovOp.mapsTo {T : X →L[ℝ] X} (hT : IsMarkovOp f T) :
    MapsTo T (baseStateSet f) (baseStateSet f) := hT.2

/-- A Markov operator preserves nonnegativity. -/
theorem IsMarkovOp.apply_nonneg {T : X →L[ℝ] X} (hT : IsMarkovOp f T) {x : X} (hx : 0 ≤ x) :
    0 ≤ T x := hT.1 hx

/-- A Markov operator maps states in `baseStateSet f` into `baseStateSet f`. -/
theorem IsMarkovOp.apply_mem_baseStateSet {T : X →L[ℝ] X} (hT : IsMarkovOp f T) {u : X}
    (hu : u ∈ baseStateSet f) : T u ∈ baseStateSet f := hT.2 hu

/-- Composition of Markov operators is a Markov operator. -/
theorem IsMarkovOp.comp {S T : X →L[ℝ] X} (hS : IsMarkovOp f S) (hT : IsMarkovOp f T) :
    IsMarkovOp f (S.comp T) :=
  ⟨hS.isPositiveLinearMap.comp (fun _ ↦ rfl) hT.isPositiveLinearMap, hS.mapsTo.comp hT.mapsTo⟩

/-- Product of Markov operators is a Markov operator. -/
theorem IsMarkovOp.mul {S T : X →L[ℝ] X} (hS : IsMarkovOp f S) (hT : IsMarkovOp f T) :
    IsMarkovOp f (S * T) :=
  hS.comp hT

/-- Natural-number powers of a Markov operator are Markov operators. -/
theorem IsMarkovOp.pow {T : X →L[ℝ] X} (hT : IsMarkovOp f T) : ∀ n : ℕ, IsMarkovOp f (T ^ n)
  | 0 => ⟨fun _ hx ↦ hx, fun _ hu ↦ hu⟩
  | n + 1 => by rw [pow_succ]; exact (hT.pow n).mul hT

/-- The identity operator `ContinuousLinearMap.id ℝ X` is Markov. -/
@[simp]
theorem isMarkovOp_id (f : X →L[ℝ] ℝ) : IsMarkovOp f (ContinuousLinearMap.id ℝ X) :=
  ⟨fun _ hx ↦ hx, fun _ hu ↦ hu⟩

/-- The identity operator `1 : X →L[ℝ] X` is Markov. -/
@[simp]
theorem isMarkovOp_one (f : X →L[ℝ] ℝ) : IsMarkovOp f (1 : X →L[ℝ] X) :=
  isMarkovOp_id f

/-- Underlying Markov operator witness of a Markov projection. -/
theorem IsMarkovProjection.isMarkovOp {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) :
    IsMarkovOp f P := hP.1

/-- Idempotence `P * P = P` of a Markov projection. -/
theorem IsMarkovProjection.mul_self {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) :
    P * P = P := hP.2

/-- Composition idempotence `P.comp P = P` of a Markov projection. -/
theorem IsMarkovProjection.comp_self {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) :
    P.comp P = P := hP.2

/-- Pointwise idempotence `P (P x) = P x` of a Markov projection. -/
theorem IsMarkovProjection.apply_apply {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) (x : X) :
    P (P x) = P x :=
  DFunLike.congr_fun hP.2 x

/-- The identity operator `ContinuousLinearMap.id ℝ X` is a Markov projection. -/
@[simp]
theorem isMarkovProjection_id (f : X →L[ℝ] ℝ) :
    IsMarkovProjection f (ContinuousLinearMap.id ℝ X) :=
  ⟨isMarkovOp_id f, ContinuousLinearMap.comp_id _⟩

/-- The identity operator `1 : X →L[ℝ] X` is a Markov projection. -/
@[simp]
theorem isMarkovProjection_one (f : X →L[ℝ] ℝ) :
    IsMarkovProjection f (1 : X →L[ℝ] X) :=
  isMarkovProjection_id f

end MarkovBasicAPI

section MarkovBasicAssAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]

/-- Every Markov operator is monotone on an ordered normed space. -/
theorem IsMarkovOp.monotone [IsOrderedAddMonoid X] {f : X →L[ℝ] ℝ} {T : X →L[ℝ] X}
    (hT : IsMarkovOp f T) : Monotone T :=
  hT.isPositiveLinearMap.monotone

/-- Every Markov operator on an abstract state space has operator norm `1`. -/
theorem IsMarkovOp.opNorm_eq_one {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {T : X →L[ℝ] X}
    (hT : IsMarkovOp f T) : ‖T‖ = 1 := by
  rw [opNorm_eq_sSup_baseStateSet (f := f)]
  have hset : {r : ℝ | ∃ u ∈ baseStateSet f, r = ‖T u‖} = {1} := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rw [mem_singleton_iff, norm_eq_one_of_mem_baseStateSet (hT.apply_mem_baseStateSet hu)]
    · intro hr
      rw [mem_singleton_iff.mp hr]
      obtain ⟨u₀, hu₀⟩ := nonempty_baseStateSet (f := f)
      exact ⟨u₀, hu₀, (norm_eq_one_of_mem_baseStateSet (hT.apply_mem_baseStateSet hu₀)).symm⟩
  rw [hset, csSup_singleton]

/-- Every Markov operator on an abstract state space is contractive: `‖T x‖ ≤ ‖x‖`. -/
theorem IsMarkovOp.norm_apply_le {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f] {T : X →L[ℝ] X}
    (hT : IsMarkovOp f T) (x : X) : ‖T x‖ ≤ ‖x‖ := by
  simpa only [hT.opNorm_eq_one, one_mul] using T.le_opNorm x

/-- On an abstract state space, every Markov projection `P` satisfies `‖1 - P‖ ≤ 2`. -/
theorem IsMarkovProjection.opNorm_one_sub_le {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]
    {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) : ‖1 - P‖ ≤ 2 := by
  have h1 : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖P‖ = 1 := hP.isMarkovOp.opNorm_eq_one
  calc ‖1 - P‖ ≤ ‖(1 : X →L[ℝ] X)‖ + ‖P‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2.le
    _ = 2 := by norm_num

end MarkovBasicAssAPI

section MarkovAssAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]

/-- Equivalence characterization of Markov operators via adjoint preservation of `f`:
`IsMarkovOp f T ↔ IsPositiveLinearMap T ∧ f.comp T = f`. -/
theorem isMarkovOp_iff_comp_eq (T : X →L[ℝ] X) :
    IsMarkovOp f T ↔ IsPositiveLinearMap T ∧ f.comp T = f := by
  refine ⟨fun hT ↦ ⟨hT.1, ContinuousLinearMap.ext fun x ↦ ?_⟩,
    fun ⟨hpos, hcomp⟩ ↦ ⟨hpos, fun u hu ↦ ⟨hpos hu.1, ?_⟩⟩⟩
  · have hpos_fn : ∀ z : X, 0 ≤ z → f (T z) = f z := fun z hz ↦ by
      rcases (apply_nonneg_of_nonneg (f := f) hz).eq_or_lt with hf0 | hfpos
      · have hz0 : z = 0 := eq_zero_of_nonneg_of_apply_eq_zero (f := f) hz hf0.symm
        simp [hz0]
      · let u : X := (f z)⁻¹ • z
        have hu : u ∈ baseStateSet f :=
          ⟨smul_nonneg (inv_nonneg.mpr hfpos.le) hz,
            by simp only [u, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hfpos.ne'⟩
        have hTu := (hT.apply_mem_baseStateSet hu).2
        simp only [u, map_smul, smul_eq_mul] at hTu
        exact ((inv_mul_eq_one₀ hfpos.ne').mp hTu).symm
    obtain ⟨y, z, hy, hz, rfl⟩ := isGeneratingCone f x
    simp [map_sub, hpos_fn y hy, hpos_fn z hz]
  · simpa using (DFunLike.congr_fun hcomp u).trans hu.2

/-- Every Markov operator preserves the base functional: `f.comp T = f`. -/
theorem IsMarkovOp.comp_baseFunctional {T : X →L[ℝ] X} (hT : IsMarkovOp f T) :
    f.comp T = f :=
  ((isMarkovOp_iff_comp_eq T).mp hT).2

/-- Pointwise base-functional preservation `f (T x) = f x` for a Markov operator `T`. -/
theorem IsMarkovOp.apply_baseFunctional {T : X →L[ℝ] X} (hT : IsMarkovOp f T) (x : X) :
    f (T x) = f x :=
  DFunLike.congr_fun hT.comp_baseFunctional x

/-- A rank-one operator `f.smulRight y₀` with `y₀ ∈ baseStateSet f` is a Markov projection. -/
theorem isMarkovProjection_smulRight {y₀ : X} (hy₀ : y₀ ∈ baseStateSet f) :
    IsMarkovProjection f (f.smulRight y₀) := by
  refine ⟨(isMarkovOp_iff_comp_eq (f.smulRight y₀)).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact smul_nonneg (apply_nonneg_of_nonneg (f := f) hx) hy₀.1
  · ext x
    simp [hy₀.2]
  · ext x
    simp [ContinuousLinearMap.mul_def, hy₀.2]

end MarkovAssAPI

section MarkovIntegralAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- Bochner set-integral positivity on abstract state spaces. -/
theorem setIntegral_apply_nonneg (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} (hS : MeasurableSet S)
    {G : α → X →L[ℝ] X} (hpos : ∀ a ∈ S, IsPositiveLinearMap (G a)) {x : X} (hx : 0 ≤ x) :
    0 ≤ ∫ a in S, G a x ∂μ := by
  refine integral_nonneg_of_isAbstractStateSpace f ?_
  filter_upwards [ae_restrict_mem hS] with a ha
  exact hpos a ha hx

/-- Interval-integral positivity on abstract state spaces for `a ≤ b`. -/
theorem intervalIntegral_apply_nonneg (f : X →L[ℝ] ℝ) [IsAbstractStateSpace f]
    {a b : ℝ} (hab : a ≤ b) {G : ℝ → X →L[ℝ] X}
    (hpos : ∀ t ∈ Ioc a b, IsPositiveLinearMap (G t)) {x : X} (hx : 0 ≤ x) :
    0 ≤ ∫ t in a..b, G t x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_apply_nonneg f measurableSet_Ioc hpos hx

end MarkovIntegralAPI

section MarkovExtraAPI

/-- On an ordered real normed space, `LinearMap.ker ((f.smulRight y₀ : X →L[ℝ] X) : X →ₗ[ℝ] X) =
LinearMap.ker (f : X →ₗ[ℝ] ℝ)` for any `y₀ ∈ baseStateSet f`. -/
theorem ker_smulRight_eq_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {f : X →L[ℝ] ℝ} {y₀ : X} (hy₀ : y₀ ∈ baseStateSet f) :
    LinearMap.ker ((f.smulRight y₀ : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      LinearMap.ker (f : X →ₗ[ℝ] ℝ) := by
  have hy_ne : y₀ ≠ 0 := by
    intro h0
    have h1 := hy₀.2
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  ext x
  simp [smul_eq_zero, hy_ne]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {f : X →L[ℝ] ℝ}

/-- Applying a continuous linear functional `f` commutes with Bochner integration. -/
theorem apply_integral_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → X} (hφ : Integrable φ μ) :
    f (∫ a, φ a ∂μ) = ∫ a, f (φ a) ∂μ :=
  (f.integral_comp_comm hφ).symm

/-- Applying a continuous linear functional `f` commutes with Bochner set integration. -/
theorem apply_setIntegral_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {φ : α → X} (hφ : IntegrableOn φ S μ) :
    f (∫ a in S, φ a ∂μ) = ∫ a in S, f (φ a) ∂μ :=
  (f.integral_comp_comm hφ).symm

/-- Applying a continuous linear functional `f` commutes with Bochner interval integration. -/
theorem apply_intervalIntegral_eq {a b : ℝ} {φ : ℝ → X}
    (hφ : IntervalIntegrable φ volume a b) :
    f (∫ t in a..b, φ t) = ∫ t in a..b, f (φ t) :=
  (f.intervalIntegral_comp_comm hφ).symm

end MarkovExtraAPI

end MarkovOperators

end PaperLib.BaseNormSpace

