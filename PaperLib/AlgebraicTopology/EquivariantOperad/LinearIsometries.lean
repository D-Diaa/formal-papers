module

public import PaperLib.AlgebraicTopology.EquivariantOperad.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Equivariant Linear Isometries Operads

This module constructs the finite-support linear isometries topological symmetric operad
`LinearIsometriesOperad.topOperad α` on the pre-Hilbert space `H := (ℕ × α) →₀ ℝ` equipped with
the genuine `Finset`-inner-product metric `dist u v := Real.sqrt (innerSum (u - v) (u - v))`
(verified via Cauchy–Schwarz on `Finset`), its equivariant enrichment
`LinearIsometriesOperad.topGOperad G α` for any `G`-action on `α`, explicit `ℕ`-coordinate shift
homotopies `shiftRightHomotopy` (`U_t : id ≃ shiftRight`) and `oddShiftHomotopy`
(`V_t : id ≃ oddShift`), which are eventually constant at both `t = 0` and `t = 1` on finitely
supported vectors and commute with `G` and `Γ`, the trigonometric contraction
`cos(πt/2) (oddShift ∘ f) + sin(πt/2) (evenShift ∘ f₀)` establishing contractibility of every
nonempty `Γ`-fixed-point space `(Op α I)^Γ`, and the two canonical `N_∞`-operads:

- `CategoryTheory.NInftyOperad.linearIsometries G` (`α = G` with left translation), a complete
  `N_∞`-operad whose nonempty fixed-point spaces are precisely all graph subgroups
  `Γ ∩ ({1} × Σ_I) = {1}` (constructed via an explicit `H`-equivariant embedding
  `I × ℕ × G ↪ ℕ × G`);
- `CategoryTheory.NInftyOperad.trivialLinearIsometries G` (`α = PUnit.{u + 1}` with trivial
  `G`-action), a minimal `E_∞` `N_∞`-operad whose nonempty fixed-point spaces are precisely the
  subgroups `Γ ≤ G × {1}`.

## Main declarations

- `CategoryTheory.LinearIsometriesOperad.innerSum`,
  `CategoryTheory.LinearIsometriesOperad.finsuppMetricSpace`,
  `CategoryTheory.LinearIsometriesOperad.instMetricSpaceNatProdFinsuppReal`: finite-support
  inner product, Cauchy–Schwarz inequality, and genuine `MetricSpace` on `(ℕ × α) →₀ ℝ`.
- `CategoryTheory.LinearIsometriesOperad.Op`, `CategoryTheory.LinearIsometriesOperad.topOperad`,
  `CategoryTheory.LinearIsometriesOperad.isFreeSymmetric_topOperad`,
  `CategoryTheory.LinearIsometriesOperad.topGOperad`: the linear isometries topological symmetric
  and `G`-equivariant operads, jointly continuous composition, and `Σ`-freeness for `[Nonempty α]`.
- `CategoryTheory.LinearIsometriesOperad.shiftRightHomotopy`,
  `CategoryTheory.LinearIsometriesOperad.oddShiftHomotopy`,
  `CategoryTheory.LinearIsometriesOperad.contractibleSpace_fixedPoints_of_nonempty`,
  `CategoryTheory.LinearIsometriesOperad.instContractibleSpaceOp`: `ℕ`-shift homotopies and
  contractibility of `Op α I` and of every nonempty fixed-point space `(Op α I)^Γ`.
- `CategoryTheory.NInftyOperad.linearIsometries`,
  `CategoryTheory.NInftyOperad.trivialLinearIsometries`,
  `CategoryTheory.NInftyOperad.nonempty_fixedPoints_linearIsometries_iff`,
  `CategoryTheory.NInftyOperad.nonempty_fixedPoints_trivialLinearIsometries_iff`,
  `CategoryTheory.NInftyOperad.not_isWeakEquivalence_trivial_to_linearIsometries`: the complete
  and trivial linear isometries `N_∞`-operads with their exact transfer-subgroup characterizations
  and separation witness.

## Source correspondence

- Standard construction of the linear isometries operad and equivariant complete/trivial
  `N_∞`-operads following J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in
  Math. 271 (1972), and A. J. Blumberg and M. A. Hill, *Operadic multiplications in equivariant
  spectra, norms, and transfers*, Adv. Math. 285 (2015), Section 3.
-/

@[expose] public section

namespace CategoryTheory

open PaperLib.CategoryTheory

universe u

namespace LinearIsometriesOperad

section InnerProductAndMetric

/-- Finite-support real inner product `∑ k ∈ u.support ∩ v.support, u k * v k` on `ι →₀ ℝ`. -/
noncomputable def innerSum {ι : Type*} (u v : ι →₀ ℝ) : ℝ :=
  u.sum fun k a ↦ a * v k

/-- Definitional unfolding of `LinearIsometriesOperad.innerSum`. -/
lemma innerSum_def {ι : Type*} (u v : ι →₀ ℝ) :
    innerSum u v = u.sum fun k a ↦ a * v k := rfl

/-- Explicit `Finset.inter` formula for `innerSum u v`. -/
theorem innerSum_eq_sum_inter {ι : Type*} [DecidableEq ι] (u v : ι →₀ ℝ) :
    innerSum u v = ∑ k ∈ u.support ∩ v.support, u k * v k := by
  rw [innerSum_def, Finsupp.sum]
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun k hk hnk ↦ ?_
  have hnv : v k = 0 := by
    by_contra hv
    exact hnk (Finset.mem_inter.mpr ⟨hk, Finsupp.mem_support_iff.mpr hv⟩)
  simp [hnv]

/-- Left zero law for `innerSum`. -/
@[simp, grind =] lemma innerSum_zero_left {ι : Type*} (v : ι →₀ ℝ) :
    innerSum (0 : ι →₀ ℝ) v = 0 := by
  simp [innerSum_def]

/-- Right zero law for `innerSum`. -/
@[simp, grind =] lemma innerSum_zero_right {ι : Type*} (u : ι →₀ ℝ) :
    innerSum u (0 : ι →₀ ℝ) = 0 := by
  simp [innerSum_def]

/-- Symmetry of `innerSum`. -/
theorem innerSum_comm {ι : Type*} (u v : ι →₀ ℝ) : innerSum u v = innerSum v u := by
  classical
  rw [innerSum_eq_sum_inter, innerSum_eq_sum_inter, Finset.inter_comm]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (u k) (v k)

/-- Left additivity of `innerSum`. -/
theorem innerSum_add_left {ι : Type*} (u₁ u₂ v : ι →₀ ℝ) :
    innerSum (u₁ + u₂) v = innerSum u₁ v + innerSum u₂ v := by
  classical
  simp only [innerSum_def]
  exact Finsupp.sum_add_index' (fun k ↦ zero_mul (v k)) fun k _ _ ↦ add_mul _ _ (v k)

/-- Right additivity of `innerSum`. -/
theorem innerSum_add_right {ι : Type*} (u v₁ v₂ : ι →₀ ℝ) :
    innerSum u (v₁ + v₂) = innerSum u v₁ + innerSum u v₂ := by
  rw [innerSum_comm, innerSum_add_left, innerSum_comm v₁ u, innerSum_comm v₂ u]

/-- Left negation law for `innerSum`. -/
@[simp, grind =] lemma innerSum_neg_left {ι : Type*} (u v : ι →₀ ℝ) :
    innerSum (-u) v = -innerSum u v :=
  eq_neg_of_add_eq_zero_left <| by rw [← innerSum_add_left, neg_add_cancel, innerSum_zero_left]

/-- Right negation law for `innerSum`. -/
@[simp, grind =] lemma innerSum_neg_right {ι : Type*} (u v : ι →₀ ℝ) :
    innerSum u (-v) = -innerSum u v := by
  rw [innerSum_comm, innerSum_neg_left, innerSum_comm]

/-- Left subtraction law for `innerSum`. -/
theorem innerSum_sub_left {ι : Type*} (u₁ u₂ v : ι →₀ ℝ) :
    innerSum (u₁ - u₂) v = innerSum u₁ v - innerSum u₂ v := by
  rw [sub_eq_add_neg, innerSum_add_left, innerSum_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `innerSum`. -/
theorem innerSum_sub_right {ι : Type*} (u v₁ v₂ : ι →₀ ℝ) :
    innerSum u (v₁ - v₂) = innerSum u v₁ - innerSum u v₂ := by
  rw [sub_eq_add_neg, innerSum_add_right, innerSum_neg_right, sub_eq_add_neg]

/-- Left scalar linearity of `innerSum`. -/
theorem innerSum_smul_left {ι : Type*} (c : ℝ) (u v : ι →₀ ℝ) :
    innerSum (c • u) v = c * innerSum u v := by
  rw [innerSum_def, Finsupp.sum_smul_index' (fun k ↦ zero_mul (v k)), innerSum_def,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_assoc]

/-- Right scalar linearity of `innerSum`. -/
theorem innerSum_smul_right {ι : Type*} (c : ℝ) (u v : ι →₀ ℝ) :
    innerSum u (c • v) = c * innerSum u v := by
  rw [innerSum_comm, innerSum_smul_left, innerSum_comm]

/-- Left `Finsupp.single` evaluation of `innerSum`. -/
@[simp, grind =] lemma innerSum_single_left {ι : Type*} (k : ι) (c : ℝ) (v : ι →₀ ℝ) :
    innerSum (Finsupp.single k c) v = c * v k := by
  rw [innerSum_def, Finsupp.sum_single_index (zero_mul (v k))]

/-- Right `Finsupp.single` evaluation of `innerSum`. -/
@[simp, grind =] lemma innerSum_single_right {ι : Type*} (u : ι →₀ ℝ) (k : ι) (c : ℝ) :
    innerSum u (Finsupp.single k c) = u k * c := by
  rw [innerSum_comm, innerSum_single_left, mul_comm]

/-- Left finite-sum linearity of `innerSum`. -/
theorem innerSum_sum_left {ι κ : Type*} (s : Finset κ) (f : κ → ι →₀ ℝ) (v : ι →₀ ℝ) :
    innerSum (∑ i ∈ s, f i) v = ∑ i ∈ s, innerSum (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerSum_add_left, ih]

/-- Right finite-sum linearity of `innerSum`. -/
theorem innerSum_sum_right {ι κ : Type*} (u : ι →₀ ℝ) (s : Finset κ) (f : κ → ι →₀ ℝ) :
    innerSum u (∑ i ∈ s, f i) = ∑ i ∈ s, innerSum u (f i) := by
  rw [innerSum_comm, innerSum_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ innerSum_comm (f i) u

/-- Nonnegativity of `innerSum u u`. -/
theorem innerSum_self_nonneg {ι : Type*} (u : ι →₀ ℝ) : 0 ≤ innerSum u u :=
  Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (u k)

/-- Positive-definiteness of `innerSum`: `innerSum u u = 0 ↔ u = 0`. -/
@[simp, grind =] theorem innerSum_self_eq_zero {ι : Type*} (u : ι →₀ ℝ) :
    innerSum u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun k ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hk
  have hkmem : k ∈ u.support := Finsupp.mem_support_iff.mpr hk
  have hterm : u k * u k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp h k hkmem
  exact hk (mul_self_eq_zero.mp hterm)

/-- Cauchy–Schwarz inequality for `innerSum` on `Finset`:
`(innerSum u v) ^ 2 ≤ innerSum u u * innerSum v v`. -/
theorem innerSum_sq_le {ι : Type*} (u v : ι →₀ ℝ) :
    (innerSum u v) ^ 2 ≤ innerSum u u * innerSum v v := by
  classical
  let s : Finset ι := u.support ∪ v.support
  have huv : innerSum u v = ∑ k ∈ s, u k * v k := by
    rw [innerSum_def]
    exact Finsupp.sum_of_support_subset u Finset.subset_union_left
      (fun k a ↦ a * v k) fun k _ ↦ zero_mul (v k)
  have huu : innerSum u u = ∑ k ∈ s, u k ^ 2 := by
    rw [innerSum_def]
    have h1 := Finsupp.sum_of_support_subset u (s := s) Finset.subset_union_left
      (fun k a ↦ a * u k) fun k _ ↦ zero_mul (u k)
    exact h1.trans (Finset.sum_congr rfl fun k _ ↦ (sq (u k)).symm)
  have hvv : innerSum v v = ∑ k ∈ s, v k ^ 2 := by
    rw [innerSum_def]
    have h1 := Finsupp.sum_of_support_subset v (s := s) Finset.subset_union_right
      (fun k a ↦ a * v k) fun k _ ↦ zero_mul (v k)
    exact h1.trans (Finset.sum_congr rfl fun k _ ↦ (sq (v k)).symm)
  rw [huv, huu, hvv]
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ u k) (fun k ↦ v k)

/-- Root Cauchy–Schwarz inequality for `innerSum`. -/
theorem innerSum_le_sqrt_mul_sqrt {ι : Type*} (u v : ι →₀ ℝ) :
    innerSum u v ≤ Real.sqrt (innerSum u u) * Real.sqrt (innerSum v v) := by
  rw [← Real.sqrt_mul (innerSum_self_nonneg u)]
  exact Real.le_sqrt_of_sq_le (innerSum_sq_le u v)

/-- `innerSum` is invariant under `Finsupp.mapDomain` along an injection. -/
theorem innerSum_mapDomain {ι κ : Type*} {e : ι → κ} (he : Function.Injective e)
    (u v : ι →₀ ℝ) : innerSum (u.mapDomain e) (v.mapDomain e) = innerSum u v := by
  rw [innerSum_def, Finsupp.sum_mapDomain_index (fun k ↦ zero_mul _) fun k _ _ ↦ add_mul _ _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [Finsupp.mapDomain_apply_of_injective he v k]

/-- `innerSum` vanishes on `Finsupp.mapDomain` along maps with disjoint images. -/
theorem innerSum_mapDomain_disjoint {ι₁ ι₂ κ : Type*} {e₁ : ι₁ → κ} {e₂ : ι₂ → κ}
    (hdisj : ∀ a b, e₁ a ≠ e₂ b) (u : ι₁ →₀ ℝ) (v : ι₂ →₀ ℝ) :
    innerSum (u.mapDomain e₁) (v.mapDomain e₂) = 0 := by
  rw [innerSum_def, Finsupp.sum_mapDomain_index (fun k ↦ zero_mul _) fun k _ _ ↦ add_mul _ _ _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : e₁ k ∉ Set.range e₂ := fun ⟨b, hb⟩ ↦ hdisj k b hb.symm
  dsimp only
  rw [Finsupp.mapDomain_of_notMem_range v (e₁ k) hnot, mul_zero]

/-- A linear map sending the standard basis vectors `single k 1` to an orthonormal family
preserves `innerSum` on all vectors. -/
theorem innerSum_eq_of_single {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (T : (ι₁ →₀ ℝ) →ₗ[ℝ] (ι₂ →₀ ℝ))
    (horth : ∀ k₁ k₂ : ι₁,
      innerSum (T (Finsupp.single k₁ 1)) (T (Finsupp.single k₂ 1)) = if k₁ = k₂ then 1 else 0)
    (u v : ι₁ →₀ ℝ) : innerSum (T u) (T v) = innerSum u v := by
  have hu : u = ∑ k₁ ∈ u.support, u k₁ • Finsupp.single k₁ (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single u]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hv : v = ∑ k₂ ∈ v.support, v k₂ • Finsupp.single k₂ (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hu, hv, map_sum, map_sum, innerSum_sum_left]
  simp_rw [map_smul, innerSum_smul_left, innerSum_sum_right, innerSum_smul_right, horth]
  rw [innerSum_eq_sum_inter]
  calc ∑ k₁ ∈ u.support, u k₁ * ∑ k₂ ∈ v.support, v k₂ * (if k₁ = k₂ then (1 : ℝ) else 0)
      = ∑ k₁ ∈ u.support, u k₁ * (if k₁ ∈ v.support then v k₁ else 0) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ congrArg (u k₁ * ·) ?_
        simp
    _ = ∑ k₁ ∈ u.support, (if k₁ ∈ v.support then u k₁ * v k₁ else 0) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ k ∈ u.support ∩ v.support, u k * v k := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp

private lemma l2Norm_add_le {ι : Type*} (x y : ι →₀ ℝ) :
    Real.sqrt (innerSum (x + y) (x + y)) ≤
      Real.sqrt (innerSum x x) + Real.sqrt (innerSum y y) := by
  have hnx : 0 ≤ Real.sqrt (innerSum x x) := Real.sqrt_nonneg _
  have hny : 0 ≤ Real.sqrt (innerSum y y) := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hnx hny, ?_⟩
  have hsq : innerSum (x + y) (x + y) = innerSum x x + 2 * innerSum x y + innerSum y y := by
    rw [innerSum_add_left, innerSum_add_right, innerSum_add_right, innerSum_comm y x]
    ring
  have hcs := innerSum_le_sqrt_mul_sqrt x y
  calc innerSum (x + y) (x + y)
      = innerSum x x + 2 * innerSum x y + innerSum y y := hsq
    _ ≤ Real.sqrt (innerSum x x) ^ 2 +
          2 * (Real.sqrt (innerSum x x) * Real.sqrt (innerSum y y)) +
          Real.sqrt (innerSum y y) ^ 2 := by
        rw [Real.sq_sqrt (innerSum_self_nonneg x), Real.sq_sqrt (innerSum_self_nonneg y)]
        linarith
    _ = (Real.sqrt (innerSum x x) + Real.sqrt (innerSum y y)) ^ 2 := by ring

/-- Genuine `MetricSpace` structure on `ι →₀ ℝ` induced by
`dist u v := Real.sqrt (innerSum (u - v) (u - v))`. -/
@[instance_reducible]
noncomputable def finsuppMetricSpace (ι : Type*) : MetricSpace (ι →₀ ℝ) where
  dist u v := Real.sqrt (innerSum (u - v) (u - v))
  dist_self u := by simp
  dist_comm u v := by
    congr 1
    rw [← neg_sub v u, innerSum_neg_left, innerSum_neg_right, neg_neg]
  dist_triangle u v w := by
    have hsub : u - w = (u - v) + (v - w) := by abel
    rw [hsub]
    exact l2Norm_add_le (u - v) (v - w)
  eq_of_dist_eq_zero {u v} h := by
    have h0 : Real.sqrt (innerSum (u - v) (u - v)) = 0 := h
    rw [Real.sqrt_eq_zero (innerSum_self_nonneg (u - v)), innerSum_self_eq_zero, sub_eq_zero] at h0
    exact h0

/-- Genuine `MetricSpace` on `H := (ℕ × α) →₀ ℝ` with
`dist u v = Real.sqrt (innerSum (u - v) (u - v))`. -/
@[instance_reducible]
noncomputable def instMetricSpaceNatProdFinsuppReal {α : Type u} :
    MetricSpace ((ℕ × α) →₀ ℝ) :=
  finsuppMetricSpace (ℕ × α)

scoped[EquivariantOperad] attribute [instance]
  CategoryTheory.LinearIsometriesOperad.instMetricSpaceNatProdFinsuppReal

open scoped EquivariantOperad

/-- Explicit formula for `dist` on `(ℕ × α) →₀ ℝ`. -/
lemma dist_eq {α : Type u} (u v : (ℕ × α) →₀ ℝ) :
    dist u v = Real.sqrt (innerSum (u - v) (u - v)) := rfl

private lemma dist_smul_eq {α : Type u} (c : ℝ) (u v : (ℕ × α) →₀ ℝ) :
    dist (c • u) (c • v) = |c| * dist u v := by
  rw [dist_eq, dist_eq, ← smul_sub, innerSum_smul_left, innerSum_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma dist_smul_zero_eq {α : Type u} (c : ℝ) (u : (ℕ × α) →₀ ℝ) :
    dist (c • u) 0 = |c| * dist u 0 := by
  simpa only [smul_zero] using dist_smul_eq c u 0

/-- Continuity of vector addition on `(ℕ × α) →₀ ℝ`. -/
theorem instContinuousAddNatProdFinsuppReal {α : Type u} :
    ContinuousAdd ((ℕ × α) →₀ ℝ) where
  continuous_add := Metric.continuous_iff.mpr fun (u₀, v₀) ε hε ↦ by
    refine ⟨ε / 2, half_pos hε, fun (u, v) huv ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at huv
    calc dist (u + v) (u₀ + v₀)
        = dist ((u - u₀) + (v - v₀)) 0 := by
          rw [dist_eq, dist_eq, sub_zero,
            show (u + v) - (u₀ + v₀) = (u - u₀) + (v - v₀) by abel]
      _ ≤ dist (u - u₀) 0 + dist (v - v₀) 0 := by
          simpa only [dist_eq, sub_zero] using l2Norm_add_le (u - u₀) (v - v₀)
      _ = dist u u₀ + dist v v₀ := by simp only [dist_eq, sub_zero]
      _ < ε / 2 + ε / 2 := add_lt_add huv.1 huv.2
      _ = ε := add_halves ε

scoped[EquivariantOperad] attribute [instance]
  CategoryTheory.LinearIsometriesOperad.instContinuousAddNatProdFinsuppReal

/-- Continuity of real scalar multiplication on `(ℕ × α) →₀ ℝ`. -/
theorem instContinuousSMulNatProdFinsuppReal {α : Type u} :
    ContinuousSMul ℝ ((ℕ × α) →₀ ℝ) where
  continuous_smul := Metric.continuous_iff.mpr fun (c₀, u₀) ε hε ↦ by
    let M : ℝ := |c₀| + dist u₀ 0 + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min 1 (ε / (2 * M))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun (c, u) hcu ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hcu
    have hc1 : |c - c₀| < 1 := hcu.1.trans_le (min_le_left _ _)
    have hcd : |c - c₀| < ε / (2 * M) := hcu.1.trans_le (min_le_right _ _)
    have hud : dist u u₀ < ε / (2 * M) := hcu.2.trans_le (min_le_right _ _)
    have hcabs : |c| ≤ |c₀| + 1 := by
      have := abs_add_le (c - c₀) c₀
      rw [sub_add_cancel] at this
      linarith
    have htri : dist (c • u) (c₀ • u₀) ≤ dist (c • u) (c • u₀) + dist (c • u₀) (c₀ • u₀) :=
      dist_triangle _ _ _
    have h1 : dist (c • u) (c • u₀) ≤ (|c₀| + 1) * (ε / (2 * M)) := by
      rw [dist_smul_eq]
      exact mul_le_mul hcabs hud.le dist_nonneg (by positivity)
    have h2 : dist (c • u₀) (c₀ • u₀) ≤ (ε / (2 * M)) * dist u₀ 0 := by
      rw [dist_eq, ← sub_smul, ← sub_zero ((c - c₀) • u₀), ← dist_eq, dist_smul_zero_eq]
      exact mul_le_mul_of_nonneg_right hcd.le dist_nonneg
    have hsum : (|c₀| + 1) * (ε / (2 * M)) + (ε / (2 * M)) * dist u₀ 0 = ε / 2 := by
      have hMne : M ≠ 0 := hM.ne'
      dsimp only [M] at hMne ⊢
      field_simp [hMne]
      ring
    linarith

scoped[EquivariantOperad] attribute [instance]
  CategoryTheory.LinearIsometriesOperad.instContinuousSMulNatProdFinsuppReal

end InnerProductAndMetric

open scoped EquivariantOperad

section OperadDefinition

/-- The space of `I`-ary orthogonal linear isometry tuples on `H := (ℕ × α) →₀ ℝ`, carrying the
subspace topology induced from `I × H → H` (point-open / strong operator topology). -/
abbrev Op (α : Type u) (I : Type) : Type u :=
  {f : I → (((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ)) //
    ∀ i j x y, innerSum (f i x) (f j y) =
      @ite ℝ (i = j) (Classical.propDecidable (i = j)) (innerSum x y) 0}

/-- Extensionality for operations in `LinearIsometriesOperad.Op α I`. -/
@[ext] lemma ext {α : Type u} {I : Type} {f g : Op α I} (h : ∀ i x, f.1 i x = g.1 i x) :
    f = g :=
  Subtype.ext (funext fun i ↦ LinearMap.ext fun x ↦ h i x)

/-- Topology on `Op α I` induced from pointwise evaluation `f ↦ (fun (i, x) ↦ f.1 i x)` into
the product space `I × ((ℕ × α) →₀ ℝ) → (ℕ × α) →₀ ℝ`. -/
noncomputable instance instTopologicalSpaceOp (α : Type u) (I : Type) :
    TopologicalSpace (Op α I) :=
  TopologicalSpace.induced
    (fun f (p : I × ((ℕ × α) →₀ ℝ)) ↦ f.1 p.1 p.2) inferInstance

/-- Pointwise evaluation `Op α I → (I × H → H)` is a topological inducing map. -/
theorem isInducing_eval {α : Type u} {I : Type} :
    Topology.IsInducing (fun (f : Op α I) (p : I × ((ℕ × α) →₀ ℝ)) ↦ f.1 p.1 p.2) := ⟨rfl⟩

/-- Continuity into `Op α I` is equivalent to continuity at every `(i, x) : I × H`. -/
theorem continuous_iff {α : Type u} {I : Type} {Z : Type*} [TopologicalSpace Z]
    {g : Z → Op α I} :
    Continuous g ↔ ∀ i x, Continuous (fun z ↦ (g z).1 i x) := by
  rw [isInducing_eval.continuous_iff, continuous_pi_iff]
  refine ⟨fun h i x ↦ h (i, x), fun h p ↦ h p.1 p.2⟩

/-- Pointwise evaluation `f ↦ f.1 i x` on `Op α I` is continuous. -/
@[continuity, fun_prop] theorem continuous_eval {α : Type u} {I : Type}
    (i : I) (x : (ℕ × α) →₀ ℝ) :
    Continuous (fun f : Op α I ↦ f.1 i x) :=
  continuous_iff.mp continuous_id i x

/-- Every component linear map `f.1 i` of `f : Op α I` is an `Isometry` of `H`. -/
theorem apply_isometry {α : Type u} {I : Type} (f : Op α I) (i : I) :
    Isometry (f.1 i) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, dist_eq, ← map_sub, f.2 i i (x - y) (x - y)]
    simp only [↓reduceIte]

/-- Operadic composition on `LinearIsometriesOperad.Op α`. -/
noncomputable def compOp {α : Type u} {I : Type} {J : I → Type}
    (θ : Op α I) (φ : ∀ i, Op α (J i)) : Op α (Σ i, J i) where
  val p := (θ.1 p.1).comp ((φ p.1).1 p.2)
  property := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ x y
    dsimp only [LinearMap.comp_apply]
    rw [θ.2 i₁ i₂ ((φ i₁).1 j₁ x) ((φ i₂).1 j₂ y)]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte, (φ i₁).2 j₁ j₂ x y]
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]
      · simp only [hj, Sigma.mk.inj_iff, heq_eq_eq, and_false, ↓reduceIte]
    · simp only [hi, Sigma.mk.inj_iff, false_and, ↓reduceIte]

/-- Joint continuity of operadic composition `compOp`. -/
theorem continuous_compOp {α : Type u} {I : Type} {J : I → Type} :
    Continuous (fun p : Op α I × (∀ i, Op α (J i)) ↦ compOp p.1 p.2) := by
  rw [continuous_iff]
  rintro ⟨i, j⟩ x
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, φ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hφ : ∀ᶠ p : Op α I × (∀ k, Op α (J k)) in nhds (θ₀, φ₀),
      dist ((p.2 i).1 j x) ((φ₀ i).1 j x) < ε / 2 :=
    ((continuous_eval j x).comp ((continuous_apply i).comp continuous_snd)).continuousAt.tendsto
      (Metric.ball_mem_nhds _ (half_pos hε))
  have hθ : ∀ᶠ p : Op α I × (∀ k, Op α (J k)) in nhds (θ₀, φ₀),
      dist (p.1.1 i ((φ₀ i).1 j x)) (θ₀.1 i ((φ₀ i).1 j x)) < ε / 2 :=
    ((continuous_eval i ((φ₀ i).1 j x)).comp continuous_fst).continuousAt.tendsto
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hφ, hθ] with ⟨θ, φ⟩ h1 h2
  have h1' : dist ((φ i).1 j x) ((φ₀ i).1 j x) < ε / 2 := h1
  have h2' : dist (θ.1 i ((φ₀ i).1 j x)) (θ₀.1 i ((φ₀ i).1 j x)) < ε / 2 := h2
  have hiso : dist (θ.1 i ((φ i).1 j x)) (θ.1 i ((φ₀ i).1 j x)) =
      dist ((φ i).1 j x) ((φ₀ i).1 j x) :=
    (apply_isometry θ i).dist_eq _ _
  have htri : dist (θ.1 i ((φ i).1 j x)) (θ₀.1 i ((φ₀ i).1 j x)) ≤
      dist (θ.1 i ((φ i).1 j x)) (θ.1 i ((φ₀ i).1 j x)) +
        dist (θ.1 i ((φ₀ i).1 j x)) (θ₀.1 i ((φ₀ i).1 j x)) :=
    dist_triangle _ _ _
  exact (htri.trans_lt (add_lt_add (hiso ▸ h1') h2')).trans_eq (add_halves ε)

/-- Linear isometries topological symmetric operad `topOperad α` on `H := (ℕ × α) →₀ ℝ`. -/
noncomputable def topOperad (α : Type u) : TopOperad.{u} where
  Op I _ := Op α I
  unit := ⟨fun _ ↦ LinearMap.id, fun i j x y ↦ by
    simp only [Subsingleton.elim i j, ↓reduceIte]; rfl⟩
  reindex e θ := ⟨fun i' ↦ θ.1 (e i'), fun i' j' x y ↦ by
    rw [θ.2 (e i') (e j') x y]
    by_cases hij : i' = j'
    · subst hij; simp only [↓reduceIte]
    · simp only [hij, e.injective.ne hij, ↓reduceIte]⟩
  comp := compOp
  reindex_refl := fun _ ↦ ext fun _ _ ↦ rfl
  reindex_trans := fun _ _ _ ↦ ext fun _ _ ↦ rfl
  comp_assoc := fun _ _ _ ↦ ext fun _ _ ↦ rfl
  unit_comp := fun _ ↦ ext fun _ _ ↦ rfl
  comp_unit := fun _ ↦ ext fun _ _ ↦ rfl
  reindex_comp := by intros; exact ext fun ⟨_, _⟩ _ ↦ rfl
  comp_reindex := by intros; exact ext fun ⟨_, _⟩ _ ↦ rfl
  topOp I _ := instTopologicalSpaceOp α I
  continuous_reindex e := continuous_iff.mpr fun i' x ↦ continuous_eval (e i') x
  continuous_comp := continuous_compOp

/-- Arity space `(topOperad α).Op I` equals `Op α I`. -/
lemma topOperad_op (α : Type u) (I : Type) [Finite I] :
    (topOperad α).Op I = Op α I := rfl

/-- Evaluation of `(topOperad α).unit` at `i : PUnit` is `LinearMap.id`. -/
@[simp, grind =] lemma topOperad_unit_apply (α : Type u) (i : PUnit) (x : (ℕ × α) →₀ ℝ) :
    ((topOperad α).unit : Op α PUnit).1 i x = x := rfl

/-- Evaluation of `(topOperad α).reindex e θ` at `i' : I'`. -/
@[simp, grind =] lemma topOperad_reindex_apply (α : Type u) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (topOperad α).Op I) (i' : I') (x : (ℕ × α) →₀ ℝ) :
    (((topOperad α).reindex e θ : Op α I')).1 i' x = (θ : Op α I).1 (e i') x := rfl

/-- Evaluation of `(topOperad α).comp θ φ` at `⟨i, j⟩`. -/
@[simp, grind =] lemma topOperad_comp_apply (α : Type u) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : (topOperad α).Op I)
    (φ : ∀ i, (topOperad α).Op (J i)) (i : I) (j : J i) (x : (ℕ × α) →₀ ℝ) :
    (((topOperad α).comp θ φ : Op α (Σ i, J i))).1 ⟨i, j⟩ x =
      (θ : Op α I).1 i ((φ i : Op α (J i)).1 j x) := rfl

/-- When `α` is nonempty, `LinearIsometriesOperad.topOperad α` has free symmetric actions. -/
theorem isFreeSymmetric_topOperad (α : Type u) [Nonempty α] :
    (topOperad α).IsFreeSymmetric := by
  refine ⟨fun {I} _ σ θ hσ ↦ Equiv.Perm.ext fun i ↦ ?_⟩
  by_contra hne
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let e₀ : (ℕ × α) →₀ ℝ := Finsupp.single (0, a₀) 1
  have heq : (θ : Op α I).1 (σ i) e₀ = (θ : Op α I).1 i e₀ :=
    congrArg (fun ψ : Op α I ↦ ψ.1 i e₀) hσ
  have h1 : innerSum ((θ : Op α I).1 (σ i) e₀) ((θ : Op α I).1 i e₀) = 1 := by
    rw [heq, (θ : Op α I).2 i i e₀ e₀]
    simp [e₀]
  have h0 : innerSum ((θ : Op α I).1 (σ i) e₀) ((θ : Op α I).1 i e₀) = 0 := by
    rw [(θ : Op α I).2 (σ i) i e₀ e₀]
    have hne' : σ i ≠ i := hne
    simp only [hne', ↓reduceIte]
  linarith

end OperadDefinition

section EquivariantAction

/-- Linear isometry on `H := (ℕ × α) →₀ ℝ` induced by `g : G` acting on the `α`-coordinate. -/
noncomputable def hSmul {G : Type u} [Group G] {α : Type u} [MulAction G α] (g : G) :
    ((ℕ × α) →₀ ℝ) ≃ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  Finsupp.domLCongr (Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g))

/-- `hSmul g` sends a basis vector `single (n, a) c` to `single (n, g • a) c`. -/
@[simp, grind =] lemma hSmul_single {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (g : G) (n : ℕ) (a : α) (c : ℝ) :
    hSmul g (Finsupp.single (n, a) c) = Finsupp.single (n, g • a) c := by
  rw [hSmul, Finsupp.domLCongr_single]; rfl

/-- `hSmul 1` is the identity linear equivalence. -/
@[simp, grind =] lemma hSmul_one {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (x : (ℕ × α) →₀ ℝ) : hSmul (1 : G) x = x := by
  have he : Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm (1 : G) : Equiv.Perm α) =
      Equiv.refl (ℕ × α) := by
    ext ⟨n, a⟩ <;> simp
  rw [hSmul, he, Finsupp.domLCongr_refl, LinearEquiv.refl_apply]

/-- Composition law `hSmul (g₁ * g₂) x = hSmul g₁ (hSmul g₂ x)`. -/
@[simp, grind =] lemma hSmul_mul {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (g₁ g₂ : G) (x : (ℕ × α) →₀ ℝ) : hSmul (g₁ * g₂) x = hSmul g₁ (hSmul g₂ x) := by
  have he : Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm (g₁ * g₂) : Equiv.Perm α) =
      (Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g₂ : Equiv.Perm α)).trans
        (Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g₁ : Equiv.Perm α)) := by
    ext ⟨n, a⟩
    · rfl
    · change (g₁ * g₂) • a = g₁ • (g₂ • a)
      exact mul_smul g₁ g₂ a
  rw [hSmul, he, ← Finsupp.domLCongr_trans]; rfl

/-- `hSmul g⁻¹` is inverse to `hSmul g`. -/
@[simp, grind =] lemma hSmul_inv_smul {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (g : G) (x : (ℕ × α) →₀ ℝ) : hSmul g (hSmul g⁻¹ x) = x := by
  rw [← hSmul_mul, mul_inv_cancel, hSmul_one]

/-- `hSmul g` is inverse to `hSmul g⁻¹`. -/
@[simp, grind =] lemma hSmul_smul_inv {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (g : G) (x : (ℕ × α) →₀ ℝ) : hSmul g⁻¹ (hSmul g x) = x := by
  rw [← hSmul_mul, inv_mul_cancel, hSmul_one]

/-- `hSmul g` preserves `innerSum`. -/
theorem innerSum_hSmul {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (g : G) (u v : (ℕ × α) →₀ ℝ) : innerSum (hSmul g u) (hSmul g v) = innerSum u v := by
  let e : Equiv.Perm (ℕ × α) := Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g)
  change innerSum (u.domCongr e) (v.domCongr e) = innerSum u v
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  exact innerSum_mapDomain e.injective u v

/-- `hSmul g` is an `Isometry` of `(ℕ × α) →₀ ℝ`. -/
theorem isometry_hSmul {G : Type u} [Group G] {α : Type u} [MulAction G α] (g : G) :
    Isometry (hSmul g : ((ℕ × α) →₀ ℝ) → ((ℕ × α) →₀ ℝ)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, dist_eq, ← map_sub, innerSum_hSmul]

/-- Conjugation action of `g : G` on an `I`-ary linear isometry operation `θ : Op α I`. -/
noncomputable def opSMul {G : Type u} [Group G] {α : Type u} [MulAction G α]
    {I : Type} (g : G) (θ : Op α I) : Op α I where
  val i := (hSmul g).toLinearMap.comp ((θ.1 i).comp (hSmul g⁻¹).toLinearMap)
  property i j x y := by
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [innerSum_hSmul, θ.2 i j (hSmul g⁻¹ x) (hSmul g⁻¹ y), innerSum_hSmul]

/-- Conjugation `opSMul g` commutes with operadic composition `compOp`. -/
theorem opSMul_comp {G : Type u} [Group G] {α : Type u} [MulAction G α]
    {I : Type} {J : I → Type} (g : G) (θ : Op α I) (φ : ∀ i, Op α (J i)) :
    opSMul g (compOp θ φ) = compOp (opSMul g θ) (fun i ↦ opSMul g (φ i)) := by
  refine ext fun ⟨i, j⟩ x ↦ ?_
  dsimp only [opSMul, compOp, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hSmul_smul_inv]

/-- Equivariant linear isometries `TopGOperad G` associated to a `G`-action on `α`. -/
noncomputable def topGOperad (G : Type u) [Group G] (α : Type u) [MulAction G α] :
    TopGOperad G where
  toTopOperad := topOperad α
  mulActionOp {I} _ :=
    { smul := opSMul
      one_smul := fun θ ↦ ext fun i x ↦ by
        change hSmul (1 : G) (θ.1 i (hSmul (1 : G)⁻¹ x)) = θ.1 i x
        rw [inv_one, hSmul_one, hSmul_one]
      mul_smul := fun g₁ g₂ θ ↦ ext fun i x ↦ by
        change hSmul (g₁ * g₂) (θ.1 i (hSmul (g₁ * g₂)⁻¹ x)) =
          hSmul g₁ (hSmul g₂ (θ.1 i (hSmul g₂⁻¹ (hSmul g₁⁻¹ x))))
        rw [mul_inv_rev, hSmul_mul, hSmul_mul g₂⁻¹ g₁⁻¹] }
  continuousConstSMulOp {I} _ :=
    @ContinuousConstSMul.mk G (Op α I) _ { smul := opSMul } fun g ↦
      continuous_iff.mpr fun i x ↦
        (isometry_hSmul g).continuous.comp (continuous_eval i (hSmul g⁻¹ x))
  smul_unit g := ext fun i x ↦ by
    change hSmul g (hSmul g⁻¹ x) = x
    exact hSmul_inv_smul g x
  smul_reindex g e θ := ext fun i' x ↦ rfl
  smul_comp g θ φ := opSMul_comp g θ φ

/-- Arity space `(topGOperad G α).Op I` equals `Op α I`. -/
lemma topGOperad_op (G : Type u) [Group G] (α : Type u) [MulAction G α]
    (I : Type) [Finite I] : (topGOperad G α).Op I = Op α I := rfl

/-- Evaluation of the `G`-action on `(topGOperad G α).Op I`. -/
@[simp, grind =] lemma topGOperad_smul_apply {G : Type u} [Group G] (α : Type u) [MulAction G α]
    {I : Type} [Finite I] (g : G) (θ : (topGOperad G α).Op I) (i : I) (x : (ℕ × α) →₀ ℝ) :
    ((g • θ : (topGOperad G α).Op I) : Op α I).1 i x =
      hSmul g ((θ : Op α I).1 i (hSmul g⁻¹ x)) :=
  rfl

end EquivariantAction

section ShiftHomotopies

/-- Cutoff sequence `1 / 2^(n + 1)` partitioning `[0, 1/2]` for `ℕ`-coordinate shift homotopies.
-/
noncomputable def shiftCutoff (n : ℕ) : ℝ := (1 : ℝ) / (2 : ℝ) ^ (n + 1)

private lemma shiftCutoff_pos (n : ℕ) : 0 < shiftCutoff n := by
  unfold shiftCutoff; positivity

private lemma shiftCutoff_zero : shiftCutoff 0 = 1 / 2 := by
  unfold shiftCutoff; norm_num

private lemma shiftCutoff_succ_lt (n : ℕ) : shiftCutoff (n + 1) < shiftCutoff n := by
  unfold shiftCutoff
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self (n + 1))

private lemma shiftCutoff_antitone : Antitone shiftCutoff :=
  antitone_nat_of_succ_le fun n ↦ (shiftCutoff_succ_lt n).le

/-- Rotation angle `shiftAngle n t ∈ [0, π/2]` interpolating `e_n` to `e_{φ n}` on
`[shiftCutoff (n + 1), shiftCutoff n]`. -/
noncomputable def shiftAngle (n : ℕ) (t : ℝ) : ℝ :=
  (Real.pi / 2) *
    max 0 (min 1 ((t - shiftCutoff (n + 1)) / (shiftCutoff n - shiftCutoff (n + 1))))

private lemma continuous_shiftAngle (n : ℕ) : Continuous (shiftAngle n) := by
  unfold shiftAngle
  exact continuous_const.mul (continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _))))

private lemma shiftAngle_of_le {n : ℕ} {t : ℝ} (ht : t ≤ shiftCutoff (n + 1)) :
    shiftAngle n t = 0 := by
  have hden : 0 < shiftCutoff n - shiftCutoff (n + 1) := sub_pos.mpr (shiftCutoff_succ_lt n)
  have hdiv : (t - shiftCutoff (n + 1)) / (shiftCutoff n - shiftCutoff (n + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  unfold shiftAngle
  rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv, mul_zero]

private lemma shiftAngle_of_ge {n : ℕ} {t : ℝ} (ht : shiftCutoff n ≤ t) :
    shiftAngle n t = Real.pi / 2 := by
  have hden : 0 < shiftCutoff n - shiftCutoff (n + 1) := sub_pos.mpr (shiftCutoff_succ_lt n)
  have hdiv : 1 ≤ (t - shiftCutoff (n + 1)) / (shiftCutoff n - shiftCutoff (n + 1)) :=
    (one_le_div hden).mpr (sub_le_sub_right ht _)
  unfold shiftAngle
  rw [min_eq_left hdiv, max_eq_right zero_le_one, mul_one]

/-- Basis image vector `cos(shiftAngle k.1 t) • e_k + sin(shiftAngle k.1 t) • e_{(φ k.1, k.2)}`.
-/
noncomputable def shiftVec {α : Type u} (φ : ℕ → ℕ) (t : ℝ) (k : ℕ × α) : (ℕ × α) →₀ ℝ :=
  Real.cos (shiftAngle k.1 t) • Finsupp.single k 1 +
    Real.sin (shiftAngle k.1 t) • Finsupp.single (φ k.1, k.2) 1

/-- Linear shift homotopy operator `shiftLinear φ t : H →ₗ[ℝ] H` sending `e_k` to `shiftVec φ t k`.
-/
noncomputable def shiftLinear {α : Type u} (φ : ℕ → ℕ) (t : ℝ) :
    ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  Finsupp.llift ((ℕ × α) →₀ ℝ) ℝ ℝ (ℕ × α) (shiftVec φ t)

/-- Evaluation of `shiftLinear φ t` on a basis vector `Finsupp.single k 1`. -/
@[simp, grind =] lemma shiftLinear_single {α : Type u} (φ : ℕ → ℕ) (t : ℝ) (k : ℕ × α) :
    shiftLinear φ t (Finsupp.single k 1) = shiftVec φ t k := by
  rw [shiftLinear, Finsupp.llift_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index (zero_smul ℝ (shiftVec φ t k)), one_smul]

/-- Shift linear map `shiftMap φ : H →ₗ[ℝ] H` induced by `(n, a) ↦ (φ n, a)`. -/
noncomputable def shiftMap {α : Type u} (φ : ℕ → ℕ) : ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (fun p : ℕ × α ↦ (φ p.1, p.2))

private lemma shiftMap_apply_single {α : Type u} (φ : ℕ → ℕ) (k : ℕ × α) (c : ℝ) :
    shiftMap φ (Finsupp.single k c) = Finsupp.single (φ k.1, k.2) c := by
  rw [shiftMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Right coordinate shift `n ↦ n + 1` on `(ℕ × α) →₀ ℝ`. -/
noncomputable def shiftRight (α : Type u) : ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  shiftMap (· + 1)

/-- Odd-index coordinate shift `n ↦ 2 * n + 1` on `(ℕ × α) →₀ ℝ`. -/
noncomputable def oddShift (α : Type u) : ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  shiftMap (fun n ↦ 2 * n + 1)

/-- Even-index coordinate shift `n ↦ 2 * n` on `(ℕ × α) →₀ ℝ`. -/
noncomputable def evenShift (α : Type u) : ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ) :=
  shiftMap (fun n ↦ 2 * n)

private lemma odd_strictMono : StrictMono (fun n : ℕ ↦ 2 * n + 1) :=
  fun _ _ h ↦ by dsimp only; omega

private lemma odd_lt_self (n : ℕ) : n < 2 * n + 1 := by omega

private lemma odd_injective : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
  odd_strictMono.injective

private lemma even_injective : Function.Injective (fun n : ℕ ↦ 2 * n) :=
  fun _ _ h ↦ by dsimp only at h; omega

/-- `shiftMap φ` preserves `innerSum` whenever `φ` is injective. -/
theorem innerSum_shiftMap {α : Type u} {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    (u v : (ℕ × α) →₀ ℝ) : innerSum (shiftMap φ u) (shiftMap φ v) = innerSum u v :=
  innerSum_mapDomain (fun p q hpq ↦ by
    rcases p with ⟨n₁, a₁⟩; rcases q with ⟨n₂, a₂⟩
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (hφ hpq.1) hpq.2) u v

private lemma innerSum_oddShift_evenShift {α : Type u} (u v : (ℕ × α) →₀ ℝ) :
    innerSum (oddShift α u) (evenShift α v) = 0 :=
  innerSum_mapDomain_disjoint (fun p q h ↦ by
    have h1 := congrArg _root_.Prod.fst h
    dsimp only at h1
    omega) u v

private lemma shiftLinear_eq_id_of_le {α : Type u} (φ : ℕ → ℕ) {t : ℝ}
    {x : (ℕ × α) →₀ ℝ} (ht : ∀ k ∈ x.support, t ≤ shiftCutoff (k.1 + 1)) :
    shiftLinear φ t x = x := by
  classical
  have hx : x = ∑ k ∈ x.support, x k • Finsupp.single k (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, shiftLinear_single, shiftVec, shiftAngle_of_le (ht k hk),
    Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

/-- On every finitely supported vector `x`, `shiftLinear φ t x = x` for all sufficiently small
`t ≥ 0`. -/
theorem shiftLinear_eventually_eq_id_at_zero {α : Type u} (φ : ℕ → ℕ) (x : (ℕ × α) →₀ ℝ) :
    ∀ t ≤ shiftCutoff (x.support.sup _root_.Prod.fst + 1), shiftLinear φ t x = x := fun _ ht ↦
  shiftLinear_eq_id_of_le φ fun _ hk ↦
    ht.trans (shiftCutoff_antitone (Nat.succ_le_succ (Finset.le_sup hk)))

/-- At `t = 0`, `shiftLinear φ 0 = LinearMap.id`. -/
@[simp, grind =] theorem shiftLinear_zero {α : Type u} (φ : ℕ → ℕ) :
    shiftLinear (α := α) φ 0 = LinearMap.id :=
  LinearMap.ext fun _ ↦
    shiftLinear_eq_id_of_le φ fun k _ ↦ (shiftCutoff_pos (k.1 + 1)).le

/-- On `[1/2, ∞)`, `shiftLinear φ t = shiftMap φ` (eventually constant at `t = 1`). -/
theorem shiftLinear_eq_shiftMap_of_half_le {α : Type u} (φ : ℕ → ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    shiftLinear (α := α) φ t = shiftMap φ := by
  refine LinearMap.ext fun x ↦ ?_
  classical
  have hx : x = ∑ k ∈ x.support, x k • Finsupp.single k (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hge : shiftCutoff k.1 ≤ t :=
    (shiftCutoff_antitone (Nat.zero_le k.1)).trans (shiftCutoff_zero.symm ▸ ht)
  rw [map_smul, map_smul, shiftLinear_single, shiftVec, shiftAngle_of_ge hge,
    Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add,
    shiftMap_apply_single]

private lemma innerSum_shiftVec_lt {α : Type u} {φ : ℕ → ℕ} (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (t : ℝ) {k₁ k₂ : ℕ × α} (h12 : k₁.1 < k₂.1) :
    innerSum (shiftVec φ t k₁) (shiftVec φ t k₂) = 0 := by
  classical
  by_cases ht : t ≤ shiftCutoff k₂.1
  · have ht1 : t ≤ shiftCutoff (k₁.1 + 1) :=
      ht.trans (shiftCutoff_antitone (Nat.succ_le_of_lt h12))
    rw [shiftVec, shiftAngle_of_le ht1, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, shiftVec, innerSum_add_right, innerSum_smul_right, innerSum_smul_right,
      innerSum_single_left, innerSum_single_left]
    have hne1 : (k₂ : ℕ × α) ≠ k₁ := fun h ↦ h12.ne' (congrArg _root_.Prod.fst h)
    have hne2 : (φ k₂.1, k₂.2) ≠ k₁ := fun h ↦
      (h12.trans (hlt k₂.1)).ne' (congrArg _root_.Prod.fst h)
    simp [hne1, hne2]
  · have ht2 : shiftCutoff k₂.1 ≤ t := le_of_not_ge ht
    rw [shiftVec, shiftVec, shiftAngle_of_ge ht2, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add, innerSum_add_left, innerSum_smul_left, innerSum_smul_left,
      innerSum_single_right, innerSum_single_right]
    have hne1 : k₁ ≠ (φ k₂.1, k₂.2) := fun h ↦
      (h12.trans (hlt k₂.1)).ne (congrArg _root_.Prod.fst h)
    have hne2 : (φ k₁.1, k₁.2) ≠ (φ k₂.1, k₂.2) := fun h ↦
      (hmono h12).ne (congrArg _root_.Prod.fst h)
    simp [hne1, hne2]

/-- `shiftLinear φ t` preserves `innerSum` for all `t : ℝ` whenever `φ` is strictly monotone
with `∀ n, n < φ n`. -/
theorem innerSum_shiftLinear {α : Type u} {φ : ℕ → ℕ} (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (t : ℝ) (u v : (ℕ × α) →₀ ℝ) :
    innerSum (shiftLinear φ t u) (shiftLinear φ t v) = innerSum u v := by
  classical
  refine innerSum_eq_of_single (shiftLinear φ t) (fun k₁ k₂ ↦ ?_) u v
  rw [shiftLinear_single, shiftLinear_single]
  by_cases ha : k₁.2 = k₂.2
  · rcases lt_trichotomy k₁.1 k₂.1 with hlt12 | h12 | hlt21
    · have hne : k₁ ≠ k₂ := fun h ↦ hlt12.ne (congrArg _root_.Prod.fst h)
      simp only [hne, ↓reduceIte]
      exact innerSum_shiftVec_lt hmono hlt t hlt12
    · have hk : k₁ = k₂ := Prod.ext h12 ha
      subst hk
      have hne : (φ k₁.1, k₁.2) ≠ k₁ := fun h ↦ (hlt k₁.1).ne' (congrArg _root_.Prod.fst h)
      simp only [shiftVec, innerSum_add_left, innerSum_add_right, innerSum_smul_left,
        innerSum_smul_right, innerSum_single_left, Finsupp.single_apply, hne, hne.symm, ↓reduceIte]
      ring_nf
      exact Real.cos_sq_add_sin_sq (shiftAngle k₁.1 t)
    · have hne : k₁ ≠ k₂ := fun h ↦ hlt21.ne' (congrArg _root_.Prod.fst h)
      simp only [hne, ↓reduceIte]
      rw [innerSum_comm]
      exact innerSum_shiftVec_lt hmono hlt t hlt21
  · have hne : k₁ ≠ k₂ := fun h ↦ ha (congrArg _root_.Prod.snd h)
    have h1 : (φ k₁.1, k₁.2) ≠ k₂ := fun h ↦
      ha (by have := congrArg _root_.Prod.snd h; exact this)
    have h2 : k₁ ≠ (φ k₂.1, k₂.2) := fun h ↦
      ha (by have := congrArg _root_.Prod.snd h; exact this)
    have h3 : (φ k₁.1, k₁.2) ≠ (φ k₂.1, k₂.2) := fun h ↦
      ha (by have := congrArg _root_.Prod.snd h; exact this)
    simp only [shiftVec, innerSum_add_left, innerSum_add_right, innerSum_smul_left,
      innerSum_smul_right, innerSum_single_left, Finsupp.single_apply, hne, hne.symm,
      h1.symm, h2.symm, h3.symm, ↓reduceIte]
    ring

private lemma isometry_shiftLinear {α : Type u} {φ : ℕ → ℕ} (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (t : ℝ) :
    Isometry (shiftLinear (α := α) φ t) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq, dist_eq, ← map_sub, innerSum_shiftLinear hmono hlt t]

private lemma continuous_finset_sum' {κ Z X : Type*} [TopologicalSpace Z] [AddCommMonoid X]
    [TopologicalSpace X] [ContinuousAdd X] (s : Finset κ) (f : κ → Z → X)
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun z ↦ ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma continuous_shiftLinear_apply {α : Type u} (φ : ℕ → ℕ) (y : (ℕ × α) →₀ ℝ) :
    Continuous (fun t : ℝ ↦ shiftLinear φ t y) := by
  have heq : (fun t : ℝ ↦ shiftLinear φ t y) =
      fun t : ℝ ↦ ∑ k ∈ y.support, y k • shiftVec φ t k := by
    ext t
    rw [shiftLinear, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum]
  rw [heq]
  refine continuous_finset_sum' _ _ fun k _ ↦ Continuous.const_smul ?_ (y k)
  exact ((Real.continuous_cos.comp (continuous_shiftAngle k.1)).smul continuous_const).add
    ((Real.continuous_sin.comp (continuous_shiftAngle k.1)).smul continuous_const)

private lemma hSmul_shiftLinear {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (φ : ℕ → ℕ) (g : G) (t : ℝ) (x : (ℕ × α) →₀ ℝ) :
    hSmul g (shiftLinear φ t x) = shiftLinear φ t (hSmul g x) := by
  classical
  have hx : x = ∑ k ∈ x.support, x k • Finsupp.single k (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, shiftLinear_single, hSmul_single,
    shiftLinear_single, shiftVec, shiftVec, map_add, map_smul, map_smul,
    hSmul_single, hSmul_single]

private lemma hSmul_shiftMap {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (φ : ℕ → ℕ) (g : G) (x : (ℕ × α) →₀ ℝ) :
    hSmul g (shiftMap φ x) = shiftMap φ (hSmul g x) := by
  simpa only [shiftLinear_eq_shiftMap_of_half_le φ (le_refl (1 / 2 : ℝ))] using
    hSmul_shiftLinear φ g (1 / 2) x

/-- Postcomposition map on `Op α I` induced by a linear isometry `T : H →ₗ[ℝ] H`. -/
noncomputable def postcompMap {α : Type u} (T : ((ℕ × α) →₀ ℝ) →ₗ[ℝ] ((ℕ × α) →₀ ℝ))
    (hT : ∀ u v, innerSum (T u) (T v) = innerSum u v) (I : Type) :
    C(Op α I, Op α I) where
  toFun f := ⟨fun i ↦ T.comp (f.1 i), fun i j x y ↦ by
    dsimp only [LinearMap.comp_apply]
    rw [hT, f.2 i j x y]⟩
  continuous_toFun := by
    have hcT : Continuous T :=
      (Isometry.of_dist_eq fun u v ↦ by rw [dist_eq, dist_eq, ← map_sub, hT]).continuous
    exact continuous_iff.mpr fun i x ↦ hcT.comp (continuous_eval i x)

/-- Underlying map `(t, f) ↦ shiftLinear φ t ∘ f` for `shiftHomotopy`. -/
noncomputable def shiftHomotopyFun {α : Type u} (φ : ℕ → ℕ) (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (I : Type) (tf : unitInterval × Op α I) : Op α I where
  val i := (shiftLinear φ tf.1).comp (tf.2.1 i)
  property i j x y := by
    dsimp only [LinearMap.comp_apply]
    rw [innerSum_shiftLinear hmono hlt tf.1, tf.2.2 i j x y]

/-- Continuity of `shiftHomotopyFun`. -/
theorem continuous_shiftHomotopyFun {α : Type u} (φ : ℕ → ℕ) (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (I : Type) :
    Continuous (shiftHomotopyFun (α := α) φ hmono hlt I) := by
  rw [continuous_iff]
  intro i x
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hf : ∀ᶠ p : unitInterval × Op α I in nhds (t₀, f₀),
      dist (p.2.1 i x) (f₀.1 i x) < ε / 2 :=
    ((continuous_eval i x).comp continuous_snd).continuousAt.tendsto
      (Metric.ball_mem_nhds _ (half_pos hε))
  have ht : ∀ᶠ p : unitInterval × Op α I in nhds (t₀, f₀),
      dist (shiftLinear φ p.1 (f₀.1 i x)) (shiftLinear φ t₀ (f₀.1 i x)) < ε / 2 :=
    ((continuous_shiftLinear_apply φ (f₀.1 i x)).comp
      (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hf, ht] with ⟨t, f⟩ h1 h2
  have h1' : dist (f.1 i x) (f₀.1 i x) < ε / 2 := h1
  have h2' : dist (shiftLinear φ t (f₀.1 i x)) (shiftLinear φ t₀ (f₀.1 i x)) < ε / 2 := h2
  have hiso : dist (shiftLinear φ t (f.1 i x)) (shiftLinear φ t (f₀.1 i x)) =
      dist (f.1 i x) (f₀.1 i x) :=
    (isometry_shiftLinear hmono hlt t).dist_eq _ _
  have htri : dist (shiftLinear φ t (f.1 i x)) (shiftLinear φ t₀ (f₀.1 i x)) ≤
      dist (shiftLinear φ t (f.1 i x)) (shiftLinear φ t (f₀.1 i x)) +
        dist (shiftLinear φ t (f₀.1 i x)) (shiftLinear φ t₀ (f₀.1 i x)) :=
    dist_triangle _ _ _
  exact (htri.trans_lt (add_lt_add (hiso ▸ h1') h2')).trans_eq (add_halves ε)

/-- Continuous homotopy on `Op α I` postcomposing by `shiftLinear φ t`, from `id` to
`postcompMap (shiftMap φ)`. -/
noncomputable def shiftHomotopy {α : Type u} (φ : ℕ → ℕ) (hmono : StrictMono φ)
    (hlt : ∀ n, n < φ n) (I : Type) :
    ContinuousMap.Homotopy (ContinuousMap.id (Op α I))
      (postcompMap (shiftMap φ) (innerSum_shiftMap hmono.injective) I) where
  toFun := shiftHomotopyFun φ hmono hlt I
  continuous_toFun := continuous_shiftHomotopyFun φ hmono hlt I
  map_zero_left f := ext fun i x ↦ by
    change shiftLinear φ 0 (f.1 i x) = f.1 i x
    rw [shiftLinear_zero, LinearMap.id_apply]
  map_one_left f := ext fun i x ↦ by
    change shiftLinear φ (1 : ℝ) (f.1 i x) = shiftMap φ (f.1 i x)
    rw [shiftLinear_eq_shiftMap_of_half_le φ (by norm_num)]

/-- Explicit `ℕ`-coordinate shift homotopy `U_t` (`id ≃ shiftRight`) on `Op α I`. -/
noncomputable def shiftRightHomotopy (α : Type u) (I : Type) :
    ContinuousMap.Homotopy (ContinuousMap.id (Op α I))
      (postcompMap (shiftRight α) (innerSum_shiftMap Nat.succ_injective) I) :=
  shiftHomotopy (· + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) Nat.lt_succ_self I

/-- Explicit `ℕ`-coordinate shift homotopy `V_t` (`id ≃ oddShift`) on `Op α I`. -/
noncomputable def oddShiftHomotopy (α : Type u) (I : Type) :
    ContinuousMap.Homotopy (ContinuousMap.id (Op α I))
      (postcompMap (oddShift α)
        (innerSum_shiftMap (fun _ _ h ↦ by omega)) I) :=
  shiftHomotopy (fun n ↦ 2 * n + 1) (fun _ _ h ↦ by dsimp only; omega) (fun _ ↦ by omega) I

private lemma shiftHomotopy_equivariant {G : Type u} [Group G] {α : Type u} [MulAction G α]
    (φ : ℕ → ℕ) (hmono : StrictMono φ) (hlt : ∀ n, n < φ n) {I : Type} [Finite I]
    {Γ : Subgroup (G × Equiv.Perm I)} (t : unitInterval)
    {f : (topGOperad G α).Op I} (hf : f ∈ MulAction.fixedPoints Γ ((topGOperad G α).Op I)) :
    (shiftHomotopy φ hmono hlt I (t, f) : (topGOperad G α).Op I) ∈
      MulAction.fixedPoints Γ ((topGOperad G α).Op I) := by
  intro ⟨⟨g, σ⟩, hmem⟩
  have hfix := hf ⟨(g, σ), hmem⟩
  change (g, σ) • f = f at hfix
  refine ext fun i x ↦ ?_
  change hSmul g (shiftLinear φ t ((f : Op α I).1 (σ⁻¹ i) (hSmul g⁻¹ x))) =
    shiftLinear φ t ((f : Op α I).1 i x)
  rw [hSmul_shiftLinear]
  exact congrArg (shiftLinear φ t) (congrArg (fun ψ : Op α I ↦ ψ.1 i x) hfix)

private noncomputable def oddEvenHomotopyFun {G : Type u} [Group G] (α : Type u) [MulAction G α]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (f₀ : MulAction.fixedPoints Γ ((topGOperad G α).Op I))
    (tf : unitInterval × Op α I) : Op α I where
  val i := Real.cos (Real.pi * (tf.1 : ℝ) / 2) • (oddShift α).comp (tf.2.1 i) +
    Real.sin (Real.pi * (tf.1 : ℝ) / 2) • (evenShift α).comp ((f₀.1 : Op α I).1 i)
  property i j x y := by
    dsimp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    set θ : ℝ := Real.pi * (tf.1 : ℝ) / 2
    simp only [innerSum_add_left, innerSum_add_right, innerSum_smul_left, innerSum_smul_right]
    rw [innerSum_oddShift_evenShift, innerSum_comm (evenShift α _) (oddShift α _),
      innerSum_oddShift_evenShift]
    dsimp only [oddShift, evenShift]
    rw [innerSum_shiftMap odd_injective, innerSum_shiftMap even_injective,
      tf.2.2 i j x y, (f₀.1 : Op α I).2 i j x y]
    split_ifs <;> simp only [mul_zero, add_zero, zero_add]
    have h1 : Real.cos θ * (Real.cos θ * innerSum x y) +
        Real.sin θ * (Real.sin θ * innerSum x y) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * innerSum x y := by ring
    rw [h1, Real.cos_sq_add_sin_sq, one_mul]

private lemma continuous_oddEvenHomotopyFun {G : Type u} [Group G] (α : Type u) [MulAction G α]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (f₀ : MulAction.fixedPoints Γ ((topGOperad G α).Op I)) :
    Continuous (oddEvenHomotopyFun α Γ f₀) := by
  rw [continuous_iff]
  intro i x
  have hc_t : Continuous (fun p : unitInterval × Op α I ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc_cos : Continuous (fun p : unitInterval × Op α I ↦
      Real.cos (Real.pi * (p.1 : ℝ) / 2)) :=
    Real.continuous_cos.comp ((continuous_const.mul hc_t).div_const 2)
  have hc_sin : Continuous (fun p : unitInterval × Op α I ↦
      Real.sin (Real.pi * (p.1 : ℝ) / 2)) :=
    Real.continuous_sin.comp ((continuous_const.mul hc_t).div_const 2)
  have hc_odd : Continuous (fun p : unitInterval × Op α I ↦ oddShift α (p.2.1 i x)) :=
    (Isometry.of_dist_eq fun u v ↦ by
      dsimp only [oddShift]
      rw [dist_eq, dist_eq, ← map_sub, innerSum_shiftMap odd_injective]).continuous.comp
      ((continuous_eval i x).comp continuous_snd)
  exact (hc_cos.smul hc_odd).add (hc_sin.smul continuous_const)

private noncomputable def oddEvenHomotopy {G : Type u} [Group G] (α : Type u) [MulAction G α]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (f₀ : MulAction.fixedPoints Γ ((topGOperad G α).Op I)) :
    ContinuousMap.Homotopy
      (postcompMap (oddShift α) (innerSum_shiftMap odd_injective) I)
      (ContinuousMap.const (Op α I)
        (postcompMap (evenShift α) (innerSum_shiftMap even_injective) I f₀.1)) where
  toFun := oddEvenHomotopyFun α Γ f₀
  continuous_toFun := by exact continuous_oddEvenHomotopyFun α Γ f₀
  map_zero_left f := ext fun i x ↦ by
    change Real.cos (Real.pi * 0 / 2) • oddShift α (f.1 i x) +
      Real.sin (Real.pi * 0 / 2) • evenShift α ((f₀.1 : Op α I).1 i x) = oddShift α (f.1 i x)
    simp
  map_one_left f := ext fun i x ↦ by
    change Real.cos (Real.pi * 1 / 2) • oddShift α (f.1 i x) +
      Real.sin (Real.pi * 1 / 2) • evenShift α ((f₀.1 : Op α I).1 i x) =
        evenShift α ((f₀.1 : Op α I).1 i x)
    simp

private lemma oddEvenHomotopy_equivariant {G : Type u} [Group G] (α : Type u) [MulAction G α]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (f₀ : MulAction.fixedPoints Γ ((topGOperad G α).Op I)) (t : unitInterval)
    {f : (topGOperad G α).Op I} (hf : f ∈ MulAction.fixedPoints Γ ((topGOperad G α).Op I)) :
    (oddEvenHomotopy α Γ f₀ (t, f) : (topGOperad G α).Op I) ∈
      MulAction.fixedPoints Γ ((topGOperad G α).Op I) := by
  intro ⟨⟨g, σ⟩, hmem⟩
  have hfix := hf ⟨(g, σ), hmem⟩
  have hfix₀ := f₀.2 ⟨(g, σ), hmem⟩
  change (g, σ) • f = f at hfix
  change (g, σ) • f₀.1 = f₀.1 at hfix₀
  refine ext fun i x ↦ ?_
  change hSmul g (Real.cos (Real.pi * (t : ℝ) / 2) •
        oddShift α ((f : Op α I).1 (σ⁻¹ i) (hSmul g⁻¹ x)) +
      Real.sin (Real.pi * (t : ℝ) / 2) •
        evenShift α ((f₀.1 : Op α I).1 (σ⁻¹ i) (hSmul g⁻¹ x))) =
    Real.cos (Real.pi * (t : ℝ) / 2) • oddShift α ((f : Op α I).1 i x) +
      Real.sin (Real.pi * (t : ℝ) / 2) • evenShift α ((f₀.1 : Op α I).1 i x)
  rw [map_add, map_smul, map_smul, oddShift, hSmul_shiftMap, evenShift, hSmul_shiftMap]
  have hf' : hSmul g ((f : Op α I).1 (σ⁻¹ i) (hSmul g⁻¹ x)) = (f : Op α I).1 i x :=
    congrArg (fun ψ : Op α I ↦ ψ.1 i x) hfix
  have hf₀' : hSmul g ((f₀.1 : Op α I).1 (σ⁻¹ i) (hSmul g⁻¹ x)) = (f₀.1 : Op α I).1 i x :=
    congrArg (fun ψ : Op α I ↦ ψ.1 i x) hfix₀
  rw [hf', hf₀']

/-- For any `G`-action on `α`, finite `I`, and subgroup `Γ ≤ G × Equiv.Perm I`, every nonempty
`Γ`-fixed-point space `(topGOperad G α).Op I ^ Γ` is contractible. -/
theorem contractibleSpace_fixedPoints_of_nonempty (G : Type u) [Group G] (α : Type u)
    [MulAction G α] {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (hne : Nonempty (MulAction.fixedPoints Γ ((topGOperad G α).Op I))) :
    ContractibleSpace (MulAction.fixedPoints Γ ((topGOperad G α).Op I)) := by
  obtain ⟨f₀⟩ := hne
  let Htot : ContinuousMap.Homotopy (ContinuousMap.id (Op α I))
      (ContinuousMap.const (Op α I)
        (postcompMap (evenShift α) (innerSum_shiftMap even_injective) I f₀.1)) :=
    (oddShiftHomotopy α I).trans (oddEvenHomotopy α Γ f₀)
  have hmem : ∀ (t : unitInterval) (f : MulAction.fixedPoints Γ ((topGOperad G α).Op I)),
      (Htot (t, f.1) : (topGOperad G α).Op I) ∈
        MulAction.fixedPoints Γ ((topGOperad G α).Op I) := by
    intro t f
    dsimp only [Htot]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact shiftHomotopy_equivariant _ _ _ _ f.2
    · exact oddEvenHomotopy_equivariant α Γ f₀ _ f.2
  let pt : MulAction.fixedPoints Γ ((topGOperad G α).Op I) :=
    ⟨postcompMap (evenShift α) (innerSum_shiftMap even_injective) I f₀.1,
      (Htot.apply_one f₀.1) ▸ hmem 1 f₀⟩
  have hsub_cont : Continuous
      (fun tf : unitInterval × MulAction.fixedPoints Γ ((topGOperad G α).Op I) ↦
        (tf.1, (tf.2.1 : Op α I))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous (fun tf : unitInterval × MulAction.fixedPoints Γ ((topGOperad G α).Op I) ↦
      (Htot (tf.1, tf.2.1) : (topGOperad G α).Op I)) :=
    Htot.continuous.comp hsub_cont
  let Hsub : ContinuousMap.Homotopy
      (ContinuousMap.id (MulAction.fixedPoints Γ ((topGOperad G α).Op I)))
      (ContinuousMap.const (MulAction.fixedPoints Γ ((topGOperad G α).Op I)) pt) :=
    { toFun := fun tf ↦ ⟨Htot (tf.1, tf.2.1), hmem tf.1 tf.2⟩
      continuous_toFun := hc.subtype_mk _
      map_zero_left := fun f ↦ Subtype.ext (Htot.apply_zero f.1)
      map_one_left := fun f ↦ Subtype.ext (Htot.apply_one f.1) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨pt, ⟨Hsub⟩⟩

/-- For every `α : Type u` and finite input set `I`, the `I`-ary operation space `Op α I` of the
linear isometries operad is nonempty and contractible. -/
instance instContractibleSpaceOp (α : Type u) (I : Type) [Finite I] :
    ContractibleSpace (Op α I) := by
  let _ : MulAction PUnit.{u + 1} α :=
    { smul := fun _ a ↦ a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let e : (I × ℕ) × α ↪ ℕ × α :=
    ⟨fun p ↦ (Nat.pairEquiv (Finite.equivFin I p.1.1, p.1.2), p.2), fun p q h ↦ by
      rcases p with ⟨⟨i₁, n₁⟩, a₁⟩; rcases q with ⟨⟨i₂, n₂⟩, a₂⟩
      simp only [Prod.mk.injEq] at h
      have hp := Nat.pairEquiv.injective h.1
      simp only [Prod.mk.injEq] at hp
      exact Prod.ext (Prod.ext ((Finite.equivFin I).injective (Fin.ext hp.1)) hp.2) h.2⟩
  let f₀ : (topGOperad PUnit.{u + 1} α).Op I :=
    ⟨fun i ↦ Finsupp.lmapDomain ℝ ℝ (fun p ↦ e ((i, p.1), p.2)), fun i j x y ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact innerSum_mapDomain (fun ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ h ↦ by
          have := e.injective h; simp only [Prod.mk.injEq] at this
          exact Prod.ext this.1.2 this.2) x y
      · simp only [hij, ↓reduceIte]
        exact innerSum_mapDomain_disjoint (fun p q h ↦ by
          have := e.injective h; simp only [Prod.mk.injEq] at this
          exact hij this.1.1) x y⟩
  let Γ : Subgroup (PUnit.{u + 1} × Equiv.Perm I) := ⊥
  have hcontr : ContractibleSpace
      (MulAction.fixedPoints Γ ((topGOperad PUnit.{u + 1} α).Op I)) :=
    contractibleSpace_fixedPoints_of_nonempty PUnit.{u + 1} α Γ
      ⟨⟨f₀, fun γ ↦ by
        have h1 : γ.1 = 1 := Subgroup.mem_bot.mp γ.2
        change γ.1 • f₀ = f₀
        rw [h1, one_smul]⟩⟩
  let homeo : Op α I ≃ₜ MulAction.fixedPoints Γ ((topGOperad PUnit.{u + 1} α).Op I) :=
    { toFun := fun f ↦
        ⟨f, fun γ ↦ by
          have h1 : γ.1 = 1 := Subgroup.mem_bot.mp γ.2
          let f' : (topGOperad PUnit.{u + 1} α).Op I := f
          change γ.1 • f' = f'
          rw [h1, one_smul]⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        (continuous_id : Continuous (fun f : (topGOperad PUnit.{u + 1} α).Op I ↦ f)).subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact homeo.contractibleSpace

end ShiftHomotopies

end LinearIsometriesOperad

namespace NInftyOperad

section GraphSubgroupEmbedding

open LinearIsometriesOperad

/-- Every element `h` in the `G`-projection of `Γ ≤ G × Equiv.Perm I` lifts to a pair `(h, σ) ∈ Γ`.
-/
theorem exists_perm_mem_of_mem_fst_map {G : Type u} [Group G] {I : Type}
    {Γ : Subgroup (G × Equiv.Perm I)} {h : G}
    (hh : h ∈ Γ.map (MonoidHom.fst G (Equiv.Perm I))) :
    ∃ σ : Equiv.Perm I, (h, σ) ∈ Γ := by
  rcases Subgroup.mem_map.mp hh with ⟨⟨g, σ⟩, hmem, hg⟩
  dsimp only [MonoidHom.coe_fst] at hg
  exact ⟨σ, hg ▸ hmem⟩

/-- Group homomorphism `H →* Equiv.Perm I` realizing a graph subgroup `Γ ≤ G × Equiv.Perm I`
satisfying `∀ σ, (1, σ) ∈ Γ → σ = 1`, where `H` is the projection of `Γ` to `G`. -/
noncomputable def graphHom {G : Type u} [Group G] {I : Type}
    (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1) :
    (Γ.map (MonoidHom.fst G (Equiv.Perm I))) →* Equiv.Perm I :=
  let H := Γ.map (MonoidHom.fst G (Equiv.Perm I))
  let toFun : H → Equiv.Perm I := fun h ↦ Classical.choose (exists_perm_mem_of_mem_fst_map h.2)
  have hspec : ∀ h : H, (h.1, toFun h) ∈ Γ :=
    fun h ↦ Classical.choose_spec (exists_perm_mem_of_mem_fst_map h.2)
  have huniq : ∀ {h : H} {σ : Equiv.Perm I}, (h.1, σ) ∈ Γ → σ = toFun h := by
    intro h σ hmem
    have hdiv : ((h.1, toFun h)⁻¹ * (h.1, σ)) ∈ Γ := Γ.mul_mem (Γ.inv_mem (hspec h)) hmem
    have h1 : (h.1, toFun h)⁻¹ * (h.1, σ) = ((1 : G), (toFun h)⁻¹ * σ) :=
      Prod.ext (inv_mul_cancel h.1) rfl
    rw [h1] at hdiv
    exact (inv_mul_eq_one.mp (hgraph _ hdiv)).symm
  { toFun := toFun
    map_one' := (huniq Γ.one_mem).symm
    map_mul' := fun h₁ h₂ ↦ (huniq (Γ.mul_mem (hspec h₁) (hspec h₂))).symm }

private lemma graphHom_spec {G : Type u} [Group G] {I : Type}
    (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1)
    (h : Γ.map (MonoidHom.fst G (Equiv.Perm I))) :
    (h.1, graphHom Γ hgraph h) ∈ Γ :=
  Classical.choose_spec (exists_perm_mem_of_mem_fst_map h.2)

private lemma graphHom_eq_of_mem {G : Type u} [Group G] {I : Type}
    {Γ : Subgroup (G × Equiv.Perm I)}
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1)
    {g : G} {σ : Equiv.Perm I} (hmem : (g, σ) ∈ Γ)
    (hg : g ∈ Γ.map (MonoidHom.fst G (Equiv.Perm I)) :=
      Subgroup.mem_map.mpr ⟨(g, σ), hmem, rfl⟩) :
    graphHom Γ hgraph ⟨g, hg⟩ = σ := by
  let h : Γ.map (MonoidHom.fst G (Equiv.Perm I)) := ⟨g, hg⟩
  have hspec : (g, graphHom Γ hgraph h) ∈ Γ := graphHom_spec Γ hgraph h
  have hdiv : (g, graphHom Γ hgraph h)⁻¹ * (g, σ) ∈ Γ := Γ.mul_mem (Γ.inv_mem hspec) hmem
  have h1 : (g, graphHom Γ hgraph h)⁻¹ * (g, σ) =
      ((1 : G), (graphHom Γ hgraph h)⁻¹ * σ) := Prod.ext (inv_mul_cancel g) rfl
  rw [h1] at hdiv
  exact inv_mul_eq_one.mp (hgraph _ hdiv)

/-- Left `H`-equivariant projection `G → H` sending `h * r` to `h` relative to chosen
left-orbit representatives `r` of `MulAction.orbitRel H G`. -/
noncomputable def cosetProj {G : Type u} [Group G] (H : Subgroup G) (x : G) : H :=
  let r : G := _root_.Quotient.out (@_root_.Quotient.mk G (MulAction.orbitRel H G) x)
  ⟨x * r⁻¹, by
    have hq : @_root_.Quotient.mk G (MulAction.orbitRel H G) r =
        @_root_.Quotient.mk G (MulAction.orbitRel H G) x := _root_.Quotient.out_eq _
    obtain ⟨h, hh⟩ := _root_.Quotient.exact hq
    change h.1 * x = r at hh
    rw [← hh, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact H.inv_mem h.2⟩

private lemma cosetProj_mul {G : Type u} [Group G] {H : Subgroup G} (h : H) (x : G) :
    cosetProj H (h.1 * x) = h * cosetProj H x := by
  have hq : @_root_.Quotient.mk G (MulAction.orbitRel H G) (h.1 * x) =
      @_root_.Quotient.mk G (MulAction.orbitRel H G) x :=
    _root_.Quotient.sound ⟨h, rfl⟩
  refine Subtype.ext ?_
  change (h.1 * x) *
      (_root_.Quotient.out (@_root_.Quotient.mk G (MulAction.orbitRel H G) (h.1 * x)))⁻¹ =
    h.1 * (x * (_root_.Quotient.out (@_root_.Quotient.mk G (MulAction.orbitRel H G) x))⁻¹)
  rw [hq, mul_assoc]

/-- Explicit `H`-equivariant embedding `I × ℕ × G ↪ ℕ × G` associated to any graph subgroup
`Γ ≤ G × Equiv.Perm I` satisfying `∀ σ, (1, σ) ∈ Γ → σ = 1`. -/
noncomputable def graphSubgroupEmbedding {G : Type u} [Group G] {I : Type} [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1) :
    I × ℕ × G ↪ ℕ × G where
  toFun p :=
    (Nat.pairEquiv (Finite.equivFin I ((graphHom Γ hgraph (cosetProj _ p.2.2))⁻¹ p.1), p.2.1),
      p.2.2)
  inj' p q hpq := by
    rcases p with ⟨i₁, n₁, x₁⟩; rcases q with ⟨i₂, n₂, x₂⟩
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hpair, rfl⟩ := hpq
    have hp := Nat.pairEquiv.injective hpair
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (((graphHom Γ hgraph (cosetProj _ x₁))⁻¹).injective
      ((Finite.equivFin I).injective (Fin.ext hp.1))) (Prod.ext hp.2 rfl)

private lemma graphSubgroupEmbedding_equivariant {G : Type u} [Group G] {I : Type} [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1)
    {g : G} {σ : Equiv.Perm I} (hmem : (g, σ) ∈ Γ) (i : I) (n : ℕ) (x : G) :
    graphSubgroupEmbedding Γ hgraph (σ i, n, g * x) =
      ((graphSubgroupEmbedding Γ hgraph (i, n, x)).1,
        g * (graphSubgroupEmbedding Γ hgraph (i, n, x)).2) := by
  let H := Γ.map (MonoidHom.fst G (Equiv.Perm I))
  have hg : g ∈ H := Subgroup.mem_map.mpr ⟨(g, σ), hmem, rfl⟩
  let h : H := ⟨g, hg⟩
  have hρ : graphHom Γ hgraph h = σ := graphHom_eq_of_mem hgraph hmem hg
  refine Prod.ext (congrArg (fun k ↦ Nat.pairEquiv (Finite.equivFin I k, n)) ?_) rfl
  change (graphHom Γ hgraph (cosetProj H (h.1 * x)))⁻¹ (σ i) =
    (graphHom Γ hgraph (cosetProj H x))⁻¹ i
  rw [cosetProj_mul, map_mul, hρ, mul_inv_rev, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply σ⁻¹ σ,
    inv_mul_cancel, Equiv.Perm.one_apply]

/-- For every graph subgroup `Γ ≤ G × Equiv.Perm I` (`∀ σ, (1, σ) ∈ Γ → σ = 1`), the `Γ`-fixed
points of `topGOperad G G` are nonempty (and hence contractible). -/
theorem nonempty_fixedPoints_of_graphSubgroup {G : Type u} [Group G] {I : Type} [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1) :
    Nonempty (MulAction.fixedPoints Γ ((topGOperad G G).Op I)) := by
  let e := graphSubgroupEmbedding Γ hgraph
  let θ : (topGOperad G G).Op I :=
    ⟨fun i ↦ Finsupp.lmapDomain ℝ ℝ (fun p ↦ e (i, p)), fun i j x y ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact innerSum_mapDomain (fun ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ h ↦ by
          have := e.injective h; simp only [Prod.mk.injEq] at this
          exact Prod.ext this.2.1 this.2.2) x y
      · simp only [hij, ↓reduceIte]
        exact innerSum_mapDomain_disjoint (fun p q h ↦ by
          have := e.injective h; simp only [Prod.mk.injEq] at this
          exact hij this.1) x y⟩
  refine ⟨⟨θ, fun ⟨⟨g, σ⟩, hmem⟩ ↦ ?_⟩⟩
  refine LinearIsometriesOperad.ext fun i x ↦ ?_
  change hSmul g (Finsupp.lmapDomain ℝ ℝ (fun p ↦ e (σ⁻¹ i, p)) (hSmul g⁻¹ x)) =
    Finsupp.lmapDomain ℝ ℝ (fun p ↦ e (i, p)) x
  classical
  have hx : x = ∑ k ∈ x.support, x k • Finsupp.single k (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, map_sum, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases k with ⟨n, a⟩
  rw [map_smul, map_smul, map_smul, map_smul, hSmul_single, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hSmul_single]
  have hmem' : (g⁻¹, σ⁻¹) ∈ Γ := Γ.inv_mem hmem
  have heq := graphSubgroupEmbedding_equivariant Γ hgraph hmem' i n a
  have heq1 := congrArg _root_.Prod.fst heq
  have heq2 := congrArg _root_.Prod.snd heq
  dsimp only at heq1 heq2
  congr 2
  refine Prod.ext heq1 ?_
  change g * (e (σ⁻¹ i, n, g⁻¹ * a)).2 = (e (i, n, a)).2
  rw [heq2, mul_inv_cancel_left]

end GraphSubgroupEmbedding

section NInftySpecializations

open LinearIsometriesOperad

/-- The complete linear isometries `N_∞`-operad `NInftyOperad.linearIsometries G` for any
group `G`, constructed from `topGOperad G G` (left translation of `G` on `(ℕ × G) →₀ ℝ`). -/
noncomputable def linearIsometries (G : Type u) [Group G] : NInftyOperad G where
  toTopGOperad := topGOperad G G
  isFreeSymmetric := isFreeSymmetric_topOperad G
  empty_or_contractible_fixedPoints {I} _ Γ := by
    by_cases hne : Nonempty (MulAction.fixedPoints Γ ((topGOperad G G).Op I))
    · exact Or.inr (contractibleSpace_fixedPoints_of_nonempty G G Γ hne)
    · exact Or.inl (not_nonempty_iff.mp hne)
  nonempty_fixedPoints_group {I} _ := by
    let ΓG : Subgroup (G × Equiv.Perm I) := (MonoidHom.inl G (Equiv.Perm I)).range
    have hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ ΓG → σ = 1 := by
      rintro σ ⟨g, hg⟩
      exact (congrArg _root_.Prod.snd hg).symm
    obtain ⟨θ, hθ⟩ := nonempty_fixedPoints_of_graphSubgroup ΓG hgraph
    refine ⟨⟨θ, fun g ↦ ?_⟩⟩
    have hgmem : (g, (1 : Equiv.Perm I)) ∈ ΓG := ⟨g, rfl⟩
    have hfix := hθ ⟨(g, 1), hgmem⟩
    change (g, (1 : Equiv.Perm I)) • θ = θ at hfix
    rw [TopGOperad.prod_mk_smul, inv_one] at hfix
    change g • (topGOperad G G).reindex (Equiv.refl I) θ = θ at hfix
    rwa [Operad.reindex_refl] at hfix

/-- Underlying topological `G`-operad of `NInftyOperad.linearIsometries G`. -/
@[simp, grind =] lemma linearIsometries_toTopGOperad (G : Type u) [Group G] :
    (linearIsometries G).toTopGOperad = topGOperad G G := rfl

/-- Exact characterization of fixed-point nonemptiness for `linearIsometries G`:
`((linearIsometries G).Op I)^Γ` is nonempty if and only if `Γ` is a graph subgroup
(`Γ ∩ ({1} × Equiv.Perm I) = {1}`). -/
theorem nonempty_fixedPoints_linearIsometries_iff {G : Type u} [Group G]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    Nonempty (MulAction.fixedPoints Γ ((linearIsometries G).Op I)) ↔
      ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1 := by
  refine ⟨fun ⟨θ, hθ⟩ σ hmem ↦ ?_, fun hgraph ↦ nonempty_fixedPoints_of_graphSubgroup Γ hgraph⟩
  have hfix := hθ ⟨((1 : G), σ), hmem⟩
  change ((1 : G), σ) • θ = θ at hfix
  rw [TopGOperad.prod_mk_smul, one_smul] at hfix
  exact inv_eq_one.mp ((linearIsometries G).isFreeSymmetric.eq_one_of_reindex_eq σ⁻¹ θ hfix)

/-- The trivial-universe linear isometries `N_∞`-operad `NInftyOperad.trivialLinearIsometries G`,
constructed from `topGOperad G PUnit.{u + 1}` with trivial `G`-action on `(ℕ × PUnit) →₀ ℝ`. -/
noncomputable def trivialLinearIsometries (G : Type u) [Group G] : NInftyOperad G :=
  let _ : MulAction G PUnit.{u + 1} :=
    { smul := fun _ u ↦ u, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  { toTopGOperad := topGOperad G PUnit.{u + 1}
    isFreeSymmetric := isFreeSymmetric_topOperad PUnit.{u + 1}
    empty_or_contractible_fixedPoints := fun {I} _ Γ ↦ by
      by_cases hne : Nonempty (MulAction.fixedPoints Γ ((topGOperad G PUnit.{u + 1}).Op I))
      · exact Or.inr (contractibleSpace_fixedPoints_of_nonempty G PUnit.{u + 1} Γ hne)
      · exact Or.inl (not_nonempty_iff.mp hne)
    nonempty_fixedPoints_group := fun {I} _ ↦ by
      let θ : (topGOperad G PUnit.{u + 1}).Op I :=
        ⟨fun i ↦ Finsupp.lmapDomain ℝ ℝ (fun p ↦
            (Nat.pairEquiv (Finite.equivFin I i, p.1), p.2)), fun i j x y ↦ by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            exact innerSum_mapDomain (fun ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ h ↦ by
              simp only [Prod.mk.injEq] at h
              have hp := Nat.pairEquiv.injective h.1
              simp only [Prod.mk.injEq] at hp
              exact Prod.ext hp.2 (Subsingleton.elim a₁ a₂)) x y
          · simp only [hij, ↓reduceIte]
            exact innerSum_mapDomain_disjoint (fun p q h ↦ by
              simp only [Prod.mk.injEq] at h
              have hp := Nat.pairEquiv.injective h.1
              simp only [Prod.mk.injEq] at hp
              exact hij ((Finite.equivFin I).injective (Fin.ext hp.1))) x y⟩
      refine ⟨θ, fun g ↦ LinearIsometriesOperad.ext fun i x ↦ ?_⟩
      change hSmul g (θ.1 i (hSmul g⁻¹ x)) = θ.1 i x
      have htriv : ∀ (h : G) (u : (ℕ × PUnit.{u + 1}) →₀ ℝ), hSmul h u = u := fun _ u ↦ by
        ext ⟨_, _⟩; rfl
      rw [htriv, htriv] }

/-- Exact characterization of fixed-point nonemptiness for `trivialLinearIsometries G`:
`((trivialLinearIsometries G).Op I)^Γ` is nonempty if and only if `Γ ≤ G × {1}`. -/
theorem nonempty_fixedPoints_trivialLinearIsometries_iff {G : Type u} [Group G]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    Nonempty (MulAction.fixedPoints Γ ((trivialLinearIsometries G).Op I)) ↔
      ∀ γ ∈ Γ, γ.2 = 1 := by
  let _ : MulAction G PUnit.{u + 1} :=
    { smul := fun _ u ↦ u, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have htriv : ∀ (g : G) (ψ : (trivialLinearIsometries G).Op I), g • ψ = ψ := fun g ψ ↦ by
    change opSMul g (ψ : LinearIsometriesOperad.Op PUnit.{u + 1} I) = ψ
    refine LinearIsometriesOperad.ext fun i x ↦ ?_
    change hSmul g ((ψ : LinearIsometriesOperad.Op PUnit.{u + 1} I).1 i (hSmul g⁻¹ x)) =
      (ψ : LinearIsometriesOperad.Op PUnit.{u + 1} I).1 i x
    have hu : ∀ (h : G) (u : (ℕ × PUnit.{u + 1}) →₀ ℝ), hSmul h u = u := fun _ u ↦ by
      ext ⟨_, _⟩; rfl
    rw [hu, hu]
  refine ⟨fun ⟨θ, hθ⟩ γ hmem ↦ ?_, fun hγ ↦ ?_⟩
  · have hfix := hθ ⟨γ, hmem⟩
    change γ • θ = θ at hfix
    rw [TopGOperad.prod_smul_eq, htriv] at hfix
    exact inv_eq_one.mp
      ((trivialLinearIsometries G).isFreeSymmetric.eq_one_of_reindex_eq γ.2⁻¹ θ hfix)
  · obtain ⟨θ₀, hθ₀⟩ := (trivialLinearIsometries G).nonempty_fixedPoints_group (I := I)
    refine ⟨θ₀, fun ⟨⟨g, σ⟩, hmem⟩ ↦ ?_⟩
    have hσ : σ = 1 := hγ (g, σ) hmem
    change (g, σ) • θ₀ = θ₀
    rw [hσ, TopGOperad.prod_mk_smul, inv_one]
    change g • (trivialLinearIsometries G).toTopGOperad.reindex (Equiv.refl I) θ₀ = θ₀
    rw [Operad.reindex_refl]
    exact hθ₀ g

/-- For any nontrivial finite group `G`, `trivialLinearIsometries G` and `linearIsometries G` are
not weakly equivalent (in particular, there is no weak equivalence
`trivialLinearIsometries G ⟶ linearIsometries G`), witnessed by the left-translation graph on
`Fin (Nat.card G)`. -/
theorem not_isWeakEquivalence_trivial_to_linearIsometries {G : Type u} [Group G] [Finite G]
    [Nontrivial G] (f : trivialLinearIsometries G ⟶ linearIsometries G) :
    ¬ IsWeakEquivalence f := by
  intro hf
  let eG : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let ρ : G →* Equiv.Perm (Fin (Nat.card G)) :=
    (Equiv.permCongrHom eG).toMonoidHom.comp (MulAction.toPermHom G G)
  let Γ : Subgroup (G × Equiv.Perm (Fin (Nat.card G))) :=
    (MonoidHom.prod (MonoidHom.id G) ρ).range
  have hgraph : ∀ σ : Equiv.Perm (Fin (Nat.card G)), ((1 : G), σ) ∈ Γ → σ = 1 := by
    rintro σ ⟨g, hg⟩
    have hg1 : g = 1 := congrArg _root_.Prod.fst hg
    have hg2 : ρ g = σ := congrArg _root_.Prod.snd hg
    rw [← hg2, hg1, map_one]
  obtain ⟨y⟩ := (nonempty_fixedPoints_linearIsometries_iff (I := Fin (Nat.card G)) Γ).mpr hgraph
  obtain ⟨x, _⟩ := (hf (I := Fin (Nat.card G)) Γ).exists_joined y
  have htriv : ∀ γ ∈ Γ, γ.2 = 1 :=
    (nonempty_fixedPoints_trivialLinearIsometries_iff (I := Fin (Nat.card G)) Γ).mp ⟨x⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmem : (g, ρ g) ∈ Γ := ⟨g, rfl⟩
  have h1 : ρ g = 1 := htriv _ hmem
  have happ := Equiv.Perm.ext_iff.mp h1 (eG 1)
  have happ' : eG (g * 1) = eG 1 := by simpa [ρ] using happ
  rw [mul_one] at happ'
  exact hg (eG.injective happ')

end NInftySpecializations

end NInftyOperad

end CategoryTheory
