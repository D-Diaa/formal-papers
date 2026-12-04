module

public import PaperLib.Analysis.Approximation.CoordinateSum.Decomposition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.PartitionOfUnity

/-!
# Golomb–Ismailov Projection-Cycle Duality and Finite Grid Suprema

This module proves norm-closedness of the coordinate-sum subspace on compact Cartesian products,
three-dimensional unequal-weight and interior supermodularity sharpness witnesses, the general
Golomb–Ismailov duality theorem on compact Hausdorff product spaces, and the finite Cartesian grid
supremum formulas under standard Lean axioms.

The reverse Golomb–Ismailov inequality is established directly from Urysohn partitions of unity on
the compact Hausdorff coordinate factors, tensor-product Markov interpolation operators on finite
Cartesian open box covers, finite-dimensional quotient Hahn–Banach separation, and Navada's
conformal minimal-cycle reduction, avoiding measure-theoretic prerequisites while applying to
arbitrary compact Hausdorff product spaces.

## Main declarations

* `ContinuousMap.bestCoordSumError_eq_zero_iff_mem_closure`,
  `ContinuousMap.coordSumSliceProj`, `ContinuousMap.isClosed_coordSumSubspace`,
  `ContinuousMap.bestCoordSumError_eq_zero_iff`,
  `ContinuousMap.bestCoordSumError_eq_zero_of_subsingleton_compl`: closure characterization of
  vanishing best approximation error, bounded coordinate-slice projections of norm at most
  $2n - 1$, unconditional norm-closedness of `coordSumSubspace` on compact products, and vanishing
  when at most one factor is nontrivial.
* `Finsupp.exists_isMinimalProjCycleVec`, `Finsupp.exists_isMinimalProjCycleVec_iff_of_pos`,
  `Finsupp.threeDimUnequalCycleVec`, `ContinuousMap.bubbleUnitSquare`: existence and exact factor
  characterization of minimal projection cycle-vectors, the five-point minimal projection cycle in
  $\{0, 1\}^3 \subset \mathbb{R}^3$ forcing unequal weight magnitudes, and the interior bivariate
  witness $f(x, y) = x(1 - x)y(1 - y)$ with zero corner difference and positive approximation
  error at least $1 / 64$.
* `ContinuousMap.bestCoordSumError_eq_sSup_golombRatio_minimal`,
  `ContinuousMap.bestCoordSumError_eq_sSup_golombRatio`,
  `ContinuousMap.bestCoordSumError_eq_sSup_golombRatio_orthonormal_rat`,
  `ContinuousMap.bestCoordSumError_eq_sSup_projCyclePairing_orthonormal_rat`: the Golomb–Ismailov
  duality theorem expressing $E(f, X)$ as the supremum of normalized Golomb ratios over minimal
  projection cycle-vectors, all projection cycle-vectors, and rational orthonormal minimal
  projection cycle-vectors.
* `ContinuousMap.bestCoordSumError_eq_sSup_finiteGrid`,
  `ContinuousMap.bestCoordSumError_eq_sSup_finiteGrid_superset`: representation of $E(f, X)$ as the
  supremum of finite-grid minimal-cycle errors over all nonempty finite Cartesian grids (and over
  all finite grids containing any prescribed finite coordinate subsets).
-/

public section

/-! ### 1. Closure characterization, slice projections, norm-closedness, and trivial factors -/

namespace ContinuousMap

section Topological

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]

/-- On an empty product space, every continuous real-valued function belongs to the coordinate-sum
subspace. -/
theorem mem_coordSumSubspace_of_isEmpty [IsEmpty (∀ i, X i)] (f : C(∀ i, X i, ℝ)) :
    f ∈ coordSumSubspace X := by
  refine mem_coordSumSubspace_iff.mpr ⟨0, ?_⟩
  ext x
  exact IsEmpty.elim ‹IsEmpty (∀ i, X i)› x

/-- On an empty product space, `coordSumSubspace X` equals the entire space $C(\prod_i X_i,
\mathbb{R})$. -/
theorem coordSumSubspace_eq_top_of_isEmpty [IsEmpty (∀ i, X i)] :
    coordSumSubspace X = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_coordSumSubspace_of_isEmpty f

private def updateSliceMap (a : ∀ i, X i) (j : Fin n) : C(X j, ∀ i, X i) where
  toFun ξ := Function.update a j ξ
  continuous_toFun := continuous_pi fun k ↦ by
    by_cases hkj : k = j
    · subst hkj
      simpa using continuous_id'
    · simpa [Function.update_of_ne hkj] using continuous_const

/-- If every coordinate factor outside a single index $i_0$ is a subsingleton, then every
continuous function on $\prod_i X_i$ belongs to the coordinate-sum subspace. -/
theorem mem_coordSumSubspace_of_subsingleton_compl {i₀ : Fin n}
    (h : ∀ j ≠ i₀, Subsingleton (X j)) (f : C(∀ i, X i, ℝ)) :
    f ∈ coordSumSubspace X := by
  by_cases hne : Nonempty (∀ i, X i)
  · rcases hne with ⟨a⟩
    let g : ∀ i, C(X i, ℝ) := fun i ↦
      if i = i₀ then f.comp (updateSliceMap a i) else 0
    refine mem_coordSumSubspace_iff.mpr ⟨g, ?_⟩
    ext x
    rw [coordSum_apply, Finset.sum_eq_single i₀]
    · simp only [g, ↓reduceIte, comp_apply, updateSliceMap]
      congr 1
      ext j
      change Function.update a i₀ (x i₀) j = x j
      by_cases hji : j = i₀
      · subst hji
        simp
      · rw [Function.update_of_ne hji]
        exact (h j hji).elim (a j) (x j)
    · intro j _ hji
      simp [g, hji]
    · intro hi₀
      exact False.elim (hi₀ (Finset.mem_univ i₀))
  · have hemp : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hne
    exact mem_coordSumSubspace_of_isEmpty f

/-- If every coordinate factor outside $i_0$ is a subsingleton, then `coordSumSubspace X` equals the
entire space $C(\prod_i X_i, \mathbb{R})$. -/
theorem coordSumSubspace_eq_top_of_subsingleton_compl {i₀ : Fin n}
    (h : ∀ j ≠ i₀, Subsingleton (X j)) :
    coordSumSubspace X = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_coordSumSubspace_of_subsingleton_compl h f

end Topological

section Compact

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]

/-- The best coordinate-sum uniform approximation error of $f$ is bounded above by $\|f\|$. -/
theorem bestCoordSumError_le_norm (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f ≤ ‖f‖ := by
  simpa using bestCoordSumError_le_norm_sub f 0

/-- The best uniform coordinate-sum approximation error vanishes if and only if $f$ belongs to the
uniform closure of `coordSumSubspace X` in $C(\prod_i X_i, \mathbb{R})$. -/
theorem bestCoordSumError_eq_zero_iff_mem_closure (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 ↔ f ∈ (coordSumSubspace X).topologicalClosure := by
  have hne : (coordSumSubspace X : Set C(∀ i, X i, ℝ)).Nonempty :=
    ⟨0, (coordSumSubspace X).zero_mem⟩
  rw [bestCoordSumError_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    (Metric.mem_closure_iff_infDist_zero hne).symm]

/-- On an empty product space, every continuous function has zero best coordinate-sum approximation
error. -/
theorem bestCoordSumError_eq_zero_of_isEmpty [IsEmpty (∀ i, X i)] (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 :=
  bestCoordSumError_eq_zero_of_mem (mem_coordSumSubspace_of_isEmpty f)

/-- If at most one factor outside $i_0$ has more than one point, then $E(f, X) = 0$. -/
theorem bestCoordSumError_eq_zero_of_subsingleton_compl {i₀ : Fin n}
    (h : ∀ j ≠ i₀, Subsingleton (X j)) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 :=
  bestCoordSumError_eq_zero_of_mem (mem_coordSumSubspace_of_subsingleton_compl h f)

/-- If $n \ge 1$ and at most one factor $X_i$ contains two or more points, then $E(f, X) = 0$ for
every $f \in C(\prod_i X_i, \mathbb{R})$. -/
theorem bestCoordSumError_eq_zero_of_forall_ne_subsingleton (hn : 0 < n)
    (h : ∀ i j : Fin n, i ≠ j → Subsingleton (X i) ∨ Subsingleton (X j))
    (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 := by
  by_cases hall : ∀ i : Fin n, Subsingleton (X i)
  · exact bestCoordSumError_eq_zero_of_subsingleton_compl (i₀ := ⟨0, hn⟩)
      (fun j _ ↦ hall j) f
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    refine bestCoordSumError_eq_zero_of_subsingleton_compl (i₀ := i₀) (fun j hji ↦ ?_) f
    rcases h i₀ j hji.symm with hsub | hsub
    · exact False.elim (hi₀ hsub)
    · exact hsub

private def sliceComponentsLinear (a : ∀ i, X i) (i₀ : Fin n) :
    C(∀ i, X i, ℝ) →ₗ[ℝ] ∀ j, C(X j, ℝ) where
  toFun f j :=
    if j = i₀ then f.comp (updateSliceMap a j)
    else f.comp (updateSliceMap a j) - ContinuousMap.const (X j) (f a)
  map_add' f₁ f₂ := by
    ext j ξ
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]; ring
  map_smul' c f := by
    ext j ξ
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]; ring

private theorem norm_coordSum_sliceComponents_le (a : ∀ i, X i) (i₀ : Fin n)
    (f : C(∀ i, X i, ℝ)) :
    ‖((coordSumLinearMap X).comp (sliceComponentsLinear a i₀)) f‖ ≤
      (2 * (n : ℝ) - 1) * ‖f‖ := by
  rw [LinearMap.comp_apply, coordSumLinearMap_apply]
  have hn_pos : 1 ≤ n := by have := i₀.isLt; omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have h2n : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  refine (norm_le _ (mul_nonneg h2n (norm_nonneg f))).mpr fun x ↦ ?_
  rw [coordSum_apply, Real.norm_eq_abs]
  have hmem : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
  rw [← Finset.add_sum_erase _ _ hmem]
  have hhead : |sliceComponentsLinear a i₀ f i₀ (x i₀)| ≤ ‖f‖ := by
    simp only [sliceComponentsLinear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, comp_apply]
    exact norm_coe_le_norm f _
  have htail : ∑ j ∈ Finset.univ.erase i₀, |sliceComponentsLinear a i₀ f j (x j)| ≤
      ((n : ℝ) - 1) * (2 * ‖f‖) := by
    calc
      ∑ j ∈ Finset.univ.erase i₀, |sliceComponentsLinear a i₀ f j (x j)|
          ≤ ∑ _j ∈ Finset.univ.erase i₀, (2 * ‖f‖) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
            simp only [sliceComponentsLinear, LinearMap.coe_mk, AddHom.coe_mk, hji, ↓reduceIte,
              sub_apply, comp_apply, const_apply]
            have h1 : |f (updateSliceMap a j (x j))| ≤ ‖f‖ := norm_coe_le_norm f _
            have h2 : |f a| ≤ ‖f‖ := norm_coe_le_norm f a
            linarith [abs_sub (f (updateSliceMap a j (x j))) (f a)]
      _ = ((Finset.univ.erase i₀).card : ℝ) * (2 * ‖f‖) := by simp
      _ = ((n : ℝ) - 1) * (2 * ‖f‖) := by
            have hcard : (Finset.univ.erase i₀).card = n - 1 := by
              rw [Finset.card_erase_of_mem hmem, Finset.card_fin]
            rw [hcard, Nat.cast_sub hn_pos, Nat.cast_one]
  calc
    |sliceComponentsLinear a i₀ f i₀ (x i₀) +
        ∑ j ∈ Finset.univ.erase i₀, sliceComponentsLinear a i₀ f j (x j)|
        ≤ |sliceComponentsLinear a i₀ f i₀ (x i₀)| +
            |∑ j ∈ Finset.univ.erase i₀, sliceComponentsLinear a i₀ f j (x j)| :=
          abs_add_le _ _
    _ ≤ |sliceComponentsLinear a i₀ f i₀ (x i₀)| +
          ∑ j ∈ Finset.univ.erase i₀, |sliceComponentsLinear a i₀ f j (x j)| :=
        add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ ‖f‖ + ((n : ℝ) - 1) * (2 * ‖f‖) := add_le_add hhead htail
    _ = (2 * (n : ℝ) - 1) * ‖f‖ := by ring

/-- The bounded linear coordinate-slice projection $P_{a, i_0} : C(\prod_i X_i, \mathbb{R}) \to
C(\prod_i X_i, \mathbb{R})$ associated to a basepoint $a \in \prod_i X_i$ and distinguished
coordinate $i_0$, sending $f$ to $x \mapsto f(a[i_0 \mapsto x_{i_0}]) + \sum_{j \neq i_0}
(f(a[j \mapsto x_j]) - f(a))$. -/
noncomputable def coordSumSliceProj (a : ∀ i, X i) (i₀ : Fin n) :
    C(∀ i, X i, ℝ) →L[ℝ] C(∀ i, X i, ℝ) :=
  LinearMap.mkContinuous
    ((coordSumLinearMap X).comp (sliceComponentsLinear a i₀))
    (2 * (n : ℝ) - 1)
    (norm_coordSum_sliceComponents_le a i₀)

@[simp, grind =]
theorem coordSumSliceProj_apply (a : ∀ i, X i) (i₀ : Fin n) (f : C(∀ i, X i, ℝ))
    (x : ∀ i, X i) :
    coordSumSliceProj a i₀ f x =
      f (Function.update a i₀ (x i₀)) +
        ∑ j ∈ Finset.univ.erase i₀, (f (Function.update a j (x j)) - f a) := by
  change ((coordSumLinearMap X).comp (sliceComponentsLinear a i₀)) f x = _
  rw [LinearMap.comp_apply, coordSumLinearMap_apply, coordSum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [sliceComponentsLinear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, comp_apply,
    updateSliceMap]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  simp [hji]

theorem coordSumSliceProj_def (a : ∀ i, X i) (i₀ : Fin n) (f : C(∀ i, X i, ℝ)) :
    ⇑(coordSumSliceProj a i₀ f) = fun x ↦
      f (Function.update a i₀ (x i₀)) +
        ∑ j ∈ Finset.univ.erase i₀, (f (Function.update a j (x j)) - f a) := by
  ext x
  exact coordSumSliceProj_apply a i₀ f x

theorem coordSumSliceProj_mem (a : ∀ i, X i) (i₀ : Fin n) (f : C(∀ i, X i, ℝ)) :
    coordSumSliceProj a i₀ f ∈ coordSumSubspace X := by
  have heq : coordSumSliceProj a i₀ f = coordSum (sliceComponentsLinear a i₀ f) := by
    change ((coordSumLinearMap X).comp (sliceComponentsLinear a i₀)) f = _
    rw [LinearMap.comp_apply, coordSumLinearMap_apply]
  rw [heq]
  exact coordSum_mem_coordSumSubspace (sliceComponentsLinear a i₀ f)

/-- Operator norm bound $\|P_{a, i_0}\| \le 2n - 1$ for the coordinate-slice projection. -/
theorem norm_coordSumSliceProj_le (a : ∀ i, X i) (i₀ : Fin n) :
    ‖coordSumSliceProj a i₀‖ ≤ 2 * (n : ℝ) - 1 := by
  have hn_pos : 1 ≤ n := by have := i₀.isLt; omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  exact LinearMap.mkContinuous_norm_le _ (by linarith) _

theorem coordSumSliceProj_coordSum (a : ∀ i, X i) (i₀ : Fin n) (g : ∀ i, C(X i, ℝ)) :
    coordSumSliceProj a i₀ (coordSum g) = coordSum g := by
  ext x
  rw [coordSumSliceProj_apply]
  have hslice (j : Fin n) (ξ : X j) :
      coordSum g (Function.update a j ξ) =
        g j ξ + ∑ k ∈ Finset.univ.erase j, g k (a k) := by
    rw [coordSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self, add_right_inj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hbase (j : Fin n) :
      coordSum g a = g j (a j) + ∑ k ∈ Finset.univ.erase j, g k (a k) := by
    rw [coordSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiff : ∀ j ∈ Finset.univ.erase i₀,
      coordSum g (Function.update a j (x j)) - coordSum g a = g j (x j) - g j (a j) := by
    intro j _
    rw [hslice j (x j), hbase j]
    ring
  rw [hslice i₀ (x i₀), Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, coordSum_apply]
  have htot : g i₀ (x i₀) + ∑ j ∈ Finset.univ.erase i₀, g j (x j) = ∑ j, g j (x j) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ g j (x j)) (Finset.mem_univ i₀)
  linarith

theorem coordSumSliceProj_eq_self_iff (a : ∀ i, X i) (i₀ : Fin n) (f : C(∀ i, X i, ℝ)) :
    coordSumSliceProj a i₀ f = f ↔ f ∈ coordSumSubspace X := by
  refine ⟨fun h ↦ h ▸ coordSumSliceProj_mem a i₀ f, fun hf ↦ ?_⟩
  rcases mem_coordSumSubspace_iff.mp hf with ⟨g, rfl⟩
  exact coordSumSliceProj_coordSum a i₀ g

/-- On any Cartesian product of compact topological spaces, the coordinate-sum subspace
`coordSumSubspace X` is norm-closed in $C(\prod_i X_i, \mathbb{R})$. -/
theorem isClosed_coordSumSubspace :
    IsClosed (coordSumSubspace X : Set C(∀ i, X i, ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have hbot : (coordSumSubspace X : Set C(∀ i : Fin 0, X i, ℝ)) = {0} := by
      ext f
      simp only [SetLike.mem_coe, mem_coordSumSubspace_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hf ↦ ⟨0, by rw [hf, coordSum_zero]⟩⟩
      rintro ⟨g, rfl⟩
      ext x
      simp [coordSum_apply]
    rw [hbot]
    exact isClosed_singleton
  · by_cases hne : Nonempty (∀ i, X i)
    · rcases hne with ⟨a⟩
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have heq : (coordSumSubspace X : Set C(∀ i, X i, ℝ)) =
          {f | coordSumSliceProj a i₀ f = f} := by
        ext f
        exact (coordSumSliceProj_eq_self_iff a i₀ f).symm
      rw [heq]
      exact isClosed_eq (coordSumSliceProj a i₀).continuous continuous_id
    · have hemp : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hne
      rw [coordSumSubspace_eq_top_of_isEmpty]
      exact isClosed_univ

/-- On any Cartesian product of compact topological spaces, the best coordinate-sum approximation
error $E(f, X)$ vanishes if and only if $f$ belongs to `coordSumSubspace X`. -/
theorem bestCoordSumError_eq_zero_iff (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 ↔ f ∈ coordSumSubspace X := by
  rw [bestCoordSumError_eq_zero_iff_mem_closure,
    isClosed_coordSumSubspace.submodule_topologicalClosure_eq]

end Compact

end ContinuousMap

/-! ### 2. Weak-cycle minimality, cycle existence, 3D unequal weights, and sharpness -/

namespace Finsupp

section CycleCharacterization

variable {n : ℕ} {X : Fin n → Type*}

/-- A finite set $p \subseteq \prod_i X_i$ is a minimal projection cycle if and only if $p$ is
minimal with respect to inclusion among weak projection cycles. -/
theorem isMinimalProjectionCycle_iff_minimal_weak {p : Finset (∀ i, X i)} :
    IsMinimalProjectionCycle p ↔
      IsWeakProjectionCycle p ∧
        ∀ q : Finset (∀ i, X i), IsWeakProjectionCycle q →
          (q : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) → q = p := by
  rw [isMinimalProjectionCycle_def]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp.isWeakProjectionCycle, fun q hq hqp ↦ ?_⟩,
    fun ⟨hpw, hmin⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hrq⟩ := isWeakProjectionCycle_iff_exists_isProjectionCycle.mp hq
    have hrp : r = p := hmin r hr (hrq.trans hqp)
    exact Finset.Subset.antisymm (Finset.coe_subset.mp hqp)
      (hrp ▸ Finset.coe_subset.mp hrq)
  · obtain ⟨r, hr, hrp⟩ := isWeakProjectionCycle_iff_exists_isProjectionCycle.mp hpw
    have hrp_eq : r = p := hmin r hr.isWeakProjectionCycle hrp
    exact ⟨hrp_eq ▸ hr, fun q hq hqp ↦ hmin q hq.isWeakProjectionCycle hqp⟩

/-- For $n \ge 2$, every projection cycle has cardinality at least $4$. -/
theorem four_le_card_of_isProjectionCycle (hn : 2 ≤ n) {p : Finset (∀ i, X i)}
    (hp : IsProjectionCycle p) : 4 ≤ p.card :=
  hp.four_le_card (by omega)

theorem projCycleL1Norm_single (x : ∀ i, X i) (c : ℝ) :
    projCycleL1Norm (single x c) = |c| := by
  rw [projCycleL1Norm_def, sum_single_index abs_zero]

/-- The four-point alternating minimal projection cycle-vector supported in a two-factor slice
through a basepoint $a \in \prod_i X_i$ along distinct coordinates $i_1 \neq i_2$. -/
noncomputable def twoFactorRectCycleVec (a : ∀ i, X i) (i₁ i₂ : Fin n)
    (x₀ x₁ : X i₁) (y₀ y₁ : X i₂) : (∀ i, X i) →₀ ℝ :=
  single (Function.update (Function.update a i₁ x₁) i₂ y₁) 1 -
    single (Function.update (Function.update a i₁ x₁) i₂ y₀) 1 -
    single (Function.update (Function.update a i₁ x₀) i₂ y₁) 1 +
    single (Function.update (Function.update a i₁ x₀) i₂ y₀) 1

/-- Any four-point rectangular slice cycle through $a$ along distinct coordinates $i_1 \neq i_2$
with $x_0 \neq x_1$ and $y_0 \neq y_1$ is a minimal projection cycle-vector. -/
theorem isMinimalProjCycleVec_twoFactorRectCycleVec (a : ∀ i, X i) {i₁ i₂ : Fin n}
    (hi : i₁ ≠ i₂) {x₀ x₁ : X i₁} (hx : x₀ ≠ x₁) {y₀ y₁ : X i₂} (hy : y₀ ≠ y₁) :
    IsMinimalProjCycleVec (twoFactorRectCycleVec a i₁ i₂ x₀ x₁ y₀ y₁) := by
  classical
  let p00 := Function.update (Function.update a i₁ x₀) i₂ y₀
  let p01 := Function.update (Function.update a i₁ x₀) i₂ y₁
  let p10 := Function.update (Function.update a i₁ x₁) i₂ y₀
  let p11 := Function.update (Function.update a i₁ x₁) i₂ y₁
  let w := twoFactorRectCycleVec a i₁ i₂ x₀ x₁ y₀ y₁
  have hw_eq : w = single p11 1 - single p10 1 - single p01 1 + single p00 1 := rfl
  have hmarg : IsMarginalZero w := by
    rw [isMarginalZero_def]
    intro k
    rw [← lmapDomain_apply ℝ ℝ (fun x : ∀ j, X j ↦ x k), hw_eq, map_add, map_sub, map_sub]
    simp only [lmapDomain_apply, mapDomain_single]
    by_cases hk₂ : k = i₂
    · subst hk₂
      simp only [p11, p10, p01, p00, Function.update_self]
      abel
    · by_cases hk₁ : k = i₁
      · subst hk₁
        simp only [p11, p10, p01, p00, Function.update_of_ne hk₂, Function.update_self]
        abel
      · simp only [p11, p10, p01, p00, Function.update_of_ne hk₂, Function.update_of_ne hk₁]
        abel
  have hp11_00 : p11 ≠ p00 := fun h ↦ hx (by
    have h1 := congr_fun h i₁
    simpa [p11, p00, Function.update_of_ne hi] using h1.symm)
  have hp10_00 : p10 ≠ p00 := fun h ↦ hx (by
    have h1 := congr_fun h i₁
    simpa [p10, p00, Function.update_of_ne hi] using h1.symm)
  have hp01_00 : p01 ≠ p00 := fun h ↦ hy (by
    have h2 := congr_fun h i₂
    simpa [p01, p00] using h2.symm)
  have hw0 : w ≠ 0 := by
    intro hzero
    have hval : w p00 = 0 := by simp [hzero]
    rw [hw_eq] at hval
    simp only [coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      hp11_00, hp10_00, hp01_00, ↓reduceIte] at hval
    norm_num at hval
  have hw_cyc : IsProjCycleVec w := (isProjCycleVec_def w).mpr ⟨hw0, hmarg⟩
  have hsupp_sub : w.support ⊆ {p00, p01, p10, p11} := by
    intro z hz
    have hne := mem_support_iff.mp hz
    rw [hw_eq] at hne
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h00, h01, h10, h11⟩ := hnot
    apply hne
    simp [Ne.symm h00, Ne.symm h01, Ne.symm h10, Ne.symm h11]
  have hcard : w.support.card ≤ 4 := by
    calc
      w.support.card ≤ ({p00, p01, p10, p11} : Finset (∀ i, X i)).card :=
        Finset.card_le_card hsupp_sub
      _ ≤ 4 := (Finset.card_insert_le _ _).trans <|
        Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
          Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1) 1
  exact (isMinimalProjCycleVec_def w).mpr ⟨hw_cyc,
    hw_cyc.isProjectionCycle_support.isMinimalProjectionCycle_of_card_le_four
      (Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact i₁.elim0) hcard⟩

/-- Whenever $\prod_i X_i$ is nonempty and at least two distinct coordinate factors $X_{i_1},
X_{i_2}$ are nontrivial, there exists a minimal projection cycle-vector on $\prod_i X_i$. -/
theorem exists_isMinimalProjCycleVec [Nonempty (∀ i, X i)] {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    [Nontrivial (X i₁)] [Nontrivial (X i₂)] :
    ∃ w : (∀ i, X i) →₀ ℝ, IsMinimalProjCycleVec w := by
  obtain ⟨a⟩ := ‹Nonempty (∀ i, X i)›
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne (X i₁)
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne (X i₂)
  exact ⟨twoFactorRectCycleVec a i₁ i₂ x₀ x₁ y₀ y₁,
    isMinimalProjCycleVec_twoFactorRectCycleVec a hi hx hy⟩

/-- Exact characterization of existence of minimal projection cycle-vectors for $n \ge 1$: a
minimal projection cycle-vector exists on $\prod_{i=1}^n X_i$ if and only if $\prod_{i=1}^n X_i$
is nonempty and at least two distinct factors $X_{i_1}, X_{i_2}$ are nontrivial. -/
theorem exists_isMinimalProjCycleVec_iff_of_pos (hn : 0 < n) :
    (∃ w : (∀ i, X i) →₀ ℝ, IsMinimalProjCycleVec w) ↔
      Nonempty (∀ i, X i) ∧
        ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ Nontrivial (X i₁) ∧ Nontrivial (X i₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨hw0, hmarg⟩ := (isProjCycleVec_def w).mp hw.isProjCycleVec
    obtain ⟨x₀, hx₀⟩ := support_nonempty_iff.mpr hw0
    refine ⟨⟨x₀⟩, ?_⟩
    let i₁ : Fin n := ⟨0, hn⟩
    obtain ⟨x₁, hx₁, hne₁₀, hcoord₁, _⟩ := hmarg.exists_mem_support_mul_neg hx₀ i₁
    obtain ⟨i₂, hi₂_ne⟩ := Function.ne_iff.mp hne₁₀
    have hii : i₁ ≠ i₂ := fun h ↦ hi₂_ne (h ▸ hcoord₁)
    have hnt₂ : Nontrivial (X i₂) := ⟨⟨x₁ i₂, x₀ i₂, hi₂_ne⟩⟩
    obtain ⟨x₂, _, hne₂₀, hcoord₂, _⟩ := hmarg.exists_mem_support_mul_neg hx₀ i₂
    obtain ⟨i₃, hi₃_ne⟩ := Function.ne_iff.mp hne₂₀
    have hi₃_ne_i₂ : i₃ ≠ i₂ := fun h ↦ hi₃_ne (h ▸ hcoord₂)
    exact ⟨i₃, i₂, hi₃_ne_i₂, ⟨⟨x₂ i₃, x₀ i₃, hi₃_ne⟩⟩, hnt₂⟩
  · rintro ⟨hne, i₁, i₂, hi, hnt₁, hnt₂⟩
    exact @exists_isMinimalProjCycleVec n X hne i₁ i₂ hi hnt₁ hnt₂

end CycleCharacterization

section ThreeDimUnequalBenchmark

/-- The five-point set $\{(0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,1,1)\} \subseteq \mathbb{R}^3$. -/
noncomputable def threeDimUnequalCycle : Finset (Fin 3 → ℝ) :=
  by classical exact {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]}

/-- The five-point unequal-weight projection cycle-vector
$2\delta_{(0,0,0)} - \delta_{(1,0,0)} - \delta_{(0,1,0)} - \delta_{(0,0,1)} + \delta_{(1,1,1)}$
on $\mathbb{R}^3$. -/
noncomputable def threeDimUnequalCycleVec : (Fin 3 → ℝ) →₀ ℝ :=
  single ![0, 0, 0] 2 - single ![1, 0, 0] 1 - single ![0, 1, 0] 1 -
    single ![0, 0, 1] 1 + single ![1, 1, 1] 1

theorem threeDimUnequalCycleVec_def :
    threeDimUnequalCycleVec =
      single ![0, 0, 0] 2 - single ![1, 0, 0] 1 - single ![0, 1, 0] 1 -
        single ![0, 0, 1] 1 + single ![1, 1, 1] 1 := by
  rfl

private theorem threeDimUnequalPoints_distinct :
    (![0, 0, 0] : Fin 3 → ℝ) ≠ ![1, 0, 0] ∧
    (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] ∧
    (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 0, 1] ∧
    (![0, 0, 0] : Fin 3 → ℝ) ≠ ![1, 1, 1] ∧
    (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] ∧
    (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 0, 1] ∧
    (![1, 0, 0] : Fin 3 → ℝ) ≠ ![1, 1, 1] ∧
    (![0, 1, 0] : Fin 3 → ℝ) ≠ ![0, 0, 1] ∧
    (![0, 1, 0] : Fin 3 → ℝ) ≠ ![1, 1, 1] ∧
    (![0, 0, 1] : Fin 3 → ℝ) ≠ ![1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun h 0; norm_num at this
  · intro h; have := congr_fun h 1; norm_num at this
  · intro h; have := congr_fun h 2; norm_num at this
  · intro h; have := congr_fun h 0; norm_num at this
  · intro h; have := congr_fun h 0; norm_num at this
  · intro h; have := congr_fun h 0; norm_num at this
  · intro h; have := congr_fun h 1; norm_num at this
  · intro h; have := congr_fun h 1; norm_num at this
  · intro h; have := congr_fun h 0; norm_num at this
  · intro h; have := congr_fun h 0; norm_num at this

theorem threeDimUnequalCycleVec_eval :
    threeDimUnequalCycleVec ![0, 0, 0] = 2 ∧
    threeDimUnequalCycleVec ![1, 0, 0] = -1 ∧
    threeDimUnequalCycleVec ![0, 1, 0] = -1 ∧
    threeDimUnequalCycleVec ![0, 0, 1] = -1 ∧
    threeDimUnequalCycleVec ![1, 1, 1] = 1 := by
  obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := threeDimUnequalPoints_distinct
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, d01.symm, d02.symm, d03.symm, d04.symm, ↓reduceIte]
    norm_num
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, d01, d12.symm, d13.symm, d14.symm, ↓reduceIte]
    norm_num
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, d02, d12, d23.symm, d24.symm, ↓reduceIte]
    norm_num
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, d03, d13, d23, d34.symm, ↓reduceIte]
    norm_num
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, d04, d14, d24, d34, ↓reduceIte]
    norm_num

theorem support_threeDimUnequalCycleVec :
    threeDimUnequalCycleVec.support = threeDimUnequalCycle := by
  classical
  obtain ⟨e0, e1, e2, e3, e4⟩ := threeDimUnequalCycleVec_eval
  ext p
  simp only [mem_support_iff, threeDimUnequalCycle, Finset.mem_insert, Finset.mem_singleton]
  by_cases hp0 : p = ![0, 0, 0]
  · subst hp0; simp [e0]
  by_cases hp1 : p = ![1, 0, 0]
  · subst hp1; simp [e1]
  by_cases hp2 : p = ![0, 1, 0]
  · subst hp2; simp [e2]
  by_cases hp3 : p = ![0, 0, 1]
  · subst hp3; simp [e3]
  by_cases hp4 : p = ![1, 1, 1]
  · subst hp4; simp [e4]
  · simp only [threeDimUnequalCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply,
      single_apply, Ne.symm hp0, Ne.symm hp1, Ne.symm hp2, Ne.symm hp3, Ne.symm hp4, ↓reduceIte,
      hp0, hp1, hp2, hp3, hp4, or_self]
    norm_num

theorem card_threeDimUnequalCycle : threeDimUnequalCycle.card = 5 := by
  classical
  obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := threeDimUnequalPoints_distinct
  simp only [threeDimUnequalCycle]
  rw [Finset.card_insert_of_notMem (by simp [d01, d02, d03, d04])]
  rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14])]
  rw [Finset.card_insert_of_notMem (by simp [d23, d24])]
  rw [Finset.card_insert_of_notMem (by simp [d34])]
  simp

theorem isMarginalZero_threeDimUnequalCycleVec :
    IsMarginalZero threeDimUnequalCycleVec := by
  rw [isMarginalZero_def]
  intro i
  rw [← lmapDomain_apply ℝ ℝ (fun x : Fin 3 → ℝ ↦ x i), threeDimUnequalCycleVec_def,
    map_add, map_sub, map_sub, map_sub]
  simp only [lmapDomain_apply, mapDomain_single]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, single_add]
      abel

private theorem marginalZero_relations_on_threeDimUnequalCycle {u : (Fin 3 → ℝ) →₀ ℝ}
    (hu : IsMarginalZero u)
    (hsub : (u.support : Set (Fin 3 → ℝ)) ⊆ (threeDimUnequalCycle : Set (Fin 3 → ℝ))) :
    u ![1, 0, 0] = -u ![1, 1, 1] ∧
    u ![0, 1, 0] = -u ![1, 1, 1] ∧
    u ![0, 0, 1] = -u ![1, 1, 1] ∧
    u ![0, 0, 0] = 2 * u ![1, 1, 1] := by
  classical
  obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := threeDimUnequalPoints_distinct
  have hsum_all (i : Fin 3) (ξ : ℝ) :
      u ![0, 0, 0] * (if (![0, 0, 0] : Fin 3 → ℝ) i = ξ then 1 else 0) +
      u ![1, 0, 0] * (if (![1, 0, 0] : Fin 3 → ℝ) i = ξ then 1 else 0) +
      u ![0, 1, 0] * (if (![0, 1, 0] : Fin 3 → ℝ) i = ξ then 1 else 0) +
      u ![0, 0, 1] * (if (![0, 0, 1] : Fin 3 → ℝ) i = ξ then 1 else 0) +
      u ![1, 1, 1] * (if (![1, 1, 1] : Fin 3 → ℝ) i = ξ then 1 else 0) = 0 := by
    have hf := hu.sum_filter_eq_zero i threeDimUnequalCycle hsub ξ
    rw [Finset.sum_filter] at hf
    simp only [threeDimUnequalCycle] at hf
    rw [Finset.sum_insert (by simp [d01, d02, d03, d04])] at hf
    rw [Finset.sum_insert (by simp [d12, d13, d14])] at hf
    rw [Finset.sum_insert (by simp [d23, d24])] at hf
    rw [Finset.sum_insert (by simp [d34]), Finset.sum_singleton] at hf
    have hite (p : Fin 3 → ℝ) :
        (if p i = ξ then u p else 0) = u p * (if p i = ξ then 1 else 0) := by
      split_ifs <;> ring
    rw [hite, hite, hite, hite, hite] at hf
    linarith
  have eq1 := hsum_all 0 1
  have eq2 := hsum_all 1 1
  have eq3 := hsum_all 2 1
  have eq0 := hsum_all 0 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at eq1 eq2 eq3 eq0
  norm_num at eq1 eq2 eq3 eq0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The five-point configuration `threeDimUnequalCycle` in $\{0, 1\}^3 \subset \mathbb{R}^3$ is a
minimal projection cycle. -/
theorem isMinimalProjectionCycle_threeDimUnequalCycle :
    IsMinimalProjectionCycle threeDimUnequalCycle := by
  classical
  have h0 : threeDimUnequalCycleVec ≠ 0 := by
    rw [← support_nonempty_iff, support_threeDimUnequalCycleVec]
    simp [threeDimUnequalCycle]
  have hcyc : IsProjectionCycle threeDimUnequalCycle :=
    (isProjectionCycle_def _).mpr
      ⟨threeDimUnequalCycleVec,
        (isProjCycleVec_def _).mpr ⟨h0, isMarginalZero_threeDimUnequalCycleVec⟩,
        support_threeDimUnequalCycleVec⟩
  rw [isMinimalProjectionCycle_def]
  refine ⟨hcyc, fun q hq hqp ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := (isProjectionCycle_def q).mp hq
  obtain ⟨hu0, humarg⟩ := (isProjCycleVec_def u).mp hu
  obtain ⟨r1, r2, r3, r0⟩ := marginalZero_relations_on_threeDimUnequalCycle humarg hqp
  have hc_ne : u ![1, 1, 1] ≠ 0 := by
    intro hc0
    apply hu0
    ext x
    rw [zero_apply]
    by_cases hx : x ∈ threeDimUnequalCycle
    · simp only [threeDimUnequalCycle, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
    · by_contra hux
      exact hx (hqp (mem_support_iff.mpr hux))
  refine Finset.Subset.antisymm (Finset.coe_subset.mp hqp) fun x hx ↦ mem_support_iff.mpr ?_
  simp only [threeDimUnequalCycle, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [r0]; exact mul_ne_zero two_ne_zero hc_ne
  · rw [r1]; exact neg_ne_zero.mpr hc_ne
  · rw [r2]; exact neg_ne_zero.mpr hc_ne
  · rw [r3]; exact neg_ne_zero.mpr hc_ne
  · exact hc_ne

/-- The five-point vector `threeDimUnequalCycleVec` in $\mathbb{R}^3$ is a minimal projection
cycle-vector. -/
theorem isMinimalProjCycleVec_threeDimUnequalCycleVec :
    IsMinimalProjCycleVec threeDimUnequalCycleVec := by
  have h0 : threeDimUnequalCycleVec ≠ 0 := by
    rw [← support_nonempty_iff, support_threeDimUnequalCycleVec]
    simp [threeDimUnequalCycle]
  exact (isMinimalProjCycleVec_def _).mpr
    ⟨(isProjCycleVec_def _).mpr ⟨h0, isMarginalZero_threeDimUnequalCycleVec⟩,
      support_threeDimUnequalCycleVec ▸ isMinimalProjectionCycle_threeDimUnequalCycle⟩

/-- Every projection cycle-vector supported on the five-point minimal cycle
`threeDimUnequalCycle` in $\mathbb{R}^3$ carries weights of strictly unequal nonzero magnitudes
($|w(0, 0, 0)| = 2 |w(1, 1, 1)| \neq |w(1, 1, 1)|$). -/
theorem not_const_abs_on_threeDimUnequalCycle {w : (Fin 3 → ℝ) →₀ ℝ}
    (hw : IsProjCycleVec w)
    (hsub : (w.support : Set (Fin 3 → ℝ)) ⊆ (threeDimUnequalCycle : Set (Fin 3 → ℝ))) :
    |w ![0, 0, 0]| = 2 * |w ![1, 1, 1]| ∧ |w ![0, 0, 0]| ≠ |w ![1, 1, 1]| := by
  obtain ⟨hw0, hwmarg⟩ := (isProjCycleVec_def w).mp hw
  obtain ⟨r1, r2, r3, r0⟩ := marginalZero_relations_on_threeDimUnequalCycle hwmarg hsub
  have hc_ne : w ![1, 1, 1] ≠ 0 := by
    intro hc0
    apply hw0
    ext x
    rw [zero_apply]
    by_cases hx : x ∈ threeDimUnequalCycle
    · simp only [threeDimUnequalCycle, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
    · by_contra hwx
      exact hx (hsub (mem_support_iff.mpr hwx))
  have habs : |w ![0, 0, 0]| = 2 * |w ![1, 1, 1]| := by
    rw [r0, abs_mul, abs_of_pos two_pos]
  have hpos : 0 < |w ![1, 1, 1]| := abs_pos.mpr hc_ne
  exact ⟨habs, by linarith⟩

end ThreeDimUnequalBenchmark

end Finsupp

namespace ContinuousMap

section BubbleSharpness

/-- The interior bivariate bubble function $(x, y) \mapsto x(1 - x)y(1 - y)$ on $[0, 1]^2$, which
vanishes at all four corners of $[0, 1]^2$ while having positive coordinate-sum approximation error.
-/
def bubbleUnitSquare : C(Fin 2 → Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := (p 0 : ℝ) * (1 - (p 0 : ℝ)) * ((p 1 : ℝ) * (1 - (p 1 : ℝ)))
  continuous_toFun := by
    have c0 : Continuous fun p : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (p 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have c1 : Continuous fun p : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (p 1 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 1)
    exact (c0.mul (continuous_const.sub c0)).mul (c1.mul (continuous_const.sub c1))

@[simp, grind =]
theorem bubbleUnitSquare_apply (p : Fin 2 → Set.Icc (0 : ℝ) 1) :
    bubbleUnitSquare p = (p 0 : ℝ) * (1 - (p 0 : ℝ)) * ((p 1 : ℝ) * (1 - (p 1 : ℝ))) := by
  rfl

theorem bubbleUnitSquare_def :
    ⇑bubbleUnitSquare = fun p ↦ (p 0 : ℝ) * (1 - (p 0 : ℝ)) * ((p 1 : ℝ) * (1 - (p 1 : ℝ))) := by
  rfl

/-- Interior hypothesis-sharpness witness for rectangularly supermodular approximation: for
$f_2(x, y) = x(1 - x)y(1 - y)$ on $[0, 1]^2$, the four-corner mixed-difference formula vanishes
whereas $E(f_2, [0, 1]^2) \ge 1 / 64 > 0$. -/
theorem bestCoordSumError_bubbleUnitSquare_ge :
    1 / 64 ≤ bestCoordSumError bubbleUnitSquare ∧
      (bubbleUnitSquare ![1, 1] - bubbleUnitSquare ![1, 0] -
        bubbleUnitSquare ![0, 1] + bubbleUnitSquare ![0, 0]) / 4 = 0 ∧
      bestCoordSumError bubbleUnitSquare ≠
        (bubbleUnitSquare ![1, 1] - bubbleUnitSquare ![1, 0] -
          bubbleUnitSquare ![0, 1] + bubbleUnitSquare ![0, 0]) / 4 := by
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have hne : (0 : Set.Icc (0 : ℝ) 1) ≠ half := by
    intro h
    have hval : ((0 : Set.Icc (0 : ℝ) 1) : ℝ) = (half : ℝ) := congr_arg Subtype.val h
    change (0 : ℝ) = 1 / 2 at hval
    norm_num at hval
  have hle :=
    golombRatio_le_bestCoordSumError (Finsupp.isMarginalZero_rectCycleVec 0 half 0 half)
      bubbleUnitSquare
  rw [Finsupp.golombRatio_rectCycleVec hne hne bubbleUnitSquare] at hle
  have hval :
      (bubbleUnitSquare ![half, half] - bubbleUnitSquare ![half, 0] -
        bubbleUnitSquare ![0, half] + bubbleUnitSquare ![0, 0]) / 4 = 1 / 64 := by
    simp only [bubbleUnitSquare_apply, Matrix.cons_val_zero, Matrix.cons_val_one, half]
    norm_num
  have hbound : 1 / 64 ≤ bestCoordSumError bubbleUnitSquare := hval ▸ hle
  have hcorner :
      (bubbleUnitSquare ![1, 1] - bubbleUnitSquare ![1, 0] -
        bubbleUnitSquare ![0, 1] + bubbleUnitSquare ![0, 0]) / 4 = 0 := by
    simp only [bubbleUnitSquare_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hbound, hcorner, by linarith⟩

end BubbleSharpness

/-! ### 3. Golomb–Ismailov duality theorem -/

section GolombIsmailovDuality

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]

/-- Upper boundedness of normalized Golomb ratios over all projection cycle-vectors. -/
theorem bddAbove_golombRatio (f : C(∀ i, X i, ℝ)) :
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  refine ⟨bestCoordSumError f, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact golombRatio_le_bestCoordSumError hw.isMarginalZero f

/-- Upper boundedness of normalized Golomb ratios over all minimal projection cycle-vectors. -/
theorem bddAbove_golombRatio_minimal (f : C(∀ i, X i, ℝ)) :
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  refine ⟨bestCoordSumError f, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f

/-- Upper boundedness of normalized Golomb ratios over rational orthonormal minimal projection
cycle-vectors. -/
theorem bddAbove_golombRatio_orthonormal_rat (f : C(∀ i, X i, ℝ)) :
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
        (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.golombRatio w f} := by
  refine ⟨bestCoordSumError f, ?_⟩
  rintro r ⟨w, hw, _, _, rfl⟩
  exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f

/-- Upper boundedness of duality pairings over rational orthonormal minimal projection
cycle-vectors. -/
theorem bddAbove_projCyclePairing_orthonormal_rat (f : C(∀ i, X i, ℝ)) :
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
        (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.projCyclePairing w f} := by
  refine ⟨bestCoordSumError f, ?_⟩
  rintro r ⟨w, hw_min, hw_orth, _, rfl⟩
  rw [← hw_orth.golombRatio_eq_pairing f]
  exact golombRatio_le_bestCoordSumError hw_min.isProjCycleVec.isMarginalZero f

private theorem sSup_le_bestCoordSumError_of_forall {R : Set ℝ} (f : C(∀ i, X i, ℝ))
    (hR : ∀ r ∈ R, r ≤ bestCoordSumError f) : sSup R ≤ bestCoordSumError f := by
  by_cases hne : R.Nonempty
  · exact csSup_le hne hR
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact bestCoordSumError_nonneg f

private theorem sSup_nonneg_of_neg_mem {R : Set ℝ} (hbdd : BddAbove R)
    (hneg : ∀ r ∈ R, -r ∈ R) : 0 ≤ sSup R := by
  by_cases hne : R.Nonempty
  · rcases hne with ⟨r, hr⟩
    have h1 : r ≤ sSup R := le_csSup hbdd hr
    have h2 : -r ≤ sSup R := le_csSup hbdd (hneg r hr)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private theorem golombRatio_le_sSup_orthonormal_rat {w : (∀ i, X i) →₀ ℝ}
    (hw : Finsupp.IsProjCycleVec w) (f : C(∀ i, X i, ℝ)) :
    Finsupp.golombRatio w f ≤
      sSup {r : ℝ | ∃ u : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec u ∧ Finsupp.IsOrthonormalProjCycleVec u ∧
          (∀ x, ∃ q : ℚ, u x = q) ∧ r = Finsupp.golombRatio u f} := by
  obtain ⟨u, hu_min, _, _, hle⟩ := hw.exists_isMinimalProjCycleVec_golombRatio_le f
  have hpos : 0 < Finsupp.projCycleL1Norm u :=
    Finsupp.projCycleL1Norm_pos_iff.mpr hu_min.isProjCycleVec.ne_zero
  let u' := (Finsupp.projCycleL1Norm u)⁻¹ • u
  have hu'_min : Finsupp.IsMinimalProjCycleVec u' := hu_min.smul (inv_ne_zero hpos.ne')
  have hu'_orth : Finsupp.IsOrthonormalProjCycleVec u' :=
    hu_min.isProjCycleVec.isOrthonormalProjCycleVec_normalize
  obtain ⟨u₀, _, _, hu₀_rat, hu₀_uniq⟩ :=
    hu_min.isMinimalProjectionCycle_support.exists_orthonormal_rat
  have hu'_sub : (u'.support : Set (∀ i, X i)) ⊆ (u.support : Set (∀ i, X i)) := by
    rw [Finsupp.support_smul_eq (inv_ne_zero hpos.ne')]
  have hu'_rat : ∀ x, ∃ q : ℚ, u' x = q := by
    rcases hu₀_uniq u' hu'_orth hu'_sub with rfl | hu'_neg
    · exact hu₀_rat
    · intro x
      obtain ⟨q, hq⟩ := hu₀_rat x
      exact ⟨-q, by rw [hu'_neg, Finsupp.coe_neg, Pi.neg_apply, hq, Rat.cast_neg]⟩
  have hscale : Finsupp.golombRatio u' f = Finsupp.golombRatio u f :=
    Finsupp.golombRatio_smul_pos (inv_pos.mpr hpos) u f
  exact hle.trans (hscale ▸ le_csSup (bddAbove_golombRatio_orthonormal_rat f)
    ⟨u', hu'_min, hu'_orth, hu'_rat, rfl⟩)

/-! #### Elementary Urysohn partition-of-unity + quotient Hahn–Banach reverse inequality -/

private theorem exists_finite_box_refinement (a₀ : ∀ i, X i)
    (f : C(∀ i, X i, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i) (a : ∀ i, Fin (m i) → X i)
      (W : ∀ i, Fin (m i) → Set (X i)),
      (∀ i k, IsOpen (W i k)) ∧
      (∀ i, (Set.univ : Set (X i)) ⊆ ⋃ k : Fin (m i), W i k) ∧
      (∀ (k : ∀ i, Fin (m i)) (x : ∀ i, X i),
        (∀ i, x i ∈ W i (k i)) → |f x - f (fun i ↦ a i (k i))| ≤ ε) := by
  classical
  have hbox : ∀ x : ∀ i, X i, ∃ V : ∀ i, Set (X i),
      (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧
      Set.univ.pi V ⊆ {y | |f y - f x| < ε / 2} := by
    intro x
    have hopen : IsOpen {y : ∀ i, X i | |f y - f x| < ε / 2} :=
      isOpen_lt (Continuous.abs (f.continuous.sub continuous_const)) continuous_const
    have hx : x ∈ {y : ∀ i, X i | |f y - f x| < ε / 2} := by
      simp [half_pos hε]
    exact isOpen_pi_iff'.mp hopen x hx
  choose V hV_open_mem hV_osc using hbox
  have hbox_open : ∀ x : ∀ i, X i, IsOpen (Set.univ.pi (V x)) := fun x ↦
    isOpen_set_pi Set.finite_univ fun i _ ↦ (hV_open_mem x i).1
  have hbox_cover : (Set.univ : Set (∀ i, X i)) ⊆ ⋃ x, Set.univ.pi (V x) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, fun i _ ↦ (hV_open_mem x i).2⟩
  obtain ⟨C, hC_cover⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.univ.pi (V x))
    hbox_open hbox_cover
  let W₀ (i : Fin n) (z : X i) : Set (X i) :=
    ⋂ c ∈ C.filter (fun c ↦ z ∈ V c i), V c i
  have hW₀_open (i : Fin n) (z : X i) : IsOpen (W₀ i z) :=
    isOpen_biInter_finset fun c _ ↦ (hV_open_mem c i).1
  have hW₀_mem (i : Fin n) (z : X i) : z ∈ W₀ i z :=
    Set.mem_iInter₂.mpr fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hfactor (i : Fin n) :
      ∃ S : Finset (X i), a₀ i ∈ S ∧ (Set.univ : Set (X i)) ⊆ ⋃ z ∈ S, W₀ i z := by
    obtain ⟨S₀, hS₀⟩ := isCompact_univ.elim_finite_subcover (W₀ i) (hW₀_open i)
      fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hW₀_mem i z⟩
    refine ⟨insert (a₀ i) S₀, Finset.mem_insert_self _ _, fun z hz ↦ ?_⟩
    obtain ⟨w, hwS₀, hwz⟩ := Set.mem_iUnion₂.mp (hS₀ hz)
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_insert_of_mem hwS₀, hwz⟩
  choose S hS_a₀ hS_cover using hfactor
  let m (i : Fin n) : ℕ := Fintype.card {z // z ∈ S i}
  have hm_pos (i : Fin n) : 0 < m i := Fintype.card_pos_iff.mpr ⟨⟨a₀ i, hS_a₀ i⟩⟩
  let eqv (i : Fin n) : {z // z ∈ S i} ≃ Fin (m i) := Fintype.equivFin {z // z ∈ S i}
  let a (i : Fin n) (k : Fin (m i)) : X i := ((eqv i).symm k).1
  let W (i : Fin n) (k : Fin (m i)) : Set (X i) := W₀ i (a i k)
  refine ⟨m, hm_pos, a, W, fun i k ↦ hW₀_open i (a i k), fun i z hz ↦ ?_,
    fun k x hx ↦ ?_⟩
  · obtain ⟨w, hwS, hwz⟩ := Set.mem_iUnion₂.mp (hS_cover i hz)
    refine Set.mem_iUnion.mpr ⟨eqv i ⟨w, hwS⟩, ?_⟩
    simpa [W, a] using hwz
  · let ak : ∀ i, X i := fun i ↦ a i (k i)
    obtain ⟨c, hcC, hak_c⟩ := Set.mem_iUnion₂.mp (hC_cover (Set.mem_univ ak))
    have hx_c : x ∈ Set.univ.pi (V c) := by
      intro i _
      have hmem_filt : c ∈ C.filter (fun c' ↦ a i (k i) ∈ V c' i) :=
        Finset.mem_filter.mpr ⟨hcC, hak_c i (Set.mem_univ i)⟩
      exact Set.mem_iInter₂.mp (hx i) c hmem_filt
    have h1 : |f x - f c| < ε / 2 := hV_osc c hx_c
    have h2 : |f ak - f c| < ε / 2 := hV_osc c hak_c
    have hid : f x - f ak = (f x - f c) - (f ak - f c) := by ring
    rw [hid]
    linarith [abs_sub (f x - f c) (f ak - f c)]

private theorem bestCoordSumError_le_sSup_golombRatio_of_nonempty [∀ i, T2Space (X i)]
    (a₀ : ∀ i, X i) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f ≤
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  classical
  let S_all := sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
    Finsupp.IsProjCycleVec w ∧ r = Finsupp.golombRatio w f}
  have hS_nonneg : 0 ≤ S_all := by
    refine sSup_nonneg_of_neg_mem (bddAbove_golombRatio f) ?_
    rintro r ⟨w, hw, rfl⟩
    exact ⟨-w, hw.neg, (Finsupp.golombRatio_neg_left w f).symm⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm_pos, a, W, hW_open, hW_cover, hW_osc⟩ :=
    exists_finite_box_refinement a₀ f hε
  have hpou (i : Fin n) :
      ∃ φ : Fin (m i) → C(X i, ℝ),
        (∀ k, tsupport (φ k) ⊆ W i k) ∧
        Set.EqOn (∑ k, φ k) 1 Set.univ ∧
        (∀ k z, φ k z ∈ Set.Icc (0 : ℝ) 1) := by
    obtain ⟨φ, hsupp, hsum, hmem, _⟩ :=
      exists_continuous_sum_one_of_isOpen_isCompact (hW_open i) isCompact_univ (hW_cover i)
    exact ⟨φ, hsupp, hsum, hmem⟩
  choose φ hφ_supp hφ_sum hφ_Icc using hpou
  have hφ_sum_one (i : Fin n) (z : X i) : ∑ k : Fin (m i), φ i k z = 1 := by
    have h := hφ_sum i (Set.mem_univ z)
    simpa only [coe_sum, Finset.sum_apply, Pi.one_apply] using h
  let Idx := ∀ i : Fin n, Fin (m i)
  let _ : Nonempty Idx := ⟨fun i ↦ ⟨0, hm_pos i⟩⟩
  let _ : Nonempty (∀ i, X i) := ⟨a₀⟩
  let a_map (k : Idx) : ∀ i, X i := fun i ↦ a i (k i)
  let wt (k : Idx) (x : ∀ i, X i) : ℝ := ∏ i : Fin n, φ i (k i) (x i)
  have hwt_nonneg (k : Idx) (x : ∀ i, X i) : 0 ≤ wt k x :=
    Finset.prod_nonneg fun i _ ↦ (hφ_Icc i (k i) (x i)).1
  have hwt_sum_one (x : ∀ i, X i) : ∑ k : Idx, wt k x = 1 :=
    (Fintype.prod_sum (fun (j : Fin n) (r : Fin (m j)) ↦ φ j r (x j))).symm.trans
      (by simp [hφ_sum_one])
  have hwt_osc (k : Idx) (x : ∀ i, X i) (hne : wt k x ≠ 0) :
      |f x - f (a_map k)| ≤ ε := by
    refine hW_osc k x fun i ↦ ?_
    have hφ_ne : φ i (k i) (x i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ i)
    exact hφ_supp i (k i) (subset_tsupport _ (Function.mem_support.mpr hφ_ne))
  let L_Idx : (∀ i, Fin (m i) → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun g k ↦ ∑ i : Fin n, g i (k i)
      map_add' := fun g₁ g₂ ↦ by ext k; simp [Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by ext k; simp [Finset.mul_sum] }
  let f_Idx : Idx → ℝ := fun k ↦ f (a_map k)
  have hmarkov_bound (g : ∀ i, Fin (m i) → ℝ) :
      bestCoordSumError f ≤ ε + ‖f_Idx - L_Idx g‖ := by
    let G : ∀ i, C(X i, ℝ) := fun i ↦ ∑ r : Fin (m i), g i r • φ i r
    have hG_intertwine (x : ∀ i, X i) :
        coordSum G x = ∑ k : Idx, L_Idx g k * wt k x := by
      simp only [L_Idx, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm, coordSum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let ψ (j : Fin n) (r : Fin (m j)) : ℝ :=
        if hj : j = i then g i (hj ▸ r) * φ i (hj ▸ r) (x i) else φ j r (x j)
      have hterm (k : Idx) : g i (k i) * wt k x = ∏ j : Fin n, ψ j (k j) := by
        dsimp [wt]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ φ j (k j) (x j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ ψ j (k j)) (Finset.mem_univ i)]
        have hhead : g i (k i) * φ i (k i) (x i) = ψ i (k i) := by simp [ψ]
        rw [← mul_assoc, hhead]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [ψ, hji]
      simp_rw [hterm]
      rw [← Fintype.prod_sum ψ,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ r, ψ j r) (Finset.mem_univ i)]
      have hhead : G i (x i) = ∑ r : Fin (m i), ψ i r := by
        simp [G, ψ]
      have htail : ∏ j ∈ Finset.univ.erase i, (∑ r : Fin (m j), ψ j r) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [ψ, hji, hφ_sum_one]
      rw [← hhead, htail, mul_one]
    refine (bestCoordSumError_le_norm_sub f G).trans ?_
    refine (norm_le _ (by positivity)).mpr fun x ↦ ?_
    rw [sub_apply, Real.norm_eq_abs, hG_intertwine]
    have hsplit : f x - ∑ k : Idx, L_Idx g k * wt k x =
        ∑ k : Idx, ((f x - f_Idx k) + (f_Idx k - L_Idx g k)) * wt k x := by
      have hfx : f x = ∑ k : Idx, f x * wt k x := by
        rw [← Finset.mul_sum, hwt_sum_one, mul_one]
      conv_lhs => rw [hfx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    calc
      |∑ k : Idx, ((f x - f_Idx k) + (f_Idx k - L_Idx g k)) * wt k x|
          ≤ ∑ k : Idx, |((f x - f_Idx k) + (f_Idx k - L_Idx g k)) * wt k x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Idx, (ε + ‖f_Idx - L_Idx g‖) * wt k x := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hwt_nonneg k x)]
            by_cases hk0 : wt k x = 0
            · simp [hk0]
            · refine mul_le_mul_of_nonneg_right ?_ (hwt_nonneg k x)
              have h1 : |f x - f_Idx k| ≤ ε := hwt_osc k x hk0
              have h2 : |f_Idx k - L_Idx g k| ≤ ‖f_Idx - L_Idx g‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (f_Idx - L_Idx g) k
              linarith [abs_add_le (f x - f_Idx k) (f_Idx k - L_Idx g k)]
      _ = ε + ‖f_Idx - L_Idx g‖ := by
            rw [← Finset.mul_sum, hwt_sum_one, mul_one]
  let V_Idx : Submodule ℝ (Idx → ℝ) := LinearMap.range L_Idx
  let q₀ : (Idx → ℝ) ⧸ V_Idx := Submodule.Quotient.mk f_Idx
  have hquot_bound : bestCoordSumError f ≤ ε + ‖q₀‖ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨u, hu_eq, hu_norm⟩ := Submodule.Quotient.norm_mk_lt q₀ hδ
    have hmem : f_Idx - u ∈ V_Idx := by
      have hsub : u - f_Idx ∈ V_Idx := (Submodule.Quotient.eq V_Idx).mp hu_eq
      simpa using V_Idx.neg_mem hsub
    rcases LinearMap.mem_range.mp hmem with ⟨g, hg⟩
    have hu_g : f_Idx - L_Idx g = u := by
      rw [hg]
      abel
    have hle := hmarkov_bound g
    rw [hu_g] at hle
    linarith
  obtain ⟨g_quot, hg_norm, hg_eval⟩ := exists_dual_vector'' ℝ q₀
  let Λ : (Idx → ℝ) →ₗ[ℝ] ℝ := g_quot.toLinearMap.comp V_Idx.mkQ
  have hΛ_bound (u : Idx → ℝ) : |Λ u| ≤ ‖u‖ := by
    change |g_quot (Submodule.Quotient.mk u)| ≤ ‖u‖
    calc
      |g_quot (Submodule.Quotient.mk u)|
          = ‖g_quot (Submodule.Quotient.mk u)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g_quot‖ * ‖(Submodule.Quotient.mk u : (Idx → ℝ) ⧸ V_Idx)‖ :=
            g_quot.le_opNorm _
      _ ≤ 1 * ‖(Submodule.Quotient.mk u : (Idx → ℝ) ⧸ V_Idx)‖ :=
            mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖(Submodule.Quotient.mk u : (Idx → ℝ) ⧸ V_Idx)‖ := one_mul _
      _ ≤ ‖u‖ := Submodule.Quotient.norm_mk_le V_Idx u
  have hΛ_vanish (g : ∀ i, Fin (m i) → ℝ) : Λ (L_Idx g) = 0 := by
    change g_quot (Submodule.Quotient.mk (L_Idx g)) = 0
    have hmk0 : (Submodule.Quotient.mk (L_Idx g) : (Idx → ℝ) ⧸ V_Idx) = 0 :=
      (Submodule.Quotient.mk_eq_zero V_Idx).mpr (LinearMap.mem_range_self L_Idx g)
    rw [hmk0, map_zero]
  let μ : Idx → ℝ := fun k ↦ Λ (Pi.single k 1)
  have hΛ_rep (u : Idx → ℝ) : Λ u = ∑ k : Idx, μ k * u k := by
    have hu_sum : u = ∑ k : Idx, u k • Pi.single k 1 := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hu_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hμ_l1 : ∑ k : Idx, |μ k| ≤ 1 := by
    let sgn : Idx → ℝ := fun k ↦ if 0 ≤ μ k then 1 else -1
    have hsgn_norm : ‖sgn‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      dsimp [sgn]
      split_ifs <;> norm_num
    have hpair : ∑ k : Idx, |μ k| = Λ sgn := by
      rw [hΛ_rep]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [sgn]
      split_ifs with hnn
      · rw [mul_one, abs_of_nonneg hnn]
      · push Not at hnn
        rw [mul_neg_one, abs_of_neg hnn]
    rw [hpair]
    exact (le_abs_self _).trans ((hΛ_bound sgn).trans hsgn_norm)
  let w : (∀ i, X i) →₀ ℝ := ∑ k : Idx, Finsupp.single (a_map k) (μ k)
  have hw_marg : Finsupp.IsMarginalZero w := by
    rw [Finsupp.isMarginalZero_def]
    intro i
    change (Finsupp.lmapDomain ℝ ℝ (fun x : ∀ j, X j ↦ x i))
      (∑ k : Idx, Finsupp.single (a_map k) (μ k)) = 0
    rw [map_sum]
    ext ξ
    have hsum_apply (s : Finset Idx) (F : Idx → (X i →₀ ℝ)) :
        (∑ r ∈ s, F r) ξ = ∑ r ∈ s, F r ξ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb _ => simp [Finset.sum_insert hb]
    rw [hsum_apply, Finsupp.zero_apply]
    let g_ind : ∀ j, Fin (m j) → ℝ :=
      Pi.single i (fun r ↦ if a i r = ξ then 1 else 0)
    have hL_ind (k : Idx) : L_Idx g_ind k = if a i (k i) = ξ then 1 else 0 := by
      simp only [L_Idx, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp [g_ind]
      · intro j _ hji
        simp [g_ind, Pi.single_eq_of_ne hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hzero := hΛ_vanish g_ind
    rw [hΛ_rep] at hzero
    refine Eq.trans ?_ hzero
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, a_map, Finsupp.single_apply,
      hL_ind k]
    split_ifs <;> ring
  have hw_pair : Finsupp.projCyclePairing w f = ‖q₀‖ := by
    dsimp [w]
    rw [Finsupp.projCyclePairing_sum_left]
    simp only [Finsupp.projCyclePairing_single]
    change ∑ k : Idx, μ k * f_Idx k = ‖q₀‖
    rw [← hΛ_rep f_Idx]
    exact hg_eval
  have hw_l1 : Finsupp.projCycleL1Norm w ≤ 1 := by
    calc
      Finsupp.projCycleL1Norm w
          ≤ ∑ k : Idx, Finsupp.projCycleL1Norm (Finsupp.single (a_map k) (μ k)) :=
            Finsupp.projCycleL1Norm_sum_le Finset.univ _
      _ = ∑ k : Idx, |μ k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact Finsupp.projCycleL1Norm_single _ _
      _ ≤ 1 := hμ_l1
  by_cases hq0 : ‖q₀‖ = 0
  · linarith [hquot_bound, hS_nonneg]
  · have hq_pos : 0 < ‖q₀‖ := lt_of_le_of_ne (norm_nonneg q₀) (Ne.symm hq0)
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, Finsupp.projCyclePairing_zero_left] at hw_pair
      linarith
    have hw_cyc : Finsupp.IsProjCycleVec w :=
      (Finsupp.isProjCycleVec_def w).mpr ⟨hw_ne, hw_marg⟩
    have hl1_pos : 0 < Finsupp.projCycleL1Norm w :=
      Finsupp.projCycleL1Norm_pos_iff.mpr hw_ne
    have hq_le_ratio : ‖q₀‖ ≤ Finsupp.golombRatio w f := by
      rw [Finsupp.golombRatio_def, ← hw_pair, le_div_iff₀ hl1_pos]
      exact mul_le_of_le_one_right (hw_pair.symm ▸ hq_pos.le) hw_l1
    have hratio_le_S : Finsupp.golombRatio w f ≤ S_all :=
      le_csSup (bddAbove_golombRatio f) ⟨w, hw_cyc, rfl⟩
    linarith [hquot_bound, hq_le_ratio, hratio_le_S]

/-- **Golomb–Ismailov duality theorem** (all projection cycle-vectors): on any Cartesian product of
compact Hausdorff spaces, the best coordinate-sum uniform approximation error $E(f, X)$ equals the
supremum of normalized Golomb ratios $\langle w, f \rangle / \|w\|_1$ over all projection
cycle-vectors $w$. -/
theorem bestCoordSumError_eq_sSup_golombRatio [∀ i, T2Space (X i)] (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  apply le_antisymm
  · by_cases hne : Nonempty (∀ i, X i)
    · rcases hne with ⟨a₀⟩
      exact bestCoordSumError_le_sSup_golombRatio_of_nonempty a₀ f
    · have hemp : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hne
      rw [bestCoordSumError_eq_zero_of_isEmpty f]
      refine sSup_nonneg_of_neg_mem (bddAbove_golombRatio f) ?_
      rintro r ⟨w, hw, rfl⟩
      exact ⟨-w, hw.neg, (Finsupp.golombRatio_neg_left w f).symm⟩
  · refine sSup_le_bestCoordSumError_of_forall f ?_
    rintro r ⟨w, hw, rfl⟩
    exact golombRatio_le_bestCoordSumError hw.isMarginalZero f

/-- **Golomb–Ismailov duality theorem** (rational orthonormal minimal projection cycle-vectors):
on any Cartesian product of compact Hausdorff spaces, $E(f, X)$ equals the supremum of
$\mathrm{golombRatio}(w, f)$ over all rational orthonormal minimal projection cycle-vectors $w$. -/
theorem bestCoordSumError_eq_sSup_golombRatio_orthonormal_rat [∀ i, T2Space (X i)]
    (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
          (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.golombRatio w f} := by
  have hS_rat_le :
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
          (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.golombRatio w f} ≤ bestCoordSumError f := by
    refine sSup_le_bestCoordSumError_of_forall f ?_
    rintro r ⟨w, hw, _, _, rfl⟩
    exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f
  apply le_antisymm _ hS_rat_le
  rw [bestCoordSumError_eq_sSup_golombRatio f]
  set S_all := {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
    Finsupp.IsProjCycleVec w ∧ r = Finsupp.golombRatio w f}
  by_cases hne : S_all.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨w, hw, rfl⟩
    exact golombRatio_le_sSup_orthonormal_rat hw f
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    refine sSup_nonneg_of_neg_mem (bddAbove_golombRatio_orthonormal_rat f) ?_
    rintro r ⟨w, hw_min, hw_orth, hw_rat, rfl⟩
    refine ⟨-w, hw_min.neg, hw_orth.neg, fun x ↦ ?_,
      (Finsupp.golombRatio_neg_left w f).symm⟩
    obtain ⟨q, hq⟩ := hw_rat x
    exact ⟨-q, by rw [Finsupp.coe_neg, Pi.neg_apply, hq, Rat.cast_neg]⟩

/-- **Golomb–Ismailov duality theorem** (minimal projection cycle-vectors): on any Cartesian
product of compact Hausdorff spaces, $E(f, X)$ equals the supremum of normalized Golomb ratios
$\langle w, f \rangle / \|w\|_1$ over all minimal projection cycle-vectors $w$. -/
theorem bestCoordSumError_eq_sSup_golombRatio_minimal [∀ i, T2Space (X i)]
    (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  apply le_antisymm
  · rw [bestCoordSumError_eq_sSup_golombRatio_orthonormal_rat f]
    set S_rat := {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
        (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.golombRatio w f}
    by_cases hne : S_rat.Nonempty
    · refine csSup_le_csSup (bddAbove_golombRatio_minimal f) hne ?_
      rintro r ⟨w, hw_min, _, _, rfl⟩
      exact ⟨w, hw_min, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      refine sSup_nonneg_of_neg_mem (bddAbove_golombRatio_minimal f) ?_
      rintro r ⟨w, hw, rfl⟩
      exact ⟨-w, hw.neg, (Finsupp.golombRatio_neg_left w f).symm⟩
  · refine sSup_le_bestCoordSumError_of_forall f ?_
    rintro r ⟨w, hw, rfl⟩
    exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f

/-- Pairing form of Golomb–Ismailov duality: $E(f, X)$ equals the supremum of linear pairings
$\langle w, f \rangle$ over all rational orthonormal minimal projection cycle-vectors $w$. -/
theorem bestCoordSumError_eq_sSup_projCyclePairing_orthonormal_rat [∀ i, T2Space (X i)]
    (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧ Finsupp.IsOrthonormalProjCycleVec w ∧
          (∀ x, ∃ q : ℚ, w x = q) ∧ r = Finsupp.projCyclePairing w f} := by
  rw [bestCoordSumError_eq_sSup_golombRatio_orthonormal_rat f]
  congr 1
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw_min, hw_orth, hw_rat, rfl⟩
    exact ⟨w, hw_min, hw_orth, hw_rat, hw_orth.golombRatio_eq_pairing f⟩
  · rintro ⟨w, hw_min, hw_orth, hw_rat, rfl⟩
    exact ⟨w, hw_min, hw_orth, hw_rat, (hw_orth.golombRatio_eq_pairing f).symm⟩

/-- Nonempty-witnessed Golomb–Ismailov duality when $\prod_i X_i$ is nonempty and at least two
distinct coordinate factors are nontrivial: the set of minimal-cycle Golomb ratios is genuinely
nonempty and bounded above, with supremum equal to $E(f, X)$. -/
theorem bestCoordSumError_eq_sSup_golombRatio_minimal_nonempty [∀ i, T2Space (X i)]
    [Nonempty (∀ i, X i)] {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    [Nontrivial (X i₁)] [Nontrivial (X i₂)] (f : C(∀ i, X i, ℝ)) :
    {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f}.Nonempty ∧
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f} ∧
    bestCoordSumError f =
      sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f} := by
  obtain ⟨w₀, hw₀⟩ := Finsupp.exists_isMinimalProjCycleVec (X := X) hi
  exact ⟨⟨Finsupp.golombRatio w₀ f, w₀, hw₀, rfl⟩,
    bddAbove_golombRatio_minimal f,
    bestCoordSumError_eq_sSup_golombRatio_minimal f⟩

end GolombIsmailovDuality

/-! ### 4. Finite Cartesian grid supremum formulas -/

section FiniteGridSupremum

/-- On any finite Cartesian grid $\prod_i A_i$, the supremum of Golomb ratios over minimal
projection cycle-vectors supported in $\{x \mid \forall i,\, x_i \in A_i\}$ agrees with the
supremum over `Fintype.piFinset A` and over all projection cycle-vectors supported in the grid. -/
theorem sSup_golombRatio_finiteGrid_eq_piFinset {n : ℕ} {X : Fin n → Type*}
    (A : ∀ i, Finset (X i)) (f : (∀ i, X i) → ℝ) :
    sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧
      (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
      r = Finsupp.golombRatio w f} =
    sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsProjCycleVec w ∧
      (w.support : Set (∀ i, X i)) ⊆ (Fintype.piFinset A : Set (∀ i, X i)) ∧
      r = Finsupp.golombRatio w f} := by
  have hgrid : ({x : ∀ i, X i | ∀ i, x i ∈ A i} : Set (∀ i, X i)) =
      (Fintype.piFinset A : Set (∀ i, X i)) := by
    ext x
    simp
  rw [hgrid, Finsupp.sSup_golombRatio_minimal_eq_sSup_golombRatio_supported]

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]

/-- Upper boundedness of finite-grid Golomb-ratio suprema over nonempty finite grids $A$
containing prescribed finite coordinate subsets $B_i \subseteq A_i$. -/
theorem bddAbove_finiteGrid_superset (B : ∀ i, Finset (X i)) (f : C(∀ i, X i, ℝ)) :
    BddAbove {e : ℝ | ∃ A : ∀ i, Finset (X i),
      (∀ i, B i ⊆ A i) ∧ (∀ i, (A i).Nonempty) ∧
      e = sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧
        (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
        r = Finsupp.golombRatio w f}} := by
  refine ⟨bestCoordSumError f, ?_⟩
  rintro e ⟨A, _, _, rfl⟩
  refine sSup_le_bestCoordSumError_of_forall f ?_
  rintro r ⟨w, hw, _, rfl⟩
  exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f

/-- Upper boundedness of finite-grid Golomb-ratio suprema over all nonempty finite Cartesian grids
$\prod_i A_i \subseteq \prod_i X_i$. -/
theorem bddAbove_finiteGrid (f : C(∀ i, X i, ℝ)) :
    BddAbove {e : ℝ | ∃ A : ∀ i, Finset (X i),
      (∀ i, (A i).Nonempty) ∧
      e = sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧
        (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
        r = Finsupp.golombRatio w f}} := by
  refine (bddAbove_finiteGrid_superset (fun _ ↦ ∅) f).mono ?_
  rintro e ⟨A, hne, rfl⟩
  exact ⟨A, fun _ ↦ Finset.empty_subset _, hne, rfl⟩

/-- **Lower-bounded finite Cartesian grid supremum formula**: for any prescribed finite coordinate
subsets $B_i \subseteq X_i$ on nonempty compact Hausdorff factors $X_i$, the best uniform
coordinate-sum approximation error $E(f, X)$ equals the supremum of finite-grid minimal-cycle
errors over all nonempty finite grids $\prod_i A_i$ satisfying $B_i \subseteq A_i$ for every $i$.
-/
theorem bestCoordSumError_eq_sSup_finiteGrid_superset
    [∀ i, T2Space (X i)] [∀ i, Nonempty (X i)]
    (B : ∀ i, Finset (X i)) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {e : ℝ | ∃ A : ∀ i, Finset (X i),
        (∀ i, B i ⊆ A i) ∧ (∀ i, (A i).Nonempty) ∧
        e = sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
          Finsupp.IsMinimalProjCycleVec w ∧
          (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
          r = Finsupp.golombRatio w f}} := by
  classical
  let gridErr (A : ∀ i, Finset (X i)) : ℝ :=
    sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧
      (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
      r = Finsupp.golombRatio w f}
  let G : Set ℝ := {e : ℝ | ∃ A : ∀ i, Finset (X i),
    (∀ i, B i ⊆ A i) ∧ (∀ i, (A i).Nonempty) ∧ e = gridErr A}
  let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  let A₀ : ∀ i, Finset (X i) := fun i ↦ B i ∪ {x₀ i}
  have hA₀_sub : ∀ i, B i ⊆ A₀ i := fun _ ↦ Finset.subset_union_left
  have hA₀_ne : ∀ i, (A₀ i).Nonempty := fun i ↦ ⟨x₀ i, by simp [A₀]⟩
  have hA₀_mem : gridErr A₀ ∈ G := ⟨A₀, hA₀_sub, hA₀_ne, rfl⟩
  have hG_bdd : BddAbove G := bddAbove_finiteGrid_superset B f
  have hbdd_grid (A : ∀ i, Finset (X i)) :
      BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        Finsupp.IsMinimalProjCycleVec w ∧
        (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
        r = Finsupp.golombRatio w f} := by
    refine ⟨bestCoordSumError f, ?_⟩
    rintro r ⟨w, hw, _, rfl⟩
    exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f
  have hgrid_nonneg (A : ∀ i, Finset (X i)) : 0 ≤ gridErr A := by
    refine sSup_nonneg_of_neg_mem (hbdd_grid A) ?_
    rintro r ⟨w, hw, hsub, rfl⟩
    exact ⟨-w, hw.neg, by simpa using hsub, (Finsupp.golombRatio_neg_left w f).symm⟩
  apply le_antisymm
  · rw [bestCoordSumError_eq_sSup_golombRatio_minimal f]
    set M := {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      Finsupp.IsMinimalProjCycleVec w ∧ r = Finsupp.golombRatio w f}
    by_cases hM : M.Nonempty
    · refine csSup_le hM ?_
      rintro r ⟨w, hw, rfl⟩
      obtain ⟨x₁, hx₁⟩ := Finsupp.support_nonempty_iff.mpr hw.isProjCycleVec.ne_zero
      let A : ∀ i, Finset (X i) := fun i ↦ B i ∪ w.support.image (fun x ↦ x i)
      have hA_sub : ∀ i, B i ⊆ A i := fun _ ↦ Finset.subset_union_left
      have hA_ne : ∀ i, (A i).Nonempty := fun i ↦
        ⟨x₁ i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₁)⟩
      have hw_A : (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} := fun x hx i ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      have hle₁ : Finsupp.golombRatio w f ≤ gridErr A :=
        le_csSup (hbdd_grid A) ⟨w, hw, hw_A, rfl⟩
      have hle₂ : gridErr A ≤ sSup G :=
        le_csSup hG_bdd ⟨A, hA_sub, hA_ne, rfl⟩
      exact hle₁.trans hle₂
    · rw [Set.not_nonempty_iff_eq_empty.mp hM, Real.sSup_empty]
      exact (hgrid_nonneg A₀).trans (le_csSup hG_bdd hA₀_mem)
  · refine csSup_le ⟨gridErr A₀, hA₀_mem⟩ ?_
    rintro e ⟨A, _, _, rfl⟩
    refine sSup_le_bestCoordSumError_of_forall f ?_
    rintro r ⟨w, hw, _, rfl⟩
    exact golombRatio_le_bestCoordSumError hw.isProjCycleVec.isMarginalZero f

/-- **Finite Cartesian grid supremum formula**: on any Cartesian product of nonempty compact
Hausdorff spaces $X_i$, the best uniform coordinate-sum approximation error $E(f, X)$ equals the
supremum over all nonempty finite subsets $A_i \subseteq X_i$ of the finite-grid minimal-cycle
supremum. -/
theorem bestCoordSumError_eq_sSup_finiteGrid
    [∀ i, T2Space (X i)] [∀ i, Nonempty (X i)] (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f =
      sSup {e : ℝ | ∃ A : ∀ i, Finset (X i),
        (∀ i, (A i).Nonempty) ∧
        e = sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
          Finsupp.IsMinimalProjCycleVec w ∧
          (w.support : Set (∀ i, X i)) ⊆ {x | ∀ i, x i ∈ A i} ∧
          r = Finsupp.golombRatio w f}} := by
  rw [bestCoordSumError_eq_sSup_finiteGrid_superset (fun _ ↦ ∅) f]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Finset.empty_subset, implies_true, true_and]

end FiniteGridSupremum

end ContinuousMap
