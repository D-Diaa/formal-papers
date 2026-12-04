module

public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cubic Voxel-Grid Discretization and $O(1/N)$ Convergence of Rigid-Body Inertia

Domain-agnostic cubic voxel-grid discretization for bounded measurable solids in $\mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`), building on `PaperLib.Dynamics.RigidBody.ContinuousInertia`:

1. **Cubic voxel-grid geometry (`Dynamics.voxelCube`, `Dynamics.voxelSide`,
   `Dynamics.voxelCenter`, `Dynamics.voxelCell`)**: measurability, exact Lebesgue volumes, pairwise
   disjointness of cells, exhaustive partition of `voxelCube origin (N * d)`, and boundary-cell
   containment inside `Metric.cthickening (Real.sqrt 3 * d) (frontier S)`.
2. **Discrete voxel moments (`Dynamics.voxelGridMass`, `Dynamics.voxelGridFirstMoment`,
   `Dynamics.voxelGridCOM`, `Dynamics.voxelGridInertiaTensorAbout`,
   `Dynamics.voxelGridInertiaTensor`)**: finite-sum mass, first moment, center of mass, and
   point-inertia tensor sums over voxel centers inside `S`.
3. **$O(1/N)$ convergence guarantees**:
   - `Dynamics.voxelDiscretization_error_le`: convergence at rate $O(1/N)$ for mass, first moment,
     center of mass (when `0 < volume.real S`), and every entry of the inertia tensor about an
     arbitrary basepoint `c`, under a linear Minkowski boundary-tube bound on `frontier S`.
   - `Dynamics.volume_real_cthickening_frontier_iUnion_ball_le` and
     `Dynamics.voxelDiscretization_converges_iUnion_ball`: unconditional Minkowski boundary-tube
     estimate and $O(1/N)$ convergence for arbitrary finite unions of open balls.
4. **Nontrivial witnesses**: exact cubic mass/COM and central inertia refinement on `voxelCube 0 1`,
   and coarse-grid discretization error versus $O(1/N)$ convergence on the unit ball inside
   `voxelCube 0 2`.

## Main declarations

- **Voxel geometry**: `Dynamics.voxelCube`, `Dynamics.voxelCube_def`, `Dynamics.mem_voxelCube_iff`,
  `Dynamics.voxelSide`, `Dynamics.voxelSide_def`, `Dynamics.voxelCenter`,
  `Dynamics.voxelCenter_def`, `Dynamics.voxelCenter_apply`, `Dynamics.voxelCell`,
  `Dynamics.voxelCell_def`, `Dynamics.mem_voxelCell_iff`, `Dynamics.measurableSet_voxelCube`,
  `Dynamics.measurableSet_voxelCell`, `Dynamics.volume_real_voxelCube`,
  `Dynamics.volume_real_voxelCell`, `Dynamics.voxelCell_pairwiseDisjoint`,
  `Dynamics.voxelCenter_mem_voxelCell`, `Dynamics.iUnion_voxelCell_eq_voxelCube`,
  `Dynamics.voxelCell_subset_cthickening_frontier`.
- **Voxel moments**: `Dynamics.voxelGridMass`, `Dynamics.voxelGridMass_def`,
  `Dynamics.voxelGridFirstMoment`, `Dynamics.voxelGridFirstMoment_def`, `Dynamics.voxelGridCOM`,
  `Dynamics.voxelGridCOM_def`, `Dynamics.voxelGridInertiaTensorAbout`,
  `Dynamics.voxelGridInertiaTensorAbout_def`, `Dynamics.voxelGridInertiaTensor`,
  `Dynamics.voxelGridInertiaTensor_def`.
- **Convergence theorems**: `Dynamics.voxelDiscretization_error_le`,
  `Dynamics.volume_real_cthickening_frontier_iUnion_ball_le`,
  `Dynamics.voxelDiscretization_converges_iUnion_ball`.
- **Witnesses**: `Dynamics.witness_unitCube_voxelGrid`,
  `Dynamics.witness_ball_voxelDiscretization`.
-/

@[expose] public section

noncomputable section

namespace Dynamics

open MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace

/-! ### Cubic voxel-grid geometry and discretization -/

section VoxelDiscretization

/-- Half-open bounding cube `{x | ∀ k, x k ∈ Set.Ioc (origin k) (origin k + L)}` of side length
`L` anchored at `origin`. -/
def voxelCube (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k : Fin 3, x k ∈ Set.Ioc (origin k) (origin k + L)}

/-- Definitional expansion of `Dynamics.voxelCube`. -/
theorem voxelCube_def (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    voxelCube origin L = {x | ∀ k : Fin 3, x k ∈ Set.Ioc (origin k) (origin k + L)} :=
  rfl

/-- Membership criterion for `Dynamics.voxelCube`. -/
@[simp, grind =]
theorem mem_voxelCube_iff (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ voxelCube origin L ↔ ∀ k : Fin 3, x k ∈ Set.Ioc (origin k) (origin k + L) :=
  Iff.rfl

/-- Side length `L / N` of a voxel cell in an `N × N × N` grid. -/
def voxelSide (N : ℕ) (L : ℝ) : ℝ :=
  L / (N : ℝ)

/-- Definitional expansion of `Dynamics.voxelSide`. -/
theorem voxelSide_def (N : ℕ) (L : ℝ) : voxelSide N L = L / (N : ℝ) := rfl

/-- Center of the voxel cell indexed by `idx : Fin 3 → ℕ` with side length `d`. -/
def voxelCenter (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ origin k + d * ((idx k : ℝ) + 1 / 2)

/-- Definitional expansion of `Dynamics.voxelCenter`. -/
theorem voxelCenter_def (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ) :
    voxelCenter origin d idx = WithLp.toLp 2 fun k ↦ origin k + d * ((idx k : ℝ) + 1 / 2) :=
  rfl

/-- Coordinate `k` of `Dynamics.voxelCenter origin d idx`. -/
@[simp, grind =]
theorem voxelCenter_apply (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ)
    (k : Fin 3) :
    voxelCenter origin d idx k = origin k + d * ((idx k : ℝ) + 1 / 2) :=
  rfl

/-- Half-open cubic voxel cell indexed by `idx : Fin 3 → ℕ` with side length `d`. -/
def voxelCell (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k : Fin 3, x k ∈ Set.Ioc (origin k + d * (idx k : ℝ)) (origin k + d * ((idx k : ℝ) + 1))}

/-- Definitional expansion of `Dynamics.voxelCell`. -/
theorem voxelCell_def (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ) :
    voxelCell origin d idx =
      {x | ∀ k : Fin 3,
        x k ∈ Set.Ioc (origin k + d * (idx k : ℝ)) (origin k + d * ((idx k : ℝ) + 1))} :=
  rfl

/-- Membership criterion for `Dynamics.voxelCell`. -/
@[simp, grind =]
theorem mem_voxelCell_iff (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ voxelCell origin d idx ↔
      ∀ k : Fin 3,
        x k ∈ Set.Ioc (origin k + d * (idx k : ℝ)) (origin k + d * ((idx k : ℝ) + 1)) :=
  Iff.rfl

private lemma measurableSet_euclideanBox_Ioc (a b : Fin 3 → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x k ∈ Set.Ioc (a k) (b k)} := by
  have hpi : {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x k ∈ Set.Ioc (a k) (b k)} =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k)) := by
    ext x
    simp
  rw [hpi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable

private lemma volume_euclideanBox_Ioc (a b : Fin 3 → ℝ) :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x k ∈ Set.Ioc (a k) (b k)} =
      ∏ k : Fin 3, ENNReal.ofReal (b k - a k) := by
  have hpi : {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x k ∈ Set.Ioc (a k) (b k)} =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k)) := by
    ext x
    simp
  rw [hpi, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_congr rfl fun k _ ↦ Real.volume_Ioc

/-- Every `Dynamics.voxelCube` is measurable. -/
theorem measurableSet_voxelCube (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    MeasurableSet (voxelCube origin L) :=
  measurableSet_euclideanBox_Ioc (fun k ↦ origin k) (fun k ↦ origin k + L)

/-- Every `Dynamics.voxelCell` is measurable. -/
theorem measurableSet_voxelCell (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (idx : Fin 3 → ℕ) :
    MeasurableSet (voxelCell origin d idx) :=
  measurableSet_euclideanBox_Ioc
    (fun k ↦ origin k + d * (idx k : ℝ)) (fun k ↦ origin k + d * ((idx k : ℝ) + 1))

/-- Real Lebesgue measure of `Dynamics.voxelCube origin L` for `0 ≤ L`. -/
theorem volume_real_voxelCube (origin : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : 0 ≤ L) :
    MeasureTheory.volume.real (voxelCube origin L) = L ^ 3 := by
  have hvol : MeasureTheory.volume (voxelCube origin L) = (ENNReal.ofReal L) ^ 3 := by
    rw [voxelCube_def, volume_euclideanBox_Ioc]
    simp
  rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- Real Lebesgue measure of `Dynamics.voxelCell origin d idx` for `0 ≤ d`. -/
theorem volume_real_voxelCell (origin : EuclideanSpace ℝ (Fin 3)) {d : ℝ} (hd : 0 ≤ d)
    (idx : Fin 3 → ℕ) :
    MeasureTheory.volume.real (voxelCell origin d idx) = d ^ 3 := by
  have hvol : MeasureTheory.volume (voxelCell origin d idx) = (ENNReal.ofReal d) ^ 3 := by
    rw [voxelCell_def, volume_euclideanBox_Ioc]
    have hsub : ∀ k : Fin 3, (origin k + d * ((idx k : ℝ) + 1)) - (origin k + d * (idx k : ℝ)) =
        d := fun k ↦ by ring
    simp [hsub]
  rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd]

/-- Distinct voxel cells are pairwise disjoint. -/
theorem voxelCell_pairwiseDisjoint (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    Pairwise (Function.onFun Disjoint fun idx : Fin 3 → ℕ ↦ voxelCell origin d idx) := by
  intro idx₁ idx₂ hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  by_cases hd : d ≤ 0
  · have h0 := (hx₁ 0).1.trans_le (hx₁ 0).2
    have hle : origin 0 + d * ((idx₁ 0 : ℝ) + 1) ≤ origin 0 + d * (idx₁ 0 : ℝ) := by nlinarith
    exact absurd h0 (not_lt_of_ge hle)
  have hd_pos : 0 < d := lt_of_not_ge hd
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, idx₁ k ≠ idx₂ k := by
    by_contra! h
    exact hne (funext h)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have h12 : (idx₁ k : ℝ) + 1 ≤ (idx₂ k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : origin k + d * ((idx₁ k : ℝ) + 1) ≤ origin k + d * (idx₂ k : ℝ) := by nlinarith
    exact absurd ((hx₁ k).2.trans hle) (not_le_of_gt (hx₂ k).1)
  · have h21 : (idx₂ k : ℝ) + 1 ≤ (idx₁ k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hle : origin k + d * ((idx₂ k : ℝ) + 1) ≤ origin k + d * (idx₁ k : ℝ) := by nlinarith
    exact absurd ((hx₂ k).2.trans hle) (not_le_of_gt (hx₁ k).1)

/-- For `0 < d`, `Dynamics.voxelCenter origin d idx` belongs to
`Dynamics.voxelCell origin d idx`. -/
theorem voxelCenter_mem_voxelCell (origin : EuclideanSpace ℝ (Fin 3)) {d : ℝ} (hd : 0 < d)
    (idx : Fin 3 → ℕ) :
    voxelCenter origin d idx ∈ voxelCell origin d idx := by
  intro k
  simp only [voxelCenter_apply, Set.mem_Ioc]
  constructor <;> nlinarith

/-- The union of the `N ^ 3` voxel cells `idx : Fin 3 → Fin N` of side `d ≥ 0` equals the
cubic domain `voxelCube origin (N * d)`. -/
theorem iUnion_voxelCell_eq_voxelCube (origin : EuclideanSpace ℝ (Fin 3)) (N : ℕ) {d : ℝ}
    (hd : 0 ≤ d) :
    (⋃ idx : Fin 3 → Fin N, voxelCell origin d (fun k ↦ (idx k).val)) =
      voxelCube origin ((N : ℝ) * d) := by
  ext x
  simp only [Set.mem_iUnion, mem_voxelCell_iff, mem_voxelCube_iff, Set.mem_Ioc]
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [zero_mul, add_zero, mul_zero]
    exact ⟨fun ⟨_, hx⟩ ↦ absurd ((hx 0).1.trans_le (hx 0).2) (lt_irrefl _),
      fun hx ↦ absurd ((hx 0).1.trans_le (hx 0).2) (lt_irrefl _)⟩
  constructor
  · rintro ⟨idx, hx⟩ k
    have hi0 : (0 : ℝ) ≤ (idx k).val := Nat.cast_nonneg _
    have hiN : ((idx k).val : ℝ) + 1 ≤ N := by exact_mod_cast (idx k).isLt
    exact ⟨by nlinarith [(hx k).1], by nlinarith [(hx k).2]⟩
  · intro hx
    have hcoord : ∀ k : Fin 3, ∃ i : Fin N,
        origin k + d * (i.val : ℝ) < x k ∧ x k ≤ origin k + d * ((i.val : ℝ) + 1) := by
      intro k
      have hk := hx k
      set t := (x k - origin k) / d
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hk.1) hd_pos
      have ht_le : t ≤ N := (div_le_iff₀ hd_pos).mpr (by linarith [hk.2])
      have hceil_pos : 1 ≤ Nat.ceil t := Nat.succ_le_of_lt (Nat.ceil_pos.mpr ht_pos)
      have hceil_le : Nat.ceil t ≤ N := Nat.ceil_le.mpr ht_le
      set n := Nat.ceil t - 1
      have hn_lt : n < N := by omega
      have hn_succ : n + 1 = Nat.ceil t := Nat.sub_add_cancel hceil_pos
      have hn_lt_t : (n : ℝ) < t := by
        by_contra! hle
        have h1 : Nat.ceil t ≤ n := Nat.ceil_le.mpr hle
        omega
      have ht_le_succ : t ≤ (n : ℝ) + 1 := by
        simpa [← hn_succ] using Nat.le_ceil t
      refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
      · have h1 := mul_lt_mul_of_pos_left hn_lt_t hd_pos
        rw [mul_div_cancel₀ _ hd_pos.ne'] at h1
        linarith
      · have h2 := mul_le_mul_of_nonneg_left ht_le_succ hd_pos.le
        rw [mul_div_cancel₀ _ hd_pos.ne'] at h2
        linarith
    exact ⟨fun k ↦ Classical.choose (hcoord k), fun k ↦ Classical.choose_spec (hcoord k)⟩

/-- Any voxel cell intersecting both `S` and `Sᶜ` is contained in the closed
`(Real.sqrt 3 * d)`-thickening of `frontier S`. -/
theorem voxelCell_subset_cthickening_frontier {origin : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    {idx : Fin 3 → ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : (voxelCell origin d idx ∩ S).Nonempty)
    (hSc : (voxelCell origin d idx ∩ Sᶜ).Nonempty) :
    voxelCell origin d idx ⊆ Metric.cthickening (Real.sqrt 3 * d) (frontier S) := by
  obtain ⟨a, ha_cell, ha_S⟩ := hS
  obtain ⟨b, hb_cell, hb_Sc⟩ := hSc
  have hd_pos : 0 < d := by
    by_contra! hle
    have h0 := (ha_cell 0).1.trans_le (ha_cell 0).2
    have : origin 0 + d * ((idx 0 : ℝ) + 1) ≤ origin 0 + d * (idx 0 : ℝ) := by nlinarith
    exact absurd h0 (not_lt_of_ge this)
  have hdiam : ∀ x ∈ voxelCell origin d idx, ∀ y ∈ voxelCell origin d idx,
      dist x y ≤ Real.sqrt 3 * d := by
    intro x hx y hy
    have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt 3 * d) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ k : Fin 3, (x k - y k) ^ 2 ≤ d ^ 2 := fun k ↦ by
        have hdiff : |x k - y k| ≤ d := abs_sub_le_iff.mpr
          ⟨by linarith [(hx k).2, (hy k).1], by linarith [(hx k).1, (hy k).2]⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      calc
        ∑ k : Fin 3, (x k - y k) ^ 2 ≤ ∑ _k : Fin 3, d ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = (Real.sqrt 3 * d) ^ 2 := by
            simp [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) hd_pos.le)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • a + t • b
  let T : Set (EuclideanSpace ℝ (Fin 3)) := g '' Set.Icc 0 1
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hT_conn : IsPreconnected T :=
    isPreconnected_Icc.image g hg_cont.continuousOn
  have hT_frontier : (T ∩ frontier S).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcov : T ⊆ interior S ∪ (closure S)ᶜ := fun z hz ↦
      by_cases (fun hzi : z ∈ interior S ↦ Or.inl hzi) fun hzi ↦ Or.inr fun hzc ↦
        Set.eq_empty_iff_forall_notMem.mp h_empty z ⟨hz, hzc, hzi⟩
    have h1 : (T ∩ interior S).Nonempty :=
      ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩, by_contra fun hnot ↦
        Set.eq_empty_iff_forall_notMem.mp h_empty a
          ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩, subset_closure ha_S, hnot⟩⟩
    have h2 : (T ∩ (closure S)ᶜ).Nonempty :=
      ⟨b, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩, fun hbc ↦
        Set.eq_empty_iff_forall_notMem.mp h_empty b
          ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩, hbc, fun hbi ↦ hb_Sc (interior_subset hbi)⟩⟩
    obtain ⟨z, _, hzi, hzc⟩ := hT_conn _ _ isOpen_interior isClosed_closure.isOpen_compl hcov h1 h2
    exact hzc (subset_closure (interior_subset hzi))
  obtain ⟨z, ⟨t, ht, rfl⟩, hz_front⟩ := hT_frontier
  intro x hx
  have hx_dist : dist x ((1 - t) • a + t • b) ≤ Real.sqrt 3 * d := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hpt : x - ((1 - t) • a + t • b) = (1 - t) • (x - a) + t • (x - b) := by module
    calc
      dist x ((1 - t) • a + t • b) = ‖(1 - t) • (x - a) + t • (x - b)‖ := by
        rw [dist_eq_norm, hpt]
      _ ≤ ‖(1 - t) • (x - a)‖ + ‖t • (x - b)‖ := norm_add_le _ _
      _ = (1 - t) * dist x a + t * dist x b := by
        simp only [norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1, dist_eq_norm]
      _ ≤ (1 - t) * (Real.sqrt 3 * d) + t * (Real.sqrt 3 * d) :=
        add_le_add (mul_le_mul_of_nonneg_left (hdiam x hx a ha_cell) h1t)
          (mul_le_mul_of_nonneg_left (hdiam x hx b hb_cell) ht.1)
      _ = Real.sqrt 3 * d := by ring
  rw [Metric.mem_cthickening_iff]
  exact (Metric.infEDist_le_edist_of_mem hz_front).trans
    (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hx_dist)

/-- Voxel-grid mass sum over an `N × N × N` grid in `voxelCube origin L`. -/
def voxelGridMass (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : ℝ :=
  ∑ idx : Fin 3 → Fin N,
    S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
      (ρ * voxelSide N L ^ 3)

/-- Definitional expansion of `Dynamics.voxelGridMass`. -/
theorem voxelGridMass_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelGridMass ρ S origin L N = ∑ idx : Fin 3 → Fin N,
      S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
        (ρ * voxelSide N L ^ 3) :=
  rfl

/-- Voxel-grid first moment sum over an `N × N × N` grid in `voxelCube origin L`. -/
def voxelGridFirstMoment (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ idx : Fin 3 → Fin N,
    (S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
        (ρ * voxelSide N L ^ 3)) •
      voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)

/-- Definitional expansion of `Dynamics.voxelGridFirstMoment`. -/
theorem voxelGridFirstMoment_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelGridFirstMoment ρ S origin L N = ∑ idx : Fin 3 → Fin N,
      (S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
          (ρ * voxelSide N L ^ 3)) •
        voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) :=
  rfl

/-- Voxel-grid center of mass over an `N × N × N` grid in `voxelCube origin L`. -/
def voxelGridCOM (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3))
    (L : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (voxelGridMass 1 S origin L N)⁻¹ • voxelGridFirstMoment 1 S origin L N

/-- Definitional expansion of `Dynamics.voxelGridCOM`. -/
theorem voxelGridCOM_def (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3))
    (L : ℝ) (N : ℕ) :
    voxelGridCOM S origin L N =
      (voxelGridMass 1 S origin L N)⁻¹ • voxelGridFirstMoment 1 S origin L N :=
  rfl

/-- Voxel-grid inertia tensor about basepoint `c`. -/
def voxelGridInertiaTensorAbout (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ idx : Fin 3 → Fin N,
    pointInertiaMatrix
      (S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
        (ρ * voxelSide N L ^ 3))
      (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c).ofLp

/-- Definitional expansion of `Dynamics.voxelGridInertiaTensorAbout`. -/
theorem voxelGridInertiaTensorAbout_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    voxelGridInertiaTensorAbout ρ S origin L N c = ∑ idx : Fin 3 → Fin N,
      pointInertiaMatrix
        (S.indicator (fun _ ↦ (1 : ℝ)) (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
          (ρ * voxelSide N L ^ 3))
        (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c).ofLp :=
  rfl

/-- Voxel-grid inertia tensor about the origin. -/
def voxelGridInertiaTensor (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  voxelGridInertiaTensorAbout ρ S origin L N 0

/-- Definitional expansion of `Dynamics.voxelGridInertiaTensor`. -/
theorem voxelGridInertiaTensor_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelGridInertiaTensor ρ S origin L N = voxelGridInertiaTensorAbout ρ S origin L N 0 :=
  rfl

private noncomputable def activeVoxelCells (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : Finset (Fin 3 → Fin N) := by
  classical
  exact Finset.univ.filter fun idx ↦
    voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∈ S

private def voxelUnion (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ idx ∈ activeVoxelCells S origin L N,
    voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)

private lemma mem_activeVoxelCells_iff {S : Set (EuclideanSpace ℝ (Fin 3))}
    {origin : EuclideanSpace ℝ (Fin 3)} {L : ℝ} {N : ℕ} {idx : Fin 3 → Fin N} :
    idx ∈ activeVoxelCells S origin L N ↔
      voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∈ S := by
  classical
  simp [activeVoxelCells]

private lemma measurableSet_voxelUnion (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    MeasurableSet (voxelUnion S origin L N) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_voxelCell _ _ _

private lemma volume_voxelCell_lt_top (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ)
    (idx : Fin 3 → ℕ) :
    MeasureTheory.volume (voxelCell origin d idx) < ⊤ := by
  rw [voxelCell_def, volume_euclideanBox_Ioc]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma volume_voxelCube_lt_top (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    MeasureTheory.volume (voxelCube origin L) < ⊤ := by
  rw [voxelCube_def, volume_euclideanBox_Ioc]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma voxelUnion_subset_voxelCube (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    voxelUnion S origin L N ⊆ voxelCube origin L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq := iUnion_voxelCell_eq_voxelCube origin N (div_nonneg hL hNpos.le)
  rw [show (N : ℝ) * (L / (N : ℝ)) = L from mul_div_cancel₀ _ hNpos.ne'] at heq
  intro x hx
  rw [← heq]
  obtain ⟨idx, _, hx_cell⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion.mpr ⟨idx, hx_cell⟩

private lemma pairwiseDisjoint_voxelCell_fin (origin : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (N : ℕ) :
    (Set.univ : Set (Fin 3 → Fin N)).PairwiseDisjoint
      (fun idx ↦ voxelCell origin d (fun k ↦ (idx k).val)) := by
  intro idx₁ _ idx₂ _ hne
  refine voxelCell_pairwiseDisjoint origin d ?_
  intro h
  exact hne (funext fun k ↦ Fin.val_injective (congrFun h k))

private lemma volume_real_voxelUnion (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.volume.real (voxelUnion S origin L N) =
      ∑ _idx ∈ activeVoxelCells S origin L N, voxelSide N L ^ 3 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdisj : (activeVoxelCells S origin L N : Set (Fin 3 → Fin N)).PairwiseDisjoint
      (fun idx ↦ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) :=
    (pairwiseDisjoint_voxelCell_fin origin (voxelSide N L) N).subset (Set.subset_univ _)
  rw [voxelUnion, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_voxelCell _ _ _)
    (fun idx _ ↦ (volume_voxelCell_lt_top origin _ _).ne)]
  exact Finset.sum_congr rfl fun idx _ ↦ volume_real_voxelCell origin (div_nonneg hL hNpos.le) _

private lemma sum_indicator_activeVoxelCells {M : Type*} [AddCommMonoid M]
    (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (g : (Fin 3 → Fin N) → M) :
    ∑ idx : Fin 3 → Fin N,
      (if S.indicator (fun _ ↦ (1 : ℝ))
          (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) = 1
        then g idx else 0) =
      ∑ idx ∈ activeVoxelCells S origin L N, g idx := by
  classical
  have hfilter : Finset.univ.filter (fun idx : Fin 3 → Fin N ↦
      S.indicator (fun _ ↦ (1 : ℝ))
        (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) = 1) =
      activeVoxelCells S origin L N := by
    ext idx
    simp [Set.indicator_apply, mem_activeVoxelCells_iff]
  rw [← hfilter, Finset.sum_filter]

private lemma sum_indicator_mul_activeVoxelCells
    (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (g : (Fin 3 → Fin N) → ℝ) :
    ∑ idx : Fin 3 → Fin N,
      S.indicator (fun _ ↦ (1 : ℝ))
        (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) * g idx =
      ∑ idx ∈ activeVoxelCells S origin L N, g idx := by
  have hpt : ∀ idx : Fin 3 → Fin N,
      S.indicator (fun _ ↦ (1 : ℝ))
          (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) * g idx =
        if S.indicator (fun _ ↦ (1 : ℝ))
            (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) = 1
          then g idx else 0 := fun idx ↦ by
    by_cases h : voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∈ S <;>
      simp [h]
  simp_rw [hpt]
  exact sum_indicator_activeVoxelCells S origin L N g

private lemma sum_indicator_smul_activeVoxelCells {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : (Fin 3 → Fin N) → ℝ) (g : (Fin 3 → Fin N) → M) :
    ∑ idx : Fin 3 → Fin N,
      (S.indicator (fun _ ↦ (1 : ℝ))
          (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) * c idx) • g idx =
      ∑ idx ∈ activeVoxelCells S origin L N, c idx • g idx := by
  have hpt : ∀ idx : Fin 3 → Fin N,
      (S.indicator (fun _ ↦ (1 : ℝ))
          (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) * c idx) • g idx =
        if S.indicator (fun _ ↦ (1 : ℝ))
            (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) = 1
          then c idx • g idx else 0 := fun idx ↦ by
    by_cases h : voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∈ S <;>
      simp [h]
  simp_rw [hpt]
  exact sum_indicator_activeVoxelCells S origin L N fun idx ↦ c idx • g idx

private lemma voxelGridMass_eq_setMass_voxelUnion (ρ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (origin : EuclideanSpace ℝ (Fin 3))
    {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    voxelGridMass ρ S origin L N = setMass ρ (voxelUnion S origin L N) := by
  rw [setMass_def, volume_real_voxelUnion S origin hL hN, Finset.mul_sum, voxelGridMass_def,
    sum_indicator_mul_activeVoxelCells S origin L N (fun _ ↦ ρ * voxelSide N L ^ 3)]

private lemma norm_sub_le_sqrt_three_mul_of_mem_voxelCube (origin : EuclideanSpace ℝ (Fin 3))
    {L : ℝ} (hL : 0 ≤ L) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ voxelCube origin L) :
    ‖x - origin‖ ≤ Real.sqrt 3 * L := by
  have hsq : ‖x - origin‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ k : Fin 3, (x k - origin k) ^ 2 ≤ L ^ 2 := fun k ↦ by
      have hle : |x k - origin k| ≤ L := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hx k).1.le)]
        linarith [(hx k).2]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc
      ∑ k : Fin 3, (x k - origin k) ^ 2 ≤ ∑ _k : Fin 3, L ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (Real.sqrt 3 * L) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) hL)

private lemma norm_le_of_mem_voxelCube (origin : EuclideanSpace ℝ (Fin 3))
    {L : ℝ} (hL : 0 ≤ L) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ voxelCube origin L) :
    ‖x‖ ≤ ‖origin‖ + Real.sqrt 3 * L :=
  calc
    ‖x‖ = ‖(x - origin) + origin‖ := by simp
    _ ≤ ‖x - origin‖ + ‖origin‖ := norm_add_le _ _
    _ ≤ ‖origin‖ + Real.sqrt 3 * L := by
      linarith [norm_sub_le_sqrt_three_mul_of_mem_voxelCube origin hL hx]

private lemma norm_sub_voxelCenter_le (origin : EuclideanSpace ℝ (Fin 3))
    {d : ℝ} (hd : 0 ≤ d) (idx : Fin 3 → ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ voxelCell origin d idx) :
    ‖x - voxelCenter origin d idx‖ ≤ Real.sqrt 3 * d := by
  have hsq : ‖x - voxelCenter origin d idx‖ ^ 2 ≤ (Real.sqrt 3 * d) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ k : Fin 3, (x k - voxelCenter origin d idx k) ^ 2 ≤ d ^ 2 := fun k ↦ by
      have habs : |x k - voxelCenter origin d idx k| ≤ d := by
        simp only [voxelCenter_apply, abs_le]
        constructor <;> nlinarith [(hx k).1, (hx k).2]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      ∑ k : Fin 3, (x k - voxelCenter origin d idx k) ^ 2 ≤ ∑ _k : Fin 3, d ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (Real.sqrt 3 * d) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) hd)

private lemma symmDiff_voxelUnion_subset_cthickening
    {S : Set (EuclideanSpace ℝ (Fin 3))} {origin : EuclideanSpace ℝ (Fin 3)}
    {L : ℝ} (hL : 0 ≤ L) (hsub : S ⊆ voxelCube origin L) {N : ℕ} (hN : 1 ≤ N) :
    symmDiff S (voxelUnion S origin L N) ⊆
      Metric.cthickening (Real.sqrt 3 * voxelSide N L) (frontier S) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hUnion : (⋃ idx : Fin 3 → Fin N,
      voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) = voxelCube origin L := by
    simpa [voxelSide_def, mul_div_cancel₀ _ hNpos.ne'] using
      iUnion_voxelCell_eq_voxelCube origin N (div_nonneg hL hNpos.le)
  intro x hx
  have hd_pos_of_mem : ∀ {idx : Fin 3 → Fin N},
      x ∈ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val) → 0 < voxelSide N L := by
    intro idx hx_cell
    by_contra! hle
    have h0 := (hx_cell 0).1.trans_le (hx_cell 0).2
    have : origin 0 + voxelSide N L * (((idx 0).val : ℝ) + 1) ≤
        origin 0 + voxelSide N L * ((idx 0).val : ℝ) := by nlinarith
    exact absurd h0 (not_lt_of_ge this)
  rcases hx with ⟨hxS, hxV⟩ | ⟨hxV, hxS⟩
  · obtain ⟨idx, hx_cell⟩ := Set.mem_iUnion.mp (hUnion ▸ hsub hxS)
    have hcenter_out : voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∉ S := fun hmem ↦
      hxV (Set.mem_iUnion₂.mpr ⟨idx, mem_activeVoxelCells_iff.mpr hmem, hx_cell⟩)
    exact voxelCell_subset_cthickening_frontier ⟨x, hx_cell, hxS⟩
      ⟨_, voxelCenter_mem_voxelCell origin (hd_pos_of_mem hx_cell) _, hcenter_out⟩ hx_cell
  · obtain ⟨idx, hidx, hx_cell⟩ := Set.mem_iUnion₂.mp hxV
    exact voxelCell_subset_cthickening_frontier
      ⟨_, voxelCenter_mem_voxelCell origin (hd_pos_of_mem hx_cell) _,
        mem_activeVoxelCells_iff.mp hidx⟩
      ⟨x, hx_cell, hxS⟩ hx_cell

private lemma cthickening_closedBall_subset {α : Type*} [PseudoMetricSpace α]
    {δ : ℝ} (hδ : 0 ≤ δ) (origin : α) {R : ℝ} (_hR : 0 ≤ R) :
    Metric.cthickening δ (Metric.closedBall origin R) ⊆ Metric.closedBall origin (δ + R) := by
  intro x hx
  rw [Metric.mem_cthickening_iff] at hx
  rw [Metric.mem_closedBall]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : Metric.infEDist x (Metric.closedBall origin R) < ENNReal.ofReal (δ + ε) :=
    hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_of_pos_right δ hε))
  obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp hlt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hxy
  rw [Metric.mem_closedBall] at hy
  linarith [dist_triangle x y origin]

private lemma volume_real_symmDiff_voxelUnion_le
    {S : Set (EuclideanSpace ℝ (Fin 3))} {origin : EuclideanSpace ℝ (Fin 3)}
    {L r₀ C_bdy : ℝ} (hL : 0 ≤ L) (hS_sub : S ⊆ voxelCube origin L) (hr₀ : 0 < r₀)
    (hC : ∀ δ ∈ Set.Ioo 0 r₀,
      MeasureTheory.volume.real (Metric.cthickening δ (frontier S)) ≤ C_bdy * δ)
    {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤
      (max C_bdy 0 * Real.sqrt 3 * L + L ^ 3 * Real.sqrt 3 * L / r₀) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsymm_sub : symmDiff S (voxelUnion S origin L N) ⊆ voxelCube origin L := by
    intro x hx
    rcases hx with ⟨hxS, _⟩ | ⟨hxV, _⟩
    · exact hS_sub hxS
    · exact voxelUnion_subset_voxelCube S origin hL hN hxV
  have hsymm_bound : MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤ L ^ 3 := by
    rw [← volume_real_voxelCube origin hL]
    exact measureReal_mono hsymm_sub (volume_voxelCube_lt_top origin L).ne
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simpa using hsymm_bound
  set δ := Real.sqrt 3 * voxelSide N L
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (div_pos hL_pos hNpos)
  by_cases hδ_lt : δ < r₀
  · have htube : MeasureTheory.volume.real (Metric.cthickening δ (frontier S)) ≤ C_bdy * δ :=
      hC δ ⟨hδ_pos, hδ_lt⟩
    have hcl_sub : closure S ⊆ Metric.closedBall origin (Real.sqrt 3 * L) :=
      closure_minimal (fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact norm_sub_le_sqrt_three_mul_of_mem_voxelCube origin hL (hS_sub hx))
        Metric.isClosed_closedBall
    have hsub_ball : Metric.cthickening δ (frontier S) ⊆
        Metric.closedBall origin (δ + Real.sqrt 3 * L) :=
      (Metric.cthickening_subset_of_subset δ (frontier_subset_closure.trans hcl_sub)).trans
        (cthickening_closedBall_subset hδ_pos.le origin (by positivity))
    have htube_fin : MeasureTheory.volume (Metric.cthickening δ (frontier S)) ≠ ⊤ :=
      ((measure_mono hsub_ball).trans_lt measure_closedBall_lt_top).ne
    have h1 := measureReal_mono (symmDiff_voxelUnion_subset_cthickening hL hS_sub hN) htube_fin
    calc
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N))
        ≤ C_bdy * δ := h1.trans htube
      _ ≤ max C_bdy 0 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le
      _ = (max C_bdy 0 * Real.sqrt 3 * L) / (N : ℝ) := by simp only [δ, voxelSide_def]; ring
      _ ≤ (max C_bdy 0 * Real.sqrt 3 * L + L ^ 3 * Real.sqrt 3 * L / r₀) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (by linarith [(by positivity : 0 ≤ L ^ 3 * Real.sqrt 3 * L / r₀)]) hNpos.le
  · push Not at hδ_lt
    have h1_le : 1 ≤ Real.sqrt 3 * L / (r₀ * (N : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hr₀ hNpos)]
      have h' : r₀ * (N : ℝ) ≤ Real.sqrt 3 * L := by
        have := mul_le_mul_of_nonneg_right hδ_lt hNpos.le
        simpa [δ, voxelSide_def, mul_div_assoc', div_mul_cancel₀ _ hNpos.ne'] using this
      linarith
    calc
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N))
        ≤ L ^ 3 := hsymm_bound
      _ ≤ L ^ 3 * (Real.sqrt 3 * L / (r₀ * (N : ℝ))) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (L ^ 3 * Real.sqrt 3 * L / r₀) / (N : ℝ) := by ring
      _ ≤ (max C_bdy 0 * Real.sqrt 3 * L + L ^ 3 * Real.sqrt 3 * L / r₀) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (by linarith [(by positivity : 0 ≤ max C_bdy 0 * Real.sqrt 3 * L)]) hNpos.le

private lemma norm_setIntegral_voxelUnion_sub_sum_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {S : Set (EuclideanSpace ℝ (Fin 3))}
    {origin : EuclideanSpace ℝ (Fin 3)} {L M_lip : ℝ} (hL : 0 ≤ L) (_hM : 0 ≤ M_lip)
    {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ (Fin 3) → F} (hf_cont : Continuous f)
    (hflip : ∀ (idx : Fin 3 → Fin N),
      ∀ x ∈ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
        ‖f x - f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))‖ ≤ M_lip) :
    ‖(∫ x in voxelUnion S origin L N, f x) -
        ∑ idx ∈ activeVoxelCells S origin L N,
          voxelSide N L ^ 3 • f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))‖ ≤
      M_lip * L ^ 3 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : 0 ≤ voxelSide N L := div_nonneg hL hNpos.le
  have hint_cell : ∀ idx ∈ activeVoxelCells S origin L N,
      IntegrableOn f (voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) := fun idx _ ↦ by
    have hsub : voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val) ⊆
        Metric.closedBall origin (Real.sqrt 3 * L) := fun x hx ↦ by
      have hx_cube : x ∈ voxelCube origin L := by
        rw [← show (N : ℝ) * voxelSide N L = L from mul_div_cancel₀ _ hNpos.ne',
          ← iUnion_voxelCell_eq_voxelCube origin N hd]
        exact Set.mem_iUnion.mpr ⟨idx, hx⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_sub_le_sqrt_three_mul_of_mem_voxelCube origin hL hx_cube
    exact (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  have hdisj : (activeVoxelCells S origin L N : Set (Fin 3 → Fin N)).PairwiseDisjoint
      (fun idx ↦ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) :=
    (pairwiseDisjoint_voxelCell_fin origin (voxelSide N L) N).subset (Set.subset_univ _)
  have hint_const : ∀ idx ∈ activeVoxelCells S origin L N,
      IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦
          f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)))
        (voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) :=
    fun idx _ ↦ integrableOn_const (volume_voxelCell_lt_top origin _ _).ne
  rw [voxelUnion, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_voxelCell _ _ _)
    hdisj hint_cell]
  have hsum_eq : ∑ idx ∈ activeVoxelCells S origin L N,
      voxelSide N L ^ 3 • f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) =
      ∑ idx ∈ activeVoxelCells S origin L N,
        ∫ _ in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
          f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) :=
    Finset.sum_congr rfl fun idx _ ↦ by rw [setIntegral_const, volume_real_voxelCell origin hd]
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  calc
    ‖∑ idx ∈ activeVoxelCells S origin L N,
        ((∫ x in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val), f x) -
          ∫ _ in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
            f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)))‖
      ≤ ∑ idx ∈ activeVoxelCells S origin L N,
          ‖(∫ x in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val), f x) -
            ∫ _ in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
              f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))‖ := norm_sum_le _ _
    _ = ∑ idx ∈ activeVoxelCells S origin L N,
          ‖∫ x in voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
              (f x - f (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)))‖ :=
          Finset.sum_congr rfl fun idx hidx ↦ by
            rw [integral_sub (hint_cell idx hidx) (hint_const idx hidx)]
    _ ≤ ∑ idx ∈ activeVoxelCells S origin L N,
          M_lip * MeasureTheory.volume.real
            (voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val)) :=
          Finset.sum_le_sum fun idx _ ↦
            norm_setIntegral_le_of_norm_le_const (volume_voxelCell_lt_top origin _ _) (hflip idx)
    _ = M_lip * MeasureTheory.volume.real (voxelUnion S origin L N) := by
          rw [← Finset.mul_sum, volume_real_voxelUnion S origin hL hN]
          exact congrArg (M_lip * ·)
            (Finset.sum_congr rfl fun idx _ ↦ volume_real_voxelCell origin hd _)
    _ ≤ M_lip * L ^ 3 := by
          gcongr
          rw [← volume_real_voxelCube origin hL]
          exact measureReal_mono (voxelUnion_subset_voxelCube S origin hL hN)
            (volume_voxelCube_lt_top origin L).ne

private lemma norm_setIntegral_sdiff_symm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S V : Set (EuclideanSpace ℝ (Fin 3))}
    {origin : EuclideanSpace ℝ (Fin 3)} {L M_bd : ℝ} (hL : 0 ≤ L)
    (hS_sub : S ⊆ voxelCube origin L) (hV_sub : V ⊆ voxelCube origin L)
    (hS_meas : MeasurableSet S) (hV_meas : MeasurableSet V)
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf_cont : Continuous f)
    (hf_bd : ∀ x ∈ voxelCube origin L, ‖f x‖ ≤ M_bd) :
    ‖(∫ x in S, f x) - ∫ x in V, f x‖ ≤ M_bd * MeasureTheory.volume.real (symmDiff S V) := by
  have hsub_ball : ∀ U ⊆ voxelCube origin L, U ⊆ Metric.closedBall origin (Real.sqrt 3 * L) :=
    fun U hU x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_sub_le_sqrt_three_mul_of_mem_voxelCube origin hL (hU hx)
  have hInt_S : IntegrableOn f S :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (hsub_ball S hS_sub)
  have hInt_V : IntegrableOn f V :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (hsub_ball V hV_sub)
  have hS_split : ∫ x in S, f x = (∫ x in S ∩ V, f x) + ∫ x in S \ V, f x :=
    (integral_inter_add_sdiff hV_meas hInt_S).symm
  have hV_split : ∫ x in V, f x = (∫ x in S ∩ V, f x) + ∫ x in V \ S, f x := by
    rw [Set.inter_comm S V]
    exact (integral_inter_add_sdiff hS_meas hInt_V).symm
  rw [hS_split, hV_split, add_sub_add_left_eq_sub]
  have hfin_SV : MeasureTheory.volume (S \ V) < ⊤ :=
    (measure_mono (Set.sdiff_subset.trans hS_sub)).trans_lt (volume_voxelCube_lt_top origin L)
  have hfin_VS : MeasureTheory.volume (V \ S) < ⊤ :=
    (measure_mono (Set.sdiff_subset.trans hV_sub)).trans_lt (volume_voxelCube_lt_top origin L)
  have h1 := norm_setIntegral_le_of_norm_le_const hfin_SV fun x hx ↦ hf_bd x (hS_sub hx.1)
  have h2 := norm_setIntegral_le_of_norm_le_const hfin_VS fun x hx ↦ hf_bd x (hV_sub hx.1)
  have hvol_symm : MeasureTheory.volume.real (S \ V) + MeasureTheory.volume.real (V \ S) =
      MeasureTheory.volume.real (symmDiff S V) := by
    rw [symmDiff_def, ← measureReal_union (disjoint_sdiff_self_right.mono_left Set.sdiff_subset)
      (hV_meas.diff hS_meas) hfin_SV.ne hfin_VS.ne]
  calc
    ‖(∫ x in S \ V, f x) - ∫ x in V \ S, f x‖
      ≤ ‖∫ x in S \ V, f x‖ + ‖∫ x in V \ S, f x‖ := norm_sub_le _ _
    _ ≤ M_bd * MeasureTheory.volume.real (S \ V) + M_bd * MeasureTheory.volume.real (V \ S) :=
        add_le_add h1 h2
    _ = M_bd * MeasureTheory.volume.real (symmDiff S V) := by rw [← mul_add, hvol_symm]

private lemma voxelDiscretization_firstMoment_error_le_aux
    {S : Set (EuclideanSpace ℝ (Fin 3))} {origin : EuclideanSpace ℝ (Fin 3)}
    {L C₀ : ℝ} (hL : 0 ≤ L) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ voxelCube origin L)
    (hsymm : ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤ C₀ / (N : ℝ))
    (ρ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖setFirstMoment ρ S - voxelGridFirstMoment ρ S origin L N‖ ≤
      (|ρ| * ((‖origin‖ + Real.sqrt 3 * L) * C₀ + Real.sqrt 3 * L ^ 4)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : 0 ≤ voxelSide N L := div_nonneg hL hNpos.le
  set M_pos := ‖origin‖ + Real.sqrt 3 * L
  have hM_nonneg : 0 ≤ M_pos := by positivity
  have hvox_fm : voxelGridFirstMoment ρ S origin L N =
      ρ • ∑ idx ∈ activeVoxelCells S origin L N,
        voxelSide N L ^ 3 • voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) := by
    rw [voxelGridFirstMoment_def, Finset.smul_sum,
      sum_indicator_smul_activeVoxelCells S origin L N (fun _ ↦ ρ * voxelSide N L ^ 3)
        (fun idx ↦ voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_smul, mul_comm ρ, ← smul_smul]
  rw [setFirstMoment_def, hvox_fm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hdiff_S := norm_setIntegral_sdiff_symm_le hL hS_sub
    (voxelUnion_subset_voxelCube S origin hL hN) hS_meas (measurableSet_voxelUnion S origin L N)
    continuous_id fun x hx ↦ norm_le_of_mem_voxelCube origin hL hx
  have hquad := norm_setIntegral_voxelUnion_sub_sum_le (S := S) hL (by positivity) hN continuous_id
    fun idx x hx ↦ norm_sub_voxelCenter_le origin hd _ hx
  have hcomb : ‖(∫ x in S, x) -
      ∑ idx ∈ activeVoxelCells S origin L N,
        voxelSide N L ^ 3 • voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)‖ ≤
      (M_pos * C₀ + Real.sqrt 3 * L ^ 4) / (N : ℝ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in voxelUnion S origin L N, x) _).trans ?_
    refine (add_le_add (hdiff_S.trans (mul_le_mul_of_nonneg_left (hsymm N hN) hM_nonneg))
      hquad).trans_eq ?_
    simp only [voxelSide_def]
    ring
  exact (mul_le_mul_of_nonneg_left hcomb (abs_nonneg ρ)).trans_eq (by ring)

private lemma voxelDiscretization_inertiaTensorAbout_error_le_aux
    {S : Set (EuclideanSpace ℝ (Fin 3))} {origin : EuclideanSpace ℝ (Fin 3)}
    {L C₀ : ℝ} (hL : 0 ≤ L) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ voxelCube origin L)
    (hsymm : ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤ C₀ / (N : ℝ))
    (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (hN : 1 ≤ N) (a b : Fin 3) :
    |(setInertiaTensorAbout ρ S c - voxelGridInertiaTensorAbout ρ S origin L N c) a b| ≤
      (|ρ| * (2 * (‖origin‖ + Real.sqrt 3 * L + ‖c‖) ^ 2 * C₀ +
        4 * (‖origin‖ + Real.sqrt 3 * L + ‖c‖) * Real.sqrt 3 * L ^ 4)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : 0 ≤ voxelSide N L := div_nonneg hL hNpos.le
  set M_c := ‖origin‖ + Real.sqrt 3 * L + ‖c‖
  have hM_c_nonneg : 0 ≤ M_c := by positivity
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        if a = b then ‖x - c‖ ^ 2 else 0) := by
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; fun_prop
      · simp [hab, continuous_const]
    exact h1.sub (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
      continuous_const).mul
      ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
        continuous_const))
  have hg_bd : ∀ x ∈ voxelCube origin L, ‖g x‖ ≤ 2 * M_c ^ 2 := fun x hx ↦ by
    have hx_c : ‖x - c‖ ≤ M_c :=
      (norm_sub_le x c).trans (add_le_add (norm_le_of_mem_voxelCube origin hL hx) le_rfl)
    have h1 : |if a = b then ‖x - c‖ ^ 2 else 0| ≤ M_c ^ 2 := by
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx_c 2
      · simp [hab, sq_nonneg]
    have ha : |x a - c a| ≤ M_c := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) a).trans hx_c
    have hb : |x b - c b| ≤ M_c := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) b).trans hx_c
    have h2 : |(x a - c a) * (x b - c b)| ≤ M_c ^ 2 := by
      rw [abs_mul]; simpa [sq] using mul_le_mul ha hb (abs_nonneg _) hM_c_nonneg
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hg_lip : ∀ (idx : Fin 3 → Fin N),
      ∀ x ∈ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
        ‖g x - g (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))‖ ≤
          4 * M_c * (Real.sqrt 3 * voxelSide N L) := by
    intro idx x hx
    set y := voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)
    have hmem_cube : ∀ z ∈ voxelCell origin (voxelSide N L) (fun k ↦ (idx k).val),
        z ∈ voxelCube origin L := fun z hz ↦ by
      rw [← show (N : ℝ) * voxelSide N L = L from mul_div_cancel₀ _ hNpos.ne',
        ← iUnion_voxelCell_eq_voxelCube origin N hd]
      exact Set.mem_iUnion.mpr ⟨idx, hz⟩
    have hx_c : ‖x - c‖ ≤ M_c :=
      (norm_sub_le x c).trans (add_le_add (norm_le_of_mem_voxelCube origin hL (hmem_cube x hx))
        le_rfl)
    have hy_c : ‖y - c‖ ≤ M_c := by
      rcases eq_or_lt_of_le hL with rfl | hL_pos
      · have h0 := (hx 0).1.trans_le (hx 0).2
        simp [voxelSide_def] at h0
      · exact (norm_sub_le y c).trans (add_le_add (norm_le_of_mem_voxelCube origin hL
          (hmem_cube y (voxelCenter_mem_voxelCell origin (div_pos hL_pos hNpos) _))) le_rfl)
    have hxy := norm_sub_voxelCenter_le origin hd _ hx
    have hsq_diff : |‖x - c‖ ^ 2 - ‖y - c‖ ^ 2| ≤ 2 * M_c * ‖x - y‖ := by
      have h1 : |‖x - c‖ - ‖y - c‖| ≤ ‖x - y‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)
      have h2 : |‖x - c‖ + ‖y - c‖| ≤ 2 * M_c := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; linarith
      calc
        |‖x - c‖ ^ 2 - ‖y - c‖ ^ 2| = |‖x - c‖ - ‖y - c‖| * |‖x - c‖ + ‖y - c‖| := by
          rw [← abs_mul]; congr 1; ring
        _ ≤ ‖x - y‖ * (2 * M_c) := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        _ = 2 * M_c * ‖x - y‖ := by ring
    have hprod_diff : |(x a - c a) * (x b - c b) - (y a - c a) * (y b - c b)| ≤
        2 * M_c * ‖x - y‖ := by
      have hxa : |x a - y a| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) a
      have hxb : |x b - y b| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) b
      have hxbc : |x b - c b| ≤ M_c := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) b).trans hx_c
      have hyac : |y a - c a| ≤ M_c := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (y - c) a).trans hy_c
      calc
        |(x a - c a) * (x b - c b) - (y a - c a) * (y b - c b)|
          = |(x a - y a) * (x b - c b) + (y a - c a) * (x b - y b)| := by congr 1; ring
        _ ≤ |x a - y a| * |x b - c b| + |y a - c a| * |x b - y b| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖x - y‖ * M_c + M_c * ‖x - y‖ := by gcongr
        _ = 2 * M_c * ‖x - y‖ := by ring
    have hcomb : |g x - g y| ≤ 4 * M_c * ‖x - y‖ := by
      by_cases hab : a = b
      · calc
          |g x - g y| = |(‖x - c‖ ^ 2 - ‖y - c‖ ^ 2) -
              ((x a - c a) * (x b - c b) - (y a - c a) * (y b - c b))| := by
                simp only [g, hab, ↓reduceIte]; congr 1; ring
          _ ≤ 2 * M_c * ‖x - y‖ + 2 * M_c * ‖x - y‖ :=
              (abs_sub _ _).trans (add_le_add hsq_diff hprod_diff)
          _ = 4 * M_c * ‖x - y‖ := by ring
      · simp only [g, hab, ↓reduceIte, zero_sub, neg_sub_neg]
        rw [abs_sub_comm]
        linarith [mul_nonneg hM_c_nonneg (norm_nonneg (x - y))]
    rw [Real.norm_eq_abs]
    exact hcomb.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hvox_ab : voxelGridInertiaTensorAbout ρ S origin L N c a b =
      ρ * ∑ idx ∈ activeVoxelCells S origin L N,
        voxelSide N L ^ 3 * g (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) := by
    rw [voxelGridInertiaTensorAbout_def, Matrix.sum_apply, Finset.mul_sum]
    have hterm : ∀ idx : Fin 3 → Fin N,
        pointInertiaMatrix
            (S.indicator (fun _ ↦ (1 : ℝ))
              (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
              (ρ * voxelSide N L ^ 3))
            (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c).ofLp a b =
          S.indicator (fun _ ↦ (1 : ℝ))
              (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)) *
            (ρ * (voxelSide N L ^ 3 *
              g (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)))) := fun idx ↦ by
      have hdot : (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c).ofLp ⬝ᵥ
          (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c).ofLp =
          ‖voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) - c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [pointInertiaMatrix_apply, hdot]
      dsimp only [g]
      by_cases hab : a = b <;> simp [hab] <;> ring
    simp_rw [hterm]
    rw [sum_indicator_mul_activeVoxelCells S origin L N
      (fun idx ↦ ρ * (voxelSide N L ^ 3 *
        g (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)))),
      ← Finset.mul_sum]
  rw [Matrix.sub_apply, setInertiaTensorAbout_apply, hvox_ab, ← mul_sub, abs_mul]
  have hdiff_S := norm_setIntegral_sdiff_symm_le hL hS_sub
    (voxelUnion_subset_voxelCube S origin hL hN) hS_meas (measurableSet_voxelUnion S origin L N)
    hg_cont hg_bd
  have hquad := norm_setIntegral_voxelUnion_sub_sum_le (S := S) hL (by positivity) hN hg_cont hg_lip
  simp only [Real.norm_eq_abs, smul_eq_mul] at hdiff_S hquad
  have hcomb : |(∫ x in S, g x) - ∑ idx ∈ activeVoxelCells S origin L N,
      voxelSide N L ^ 3 * g (voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))| ≤
      (2 * M_c ^ 2 * C₀ + 4 * M_c * Real.sqrt 3 * L ^ 4) / (N : ℝ) := by
    refine (abs_sub_le (∫ x in S, g x) (∫ x in voxelUnion S origin L N, g x) _).trans
      ((add_le_add (hdiff_S.trans (mul_le_mul_of_nonneg_left (hsymm N hN) (by positivity)))
        hquad).trans_eq ?_)
    simp only [voxelSide_def]
    ring
  exact (mul_le_mul_of_nonneg_left hcomb (abs_nonneg ρ)).trans_eq (by ring)

private lemma voxelDiscretization_com_error_le_aux
    {S : Set (EuclideanSpace ℝ (Fin 3))} {origin : EuclideanSpace ℝ (Fin 3)}
    {L C₀ : ℝ} (hL : 0 ≤ L) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ voxelCube origin L)
    (hsymm : ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤ C₀ / (N : ℝ))
    (hVpos : 0 < MeasureTheory.volume.real S) {N : ℕ} (hN : 1 ≤ N) :
    ‖setCOM S - voxelGridCOM S origin L N‖ ≤
      max (4 * (‖origin‖ + Real.sqrt 3 * L) * C₀ / MeasureTheory.volume.real S)
        (((‖origin‖ + Real.sqrt 3 * L) * C₀ + Real.sqrt 3 * L ^ 4) /
          MeasureTheory.volume.real S +
          (‖origin‖ + Real.sqrt 3 * L) * C₀ / MeasureTheory.volume.real S) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M_pos := ‖origin‖ + Real.sqrt 3 * L
  set V_S := MeasureTheory.volume.real S
  set V_G := voxelGridMass 1 S origin L N
  have hM_nonneg : 0 ≤ M_pos := by positivity
  have hVG_eq : V_G = MeasureTheory.volume.real (voxelUnion S origin L N) := by
    simpa [setMass_def, one_mul] using voxelGridMass_eq_setMass_voxelUnion 1 S origin hL hN
  have hVG_nonneg : 0 ≤ V_G := hVG_eq ▸ measureReal_nonneg
  have hfin_S : MeasureTheory.volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (volume_voxelCube_lt_top origin L)
  have hsetCOM_norm : ‖setCOM S‖ ≤ M_pos := by
    have hint_S := norm_setIntegral_le_of_norm_le_const hfin_S
      fun x hx ↦ norm_le_of_mem_voxelCube origin hL (hS_sub hx)
    rw [setCOM_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le)]
    calc
      V_S⁻¹ * ‖∫ x in S, x‖ ≤ V_S⁻¹ * (M_pos * V_S) :=
        mul_le_mul_of_nonneg_left hint_S (inv_nonneg.mpr hVpos.le)
      _ = M_pos := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hVpos.ne', mul_one]
  have hvoxCOM_norm : ‖voxelGridCOM S origin L N‖ ≤ M_pos := by
    rcases hVG_nonneg.eq_or_lt with hVG0 | hVGpos
    · dsimp only [V_G] at hVG0
      rw [voxelGridCOM_def, ← hVG0, inv_zero, zero_smul, norm_zero]
      exact hM_nonneg
    · have hvox_fm : voxelGridFirstMoment 1 S origin L N =
          ∑ idx ∈ activeVoxelCells S origin L N,
            voxelSide N L ^ 3 • voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) := by
        rw [voxelGridFirstMoment_def, sum_indicator_smul_activeVoxelCells S origin L N
          (fun _ ↦ (1 : ℝ) * voxelSide N L ^ 3)
          (fun idx ↦ voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val))]
        simp only [one_mul]
      have hd : 0 ≤ voxelSide N L := div_nonneg hL hNpos.le
      have hfm_norm : ‖voxelGridFirstMoment 1 S origin L N‖ ≤ V_G * M_pos := by
        rw [hvox_fm]
        calc
          ‖∑ idx ∈ activeVoxelCells S origin L N,
              voxelSide N L ^ 3 • voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)‖
            ≤ ∑ idx ∈ activeVoxelCells S origin L N,
                ‖voxelSide N L ^ 3 •
                  voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val)‖ := norm_sum_le _ _
          _ ≤ ∑ idx ∈ activeVoxelCells S origin L N, voxelSide N L ^ 3 * M_pos :=
                Finset.sum_le_sum fun idx hidx ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hd 3)]
                  have hmem : voxelCenter origin (voxelSide N L) (fun k ↦ (idx k).val) ∈ S :=
                    mem_activeVoxelCells_iff.mp hidx
                  exact mul_le_mul_of_nonneg_left
                    (norm_le_of_mem_voxelCube origin hL (hS_sub hmem)) (pow_nonneg hd 3)
          _ = V_G * M_pos := by rw [← Finset.sum_mul, hVG_eq, volume_real_voxelUnion S origin hL hN]
      rw [voxelGridCOM_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hVGpos.le)]
      calc
        V_G⁻¹ * ‖voxelGridFirstMoment 1 S origin L N‖ ≤ V_G⁻¹ * (V_G * M_pos) :=
          mul_le_mul_of_nonneg_left hfm_norm (inv_nonneg.mpr hVGpos.le)
        _ = M_pos := by rw [← mul_assoc, inv_mul_cancel₀ hVGpos.ne', one_mul]
  have hV_diff : |V_S - V_G| ≤ C₀ / (N : ℝ) := by
    have hbd := norm_setIntegral_sdiff_symm_le (M_bd := 1) hL hS_sub
      (voxelUnion_subset_voxelCube S origin hL hN) hS_meas (measurableSet_voxelUnion S origin L N)
      (continuous_const (y := (1 : ℝ))) fun _ _ ↦ by norm_num
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, Real.norm_eq_abs] at hbd
    rw [← hVG_eq] at hbd
    exact hbd.trans (hsymm N hN)
  by_cases hhalf : V_G ≤ V_S / 2
  · have h1_le : 1 ≤ (2 * C₀ / V_S) / (N : ℝ) := by
      have hle : V_S / 2 ≤ C₀ / (N : ℝ) :=
        (by linarith : V_S / 2 ≤ V_S - V_G).trans ((le_abs_self _).trans hV_diff)
      have hdiv := div_le_div_of_nonneg_right hle (by positivity : 0 ≤ V_S / 2)
      rw [div_self (by positivity)] at hdiv
      refine hdiv.trans_eq ?_
      field_simp
    calc
      ‖setCOM S - voxelGridCOM S origin L N‖ ≤ ‖setCOM S‖ + ‖voxelGridCOM S origin L N‖ :=
        norm_sub_le _ _
      _ ≤ 2 * M_pos := by linarith
      _ ≤ (2 * M_pos) * ((2 * C₀ / V_S) / (N : ℝ)) := le_mul_of_one_le_right (by positivity) h1_le
      _ = (4 * M_pos * C₀ / V_S) / (N : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le
  · have hVG_pos : 0 < V_G := by linarith
    have hF_diff : ‖setFirstMoment 1 S - voxelGridFirstMoment 1 S origin L N‖ ≤
        (M_pos * C₀ + Real.sqrt 3 * L ^ 4) / (N : ℝ) := by
      simpa using voxelDiscretization_firstMoment_error_le_aux hL hS_meas hS_sub hsymm 1 hN
    have hdecomp : setCOM S - voxelGridCOM S origin L N =
        V_S⁻¹ • (setFirstMoment 1 S - voxelGridFirstMoment 1 S origin L N) +
          (V_S⁻¹ * (V_G - V_S)) • voxelGridCOM S origin L N := by
      have hv1 : setCOM S = V_S⁻¹ • setFirstMoment 1 S := by
        simp only [setCOM_def, setFirstMoment_def, one_smul, V_S]
      have hv2 : voxelGridCOM S origin L N = V_G⁻¹ • voxelGridFirstMoment 1 S origin L N := rfl
      rw [hv1, hv2, smul_sub, smul_smul]
      have h1 : V_S⁻¹ * (V_G - V_S) * V_G⁻¹ = V_S⁻¹ - V_G⁻¹ := by
        field_simp [hVpos.ne', hVG_pos.ne']
      rw [h1, sub_smul]
      abel
    rw [hdecomp]
    calc
      ‖V_S⁻¹ • (setFirstMoment 1 S - voxelGridFirstMoment 1 S origin L N) +
          (V_S⁻¹ * (V_G - V_S)) • voxelGridCOM S origin L N‖
        ≤ ‖V_S⁻¹ • (setFirstMoment 1 S - voxelGridFirstMoment 1 S origin L N)‖ +
            ‖(V_S⁻¹ * (V_G - V_S)) • voxelGridCOM S origin L N‖ := norm_add_le _ _
      _ = V_S⁻¹ * ‖setFirstMoment 1 S - voxelGridFirstMoment 1 S origin L N‖ +
            V_S⁻¹ * |V_G - V_S| * ‖voxelGridCOM S origin L N‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr hVpos.le)]
      _ ≤ V_S⁻¹ * ((M_pos * C₀ + Real.sqrt 3 * L ^ 4) / (N : ℝ)) +
            V_S⁻¹ * (C₀ / (N : ℝ)) * M_pos := by
            have hVG_diff : |V_G - V_S| ≤ C₀ / (N : ℝ) := by rwa [abs_sub_comm]
            have hC₀N : 0 ≤ C₀ / (N : ℝ) := (abs_nonneg _).trans hVG_diff
            gcongr
      _ = ((M_pos * C₀ + Real.sqrt 3 * L ^ 4) / V_S + M_pos * C₀ / V_S) / (N : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hNpos.le

/-- General $O(1/N)$ convergence theorem for cubic voxel-grid discretization of a measurable
subset `S ⊆ voxelCube origin L` satisfying a linear Minkowski boundary-tube bound on
`Set.Ioo 0 r₀`. Bounds mass, first moment, center of mass (when `0 < volume.real S`), and
entrywise inertia tensor about any basepoint `c` for all `1 ≤ N`. -/
theorem voxelDiscretization_error_le (ρ : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {origin : EuclideanSpace ℝ (Fin 3)} {L r₀ C_bdy : ℝ} (hL : 0 ≤ L)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ voxelCube origin L) (hr₀ : 0 < r₀)
    (hC : ∀ δ ∈ Set.Ioo 0 r₀,
      MeasureTheory.volume.real (Metric.cthickening δ (frontier S)) ≤ C_bdy * δ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |setMass ρ S - voxelGridMass ρ S origin L N| ≤ C / (N : ℝ) ∧
      ‖setFirstMoment ρ S - voxelGridFirstMoment ρ S origin L N‖ ≤ C / (N : ℝ) ∧
      (0 < MeasureTheory.volume.real S →
        ‖setCOM S - voxelGridCOM S origin L N‖ ≤ C / (N : ℝ)) ∧
      (∀ a b : Fin 3,
        |(setInertiaTensorAbout ρ S c - voxelGridInertiaTensorAbout ρ S origin L N c) a b| ≤
          C / (N : ℝ)) := by
  set C₀ := max C_bdy 0 * Real.sqrt 3 * L + L ^ 3 * Real.sqrt 3 * L / r₀
  set M_pos := ‖origin‖ + Real.sqrt 3 * L
  set M_c := M_pos + ‖c‖
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hsymm : ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.volume.real (symmDiff S (voxelUnion S origin L N)) ≤ C₀ / (N : ℝ) :=
    fun N hN ↦ volume_real_symmDiff_voxelUnion_le hL hS_sub hr₀ hC hN
  have hmass : ∀ N : ℕ, 1 ≤ N →
      |setMass ρ S - voxelGridMass ρ S origin L N| ≤ (|ρ| * C₀) / (N : ℝ) := fun N hN ↦ by
    rw [voxelGridMass_eq_setMass_voxelUnion ρ S origin hL hN, setMass_def, setMass_def, ← mul_sub,
      abs_mul]
    have hV_bd := norm_setIntegral_sdiff_symm_le (M_bd := 1) hL hS_sub
      (voxelUnion_subset_voxelCube S origin hL hN) hS_meas (measurableSet_voxelUnion S origin L N)
      (continuous_const (y := (1 : ℝ))) fun _ _ ↦ by norm_num
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, Real.norm_eq_abs] at hV_bd
    exact (mul_le_mul_of_nonneg_left (hV_bd.trans (hsymm N hN)) (abs_nonneg ρ)).trans_eq (by ring)
  set C₁ := |ρ| * (M_pos * C₀ + Real.sqrt 3 * L ^ 4)
  set C_I := |ρ| * (2 * M_c ^ 2 * C₀ + 4 * M_c * Real.sqrt 3 * L ^ 4)
  by_cases hVpos : 0 < MeasureTheory.volume.real S
  · set V_S := MeasureTheory.volume.real S
    set C_com := max (4 * M_pos * C₀ / V_S)
      ((M_pos * C₀ + Real.sqrt 3 * L ^ 4) / V_S + M_pos * C₀ / V_S)
    refine ⟨max (|ρ| * C₀) (max C₁ (max C_com C_I)), by positivity, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨(hmass N hN).trans (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le),
      (voxelDiscretization_firstMoment_error_le_aux hL hS_meas hS_sub hsymm ρ hN).trans
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hNpos.le),
      fun _ ↦ (voxelDiscretization_com_error_le_aux hL hS_meas hS_sub hsymm hVpos hN).trans
        (div_le_div_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hNpos.le),
      fun a b ↦ (voxelDiscretization_inertiaTensorAbout_error_le_aux hL hS_meas hS_sub hsymm ρ c
        hN a b).trans (div_le_div_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hNpos.le)⟩
  · refine ⟨max (|ρ| * C₀) (max C₁ C_I), by positivity, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨(hmass N hN).trans (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le),
      (voxelDiscretization_firstMoment_error_le_aux hL hS_meas hS_sub hsymm ρ hN).trans
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hNpos.le),
      fun h ↦ absurd h hVpos,
      fun a b ↦ (voxelDiscretization_inertiaTensorAbout_error_le_aux hL hS_meas hS_sub hsymm ρ c
        hN a b).trans (div_le_div_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) hNpos.le)⟩

/-- Unconditional Minkowski boundary-tube bound for an arbitrary finite union of open balls in
$\mathbb{R}^3$: for `0 ≤ δ` and `∀ i, δ ≤ r i`,
$$\mathrm{vol}\bigl(\mathrm{cthickening}_\delta(\partial \bigcup_i B(c_i, r_i))\bigr)
  \le \frac{32}{3}\pi \Bigl(\sum_i r_i^2\Bigr)\delta.$$ -/
theorem volume_real_cthickening_frontier_iUnion_ball_le {ι : Type*} [Fintype ι]
    (c : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, δ ≤ r i) :
    MeasureTheory.volume.real
        (Metric.cthickening δ (frontier (⋃ i : ι, Metric.ball (c i) (r i)))) ≤
      ((32 / 3 : ℝ) * Real.pi * ∑ i : ι, r i ^ 2) * δ := by
  classical
  have hfront : frontier (⋃ i : ι, Metric.ball (c i) (r i)) ⊆
      ⋃ i : ι, Metric.sphere (c i) (r i) := by
    have hcl := closure_iUnion_of_finite (fun i : ι ↦ Metric.ball (c i) (r i))
    intro x hx
    rw [frontier, hcl] at hx
    rcases hx with ⟨⟨_, ⟨i, rfl⟩, hxi⟩, hxnot⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [← frontier_ball (c i) (hr i).ne']
    exact ⟨hxi, fun hxin ↦ hxnot (interior_mono (Set.subset_iUnion _ i) hxin)⟩
  have hcthick : Metric.cthickening δ (⋃ i : ι, Metric.sphere (c i) (r i)) ⊆
      ⋃ i : ι, (Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ)) := by
    intro x hx
    rw [Metric.mem_cthickening_iff] at hx
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp only [Set.iUnion_of_empty, Metric.infEDist_empty] at hx
      exact absurd hx (by simp)
    have hinf_eq : Metric.infEDist x (⋃ i : ι, Metric.sphere (c i) (r i)) =
        ⨅ i : ι, Metric.infEDist x (Metric.sphere (c i) (r i)) := by
      simp [Metric.infEDist_iUnion]
    rw [hinf_eq] at hx
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
      (f := fun i : ι ↦ Metric.infEDist x (Metric.sphere (c i) (r i)))
    have hxi : Metric.infEDist x (Metric.sphere (c i) (r i)) ≤ ENNReal.ofReal δ := hi ▸ hx
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hlt : Metric.infEDist x (Metric.sphere (c i) (r i)) < ENNReal.ofReal (δ + ε) :=
        hxi.trans_lt
          (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_of_pos_right δ hε))
      obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp hlt
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hxy
      rw [Metric.mem_sphere] at hy
      linarith [dist_triangle x y (c i)]
    · intro hball
      rw [Metric.mem_ball] at hball
      have hle : ENNReal.ofReal (r i) - edist x (c i) ≤
          Metric.infEDist x (Metric.sphere (c i) (r i)) := by
        refine Metric.le_infEDist.mpr fun y hy ↦ tsub_le_iff_right.mpr ?_
        rw [Metric.mem_sphere] at hy
        calc
          ENNReal.ofReal (r i) = edist y (c i) := by rw [edist_dist, hy]
          _ ≤ edist y x + edist x (c i) := edist_triangle _ _ _
          _ = edist x y + edist x (c i) := by rw [edist_comm]
      have hdist_le : ENNReal.ofReal (r i) ≤ ENNReal.ofReal δ + edist x (c i) :=
        tsub_le_iff_right.mp (hle.trans hxi)
      rw [edist_dist, ← ENNReal.ofReal_add hδ0 dist_nonneg,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg hδ0 dist_nonneg)] at hdist_le
      linarith
  have hfin : ∀ i : ι,
      MeasureTheory.volume (Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ)) <
        ⊤ := fun i ↦ (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top
  have hU_fin : MeasureTheory.volume
      (⋃ i : ι, (Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ))) ≠ ⊤ := by
    refine ((measure_iUnion_le _).trans_lt ?_).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ hfin i
  have hmono :=
    measureReal_mono ((Metric.cthickening_subset_of_subset δ hfront).trans hcthick) hU_fin
  have hsum := measureReal_iUnion_fintype_le (μ := MeasureTheory.volume)
    (fun i : ι ↦ Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ))
  refine hmono.trans (hsum.trans ?_)
  have hterm : ∀ i : ι,
      MeasureTheory.volume.real
          (Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ)) ≤
        (32 / 3 : ℝ) * Real.pi * r i ^ 2 * δ := fun i ↦ by
    have hsub_ball : Metric.ball (c i) (r i - δ) ⊆ Metric.closedBall (c i) (r i + δ) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
    rw [measureReal_sdiff hsub_ball measurableSet_ball measure_closedBall_lt_top.ne]
    have hm₁ : MeasureTheory.volume.real (Metric.closedBall (c i) (r i + δ)) =
        (4 / 3 : ℝ) * Real.pi * (r i + δ) ^ 3 := by
      simpa [setMass_def, one_mul, ballMass_def] using
        setMass_closedBall 1 (c i) (add_nonneg (hr i).le hδ0)
    have hm₂ : MeasureTheory.volume.real (Metric.ball (c i) (r i - δ)) =
        (4 / 3 : ℝ) * Real.pi * (r i - δ) ^ 3 := by
      simpa [setMass_def, one_mul, ballMass_def] using
        setMass_ball 1 (c i) (sub_nonneg.mpr (hδ i))
    rw [hm₁, hm₂]
    have hδr : δ ^ 2 ≤ r i ^ 2 := pow_le_pow_left₀ hδ0 (hδ i) 2
    have hdiff_cube : (r i + δ) ^ 3 - (r i - δ) ^ 3 = 6 * r i ^ 2 * δ + 2 * δ ^ 3 := by ring
    have hδ3 : δ ^ 3 ≤ r i ^ 2 * δ := by
      calc δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ r i ^ 2 * δ := mul_le_mul_of_nonneg_right hδr hδ0
    calc
      (4 / 3 : ℝ) * Real.pi * (r i + δ) ^ 3 - (4 / 3 : ℝ) * Real.pi * (r i - δ) ^ 3
        = (4 / 3 : ℝ) * Real.pi * (6 * r i ^ 2 * δ + 2 * δ ^ 3) := by rw [← mul_sub, hdiff_cube]
      _ ≤ (4 / 3 : ℝ) * Real.pi * (6 * r i ^ 2 * δ + 2 * (r i ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (32 / 3 : ℝ) * Real.pi * r i ^ 2 * δ := by ring
  calc
    ∑ i : ι, MeasureTheory.volume.real
        (Metric.closedBall (c i) (r i + δ) \ Metric.ball (c i) (r i - δ))
      ≤ ∑ i : ι, (32 / 3 : ℝ) * Real.pi * r i ^ 2 * δ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((32 / 3 : ℝ) * Real.pi * ∑ i : ι, r i ^ 2) * δ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Unconditional $O(1/N)$ voxel-grid convergence for any finite union of open balls contained in
`voxelCube origin L`. -/
theorem voxelDiscretization_converges_iUnion_ball {ι : Type*} [Finite ι] (ρ : ℝ)
    (c : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (origin : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : 0 ≤ L)
    (hsub : (⋃ i : ι, Metric.ball (c i) (r i)) ⊆ voxelCube origin L)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |setMass ρ (⋃ i : ι, Metric.ball (c i) (r i)) -
          voxelGridMass ρ (⋃ i : ι, Metric.ball (c i) (r i)) origin L N| ≤ C / (N : ℝ) ∧
      ‖setFirstMoment ρ (⋃ i : ι, Metric.ball (c i) (r i)) -
          voxelGridFirstMoment ρ (⋃ i : ι, Metric.ball (c i) (r i)) origin L N‖ ≤ C / (N : ℝ) ∧
      ‖setCOM (⋃ i : ι, Metric.ball (c i) (r i)) -
          voxelGridCOM (⋃ i : ι, Metric.ball (c i) (r i)) origin L N‖ ≤ C / (N : ℝ) ∧
      (∀ a b : Fin 3,
        |(setInertiaTensorAbout ρ (⋃ i : ι, Metric.ball (c i) (r i)) p -
            voxelGridInertiaTensorAbout ρ (⋃ i : ι, Metric.ball (c i) (r i)) origin L N p) a b| ≤
          C / (N : ℝ)) := by
  cases nonempty_fintype ι
  set S := ⋃ i : ι, Metric.ball (c i) (r i)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, le_rfl, fun N _ ↦ ?_⟩
    have hS0 : S = ∅ := by simp [S]
    simp [hS0, setCOM_def, voxelGridMass_def, voxelGridFirstMoment_def, voxelGridCOM_def,
      voxelGridInertiaTensorAbout_def]
  · set r₀ := Finset.univ.inf' Finset.univ_nonempty r
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
    have hr₀_le : ∀ i, r₀ ≤ r i := fun i ↦ Finset.inf'_le r (Finset.mem_univ i)
    have hC := fun δ (hδ : δ ∈ Set.Ioo 0 r₀) ↦
      volume_real_cthickening_frontier_iUnion_ball_le c r hr hδ.1.le
        fun i ↦ hδ.2.le.trans (hr₀_le i)
    obtain ⟨C, hC0, hbd⟩ := voxelDiscretization_error_le ρ hL hS_meas hsub hr₀ hC p
    obtain ⟨i₀⟩ := hι
    have hVpos : 0 < MeasureTheory.volume.real S := by
      have hfin : MeasureTheory.volume S ≠ ⊤ :=
        ((measure_mono hsub).trans_lt (volume_voxelCube_lt_top origin L)).ne
      have hball_pos : 0 < MeasureTheory.volume.real (Metric.ball (c i₀) (r i₀)) := by
        have hm : 0 < setMass 1 (Metric.ball (c i₀) (r i₀)) := by
          rw [setMass_ball 1 (c i₀) (hr i₀).le, ballMass_def]
          exact mul_pos one_pos
            (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos (hr i₀) 3))
        simpa [setMass_def, one_mul] using hm
      exact hball_pos.trans_le
        (measureReal_mono (Set.subset_iUnion (fun i ↦ Metric.ball (c i) (r i)) i₀) hfin)
    refine ⟨C, hC0, fun N hN ↦ ?_⟩
    obtain ⟨hm, hfm, hcom, hI⟩ := hbd N hN
    exact ⟨hm, hfm, hcom hVpos, hI⟩

end VoxelDiscretization

/-! ### Positive and negative voxel witnesses -/

section Witnesses

/-- Positive witness: on the unit cube `voxelCube 0 1`, the `2 × 2 × 2` voxel discretization
recovers exact unit mass `1` and center of mass `(1/2, 1/2, 1/2)`, gives central inertia tensor
`(1/8) • 1`, and strictly improves the degenerate `1 × 1 × 1` central inertia tensor `0`. -/
theorem witness_unitCube_voxelGrid :
    let cube := voxelCube (0 : EuclideanSpace ℝ (Fin 3)) 1
    let com := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2, 1 / 2]
    voxelGridMass 1 cube 0 1 2 = 1 ∧
      voxelGridCOM cube 0 1 2 = com ∧
      voxelGridInertiaTensorAbout 1 cube 0 1 2 com =
        (1 / 8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      voxelGridInertiaTensorAbout 1 cube 0 1 1 com = 0 ∧
      voxelGridInertiaTensorAbout 1 cube 0 1 2 com ≠
        voxelGridInertiaTensorAbout 1 cube 0 1 1 com := by
  intro cube com
  let ctr₂ : (Fin 3 → Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ voxelCenter 0 (voxelSide 2 1) (fun k ↦ (idx k).val)
  let ctr₁ : (Fin 3 → Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ voxelCenter 0 (voxelSide 1 1) (fun k ↦ (idx k).val)
  let e23 : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun f ↦ (f 0, f 1, f 2), fun t ↦ ![t.1, t.2.1, t.2.2],
      fun f ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hmem₂ : ∀ idx : Fin 3 → Fin 2, ctr₂ idx ∈ cube := fun idx k ↦ by
    rcases (by omega : (idx k).val = 0 ∨ (idx k).val = 1) with hk | hk <;>
      simp [ctr₂, voxelCenter_apply, voxelSide_def, hk] <;> norm_num
  have hm : voxelGridMass 1 cube 0 1 2 = 1 := by
    rw [voxelGridMass_def]
    have hpt : ∀ idx : Fin 3 → Fin 2,
        cube.indicator (fun _ ↦ (1 : ℝ)) (ctr₂ idx) * (1 * voxelSide 2 1 ^ 3) = 1 / 8 :=
      fun idx ↦ by rw [Set.indicator_of_mem (hmem₂ idx), voxelSide_def]; norm_num
    dsimp only [ctr₂] at hpt
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
    norm_num
  have hfm : voxelGridFirstMoment 1 cube 0 1 2 = com := by
    rw [voxelGridFirstMoment_def]
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hpt : ∀ idx : Fin 3 → Fin 2,
        cube.indicator (fun _ ↦ (1 : ℝ)) (ctr₂ idx) * (1 * voxelSide 2 1 ^ 3) * ctr₂ idx k =
          (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (idx k : ℝ) + 1 / 4) := fun idx ↦ by
      rw [Set.indicator_of_mem (hmem₂ idx)]
      simp only [ctr₂, voxelCenter_apply, voxelSide_def, PiLp.zero_apply, zero_add]
      ring
    dsimp only [ctr₂] at hpt
    simp_rw [hpt, ← Equiv.sum_comp e23.symm]
    fin_cases k <;> (simp [e23, Fintype.sum_prod_type, Fin.sum_univ_two, com]; norm_num)
  have hcom : voxelGridCOM cube 0 1 2 = com := by
    rw [voxelGridCOM_def, hm, hfm, inv_one, one_smul]
  have hI₂ : voxelGridInertiaTensorAbout 1 cube 0 1 2 com =
      (1 / 8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    rw [voxelGridInertiaTensorAbout_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hcom_k : ∀ j : Fin 3, com j = 1 / 2 := fun j ↦ by fin_cases j <;> rfl
    have hdiff : ∀ idx : Fin 3 → Fin 2, ∀ k : Fin 3,
        ctr₂ idx k - com k = if (idx k : ℕ) = 0 then -(1 / 4 : ℝ) else 1 / 4 := fun idx k ↦ by
      by_cases hk : (idx k : ℕ) = 0
      · simp [ctr₂, voxelCenter_apply, voxelSide_def, hcom_k k, hk]; norm_num
      · have h1 : (idx k : ℕ) = 1 := by omega
        simp [ctr₂, voxelCenter_apply, voxelSide_def, hcom_k k, h1]; norm_num
    have hdot_idx : ∀ idx : Fin 3 → Fin 2,
        (ctr₂ idx - com).ofLp ⬝ᵥ (ctr₂ idx - com).ofLp = 3 / 16 := fun idx ↦ by
      simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply, hdiff]
      rcases eq_or_ne (idx 0 : ℕ) 0 with h0 | h0 <;>
        rcases eq_or_ne (idx 1 : ℕ) 0 with h1 | h1 <;>
        rcases eq_or_ne (idx 2 : ℕ) 0 with h2 | h2 <;> simp [h0, h1, h2] <;> norm_num
    have hpt : ∀ idx : Fin 3 → Fin 2,
        pointInertiaMatrix (cube.indicator (fun _ ↦ (1 : ℝ)) (ctr₂ idx) * (1 * voxelSide 2 1 ^ 3))
            (ctr₂ idx - com).ofLp a b =
          (1 / 8 : ℝ) * ((if a = b then (3 / 16 : ℝ) else 0) -
            (ctr₂ idx a - com a) * (ctr₂ idx b - com b)) := fun idx ↦ by
      rw [pointInertiaMatrix_apply, Set.indicator_of_mem (hmem₂ idx), hdot_idx idx, voxelSide_def]
      norm_num
    dsimp only [ctr₂] at hpt
    simp_rw [hpt]
    by_cases hab : a = b
    · subst hab
      have hc : ∀ idx : Fin 3 → Fin 2,
          (1 / 8 : ℝ) * ((3 / 16 : ℝ) - (ctr₂ idx a - com a) * (ctr₂ idx a - com a)) =
            1 / 64 := fun idx ↦ by
        rw [hdiff]; split_ifs <;> norm_num
      dsimp only [ctr₂] at hc
      simp only [↓reduceIte]
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
      norm_num
    · have hc : ∀ idx : Fin 3 → Fin 2,
          (1 / 8 : ℝ) * ((if a = b then (3 / 16 : ℝ) else 0) -
            (ctr₂ idx a - com a) * (ctr₂ idx b - com b)) =
            -(1 / 8 : ℝ) * ((if (idx a : ℕ) = 0 then -(1 / 4 : ℝ) else 1 / 4) *
              (if (idx b : ℕ) = 0 then -(1 / 4 : ℝ) else 1 / 4)) := fun idx ↦ by
        simp only [hab, ↓reduceIte, zero_sub, hdiff]; ring
      dsimp only [ctr₂] at hc
      simp_rw [hc]
      simp only [hab, ↓reduceIte, mul_zero]
      rw [← Equiv.sum_comp e23.symm]
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | simp [e23, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hI₁ : voxelGridInertiaTensorAbout 1 cube 0 1 1 com = 0 := by
    rw [voxelGridInertiaTensorAbout_def]
    have hpt : ∀ idx : Fin 3 → Fin 1,
        pointInertiaMatrix
            (cube.indicator (fun _ ↦ (1 : ℝ)) (ctr₁ idx) * (1 * voxelSide 1 1 ^ 3))
            (ctr₁ idx - com).ofLp = 0 := fun idx ↦ by
      have hzero : (ctr₁ idx - com).ofLp = 0 := by
        ext k; fin_cases k <;> simp [ctr₁, voxelCenter_apply, voxelSide_def, com]
      rw [hzero, pointInertiaMatrix_zero_pos]
    dsimp only [ctr₁] at hpt
    simp_rw [hpt, Finset.sum_const_zero]
  refine ⟨hm, hcom, hI₂, hI₁, fun h ↦ ?_⟩
  rw [hI₂, hI₁] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- Ball-discretization convergence & coarse-error witness: the unit ball centered at `(1, 1, 1)`
lies in `voxelCube 0 2`, obeys unconditional $O(1/N)$ voxel convergence for mass, first moment,
center of mass, and inertia tensor, yet at coarse resolution `N = 1` gives `voxelGridMass = 8 ≠
(4/3)π = setMass`. -/
theorem witness_ball_voxelDiscretization :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let B := Metric.ball c 1
    voxelGridMass 1 B 0 2 1 = 8 ∧ setMass 1 B = (4 / 3 : ℝ) * Real.pi ∧
      voxelGridMass 1 B 0 2 1 ≠ setMass 1 B ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |setMass 1 B - voxelGridMass 1 B 0 2 N| ≤ C / (N : ℝ) ∧
        ‖setFirstMoment 1 B - voxelGridFirstMoment 1 B 0 2 N‖ ≤ C / (N : ℝ) ∧
        ‖setCOM B - voxelGridCOM B 0 2 N‖ ≤ C / (N : ℝ) ∧
        (∀ a b : Fin 3,
          |(setInertiaTensorAbout 1 B c - voxelGridInertiaTensorAbout 1 B 0 2 N c) a b| ≤
            C / (N : ℝ)) := by
  intro c B
  have hsub : B ⊆ voxelCube (0 : EuclideanSpace ℝ (Fin 3)) 2 := fun x hx k ↦ by
    have hck : c k = 1 := by fin_cases k <;> rfl
    have habs : |x k - 1| < 1 := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs, hck] using (PiLp.norm_apply_le (x - c) k).trans_lt
        (by simpa [B, Metric.mem_ball, dist_eq_norm] using hx)
    exact ⟨by simp; linarith [(abs_lt.mp habs).1], by simp; linarith [(abs_lt.mp habs).2]⟩
  have hconv := voxelDiscretization_converges_iUnion_ball (ι := Fin 1) 1 (fun _ ↦ c) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) 0 (by norm_num : (0 : ℝ) ≤ 2) (by simpa [B] using hsub) c
  rw [show (⋃ _i : Fin 1, Metric.ball c 1) = B from by ext x; simp [B]] at hconv
  have hgrid1 : voxelGridMass 1 B 0 2 1 = 8 := by
    rw [voxelGridMass_def]
    have hpt : ∀ idx : Fin 3 → Fin 1, B.indicator (fun _ ↦ (1 : ℝ))
        (voxelCenter 0 (voxelSide 1 2) (fun k ↦ (idx k).val)) * (1 * voxelSide 1 2 ^ 3) = 8 :=
      fun idx ↦ by
        have hc : voxelCenter 0 (voxelSide 1 2) (fun k ↦ (idx k).val) = c := by
          ext k; fin_cases k <;> simp [voxelCenter_apply, voxelSide_def, c]
        rw [Set.indicator_of_mem (by rw [hc]; simp [B]), voxelSide_def]; norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
    norm_num
  refine ⟨hgrid1, by rw [setMass_ball 1 c zero_le_one, ballMass_def]; ring, fun h ↦ ?_, hconv⟩
  rw [hgrid1, setMass_ball 1 c zero_le_one, ballMass_def] at h
  linarith [Real.pi_lt_four]

end Witnesses

end Dynamics

end
