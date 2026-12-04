module

public import PaperLib.Geometry.Euclidean.ReifenbergFlat.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Almost-Opposite Outward Normals and Three-Domain Exclusion for Reifenberg Flat Domains

This module establishes quantitative boundary-normal control along `(δ, R)`-Reifenberg flat
domains in `ℝⁿ` and proves Lemmas 2.4 and 2.5 of Jang and Kim (*Calc. Var. Partial Differential
Equations* **57** (2018), Art. 63) under standard Lean axioms:

1. **Universal threshold `reifDeltaOne`**: explicit dimension-free flatness threshold
   `EuclideanGeometry.reifDeltaOne n = 1 / 100000000 ∈ (0, 1 / 16)`.
2. **Tangential frontier stepping and frame-normal oscillation**:
   `EuclideanGeometry.exists_frontier_step_reifenberg` constructs bounded-drift boundary steps
   along any unit direction `u`, and `EuclideanGeometry.norm_sub_frameFirstVec_le` /
   `EuclideanGeometry.norm_sub_outwardNormalOfFrame_le` bound the oscillation of `(δ, 5r)`
   Reifenberg flat frame normals across distance `≤ (21 / 10) * r` by `12 * δ`.
3. **Almost-opposite normals of disjoint Reifenberg flat domains (`[JK_CV1, Lemma 2.4]`)**:
   `EuclideanGeometry.disjoint_reifenberg_normals_almost_opposite` proves
   `‖outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂‖ ≤ δ ^ ((1 : ℝ) / 4) / 2` for nearby
   boundary points `P ∈ frontier U₁`, `Q ∈ frontier U₂` (`dist P Q < r`) of disjoint
   `(δ, 5R)`-Reifenberg flat domains with `δ ≤ reifDeltaOne n`.
4. **Three-domain ball exclusion (`[JK_CV1, Lemma 2.5]`)**:
   `EuclideanGeometry.exists_disjoint_ball_of_three_reifenberg` proves that among any three
   pairwise disjoint `(δ, 10R)`-Reifenberg flat domains (`δ ≤ reifDeltaOne n`), at least one has
   empty intersection with `ball x₀ R`, together with two-domain sharpness
   `EuclideanGeometry.two_disjoint_halfSpaces_inter_ball_nonempty`.

## Main declarations

* `EuclideanGeometry.reifDeltaOne`, `EuclideanGeometry.reifDeltaOne_pos`,
  `EuclideanGeometry.reifDeltaOne_lt_one_div_sixteen`, `EuclideanGeometry.reifDeltaOne_mem_Ioo`
* `EuclideanGeometry.exists_frontier_step_reifenberg`,
  `EuclideanGeometry.norm_sub_frameFirstVec_le`,
  `EuclideanGeometry.norm_sub_outwardNormalOfFrame_le`
* `EuclideanGeometry.disjoint_reifenberg_normals_almost_opposite`
* `EuclideanGeometry.exists_disjoint_ball_of_three_reifenberg`,
  `EuclideanGeometry.two_disjoint_halfSpaces_inter_ball_nonempty`
-/

public section

noncomputable section

open Metric Set Matrix
open scoped InnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Explicit Flatness Threshold `reifDeltaOne` -/

/-- Explicit flatness threshold `δ₁(n) = 10⁻⁸ ∈ (0, 1 / 16)` for the multi-domain Reifenberg
normal-opposition and three-domain exclusion theorems. -/
def reifDeltaOne (_n : ℕ) : ℝ :=
  1 / 100000000

/-- Unfolding of `reifDeltaOne`. -/
theorem reifDeltaOne_def (n : ℕ) : reifDeltaOne n = 1 / 100000000 := by
  rfl

/-- Positivity `0 < reifDeltaOne n`. -/
theorem reifDeltaOne_pos (n : ℕ) : 0 < reifDeltaOne n := by
  rw [reifDeltaOne_def]; norm_num

/-- Upper bound `reifDeltaOne n < 1 / 16`. -/
theorem reifDeltaOne_lt_one_div_sixteen (n : ℕ) : reifDeltaOne n < 1 / 16 := by
  rw [reifDeltaOne_def]; norm_num

/-- Interval membership `reifDeltaOne n ∈ Set.Ioo 0 (1 / 16)`. -/
theorem reifDeltaOne_mem_Ioo (n : ℕ) : reifDeltaOne n ∈ Ioo 0 (1 / 16) :=
  ⟨reifDeltaOne_pos n, reifDeltaOne_lt_one_div_sixteen n⟩

/-! ### 2. Tangential Frontier Stepping and Frame-Normal Oscillation -/

section LocalStepAndTilt

variable {n : ℕ}

/-- Pythagorean norm-square identity for orthogonal projection off a unit vector `v`. -/
private lemma norm_sub_inner_smul_sq (x : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖x - ⟪x, v⟫_ℝ • v‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv]
  ring

/-- Projection off a unit vector `v` is norm-nonincreasing. -/
private lemma norm_sub_inner_smul_le (x : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖x - ⟪x, v⟫_ℝ • v‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_inner_smul_sq x hv]
  linarith [sq_nonneg ⟪x, v⟫_ℝ]

/-- Pythagorean norm-square identity for `x + t • v` when `⟪x, v⟫_ℝ = 0` and `‖v‖ = 1`. -/
private lemma norm_orth_add_smul_sq {x v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hxv : ⟪x, v⟫_ℝ = 0) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x v, hxv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv]
  ring

/-- Every continuous path `γ : ℝ → E` on `[a, b]` (`a ≤ b`) starting outside `U` and ending inside
`U` intersects `frontier U`. -/
private lemma exists_mem_Icc_frontier_of_notMem_of_mem {E : Type*} [TopologicalSpace E]
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} (hγ : Continuous γ) {U : Set E}
    (ha : γ a ∉ U) (hb : γ b ∈ U) :
    ∃ t ∈ Icc a b, γ t ∈ frontier U := by
  let T : Set ℝ := Icc a b ∩ γ ⁻¹' closure U
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, subset_closure hb⟩
  have hT_closed : IsClosed T := isClosed_Icc.inter (isClosed_closure.preimage hγ)
  have hT_bdd : BddBelow T := ⟨a, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf T
  have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem ⟨b, hbT⟩ hT_bdd
  refine ⟨t₀, ht₀_mem.1, ht₀_mem.2, fun ht₀_int ↦ ?_⟩
  have ha_lt : a < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ ha (h ▸ interior_subset ht₀_int)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hγ) t₀ ht₀_int
  let t₁ : ℝ := max a (t₀ - ε / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ha_lt (by linarith)
  have ht₁_ball : t₁ ∈ ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : t₀ - ε / 2 ≤ t₁ := le_max_right _ _
    constructor <;> linarith only [hle, ht₁_lt, hε]
  have ht₁_int : γ t₁ ∈ interior U := hball ht₁_ball
  have ht₁_T : t₁ ∈ T :=
    ⟨⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.1.2⟩, subset_closure (interior_subset ht₁_int)⟩
  exact not_lt_of_ge (csInf_le hT_bdd ht₁_T) ht₁_lt

/-- Tangential frontier step at scale `5 * r`: from `P ∈ frontier U` with `(δ, 5 * r)`-Reifenberg
flat frame `V` (`0 < n`, `0 < r`, `0 < δ ≤ 1 / 20`) along any unit vector `u`, there exists
`t ∈ [-6 δ r, 6 δ r]` such that `P + (2 * r) • u + (t - 2 * r * ⟪u, V₁⟫) • V₁ ∈ frontier U` with
distance at most `(21 / 10) * r` from `P`. -/
theorem exists_frontier_step_reifenberg (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hr : 0 < r)
    {P : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsReifenbergFlatFrame U δ (5 * r) P V)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ t ∈ Icc (-(6 * δ * r)) (6 * δ * r),
      let P' := P + (2 * r) • u + (t - 2 * r * ⟪u, frameFirstVec V⟫_ℝ) • frameFirstVec V
      P' ∈ frontier U ∧ dist P' P ≤ (21 / 10) * r := by
  let v : EuclideanSpace ℝ (Fin n) := frameFirstVec V
  have hv : ‖v‖ = 1 := hV.norm_frameFirstVec hn
  let c : ℝ := ⟪u, v⟫_ℝ
  let h : EuclideanSpace ℝ (Fin n) := (2 * r) • (u - c • v)
  have hhv : ⟪h, v⟫_ℝ = 0 := by
    rw [show h = (2 * r) • (u - c • v) from rfl, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    dsimp only [c]; ring
  have hh_sq : ‖h‖ ^ 2 ≤ 4 * r ^ 2 := by
    have h1 : ‖u - c • v‖ ^ 2 = 1 - c ^ 2 := by
      have hsq := norm_sub_inner_smul_sq u hv
      rw [hu, one_pow] at hsq
      exact hsq
    rw [show h = (2 * r) • (u - c • v) from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h1]
    nlinarith only [sq_nonneg c]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ P + (2 * r) • u + (t - 2 * r * c) • v
  have hγ_eq : ∀ t : ℝ, γ t - P = h + t • v := fun t ↦ by
    simp only [γ, h, smul_sub, sub_smul, smul_smul]
    abel
  have hγ_dist : ∀ t ∈ Icc (-(6 * δ * r)) (6 * δ * r), dist (γ t) P ≤ (21 / 10) * r := by
    intro t ht
    rw [dist_eq_norm, hγ_eq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      norm_orth_add_smul_sq hv hhv t]
    have ht_sq : t ^ 2 ≤ (6 * δ * r) ^ 2 := by
      have habs : |t| ≤ 6 * δ * r := abs_le.mpr ht
      exact (sq_abs t).symm.trans_le (sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr habs)
    have hδ2 : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
      sq_le_sq₀ hδ0.le (by norm_num) |>.mpr hδ
    nlinarith only [hh_sq, ht_sq, hδ2]
  have hγ_inner : ∀ t : ℝ, ⟪γ t - P, v⟫_ℝ = t := fun t ↦ by
    rw [hγ_eq, inner_add_left, hhv, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hlo_notMem : γ (-(6 * δ * r)) ∉ U := by
    have hd : dist (γ (-(6 * δ * r))) P < 5 * r :=
      (hγ_dist _ ⟨le_rfl, by nlinarith only [hδ0, hr]⟩).trans_lt (by linarith only [hr])
    refine hV.notMem_of_le (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup P (5 * r) hd) ?_
    change ⟪γ (-(6 * δ * r)) - P, v⟫_ℝ ≤ -(δ * (5 * r))
    rw [hγ_inner]
    nlinarith only [hδ0, hr]
  have hhi_mem : γ (6 * δ * r) ∈ U := by
    have hd : dist (γ (6 * δ * r)) P < 5 * r :=
      (hγ_dist _ ⟨by nlinarith only [hδ0, hr], le_rfl⟩).trans_lt (by linarith only [hr])
    refine hV.mem_of_lt (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup P (5 * r) hd) ?_
    change δ * (5 * r) < ⟪γ (6 * δ * r) - P, v⟫_ℝ
    rw [hγ_inner]
    nlinarith only [hδ0, hr]
  obtain ⟨t, ht, hfr⟩ :=
    exists_mem_Icc_frontier_of_notMem_of_mem (by nlinarith only [hδ0, hr]) hγ_cont hlo_notMem
      hhi_mem
  exact ⟨t, ht, hfr, hγ_dist t ht⟩

/-- Frame-normal oscillation bound: if `P, P' ∈ frontier U` satisfy `dist P' P ≤ (21 / 10) * r`
and `V, V'` are `(δ, 5 * r)`-Reifenberg flat frames at `P, P'` (`0 < n`, `0 < r`, `0 < δ ≤ 1 / 20`),
then `‖frameFirstVec V' - frameFirstVec V‖ ≤ 12 * δ`. -/
theorem norm_sub_frameFirstVec_le (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hr : 0 < r)
    {P P' : EuclideanSpace ℝ (Fin n)} (hP' : P' ∈ frontier U)
    (hdist : dist P' P ≤ (21 / 10) * r)
    {V V' : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsReifenbergFlatFrame U δ (5 * r) P V)
    (hV' : IsReifenbergFlatFrame U δ (5 * r) P' V') :
    ‖frameFirstVec V' - frameFirstVec V‖ ≤ 12 * δ := by
  let v : EuclideanSpace ℝ (Fin n) := frameFirstVec V
  let v' : EuclideanSpace ℝ (Fin n) := frameFirstVec V'
  have hv : ‖v‖ = 1 := hV.norm_frameFirstVec hn
  have hv' : ‖v'‖ = 1 := hV'.norm_frameFirstVec hn
  let c : ℝ := ⟪v', v⟫_ℝ
  have hP'_Q : P' ∈ reifenbergCylinder V P (5 * r) :=
    ball_subset_reifenbergCylinder hV.mem_orthogonalGroup P (5 * r)
      (by rw [mem_ball]; exact hdist.trans_lt (by linarith only [hr]))
  have hP'_slab : |⟪P' - P, v⟫_ℝ| ≤ 5 * δ * r := by
    have habs := hV.abs_inner_le_of_mem_frontier hP' hP'_Q
    linarith only [habs]
  have hP'_le : ⟪P' - P, v⟫_ℝ ≤ 5 * δ * r := (le_abs_self _).trans hP'_slab
  -- Step 1: test `x₁ = P' + (2 * r) • v'` to obtain `c > -5 * δ`.
  have hc_gt : -(5 * δ) < c := by
    let x₁ : EuclideanSpace ℝ (Fin n) := P' + (2 * r) • v'
    have hx₁_P'_eq : dist x₁ P' = 2 * r := by
      rw [dist_eq_norm, show x₁ - P' = (2 * r) • v' by simp [x₁], norm_smul, Real.norm_eq_abs,
        hv', mul_one, abs_of_pos (by positivity)]
    have hx₁_U : x₁ ∈ U := by
      refine hV'.mem_of_lt
        (ball_subset_reifenbergCylinder hV'.mem_orthogonalGroup P' (5 * r)
          (by rw [mem_ball, hx₁_P'_eq]; linarith only [hr])) ?_
      have hinner : ⟪x₁ - P', v'⟫_ℝ = 2 * r := by
        rw [show x₁ - P' = (2 * r) • v' by simp [x₁], real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv']
        ring
      change δ * (5 * r) < ⟪x₁ - P', v'⟫_ℝ
      rw [hinner]; nlinarith only [hδ, hr]
    have hx₁_P : dist x₁ P < 5 * r := by
      calc
        dist x₁ P ≤ dist x₁ P' + dist P' P := dist_triangle _ _ _
        _ ≤ 2 * r + (21 / 10) * r := by linarith only [hx₁_P'_eq, hdist]
        _ < 5 * r := by linarith only [hr]
    have hlt := hV.lt_of_mem
      (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup P (5 * r) hx₁_P) hx₁_U
    have hinner : ⟪x₁ - P, v⟫_ℝ = ⟪P' - P, v⟫_ℝ + (2 * r) * c := by
      have hsub : x₁ - P = (P' - P) + (2 * r) • v' := by simp [x₁]; abel
      rw [hsub, inner_add_left, real_inner_smul_left]
    change -(δ * (5 * r)) < ⟪x₁ - P, v⟫_ℝ at hlt
    nlinarith only [hlt, hinner, hP'_le, hr]
  -- Step 2: bound `w = v - c • v'` by `‖w‖ ≤ 8 * δ`.
  let w : EuclideanSpace ℝ (Fin n) := v - c • v'
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    have hsq := norm_sub_inner_smul_sq v hv'
    rw [hv, one_pow, real_inner_comm v' v] at hsq
    exact hsq
  have hw_le : ‖w‖ ≤ 8 * δ := by
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      have huv' : ⟪u, v'⟫_ℝ = 0 := by
        rw [show u = ‖w‖⁻¹ • (v - c • v') from rfl, real_inner_smul_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hv', real_inner_comm v' v]
        dsimp only [c]; ring
      have huv : ⟪u, v⟫_ℝ = ‖w‖ := by
        have hwv : ⟪w, v⟫_ℝ = ‖w‖ ^ 2 := by
          rw [hw_sq, show w = v - c • v' from rfl, inner_sub_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hv]
          dsimp only [c]; ring
        rw [real_inner_smul_left, hwv, sq, inv_mul_cancel_left₀ hw_pos.ne']
      let x₂ : EuclideanSpace ℝ (Fin n) := P' + (6 * δ * r) • v' - (2 * r) • u
      have hx₂_P'_le : dist x₂ P' ≤ (23 / 10) * r := by
        rw [dist_eq_norm]
        have hsub : x₂ - P' = (6 * δ * r) • v' - (2 * r) • u := by simp [x₂]; abel
        rw [hsub]
        calc
          ‖(6 * δ * r) • v' - (2 * r) • u‖
              ≤ ‖(6 * δ * r) • v'‖ + ‖(2 * r) • u‖ := norm_sub_le _ _
          _ = 6 * δ * r + 2 * r := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv', hu_norm,
                mul_one, mul_one, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          _ ≤ (23 / 10) * r := by nlinarith only [hδ, hr]
      have hx₂_U : x₂ ∈ U := by
        refine hV'.mem_of_lt
          (ball_subset_reifenbergCylinder hV'.mem_orthogonalGroup P' (5 * r)
            (by rw [mem_ball]; exact hx₂_P'_le.trans_lt (by linarith only [hr]))) ?_
        have hsub : x₂ - P' = (6 * δ * r) • v' - (2 * r) • u := by simp [x₂]; abel
        have hinner : ⟪x₂ - P', v'⟫_ℝ = 6 * δ * r := by
          rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hv', huv']
          ring
        change δ * (5 * r) < ⟪x₂ - P', v'⟫_ℝ
        rw [hinner]; nlinarith only [hδ0, hr]
      have hx₂_P : dist x₂ P < 5 * r := by
        calc
          dist x₂ P ≤ dist x₂ P' + dist P' P := dist_triangle _ _ _
          _ ≤ (23 / 10) * r + (21 / 10) * r := add_le_add hx₂_P'_le hdist
          _ < 5 * r := by linarith only [hr]
      have hlt := hV.lt_of_mem
        (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup P (5 * r) hx₂_P) hx₂_U
      have hc_le1 : c ≤ 1 := by
        calc
          c ≤ |c| := le_abs_self c
          _ ≤ ‖v'‖ * ‖v‖ := abs_real_inner_le_norm v' v
          _ = 1 := by rw [hv', hv, mul_one]
      have hcr : (6 * δ * r) * c ≤ 6 * δ * r :=
        mul_le_of_le_one_right (by positivity) hc_le1
      have hinner : ⟪x₂ - P, v⟫_ℝ = ⟪P' - P, v⟫_ℝ + (6 * δ * r) * c - (2 * r) * ‖w‖ := by
        have hsub : x₂ - P = (P' - P) + (6 * δ * r) • v' - (2 * r) • u := by simp [x₂]; abel
        rw [hsub, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, huv]
      change -(δ * (5 * r)) < ⟪x₂ - P, v⟫_ℝ at hlt
      nlinarith only [hlt, hinner, hP'_le, hcr, hr]
  -- Step 3: deduce `0 ≤ c` and `‖v' - v‖ ≤ 12 * δ`.
  have hw_sq_le : 1 - c ^ 2 ≤ 64 * δ ^ 2 := by
    rw [← hw_sq]
    have hsq := sq_le_sq₀ (norm_nonneg w) (by positivity) |>.mpr hw_le
    linarith only [hsq, show (8 * δ) ^ 2 = 64 * δ ^ 2 by ring]
  have hc_nonneg : 0 ≤ c := by
    by_contra! hc_neg
    have hc_sq : c ^ 2 < 25 * δ ^ 2 := by nlinarith only [hc_gt, hc_neg]
    have hδ2 : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := sq_le_sq₀ hδ0.le (by norm_num) |>.mpr hδ
    linarith only [hw_sq_le, hc_sq, hδ2]
  have hdiff_sq : ‖v' - v‖ ^ 2 = 2 * (1 - c) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v' v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv', hv]
    dsimp only [c]; ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hdiff_sq]
  nlinarith only [hw_sq_le, hc_nonneg]

/-- Outward-normal form of `norm_sub_frameFirstVec_le`. -/
theorem norm_sub_outwardNormalOfFrame_le (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hr : 0 < r)
    {P P' : EuclideanSpace ℝ (Fin n)} (hP' : P' ∈ frontier U)
    (hdist : dist P' P ≤ (21 / 10) * r)
    {V V' : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsReifenbergFlatFrame U δ (5 * r) P V)
    (hV' : IsReifenbergFlatFrame U δ (5 * r) P' V') :
    ‖outwardNormalOfFrame V' - outwardNormalOfFrame V‖ ≤ 12 * δ := by
  have heq : outwardNormalOfFrame V' - outwardNormalOfFrame V =
      -(frameFirstVec V' - frameFirstVec V) := by
    simp only [outwardNormalOfFrame_def]; abel
  rw [heq, norm_neg]
  exact norm_sub_frameFirstVec_le hn hδ0 hδ hr hP' hdist hV hV'

end LocalStepAndTilt

/-! ### 3. Almost-Opposite Normals of Disjoint Reifenberg Flat Domains (`[JK_CV1, Lemma 2.4]`) -/

section DisjointNormals

variable {n : ℕ}

/-- Quadratic bound `δ < (1 / 2500) * θ ^ 2` whenever `0 < δ ≤ reifDeltaOne n` and
`δ ^ (1 / 4) / 2 < θ`. -/
private lemma delta_lt_theta_sq_div_2500 {δ θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ reifDeltaOne n)
    (hθ : δ ^ ((1 : ℝ) / 4) / 2 < θ) :
    δ < 1 / 2500 * θ ^ 2 := by
  let s : ℝ := δ ^ ((1 : ℝ) / 4)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ0 _
  have hs4 : s ^ 4 = δ := by
    change (δ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = δ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    norm_num
  have hs2_le : s ^ 2 ≤ 1 / 10000 := by
    rw [← sq_le_sq₀ (sq_nonneg s) (by norm_num)]
    have h4 : (s ^ 2) ^ 2 = δ := by rw [← hs4]; ring
    rw [h4]
    rw [reifDeltaOne_def] at hδ1
    linarith only [hδ1, show (1 / 100000000 : ℝ) = (1 / 10000 : ℝ) ^ 2 by norm_num]
  have hs_2θ : s < 2 * θ := by change δ ^ ((1 : ℝ) / 4) < 2 * θ; linarith only [hθ]
  have hs2_4θ : s ^ 2 < 4 * θ ^ 2 := by nlinarith only [hs_pos, hs_2θ]
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  calc
    δ = s ^ 2 * s ^ 2 := by rw [← hs4]; ring
    _ < (1 / 10000) * (4 * θ ^ 2) := by nlinarith only [hs2_pos, hs2_le, hs2_4θ]
    _ = 1 / 2500 * θ ^ 2 := by ring

/-- Midpoint overlap contradiction in Case 2: once `6 / 5 * r ≤ ⟪Q_k - P_k, v₀⟫ < 9 / 5 * r`
with perpendicular drift `< 9 / 5 * r` and normal drift `≤ 1 / 400`, the midpoint of `P_k` and
`Q_k` lies in `U₁ ∩ U₂`. -/
private lemma midpoint_mem_inter_contradiction
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hdisj : Disjoint U₁ U₂)
    {δ r θ : ℝ} (hδ1 : δ ≤ reifDeltaOne n) (hr : 0 < r) (hθ_lt : θ < 1 / 4)
    {v₀ w₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : ‖v₀‖ = 1) (hθ_eq : ‖v₀ + w₀‖ = θ)
    {Pk Qk : EuclideanSpace ℝ (Fin n)} {Gk Hk : Matrix (Fin n) (Fin n) ℝ}
    (hGk : IsReifenbergFlatFrame U₁ δ (5 * r) Pk Gk)
    (hHk : IsReifenbergFlatFrame U₂ δ (5 * r) Qk Hk)
    (hv_err : ‖frameFirstVec Gk - v₀‖ ≤ 1 / 400)
    (hw_err : ‖frameFirstVec Hk - w₀‖ ≤ 1 / 400)
    (hα_lo : 6 / 5 * r ≤ ⟪Qk - Pk, v₀⟫_ℝ)
    (hα_hi : ⟪Qk - Pk, v₀⟫_ℝ < 9 / 5 * r)
    (hz_hi : ‖(Qk - Pk) - ⟪Qk - Pk, v₀⟫_ℝ • v₀‖ < 9 / 5 * r) :
    False := by
  rw [reifDeltaOne_def] at hδ1
  let d : EuclideanSpace ℝ (Fin n) := Qk - Pk
  let α : ℝ := ⟪d, v₀⟫_ℝ
  let z : EuclideanSpace ℝ (Fin n) := d - α • v₀
  have hzv₀ : ⟪z, v₀⟫_ℝ = 0 := by
    rw [show z = d - α • v₀ from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv₀]
    dsimp only [α]; ring
  have hd_norm : ‖d‖ < 13 / 5 * r := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
    have hd_eq : d = z + α • v₀ := by simp [z]
    have hinner : ‖d‖ ^ 2 = ‖z‖ ^ 2 + α ^ 2 := by
      conv_lhs => rw [hd_eq]
      exact norm_orth_add_smul_sq hv₀ hzv₀ α
    have hα_nn : 0 ≤ α := by dsimp only [α, d]; linarith only [hr, hα_lo]
    have hα_sq : α ^ 2 < (9 / 5 * r) ^ 2 :=
      sq_lt_sq₀ hα_nn (by positivity) |>.mpr hα_hi
    have hz_sq : ‖z‖ ^ 2 < (9 / 5 * r) ^ 2 :=
      sq_lt_sq₀ (norm_nonneg z) (by positivity) |>.mpr hz_hi
    rw [hinner]
    nlinarith only [hα_sq, hz_sq, hr]
  let M : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (Pk + Qk)
  have hMP : M - Pk = (1 / 2 : ℝ) • d := by
    simp only [M, d, smul_add, smul_sub]
    ext i; simp; ring
  have hMQ : M - Qk = -((1 / 2 : ℝ) • d) := by
    simp only [M, d, smul_add, smul_sub]
    ext i; simp; ring
  have hMP_dist : dist M Pk < 5 * r := by
    rw [dist_eq_norm, hMP, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hd_norm, hr]
  have hMQ_dist : dist M Qk < 5 * r := by
    rw [dist_eq_norm, hMQ, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hd_norm, hr]
  have hM_U₁ : M ∈ U₁ := by
    refine hGk.mem_of_lt
      (ball_subset_reifenbergCylinder hGk.mem_orthogonalGroup Pk (5 * r) hMP_dist) ?_
    have hsplit : ⟪M - Pk, frameFirstVec Gk⟫_ℝ =
        1 / 2 * α + 1 / 2 * ⟪d, frameFirstVec Gk - v₀⟫_ℝ := by
      conv_lhs =>
        rw [hMP, show frameFirstVec Gk = v₀ + (frameFirstVec Gk - v₀) by abel]
      rw [real_inner_smul_left, inner_add_right]
      dsimp only [α]; ring
    have herr : -(13 / 5 * r * (1 / 400)) ≤ ⟪d, frameFirstVec Gk - v₀⟫_ℝ := by
      have hcs : |⟪d, frameFirstVec Gk - v₀⟫_ℝ| ≤ ‖d‖ * ‖frameFirstVec Gk - v₀‖ :=
        abs_real_inner_le_norm _ _
      have h1 : ‖d‖ * ‖frameFirstVec Gk - v₀‖ ≤ (13 / 5 * r) * (1 / 400) :=
        mul_le_mul hd_norm.le hv_err (norm_nonneg _) (by positivity)
      linarith only [(abs_le.mp (hcs.trans h1)).1]
    change δ * (5 * r) < ⟪M - Pk, frameFirstVec Gk⟫_ℝ
    rw [hsplit]
    have hα_lo' : 6 / 5 * r ≤ α := hα_lo
    nlinarith only [hα_lo', herr, hδ1, hr]
  have hM_U₂ : M ∈ U₂ := by
    refine hHk.mem_of_lt
      (ball_subset_reifenbergCylinder hHk.mem_orthogonalGroup Qk (5 * r) hMQ_dist) ?_
    have hw_decomp : frameFirstVec Hk = -v₀ + (v₀ + w₀) + (frameFirstVec Hk - w₀) := by abel
    have hsplit : ⟪M - Qk, frameFirstVec Hk⟫_ℝ =
        1 / 2 * α - 1 / 2 * ⟪d, v₀ + w₀⟫_ℝ - 1 / 2 * ⟪d, frameFirstVec Hk - w₀⟫_ℝ := by
      conv_lhs => rw [hMQ, hw_decomp]
      rw [inner_neg_left, real_inner_smul_left, inner_add_right, inner_add_right, inner_neg_right]
      dsimp only [α]; ring
    have hθ_nn : 0 ≤ θ := hθ_eq ▸ norm_nonneg _
    have he1 : ⟪d, v₀ + w₀⟫_ℝ ≤ (13 / 5 * r) * (1 / 4) := by
      calc
        ⟪d, v₀ + w₀⟫_ℝ ≤ |⟪d, v₀ + w₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖d‖ * ‖v₀ + w₀‖ := abs_real_inner_le_norm _ _
        _ = ‖d‖ * θ := by rw [hθ_eq]
        _ ≤ (13 / 5 * r) * (1 / 4) :=
            mul_le_mul hd_norm.le hθ_lt.le hθ_nn (by positivity)
    have he2 : ⟪d, frameFirstVec Hk - w₀⟫_ℝ ≤ (13 / 5 * r) * (1 / 400) := by
      calc
        ⟪d, frameFirstVec Hk - w₀⟫_ℝ ≤ |⟪d, frameFirstVec Hk - w₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖d‖ * ‖frameFirstVec Hk - w₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (13 / 5 * r) * (1 / 400) :=
            mul_le_mul hd_norm.le hw_err (norm_nonneg _) (by positivity)
    change δ * (5 * r) < ⟪M - Qk, frameFirstVec Hk⟫_ℝ
    rw [hsplit]
    have hα_lo' : 6 / 5 * r ≤ α := hα_lo
    nlinarith only [hα_lo', he1, he2, hδ1, hr]
  exact hdisj.le_bot ⟨hM_U₁, hM_U₂⟩

/-- **Jang–Kim Normal-Opposition Lemma** (`[JK_CV1, Lemma 2.4]`): if `U₁, U₂ ⊆ ℝⁿ` (`0 < n`, in
particular for `2 ≤ n`) are disjoint `(δ, 5 * R)`-Reifenberg flat domains with
`0 < δ ≤ reifDeltaOne n`, then at any scale `r ∈ (0, R]` and any frontier points `P ∈ frontier U₁`,
`Q ∈ frontier U₂` satisfying `dist P Q < r`, the outward normals of any `(δ, 5 * r)`-Reifenberg flat
frames `V₁` (at `P`) and `V₂` (at `Q`) satisfy
`‖outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂‖ ≤ δ ^ (1 / 4) / 2`. -/
theorem disjoint_reifenberg_normals_almost_opposite
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {δ R r : ℝ}
    (hδ1 : δ ≤ reifDeltaOne n)
    (hdisj : Disjoint U₁ U₂)
    (hU₁ : IsReifenbergFlatDomain U₁ δ (5 * R))
    (hU₂ : IsReifenbergFlatDomain U₂ δ (5 * R))
    (hr : r ∈ Ioc 0 R)
    {P Q : EuclideanSpace ℝ (Fin n)} (hP : P ∈ frontier U₁) (hQ : Q ∈ frontier U₂)
    (hPQ : dist P Q < r)
    {V₁ V₂ : Matrix (Fin n) (Fin n) ℝ}
    (hV₁ : IsReifenbergFlatFrame U₁ δ (5 * r) P V₁)
    (hV₂ : IsReifenbergFlatFrame U₂ δ (5 * r) Q V₂) :
    ‖outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂‖ ≤ δ ^ ((1 : ℝ) / 4) / 2 := by
  have hn : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hclopen : IsClopen U₁ := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rw [hclopen.frontier_eq] at hP
    exact hP
  have hδ0 : 0 < δ := hU₁.delta_pos
  have hr0 : 0 < r := hr.1
  have h5r_mem : 5 * r ∈ Ioc 0 (5 * R) := ⟨by positivity, by linarith only [hr.2]⟩
  have hδ_20 : δ ≤ 1 / 20 := hδ1.trans (by rw [reifDeltaOne_def]; norm_num)
  let v₀ : EuclideanSpace ℝ (Fin n) := frameFirstVec V₁
  let w₀ : EuclideanSpace ℝ (Fin n) := frameFirstVec V₂
  have hv₀ : ‖v₀‖ = 1 := hV₁.norm_frameFirstVec hn
  have hw₀ : ‖w₀‖ = 1 := hV₂.norm_frameFirstVec hn
  have hsum_norm : ‖outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂‖ = ‖v₀ + w₀‖ := by
    have hneg : outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂ = -(v₀ + w₀) := by
      simp only [outwardNormalOfFrame_def, v₀, w₀]; abel
    rw [hneg, norm_neg]
  rw [hsum_norm]
  set θ : ℝ := ‖v₀ + w₀‖ with hθ_def
  by_contra! hθ_gt
  have hθ_pos : 0 < θ := (half_pos (Real.rpow_pos_of_pos hδ0 _)).trans hθ_gt
  let u : EuclideanSpace ℝ (Fin n) := θ⁻¹ • (v₀ + w₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_pos), ← hθ_def]
    exact inv_mul_cancel₀ hθ_pos.ne'
  have h1_vw : 1 + ⟪v₀, w₀⟫_ℝ = θ ^ 2 / 2 := by
    have hsq : θ ^ 2 = 2 + 2 * ⟪v₀, w₀⟫_ℝ := by
      rw [hθ_def, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm v₀ w₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₀, hw₀]
      ring
    linarith only [hsq]
  have huv₀ : ⟪u, v₀⟫_ℝ = θ / 2 := by
    rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hv₀, one_pow,
      real_inner_comm v₀ w₀, h1_vw]
    field_simp
  have huw₀ : ⟪u, w₀⟫_ℝ = θ / 2 := by
    rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hw₀, one_pow]
    have hvw1 : ⟪v₀, w₀⟫_ℝ + 1 = θ ^ 2 / 2 := by linarith only [h1_vw]
    rw [hvw1]
    field_simp
  -- Split into Case 1 (`1 / 4 ≤ θ`) and Case 2 (`θ < 1 / 4`).
  by_cases hcase : 1 / 4 ≤ θ
  · -- Case 1: single test point `x = (1 / 2) • (P + Q) + (21 / 5 * r) • u`.
    let x : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (P + Q) + (21 / 5 * r) • u
    have hxP_sub : x - P = (1 / 2 : ℝ) • (Q - P) + (21 / 5 * r) • u := by
      simp only [x, smul_add, smul_sub]; ext i; simp; ring
    have hxQ_sub : x - Q = (1 / 2 : ℝ) • (P - Q) + (21 / 5 * r) • u := by
      simp only [x, smul_add, smul_sub]; ext i; simp; ring
    have hQP_norm : ‖Q - P‖ < r := by rwa [← dist_eq_norm, dist_comm]
    have hPQ_norm : ‖P - Q‖ < r := by rwa [← dist_eq_norm]
    have hxP_dist : dist x P < 5 * r := by
      rw [dist_eq_norm, hxP_sub]
      calc
        ‖(1 / 2 : ℝ) • (Q - P) + (21 / 5 * r) • u‖
            ≤ ‖(1 / 2 : ℝ) • (Q - P)‖ + ‖(21 / 5 * r) • u‖ := norm_add_le _ _
        _ = 1 / 2 * ‖Q - P‖ + 21 / 5 * r := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, mul_one,
              abs_of_pos (by norm_num), abs_of_pos (by positivity)]
        _ < 1 / 2 * r + 21 / 5 * r := by linarith only [hQP_norm]
        _ < 5 * r := by linarith only [hr0]
    have hxQ_dist : dist x Q < 5 * r := by
      rw [dist_eq_norm, hxQ_sub]
      calc
        ‖(1 / 2 : ℝ) • (P - Q) + (21 / 5 * r) • u‖
            ≤ ‖(1 / 2 : ℝ) • (P - Q)‖ + ‖(21 / 5 * r) • u‖ := norm_add_le _ _
        _ = 1 / 2 * ‖P - Q‖ + 21 / 5 * r := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, mul_one,
              abs_of_pos (by norm_num), abs_of_pos (by positivity)]
        _ < 1 / 2 * r + 21 / 5 * r := by linarith only [hPQ_norm]
        _ < 5 * r := by linarith only [hr0]
    have hx_U₁ : x ∈ U₁ := by
      refine hV₁.mem_of_lt
        (ball_subset_reifenbergCylinder hV₁.mem_orthogonalGroup P (5 * r) hxP_dist) ?_
      have hinner : ⟪x - P, v₀⟫_ℝ = 1 / 2 * ⟪Q - P, v₀⟫_ℝ + (21 / 5 * r) * (θ / 2) := by
        rw [hxP_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, huv₀]
      have hcs : -r < ⟪Q - P, v₀⟫_ℝ := by
        have h1 : |⟪Q - P, v₀⟫_ℝ| ≤ ‖Q - P‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
        rw [hv₀, mul_one] at h1
        linarith only [(abs_le.mp h1).1, hQP_norm]
      rw [reifDeltaOne_def] at hδ1
      change δ * (5 * r) < ⟪x - P, v₀⟫_ℝ
      rw [hinner]
      nlinarith only [hcs, hcase, hδ1, hr0]
    have hx_U₂ : x ∈ U₂ := by
      refine hV₂.mem_of_lt
        (ball_subset_reifenbergCylinder hV₂.mem_orthogonalGroup Q (5 * r) hxQ_dist) ?_
      have hinner : ⟪x - Q, w₀⟫_ℝ = 1 / 2 * ⟪P - Q, w₀⟫_ℝ + (21 / 5 * r) * (θ / 2) := by
        rw [hxQ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, huw₀]
      have hcs : -r < ⟪P - Q, w₀⟫_ℝ := by
        have h1 : |⟪P - Q, w₀⟫_ℝ| ≤ ‖P - Q‖ * ‖w₀‖ := abs_real_inner_le_norm _ _
        rw [hw₀, mul_one] at h1
        linarith only [(abs_le.mp h1).1, hPQ_norm]
      rw [reifDeltaOne_def] at hδ1
      change δ * (5 * r) < ⟪x - Q, w₀⟫_ℝ
      rw [hinner]
      nlinarith only [hcs, hcase, hδ1, hr0]
    exact hdisj.le_bot ⟨hx_U₁, hx_U₂⟩
  · -- Case 2: `δ ^ (1 / 4) / 2 < θ < 1 / 4` via inductive boundary walk.
    push Not at hcase
    have hδ_θ2 : δ < 1 / 2500 * θ ^ 2 := delta_lt_theta_sq_div_2500 hδ0 hδ1 hθ_gt
    have hQP_norm : ‖Q - P‖ < r := by rwa [← dist_eq_norm, dist_comm]
    have hQP_v₀_gt : -r < ⟪Q - P, v₀⟫_ℝ := by
      have h1 : |⟪Q - P, v₀⟫_ℝ| ≤ ‖Q - P‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
      rw [hv₀, mul_one] at h1
      linarith only [(abs_le.mp h1).1, hQP_norm]
    have hQP_v₀_lt : ⟪Q - P, v₀⟫_ℝ < r := by
      have h1 : |⟪Q - P, v₀⟫_ℝ| ≤ ‖Q - P‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
      rw [hv₀, mul_one] at h1
      linarith only [(abs_le.mp h1).2, hQP_norm]
    -- Inductive boundary-walk invariant for `(k : ℝ) ≤ 2 / θ`.
    have hwalk : ∀ k : ℕ, (k : ℝ) ≤ 2 / θ →
        ∃ Pk ∈ frontier U₁, ∃ Gk, ∃ Qk ∈ frontier U₂, ∃ Hk,
          IsReifenbergFlatFrame U₁ δ (5 * r) Pk Gk ∧
          IsReifenbergFlatFrame U₂ δ (5 * r) Qk Hk ∧
          ‖frameFirstVec Gk - v₀‖ ≤ 12 * (k : ℝ) * δ ∧
          ‖frameFirstVec Hk - w₀‖ ≤ 12 * (k : ℝ) * δ ∧
          ⟪Q - P, v₀⟫_ℝ + (k : ℝ) * (8 / 5 * r * θ) ≤ ⟪Qk - Pk, v₀⟫_ℝ ∧
          ⟪Qk - Pk, v₀⟫_ℝ < 6 / 5 * r ∧
          ‖(Qk - Pk) - ⟪Qk - Pk, v₀⟫_ℝ • v₀‖ ≤ ‖Q - P‖ + (k : ℝ) * (2 / 5 * r * θ) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨P, hP, V₁, Q, hQ, V₂, hV₁, hV₂, ?_, ?_, ?_, ?_, ?_⟩
        · simp [v₀]
        · simp [w₀]
        · simp
        · linarith only [hQP_v₀_lt, hr0]
        · simp only [Nat.cast_zero, zero_mul, add_zero]
          exact norm_sub_inner_smul_le (Q - P) hv₀
      | succ k ih =>
        intro hk1
        have hk : (k : ℝ) ≤ 2 / θ := by
          have hk1' := hk1; push_cast at hk1'; linarith only [hk1']
        obtain ⟨Pk, hPk, Gk, Qk, hQk, Hk, hGk, hHk, hv_err, hw_err, hα_lo, hα_lt, hz_le⟩ := ih hk
        let vk : EuclideanSpace ℝ (Fin n) := frameFirstVec Gk
        let wk : EuclideanSpace ℝ (Fin n) := frameFirstVec Hk
        have hvk_norm : ‖vk‖ = 1 := hGk.norm_frameFirstVec hn
        have hwk_norm : ‖wk‖ = 1 := hHk.norm_frameFirstVec hn
        -- Advance `Pk` along `u` on `frontier U₁` and `Qk` along `u` on `frontier U₂`.
        obtain ⟨t, ht, hPk'_fr, hPk'_dist⟩ :=
          exists_frontier_step_reifenberg hn hδ0 hδ_20 hr0 hGk hu_norm
        let Pk' : EuclideanSpace ℝ (Fin n) := Pk + (2 * r) • u + (t - 2 * r * ⟪u, vk⟫_ℝ) • vk
        obtain ⟨Gk', _, hGk'⟩ := hU₁.exists_frame (y := Pk') hPk'_fr h5r_mem
        obtain ⟨s, hs, hQk'_fr, hQk'_dist⟩ :=
          exists_frontier_step_reifenberg hn hδ0 hδ_20 hr0 hHk hu_norm
        let Qk' : EuclideanSpace ℝ (Fin n) := Qk + (2 * r) • u + (s - 2 * r * ⟪u, wk⟫_ℝ) • wk
        obtain ⟨Hk', _, hHk'⟩ := hU₂.exists_frame (y := Qk') hQk'_fr h5r_mem
        have hvk'_step : ‖frameFirstVec Gk' - vk‖ ≤ 12 * δ :=
          norm_sub_frameFirstVec_le hn hδ0 hδ_20 hr0 hPk'_fr hPk'_dist hGk hGk'
        have hwk'_step : ‖frameFirstVec Hk' - wk‖ ≤ 12 * δ :=
          norm_sub_frameFirstVec_le hn hδ0 hδ_20 hr0 hQk'_fr hQk'_dist hHk hHk'
        have hv'_err : ‖frameFirstVec Gk' - v₀‖ ≤ 12 * ((k + 1 : ℕ) : ℝ) * δ := by
          calc
            ‖frameFirstVec Gk' - v₀‖
                ≤ ‖frameFirstVec Gk' - vk‖ + ‖vk - v₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 12 * δ + 12 * (k : ℝ) * δ := add_le_add hvk'_step hv_err
            _ = 12 * ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        have hw'_err : ‖frameFirstVec Hk' - w₀‖ ≤ 12 * ((k + 1 : ℕ) : ℝ) * δ := by
          calc
            ‖frameFirstVec Hk' - w₀‖
                ≤ ‖frameFirstVec Hk' - wk‖ + ‖wk - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 12 * δ + 12 * (k : ℝ) * δ := add_le_add hwk'_step hw_err
            _ = 12 * ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        -- Uniform drift bounds from `(k + 1 : ℝ) ≤ 2 / θ` and `δ < 1 / 2500 * θ ^ 2`.
        have hk1_mul : ((k + 1 : ℕ) : ℝ) * θ ≤ 2 := (le_div_iff₀ hθ_pos).mp hk1
        have hk_mul : (k : ℝ) * θ ≤ 2 := by
          have hk1' := hk1_mul; push_cast at hk1'; linarith only [hk1', hθ_pos]
        have hk_δ_θ : 12 * (k : ℝ) * δ ≤ 1 / 100 * θ := by
          have h1 : (k : ℝ) * δ ≤ (k : ℝ) * (1 / 2500 * θ ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_θ2.le (Nat.cast_nonneg k)
          calc
            12 * (k : ℝ) * δ = 12 * ((k : ℝ) * δ) := by ring
            _ ≤ 12 * ((k : ℝ) * (1 / 2500 * θ ^ 2)) := by linarith only [h1]
            _ = (12 / 2500 * ((k : ℝ) * θ)) * θ := by ring
            _ ≤ (12 / 2500 * 2) * θ :=
                mul_le_mul_of_nonneg_right (by linarith only [hk_mul]) hθ_pos.le
            _ ≤ 1 / 100 * θ :=
                mul_le_mul_of_nonneg_right (by norm_num) hθ_pos.le
        have hk1_δ_θ : 12 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1 / 100 * θ := by
          have h1 : ((k + 1 : ℕ) : ℝ) * δ ≤ ((k + 1 : ℕ) * (1 / 2500 * θ ^ 2) : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left hδ_θ2.le (Nat.cast_nonneg (k + 1))
          calc
            12 * ((k + 1 : ℕ) : ℝ) * δ = 12 * (((k + 1 : ℕ) : ℝ) * δ) := by ring
            _ ≤ 12 * (((k + 1 : ℕ) : ℝ) * (1 / 2500 * θ ^ 2)) := by linarith only [h1]
            _ = (12 / 2500 * (((k + 1 : ℕ) : ℝ) * θ)) * θ := by ring
            _ ≤ (12 / 2500 * 2) * θ :=
                mul_le_mul_of_nonneg_right (by linarith only [hk1_mul]) hθ_pos.le
            _ ≤ 1 / 100 * θ :=
                mul_le_mul_of_nonneg_right (by norm_num) hθ_pos.le
        have h12δ_θ : 12 * δ ≤ 1 / 500 * θ := by
          have hθ2_le : θ ^ 2 ≤ 1 / 4 * θ := by nlinarith only [hθ_pos, hcase]
          calc
            12 * δ ≤ 12 * (1 / 2500 * θ ^ 2) := by linarith only [hδ_θ2]
            _ = 12 / 2500 * θ ^ 2 := by ring
            _ ≤ 12 / 2500 * (1 / 4 * θ) := by linarith only [hθ2_le]
            _ ≤ 1 / 500 * θ := by linarith only [hθ_pos]
        -- Step error `Δ = (Qk' - Pk') - (Qk - Pk) - (2 * r * θ) • v₀`.
        let Δ : EuclideanSpace ℝ (Fin n) := (Qk' - Pk') - (Qk - Pk) - (2 * r * θ) • v₀
        have hΔ_eq : Δ = s • wk - t • vk -
            (2 * r) • (⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀) -
              (⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀)) + (θ / 2) • (w₀ + v₀)) := by
          have hinner_wk : ⟪u, wk⟫_ℝ = ⟪u, wk - w₀⟫_ℝ + θ / 2 := by
            rw [← huw₀, ← inner_add_right, sub_add_cancel]
          have hinner_vk : ⟪u, vk⟫_ℝ = ⟪u, vk - v₀⟫_ℝ + θ / 2 := by
            rw [← huv₀, ← inner_add_right, sub_add_cancel]
          ext i
          simp [Δ, Pk', Qk', hinner_wk, hinner_vk]
          ring
        have hΔ_norm : ‖Δ‖ ≤ 2 / 5 * r * θ := by
          have hs_norm : ‖s • wk‖ ≤ 6 * δ * r := by
            rw [norm_smul, Real.norm_eq_abs, hwk_norm, mul_one]; exact abs_le.mpr hs
          have ht_norm : ‖t • vk‖ ≤ 6 * δ * r := by
            rw [norm_smul, Real.norm_eq_abs, hvk_norm, mul_one]; exact abs_le.mpr ht
          have hst_norm : ‖s • wk - t • vk‖ ≤ 12 * δ * r :=
            (norm_sub_le _ _).trans (by linarith only [hs_norm, ht_norm])
          have hterm_w : ‖⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀)‖ ≤ 3 / 2 * ‖wk - w₀‖ := by
            have hnn_w : 0 ≤ ‖wk - w₀‖ := norm_nonneg _
            calc
              ‖⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀)‖
                  ≤ ‖⟪u, wk - w₀⟫_ℝ • wk‖ + ‖(θ / 2) • (wk - w₀)‖ := norm_add_le _ _
              _ = |⟪u, wk - w₀⟫_ℝ| + θ / 2 * ‖wk - w₀‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hwk_norm, mul_one,
                    abs_of_pos (half_pos hθ_pos)]
              _ ≤ ‖wk - w₀‖ + θ / 2 * ‖wk - w₀‖ := by
                  have hcs := abs_real_inner_le_norm u (wk - w₀)
                  rw [hu_norm, one_mul] at hcs; linarith only [hcs]
              _ ≤ 3 / 2 * ‖wk - w₀‖ := by nlinarith only [hcase, hnn_w]
          have hterm_v : ‖⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀)‖ ≤ 3 / 2 * ‖vk - v₀‖ := by
            have hnn_v : 0 ≤ ‖vk - v₀‖ := norm_nonneg _
            calc
              ‖⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀)‖
                  ≤ ‖⟪u, vk - v₀⟫_ℝ • vk‖ + ‖(θ / 2) • (vk - v₀)‖ := norm_add_le _ _
              _ = |⟪u, vk - v₀⟫_ℝ| + θ / 2 * ‖vk - v₀‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hvk_norm, mul_one,
                    abs_of_pos (half_pos hθ_pos)]
              _ ≤ ‖vk - v₀‖ + θ / 2 * ‖vk - v₀‖ := by
                  have hcs := abs_real_inner_le_norm u (vk - v₀)
                  rw [hu_norm, one_mul] at hcs; linarith only [hcs]
              _ ≤ 3 / 2 * ‖vk - v₀‖ := by nlinarith only [hcase, hnn_v]
          have hterm_vw0 : ‖(θ / 2) • (w₀ + v₀)‖ = θ ^ 2 / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hθ_pos), add_comm w₀ v₀, ← hθ_def]
            ring
          let B : EuclideanSpace ℝ (Fin n) :=
            ⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀) -
              (⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀)) + (θ / 2) • (w₀ + v₀)
          have hB_norm : ‖B‖ ≤ 3 / 2 * ‖wk - w₀‖ + 3 / 2 * ‖vk - v₀‖ + θ ^ 2 / 2 := by
            have hsub_le := norm_sub_le (⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀))
              (⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀))
            calc
              ‖B‖ ≤ ‖⟪u, wk - w₀⟫_ℝ • wk + (θ / 2) • (wk - w₀) -
                      (⟪u, vk - v₀⟫_ℝ • vk + (θ / 2) • (vk - v₀))‖ +
                    ‖(θ / 2) • (w₀ + v₀)‖ := norm_add_le _ _
              _ ≤ 3 / 2 * ‖wk - w₀‖ + 3 / 2 * ‖vk - v₀‖ + θ ^ 2 / 2 := by
                  linarith only [hsub_le, hterm_w, hterm_v, hterm_vw0]
          have hΔ_bound : ‖Δ‖ ≤ 12 * δ * r + 2 * r * ‖B‖ := by
            rw [hΔ_eq]
            have h2B : ‖(2 * r) • B‖ = 2 * r * ‖B‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith only [norm_sub_le (s • wk - t • vk) ((2 * r) • B), hst_norm, h2B]
          have hv_err' : ‖vk - v₀‖ ≤ 1 / 100 * θ := hv_err.trans hk_δ_θ
          have hw_err' : ‖wk - w₀‖ ≤ 1 / 100 * θ := hw_err.trans hk_δ_θ
          have hθ2_le : θ ^ 2 ≤ 1 / 4 * θ := by nlinarith only [hθ_pos, hcase]
          have hB_θ : ‖B‖ ≤ 31 / 200 * θ := by
            linarith only [hB_norm, hv_err', hw_err', hθ2_le]
          have h12δr : 12 * δ * r ≤ 1 / 500 * r * θ := by
            have := mul_le_mul_of_nonneg_right h12δ_θ hr0.le
            linarith only [this]
          have h2rB : 2 * r * ‖B‖ ≤ 31 / 100 * r * θ := by
            have := mul_le_mul_of_nonneg_left hB_θ (by positivity : 0 ≤ 2 * r)
            linarith only [this]
          have hrθ_pos : 0 < r * θ := mul_pos hr0 hθ_pos
          linarith only [hΔ_bound, h12δr, h2rB, hrθ_pos]
        -- Deduce normal separation bounds and perpendicular drift bound at `k + 1`.
        have hα_diff : ⟪Qk' - Pk', v₀⟫_ℝ - ⟪Qk - Pk, v₀⟫_ℝ = 2 * r * θ + ⟪Δ, v₀⟫_ℝ := by
          have hsub : (Qk' - Pk') - (Qk - Pk) = (2 * r * θ) • v₀ + Δ := by simp [Δ]
          rw [← inner_sub_left, hsub, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hv₀]
          ring
        have hΔ_v₀_abs : |⟪Δ, v₀⟫_ℝ| ≤ 2 / 5 * r * θ := by
          calc
            |⟪Δ, v₀⟫_ℝ| ≤ ‖Δ‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
            _ = ‖Δ‖ := by rw [hv₀, mul_one]
            _ ≤ 2 / 5 * r * θ := hΔ_norm
        have hα'_lo : ⟪Q - P, v₀⟫_ℝ + ((k + 1 : ℕ) : ℝ) * (8 / 5 * r * θ) ≤
            ⟪Qk' - Pk', v₀⟫_ℝ := by
          have h1 : -(2 / 5 * r * θ) ≤ ⟪Δ, v₀⟫_ℝ := (abs_le.mp hΔ_v₀_abs).1
          have hcast : ((k + 1 : ℕ) : ℝ) * (8 / 5 * r * θ) =
              (k : ℝ) * (8 / 5 * r * θ) + 8 / 5 * r * θ := by push_cast; ring
          linarith only [hα_lo, hα_diff, h1, hcast]
        have hα'_hi9 : ⟪Qk' - Pk', v₀⟫_ℝ < 9 / 5 * r := by
          have h1 : ⟪Δ, v₀⟫_ℝ ≤ 2 / 5 * r * θ := (abs_le.mp hΔ_v₀_abs).2
          have hrθ_lt : r * θ < 1 / 4 * r := by nlinarith only [hr0, hcase]
          linarith only [hα_lt, hα_diff, h1, hrθ_lt]
        have hz'_le : ‖(Qk' - Pk') - ⟪Qk' - Pk', v₀⟫_ℝ • v₀‖ ≤
            ‖Q - P‖ + ((k + 1 : ℕ) : ℝ) * (2 / 5 * r * θ) := by
          let zk : EuclideanSpace ℝ (Fin n) := (Qk - Pk) - ⟪Qk - Pk, v₀⟫_ℝ • v₀
          let Δp : EuclideanSpace ℝ (Fin n) := Δ - ⟪Δ, v₀⟫_ℝ • v₀
          have hzeq : (Qk' - Pk') - ⟪Qk' - Pk', v₀⟫_ℝ • v₀ = zk + Δp := by
            have hsub : Qk' - Pk' = (Qk - Pk) + (2 * r * θ) • v₀ + Δ := by
              simp only [Δ]; abel
            have hα' : ⟪Qk' - Pk', v₀⟫_ℝ = ⟪Qk - Pk, v₀⟫_ℝ + 2 * r * θ + ⟪Δ, v₀⟫_ℝ := by
              linarith only [hα_diff]
            rw [hα', add_smul, add_smul]
            simp only [zk, Δp]
            rw [hsub]
            abel
          have hΔp_le : ‖Δp‖ ≤ ‖Δ‖ := norm_sub_inner_smul_le Δ hv₀
          rw [hzeq]
          calc
            ‖zk + Δp‖ ≤ ‖zk‖ + ‖Δp‖ := norm_add_le _ _
            _ ≤ (‖Q - P‖ + (k : ℝ) * (2 / 5 * r * θ)) + 2 / 5 * r * θ :=
                add_le_add hz_le (hΔp_le.trans hΔ_norm)
            _ = ‖Q - P‖ + ((k + 1 : ℕ) : ℝ) * (2 / 5 * r * θ) := by push_cast; ring
        have hα'_lt : ⟪Qk' - Pk', v₀⟫_ℝ < 6 / 5 * r := by
          by_contra! hα'_ge
          have hz'_lt : ‖(Qk' - Pk') - ⟪Qk' - Pk', v₀⟫_ℝ • v₀‖ < 9 / 5 * r := by
            have hrmul : ((k + 1 : ℕ) : ℝ) * (2 / 5 * r * θ) ≤ 4 / 5 * r := by
              have h1 := mul_le_mul_of_nonneg_left hk1_mul (by positivity : 0 ≤ 2 / 5 * r)
              linarith only [h1, show 2 / 5 * r * (((k + 1 : ℕ) : ℝ) * θ) =
                ((k + 1 : ℕ) : ℝ) * (2 / 5 * r * θ) by ring]
            linarith only [hz'_le, hQP_norm, hrmul]
          have hv1_400 : 1 / 100 * θ ≤ 1 / 400 := by linarith only [hcase]
          exact midpoint_mem_inter_contradiction hdisj hδ1 hr0 hcase hv₀ hθ_def hGk' hHk'
            (hv'_err.trans (hk1_δ_θ.trans hv1_400))
            (hw'_err.trans (hk1_δ_θ.trans hv1_400))
            hα'_ge hα'_hi9 hz'_lt
        exact ⟨Pk', hPk'_fr, Gk', Qk', hQk'_fr, Hk', hGk', hHk', hv'_err, hw'_err,
          hα'_lo, hα'_lt, hz'_le⟩
    -- Evaluate `hwalk` at `K = ⌈7 / (5 * θ)⌉` to reach a contradiction.
    let K : ℕ := ⌈7 / (5 * θ)⌉₊
    have hK_lo : 7 / (5 * θ) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_hi : (K : ℝ) ≤ 2 / θ := by
      have hceil : (K : ℝ) < 7 / (5 * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_lt : (1 : ℝ) < 1 / (4 * θ) := by
        rw [lt_div_iff₀ (by positivity)]; linarith only [hcase]
      have hsum : 7 / (5 * θ) + 1 / (4 * θ) = (33 / 20) / θ := by field_simp; ring
      have h33 : (33 / 20) / θ ≤ 2 / θ :=
        div_le_div_of_nonneg_right (by norm_num) hθ_pos.le
      linarith only [hceil, h1_lt, hsum, h33]
    obtain ⟨Pk, _, _, Qk, _, _, _, _, _, _, hα_lo, hα_lt, _⟩ := hwalk K hK_hi
    have hKθ : 7 / 5 ≤ (K : ℝ) * θ := by
      have h1 := mul_le_mul_of_nonneg_right hK_lo hθ_pos.le
      have h2 : 7 / (5 * θ) * θ = 7 / 5 := by field_simp
      linarith only [h1, h2]
    have hK_gain : (7 / 5) * (8 / 5 * r) ≤ (K : ℝ) * (8 / 5 * r * θ) := by
      have h1 := mul_le_mul_of_nonneg_right hKθ (by positivity : 0 ≤ 8 / 5 * r)
      linarith only [h1, show (K : ℝ) * θ * (8 / 5 * r) = (K : ℝ) * (8 / 5 * r * θ) by ring]
    linarith only [hQP_v₀_gt, hα_lo, hα_lt, hK_gain, hr0]

end DisjointNormals

/-! ### 4. Three-Domain Ball Exclusion (`[JK_CV1, Lemma 2.5]`) and Sharpness -/

section ThreeDomains

variable {n : ℕ}

/-- **Jang–Kim Three-Domain Ball Exclusion** (`[JK_CV1, Lemma 2.5]`): if `U₁, U₂, U₃ ⊆ ℝⁿ` are
pairwise disjoint `(δ, 10 * R)`-Reifenberg flat domains with `δ ≤ reifDeltaOne n`, then for every
center `x₀ ∈ ℝⁿ`, at least one of `U₁`, `U₂`, `U₃` has empty intersection with `ball x₀ R`. -/
theorem exists_disjoint_ball_of_three_reifenberg
    {U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hδ1 : δ ≤ reifDeltaOne n)
    (hU₁ : IsReifenbergFlatDomain U₁ δ (10 * R))
    (hU₂ : IsReifenbergFlatDomain U₂ δ (10 * R))
    (hU₃ : IsReifenbergFlatDomain U₃ δ (10 * R))
    (h12 : Disjoint U₁ U₂) (h23 : Disjoint U₂ U₃) (h31 : Disjoint U₃ U₁) :
    U₁ ∩ ball x₀ R = ∅ ∨ U₂ ∩ ball x₀ R = ∅ ∨ U₃ ∩ ball x₀ R = ∅ := by
  by_contra! hne
  rcases hne with ⟨⟨p₁, hp₁U, hp₁B⟩, ⟨p₂, hp₂U, hp₂B⟩, ⟨p₃, hp₃U, hp₃B⟩⟩
  have h10R : 0 < 10 * R := hU₁.radius_pos
  have hR : 0 < R := by linarith only [h10R]
  -- Helper extracting a frontier point inside `ball x₀ R` along a segment from outside to inside.
  have hex_fr : ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {a b : EuclideanSpace ℝ (Fin n)},
      a ∉ U → b ∈ U → a ∈ ball x₀ R → b ∈ ball x₀ R → ∃ P ∈ frontier U, P ∈ ball x₀ R := by
    intro U a b ha hb haB hbB
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • a + t • b
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 ∉ U := by simpa [γ] using ha
    have hγ1 : γ 1 ∈ U := by simpa [γ] using hb
    obtain ⟨t, ht, hfr⟩ :=
      exists_mem_Icc_frontier_of_notMem_of_mem zero_le_one hγ_cont hγ0 hγ1
    refine ⟨γ t, hfr, ?_⟩
    rw [mem_ball, dist_eq_norm] at haB hbB ⊢
    have hsub : γ t - x₀ = (1 - t) • (a - x₀) + t • (b - x₀) := by
      ext i; simp [γ]; ring
    rw [hsub]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simpa using haB
    · calc
        ‖(1 - t) • (a - x₀) + t • (b - x₀)‖
            ≤ ‖(1 - t) • (a - x₀)‖ + ‖t • (b - x₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖a - x₀‖ + t * ‖b - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht1, abs_of_pos ht0_pos]
        _ < (1 - t) * R + t * R := by nlinarith only [haB, hbB, ht1, ht0_pos]
        _ = R := by ring
  obtain ⟨P₁, hP₁_fr, hP₁_B⟩ :=
    hex_fr (fun h ↦ h12.le_bot ⟨h, hp₂U⟩) hp₁U hp₂B hp₁B
  obtain ⟨P₂, hP₂_fr, hP₂_B⟩ :=
    hex_fr (fun h ↦ h23.le_bot ⟨h, hp₃U⟩) hp₂U hp₃B hp₂B
  obtain ⟨P₃, hP₃_fr, hP₃_B⟩ :=
    hex_fr (fun h ↦ h31.le_bot ⟨h, hp₁U⟩) hp₃U hp₁B hp₃B
  have hn : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hclopen : IsClopen U₁ := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rw [hclopen.frontier_eq] at hP₁_fr
    exact hP₁_fr
  have h10_eq : 10 * R = 5 * (2 * R) := by ring
  have h2R_mem : 2 * R ∈ Ioc 0 (2 * R) := ⟨by positivity, le_rfl⟩
  have h10R_mem : 10 * R ∈ Ioc 0 (10 * R) := ⟨h10R, le_rfl⟩
  obtain ⟨V₁, _, hV₁⟩ := hU₁.exists_frame hP₁_fr h10R_mem
  obtain ⟨V₂, _, hV₂⟩ := hU₂.exists_frame hP₂_fr h10R_mem
  obtain ⟨V₃, _, hV₃⟩ := hU₃.exists_frame hP₃_fr h10R_mem
  rw [h10_eq] at hU₁ hU₂ hU₃ hV₁ hV₂ hV₃
  have hd12 : dist P₁ P₂ < 2 * R := by
    calc
      dist P₁ P₂ ≤ dist P₁ x₀ + dist x₀ P₂ := dist_triangle _ _ _
      _ < R + R := add_lt_add hP₁_B (by rw [dist_comm]; exact hP₂_B)
      _ = 2 * R := by ring
  have hd23 : dist P₂ P₃ < 2 * R := by
    calc
      dist P₂ P₃ ≤ dist P₂ x₀ + dist x₀ P₃ := dist_triangle _ _ _
      _ < R + R := add_lt_add hP₂_B (by rw [dist_comm]; exact hP₃_B)
      _ = 2 * R := by ring
  have hd31 : dist P₃ P₁ < 2 * R := by
    calc
      dist P₃ P₁ ≤ dist P₃ x₀ + dist x₀ P₁ := dist_triangle _ _ _
      _ < R + R := add_lt_add hP₃_B (by rw [dist_comm]; exact hP₁_B)
      _ = 2 * R := by ring
  have hn12 := disjoint_reifenberg_normals_almost_opposite hδ1 h12 hU₁ hU₂ h2R_mem hP₁_fr hP₂_fr
    hd12 hV₁ hV₂
  have hn23 := disjoint_reifenberg_normals_almost_opposite hδ1 h23 hU₂ hU₃ h2R_mem hP₂_fr hP₃_fr
    hd23 hV₂ hV₃
  have hn31 := disjoint_reifenberg_normals_almost_opposite hδ1 h31 hU₃ hU₁ h2R_mem hP₃_fr hP₁_fr
    hd31 hV₃ hV₁
  let n₁ : EuclideanSpace ℝ (Fin n) := outwardNormalOfFrame V₁
  let n₂ : EuclideanSpace ℝ (Fin n) := outwardNormalOfFrame V₂
  let n₃ : EuclideanSpace ℝ (Fin n) := outwardNormalOfFrame V₃
  have hn₁_norm : ‖n₁‖ = 1 := hV₁.norm_outwardNormalOfFrame hn
  have h2n₁ : ‖(2 : ℝ) • n₁‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, hn₁_norm, mul_one]; norm_num
  have h2n₁_eq : (2 : ℝ) • n₁ = (n₁ + n₂) + (n₃ + n₁) - (n₂ + n₃) := by
    ext i; simp; ring
  have htri : 2 ≤ 3 * (δ ^ ((1 : ℝ) / 4) / 2) := by
    calc
      2 = ‖(2 : ℝ) • n₁‖ := h2n₁.symm
      _ = ‖(n₁ + n₂) + (n₃ + n₁) - (n₂ + n₃)‖ := by rw [h2n₁_eq]
      _ ≤ ‖(n₁ + n₂) + (n₃ + n₁)‖ + ‖n₂ + n₃‖ := norm_sub_le _ _
      _ ≤ ‖n₁ + n₂‖ + ‖n₃ + n₁‖ + ‖n₂ + n₃‖ := by
          linarith only [norm_add_le (n₁ + n₂) (n₃ + n₁)]
      _ ≤ 3 * (δ ^ ((1 : ℝ) / 4) / 2) := by linarith only [hn12, hn23, hn31]
  have hs_lt1 : δ ^ ((1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one hU₁.delta_pos.le hU₁.delta_lt_one (by norm_num)
  linarith only [htri, hs_lt1]

/-- Two-domain sharpness for `exists_disjoint_ball_of_three_reifenberg`: for `2 ≤ n`, `0 < R`, and
`0 < δ ≤ reifDeltaOne n`, the two disjoint `(δ, 10 * R)`-Reifenberg flat half-spaces
`upperHalfSpaceFirst n 0` and `lowerHalfSpaceFirst n 0` both intersect `ball 0 R`. -/
theorem two_disjoint_halfSpaces_inter_ball_nonempty (hn : 2 ≤ n) {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ reifDeltaOne n) (hR : 0 < R) :
    Disjoint (upperHalfSpaceFirst n 0) (lowerHalfSpaceFirst n 0) ∧
      IsReifenbergFlatDomain (upperHalfSpaceFirst n 0) δ (10 * R) ∧
      IsReifenbergFlatDomain (lowerHalfSpaceFirst n 0) δ (10 * R) ∧
      (upperHalfSpaceFirst n 0 ∩ ball 0 R).Nonempty ∧
      (lowerHalfSpaceFirst n 0 ∩ ball 0 R).Nonempty := by
  have hδ_lt1 : δ < 1 := hδ1.trans_lt ((reifDeltaOne_lt_one_div_sixteen n).trans (by norm_num))
  have h10R : 0 < 10 * R := by positivity
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_head : headCoord e0 = 1 := by
    rw [headCoord_apply_of_pos (by omega)]; simp [e0]
  refine ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_,
    isReifenbergFlatDomain_upperHalfSpaceFirst (by omega) 0 hδ0 hδ_lt1 h10R,
    isReifenbergFlatDomain_lowerHalfSpaceFirst hn 0 hδ0 hδ_lt1 h10R,
    ⟨(R / 2) • e0, ?_, ?_⟩, ⟨-((R / 2) • e0), ?_, ?_⟩⟩
  · rw [mem_upperHalfSpaceFirst] at hx1
    rw [mem_lowerHalfSpaceFirst] at hx2
    linarith only [hx1, hx2]
  · rw [mem_upperHalfSpaceFirst, headCoord_smul, he0_head, mul_one]; positivity
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
      abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  · rw [mem_lowerHalfSpaceFirst, headCoord_neg, headCoord_smul, he0_head, mul_one]
    linarith only [half_pos hR]
  · rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
      abs_of_pos (half_pos hR)]
    exact half_lt_self hR

end ThreeDomains

end EuclideanGeometry
