module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszChristCubes

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Corona Flat Trees and Lipschitz Graphs

This module constructs:
1. Explicit Householder hyperplane coordinate systems (`MeasureTheory.coordIsoOfUnitVec`,
   `MeasureTheory.horizProj`, `MeasureTheory.vertCoord`).
2. Radial ball clamping (`MeasureTheory.radialClamp`) and Euclidean McShane Lipschitz extension
   preserving closed-ball range (`MeasureTheory.exists_lipschitzWith_extend_closedBall`).
3. Ancestor-level wrappers for `MeasureTheory.NetHierarchy` (`ancUp`, `self_mem_cube`,
   `cube_subset_ball`, `inter_tenth_ball_subset_cube`).
4. The `(4 α)`-Lipschitz graph and disjoint stopping-ball projection property for any
   `(ε₂, α)`-flat stopping-time tree (`MeasureTheory.FlatTree.exists_lipschitz_graph`,
   `MeasureTheory.FlatTree.stop_proj_balls_disjoint`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section HyperplaneCoords

variable {n : ℕ}

/-- Householder reflection linear map across the hyperplane orthogonal to `u` (`‖u‖ = 1`):
`H_u(x) = x - 2 ⟪x, u⟫ u`. -/
noncomputable def householderMap (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := x - (2 * ⟪x, u⟫) • u
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    module
  map_smul' c x := by
    rw [inner_smul_left, conj_trivial]
    simp only [RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

@[simp]
lemma householderMap_apply (u x : EuclideanSpace ℝ (Fin (n + 1))) :
    householderMap u x = x - (2 * ⟪x, u⟫) • u := rfl

lemma householderMap_involutive {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    householderMap u (householderMap u x) = x := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [householderMap_apply, inner_sub_left, inner_smul_left, conj_trivial, hu2]
  have h : 2 * (⟪x, u⟫ - 2 * ⟪x, u⟫ * 1) = -(2 * ⟪x, u⟫) := by ring
  rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma householderMap_norm {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖householderMap u x‖ = ‖x‖ := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsq : ‖householderMap u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [householderMap_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial, hu2, real_inner_comm u x]
    ring
  nlinarith [norm_nonneg (householderMap u x), norm_nonneg x]

/-- Linear isometry equivalence on `ℝ^{n+1}` mapping a given unit vector `ν` to `e_{last}`. -/
noncomputable def coordIsoOfUnitVec {ν : EuclideanSpace ℝ (Fin (n + 1))} (_hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  @dite _ (ν = e) (Classical.propDecidable _)
    (fun _ ↦ LinearIsometryEquiv.refl ℝ _)
    (fun hve ↦
      let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖ν - e‖⁻¹ • (ν - e)
      have hne : ‖ν - e‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hve)
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hne]
      { toLinearEquiv := LinearEquiv.ofLinearMap (householderMap u) (householderMap u)
          (LinearMap.ext fun x ↦ householderMap_involutive hu x)
          (LinearMap.ext fun x ↦ householderMap_involutive hu x)
        norm_map' := fun x ↦ householderMap_norm hu x })

lemma coordIsoOfUnitVec_apply_self {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1) :
    coordIsoOfUnitVec hν ν = EuclideanSpace.single (Fin.last n) 1 := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  unfold coordIsoOfUnitVec
  by_cases hve : ν = e
  · simp [hve, e]
  · have hve' : ν ≠ EuclideanSpace.single (Fin.last n) 1 := hve
    simp only [hve', ↓reduceDIte]
    let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖ν - e‖⁻¹ • (ν - e)
    have he : ‖e‖ = 1 := by simp [e]
    have hne : ‖ν - e‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hve)
    have hsq : ‖ν - e‖ ^ 2 = 2 * (1 - ⟪ν, e⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hν, he, real_inner_comm e ν]
      ring
    have hinn : ⟪ν, ν - e⟫ = 1 - ⟪ν, e⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hν, one_pow]
    change householderMap u ν = e
    rw [householderMap_apply]
    have hcoef : (2 * ⟪ν, u⟫) • u = ν - e := by
      simp only [u, inner_smul_right, smul_smul]
      have hsc : 2 * (‖ν - e‖⁻¹ * ⟪ν, ν - e⟫) * ‖ν - e‖⁻¹ = 1 := by
        rw [hinn]
        have hpos : 0 < ‖ν - e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hve))
        field_simp [hne]
        linarith
      rw [hsc, one_smul]
    rw [hcoef]
    abel

/-- Horizontal projection onto `ν^⊥ ≅ ℝ^n` induced by `coordIsoOfUnitVec hν`. -/
noncomputable def horizProj {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.initCoords (coordIsoOfUnitVec hν x)

/-- Vertical coordinate along `ν` induced by `coordIsoOfUnitVec hν`. -/
noncomputable def vertCoord {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (coordIsoOfUnitVec hν x) (Fin.last n)

lemma vertCoord_eq_inner {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    vertCoord hν x = ⟪x, ν⟫ := by
  unfold vertCoord
  have h1 : (coordIsoOfUnitVec hν x) (Fin.last n) =
      ⟪coordIsoOfUnitVec hν x, EuclideanSpace.single (Fin.last n) 1⟫ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, ← coordIsoOfUnitVec_apply_self hν, LinearIsometryEquiv.inner_map_map]

lemma horizProj_sub {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    horizProj hν (x - y) = horizProj hν x - horizProj hν y := by
  ext i
  simp [horizProj, map_sub]

lemma norm_sq_eq_horizProj_add_vertCoord {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ‖horizProj hν x‖ ^ 2 + (vertCoord hν x) ^ 2 := by
  have hsnoc : (horizProj hν x).snocCoords (vertCoord hν x) = coordIsoOfUnitVec hν x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [vertCoord]
    · intro j
      simp [horizProj]
  have hnorm := EuclideanSpace.norm_sq_snocCoords (horizProj hν x) (vertCoord hν x)
  rw [hsnoc, LinearIsometryEquiv.norm_map] at hnorm
  exact hnorm

lemma norm_horizProj_le {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖horizProj hν x‖ ≤ ‖x‖ := by
  have hsq := norm_sq_eq_horizProj_add_vertCoord hν x
  nlinarith [norm_nonneg (horizProj hν x), norm_nonneg x, sq_nonneg (vertCoord hν x)]

lemma reconstruct_horizProj_vertCoord {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (coordIsoOfUnitVec hν).symm ((horizProj hν x).snocCoords (vertCoord hν x)) = x := by
  have hsnoc : (horizProj hν x).snocCoords (vertCoord hν x) = coordIsoOfUnitVec hν x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [vertCoord]
    · intro j
      simp [horizProj]
  rw [hsnoc, LinearIsometryEquiv.symm_apply_apply]

end HyperplaneCoords

section RadialClampAndExtend

variable {n : ℕ}

/-- Radial 1-Lipschitz projection of `ℝ^{n+1}` onto `closedBall x₀ R` (`R ≥ 0`). -/
noncomputable def radialClamp (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  if ‖z - x₀‖ ≤ R then z else x₀ + (R / ‖z - x₀‖) • (z - x₀)

lemma radialClamp_of_mem {x₀ z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hz : z ∈ Metric.closedBall x₀ R) :
    radialClamp x₀ R z = z := by
  have h : ‖z - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  simp [radialClamp, h]

lemma radialClamp_mem_closedBall {x₀ z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R) :
    radialClamp x₀ R z ∈ Metric.closedBall x₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  unfold radialClamp
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖z - x₀‖ := lt_of_le_of_lt hR h
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ R hpos.ne']

/-- Helper for 1-Lipschitzness of `radialClamp` centered at `0`. -/
lemma norm_radialClamp_zero_sub_le {R : ℝ} (hR : 0 ≤ R)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖radialClamp 0 R u - radialClamp 0 R v‖ ≤ ‖u - v‖ := by
  suffices hsym : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ ≤ ‖b‖ →
      ‖radialClamp 0 R a - radialClamp 0 R b‖ ^ 2 ≤ ‖a - b‖ ^ 2 by
    have hsq : ‖radialClamp 0 R u - radialClamp 0 R v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rcases le_total ‖u‖ ‖v‖ with h | h
      · exact hsym u v h
      · rw [norm_sub_rev (radialClamp 0 R u), norm_sub_rev u v]
        exact hsym v u h
    nlinarith [norm_nonneg (radialClamp 0 R u - radialClamp 0 R v), norm_nonneg (u - v)]
  intro a b hab
  simp only [radialClamp, sub_zero, zero_add]
  split_ifs with ha hb hb
  · exact le_rfl
  · push Not at hb
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
    let t : ℝ := R / ‖b‖
    have ht_nonneg : 0 ≤ t := div_nonneg hR hb_pos.le
    have ht_lt : t < 1 := (div_lt_one hb_pos).mpr hb
    have htb : t * ‖b‖ = R := div_mul_cancel₀ R hb_pos.ne'
    have hcs : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := (le_abs_self ⟪a, b⟫).trans (abs_real_inner_le_norm a b)
    have hdiff : ‖a - b‖ ^ 2 - ‖a - t • b‖ ^ 2 =
        (1 - t) * ((1 + t) * ‖b‖ ^ 2 - 2 * ⟪a, b⟫) := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
      simp only [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      ring
    have h1 : 2 * ⟪a, b⟫ ≤ (1 + t) * ‖b‖ ^ 2 := by
      have h2 : ‖a‖ * ‖b‖ ≤ R * ‖b‖ := mul_le_mul_of_nonneg_right ha hb_pos.le
      nlinarith [sq_nonneg ‖b‖]
    have hnonneg : 0 ≤ (1 - t) * ((1 + t) * ‖b‖ ^ 2 - 2 * ⟪a, b⟫) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · exfalso; linarith
  · push Not at ha hb
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hR ha
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
    have hna : ‖(R / ‖a‖) • a‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR ha_pos.le),
        div_mul_cancel₀ R ha_pos.ne']
    have hnb : ‖(R / ‖b‖) • b‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hb_pos.le),
        div_mul_cancel₀ R hb_pos.ne']
    have hLHS : ‖(R / ‖a‖) • a - (R / ‖b‖) • b‖ ^ 2 =
        2 * R ^ 2 * (1 - ⟪a, b⟫ / (‖a‖ * ‖b‖)) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hna, hnb,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm b a]
      simp only [conj_trivial]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    have hRHS : ‖a - b‖ ^ 2 =
        (‖a‖ - ‖b‖) ^ 2 + 2 * (‖a‖ * ‖b‖) * (1 - ⟪a, b⟫ / (‖a‖ * ‖b‖)) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    have h1 : 0 ≤ 1 - ⟪a, b⟫ / (‖a‖ * ‖b‖) := by
      have hcs : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := (le_abs_self ⟪a, b⟫).trans (abs_real_inner_le_norm a b)
      have hdiv : ⟪a, b⟫ / (‖a‖ * ‖b‖) ≤ 1 := (div_le_one (mul_pos ha_pos hb_pos)).mpr hcs
      linarith
    have h2 : R ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
    rw [hLHS, hRHS]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma lipschitzWith_radialClamp (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialClamp x₀ R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hshift : ∀ z, radialClamp x₀ R z = x₀ + radialClamp 0 R (z - x₀) := fun z ↦ by
    unfold radialClamp
    simp only [sub_zero, zero_add]
    split_ifs <;> abel
  rw [hshift u, hshift v, add_sub_add_left_eq_sub]
  simpa [sub_sub_sub_cancel_right] using norm_radialClamp_zero_sub_le hR (u - x₀) (v - x₀)

/-- Coordinatewise McShane Lipschitz extension from a subset `s ⊆ ℝ^n` to all of `ℝ^n`, clamped
to `closedBall x₀ R` so that `range g ⊆ closedBall x₀ R`. -/
lemma exists_lipschitzWith_extend_closedBall
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M : ℝ≥0} (hf : LipschitzOnWith M f s)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (himg : ∀ u ∈ s, f u ∈ Metric.closedBall x₀ R) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (Real.toNNReal (Real.sqrt ((n : ℝ) + 1) * (M : ℝ))) g ∧
      (∀ u ∈ s, g u = f u) ∧
      (∀ u, g u ∈ Metric.closedBall x₀ R) := by
  have hcoord : ∀ j : Fin (n + 1),
      ∃ g_j : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith M g_j ∧ EqOn (fun u ↦ f u j) g_j s := by
    intro j
    have hfj : LipschitzOnWith M (fun u ↦ f u j) s := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      have h1 : dist (f u j) (f v j) ≤ dist (f u) (f v) := by
        rw [Real.dist_eq, dist_eq_norm]
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (f u - f v) j
      exact h1.trans (hf.dist_le_mul u hu v hv)
    exact hfj.extend_real
  choose gj hgj_lip hgj_eq using hcoord
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ WithLp.toLp 2 (fun j ↦ gj j u)
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt ((n : ℝ) + 1) * (M : ℝ))
  have hK_coe : (K : ℝ) = Real.sqrt ((n : ℝ) + 1) * (M : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hg₀_lip : LipschitzWith K g₀ := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [hK_coe, dist_eq_norm]
    have hsq : ‖g₀ u - g₀ v‖ ^ 2 ≤ ((n : ℝ) + 1) * ((M : ℝ) * dist u v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin (n + 1), ‖(g₀ u - g₀ v) j‖ ^ 2
          ≤ ∑ _ : Fin (n + 1), ((M : ℝ) * dist u v) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : ‖(g₀ u - g₀ v) j‖ ≤ (M : ℝ) * dist u v := by
              have := (hgj_lip j).dist_le_mul u v
              rwa [Real.dist_eq] at this
            nlinarith [norm_nonneg ((g₀ u - g₀ v) j)]
        _ = ((n : ℝ) + 1) * ((M : ℝ) * dist u v) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hprod : (Real.sqrt ((n : ℝ) + 1) * (M : ℝ) * dist u v) ^ 2 =
        ((n : ℝ) + 1) * ((M : ℝ) * dist u v) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      ring
    nlinarith [norm_nonneg (g₀ u - g₀ v),
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg ((n : ℝ) + 1)) M.coe_nonneg)
        (dist_nonneg (x := u) (y := v))]
  let g := radialClamp x₀ R ∘ g₀
  refine ⟨g, ?_, ?_, fun u ↦ radialClamp_mem_closedBall hR⟩
  · simpa using (lipschitzWith_radialClamp x₀ hR).comp hg₀_lip
  · intro u hu
    have heq : g₀ u = f u := by
      ext j
      exact (hgj_eq j hu).symm
    simp only [g, Function.comp_apply, heq]
    exact radialClamp_of_mem (himg u hu)

end RadialClampAndExtend

section NetHierarchyAncUp

variable {n : ℕ}

/-- Ancestor at level `j` of a point `x` at level `k` (`j ≤ k`). -/
def NetHierarchy.ancUp {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (j k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  H.ancestor j (k - j) x

lemma NetHierarchy.ancUp_self {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancUp k k x = x := by
  simp [NetHierarchy.ancUp, H.ancestor_zero]

lemma NetHierarchy.ancUp_mem_net {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) {j k : ℕ} (hjk : j ≤ k) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ H.net k) : H.ancUp j k x ∈ H.net j := by
  refine H.ancestor_mem j (k - j) ?_
  rwa [Nat.add_sub_of_le hjk]

lemma NetHierarchy.ancUp_trans {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancUp i j (H.ancUp j k x) = H.ancUp i k x := by
  simp only [NetHierarchy.ancUp]
  have h1 : i + (j - i) = j := Nat.add_sub_of_le hij
  have h2 : (j - i) + (k - j) = k - i := by omega
  have h := H.ancestor_add i (j - i) (k - j) x
  rw [h1, h2] at h
  exact h.symm

lemma NetHierarchy.cube_subset_ancUp {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) {j k : ℕ} (hjk : j ≤ k) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ H.net k) : H.cube k x ⊆ H.cube j (H.ancUp j k x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m generalizing x with
  | zero => simp [NetHierarchy.ancUp, H.ancestor_zero]
  | succ m ih =>
    have hpar_mem : H.parent (j + m) x ∈ H.net (j + m) := H.parent_mem (j + m) x hx
    have hstep : H.cube (j + m + 1) x ⊆ H.cube (j + m) (H.parent (j + m) x) := by
      rw [H.cube_eq_biUnion_children (j + m) hpar_mem]
      exact subset_biUnion_of_mem (H.mem_children_iff.mpr ⟨hx, rfl⟩)
    have hih := ih (Nat.le_add_right j m) hpar_mem
    have hanc : H.ancUp j (j + m) (H.parent (j + m) x) = H.ancUp j (j + (m + 1)) x := by
      simp only [NetHierarchy.ancUp, Nat.add_sub_cancel_left]
      exact (H.ancestor_succ j m x).symm
    rw [hanc] at hih
    exact hstep.trans hih

lemma NetHierarchy.self_mem_cube {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (hK : IsClosed K) {k : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ H.net k) : x ∈ H.cube k x :=
  H.inter_ball_subset_cube hK k hx
    ⟨H.subset k hx, Metric.mem_ball_self (by have := tenScale_pos k; positivity)⟩

lemma NetHierarchy.cube_subset_ball {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.cube k x ⊆ Metric.ball x (2 * tenScale k) :=
  (H.cube_subset_closedBall k x).trans fun _ hz ↦
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (by have := tenScale_pos k; linarith))

lemma NetHierarchy.inter_tenth_ball_subset_cube {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (hK : IsClosed K) (k : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ H.net k) : K ∩ Metric.ball x (tenScale k / 10) ⊆ H.cube k x :=
  (inter_subset_inter_right K (Metric.ball_subset_ball (by
    have := tenScale_pos k; linarith))).trans (H.inter_ball_subset_cube hK k hx)

end NetHierarchyAncUp

section FlatTreeGraph

variable {n : ℕ}

/-- An `(ε₂, α)`-flat stopping-time tree rooted at `(k₀, x₀)` inside a `NetHierarchy K`. -/
structure FlatTree {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (k₀ : ℕ) (x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (ε₂ α : ℝ) where
  /-- Membership predicate for dyadic cubes `(k, x)` belonging to the flat stopping-time tree. -/
  mem : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop
  hν₀ : ‖ν₀‖ = 1
  root_net : x₀ ∈ H.net k₀
  root_mem : mem k₀ x₀
  scale_ge : ∀ k x, mem k x → k₀ ≤ k
  net_mem : ∀ k x, mem k x → x ∈ H.net k
  ancestor_root : ∀ k x, mem k x → H.ancUp k₀ k x = x₀
  ancestor_closed : ∀ k x j, mem k x → k₀ ≤ j → j ≤ k → mem j (H.ancUp j k x)
  flat_and_angle : ∀ k x, mem k x →
    ∃ p ν : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ν‖ = 1 ∧
      (∀ y ∈ E ∩ Metric.closedBall x (10 * tenScale k),
        |⟪y - p, ν⟫| ≤ ε₂ * (10 * tenScale k)) ∧
      (‖ν - ν₀‖ ≤ α ∨ ‖ν + ν₀‖ ≤ α)

/-- Stopping cubes of a `FlatTree`: pairs `(k, x)` not in the tree whose parent is in the tree. -/
def FlatTree.IsStop {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  k₀ < k ∧ x ∈ H.net k ∧ ¬ T.mem k x ∧ T.mem (k - 1) (H.ancUp (k - 1) k x)

/-- Good unstopped remainder `S₀ = Q_R \ ⋃_{Q ∈ Stop} Q` of a `FlatTree`. -/
noncomputable def FlatTree.goodSet {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  H.cube k₀ x₀ \ ⋃ (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (_ : T.IsStop k x), H.cube k x

lemma FlatTree.isStop_subset_root {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {k : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hstop : T.IsStop k x) :
    H.cube k x ⊆ H.cube k₀ x₀ := by
  have hk_ge : k₀ ≤ k - 1 := Nat.le_sub_one_of_lt hstop.1
  have hanc : H.ancUp k₀ k x = x₀ := by
    rw [← H.ancUp_trans hk_ge (Nat.sub_le k 1) x]
    exact T.ancestor_root (k - 1) (H.ancUp (k - 1) k x) hstop.2.2.2
  have hsub := H.cube_subset_ancUp (le_of_lt hstop.1) hstop.2.1
  rwa [hanc] at hsub

lemma FlatTree.pairwiseDisjoint_stop {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α)
    {k₁ k₂ : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (h1 : T.IsStop k₁ x₁) (h2 : T.IsStop k₂ x₂) (hne : (k₁, x₁) ≠ (k₂, x₂)) :
    Disjoint (H.cube k₁ x₁) (H.cube k₂ x₂) := by
  by_contra hnd
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨z, hz1, hz2⟩ := hnd
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hanc_eq : H.ancUp k₁ k₂ x₂ = x₁ := by
      have hz_anc : z ∈ H.cube k₁ (H.ancUp k₁ k₂ x₂) :=
        H.cube_subset_ancUp hlt.le h2.2.1 hz2
      have hnet_anc : H.ancUp k₁ k₂ x₂ ∈ H.net k₁ :=
        H.ancUp_mem_net hlt.le h2.2.1
      by_contra hne_x
      exact Set.disjoint_left.mp (H.pairwiseDisjoint_cube k₁ hnet_anc h1.2.1 hne_x) hz_anc hz1
    have hmem1 : T.mem k₁ x₁ := by
      have hk1_le : k₁ ≤ k₂ - 1 := Nat.le_sub_one_of_lt hlt
      have h12 : H.ancUp k₁ (k₂ - 1) (H.ancUp (k₂ - 1) k₂ x₂) = x₁ := by
        rw [H.ancUp_trans hk1_le (Nat.sub_le k₂ 1) x₂, hanc_eq]
      rw [← h12]
      exact T.ancestor_closed (k₂ - 1) (H.ancUp (k₂ - 1) k₂ x₂) k₁ h2.2.2.2
        h1.1.le hk1_le
    exact h1.2.2.1 hmem1
  · have hne_x : x₁ ≠ x₂ := fun h ↦ hne (by simp [h])
    exact Set.disjoint_left.mp (H.pairwiseDisjoint_cube k₁ h1.2.1 h2.2.1 hne_x) hz1 hz2
  · have hanc_eq : H.ancUp k₂ k₁ x₁ = x₂ := by
      have hz_anc : z ∈ H.cube k₂ (H.ancUp k₂ k₁ x₁) :=
        H.cube_subset_ancUp hgt.le h1.2.1 hz1
      have hnet_anc : H.ancUp k₂ k₁ x₁ ∈ H.net k₂ :=
        H.ancUp_mem_net hgt.le h1.2.1
      by_contra hne_x
      exact Set.disjoint_left.mp (H.pairwiseDisjoint_cube k₂ hnet_anc h2.2.1 hne_x) hz_anc hz2
    have hmem2 : T.mem k₂ x₂ := by
      have hk2_le : k₂ ≤ k₁ - 1 := Nat.le_sub_one_of_lt hgt
      have h21 : H.ancUp k₂ (k₁ - 1) (H.ancUp (k₁ - 1) k₁ x₁) = x₂ := by
        rw [H.ancUp_trans hk2_le (Nat.sub_le k₁ 1) x₁, hanc_eq]
      rw [← h21]
      exact T.ancestor_closed (k₁ - 1) (H.ancUp (k₁ - 1) k₁ x₁) k₂ h1.2.2.2
        h2.1.le hk2_le
    exact h2.2.2.1 hmem2

/-- If `z ∈ T.goodSet`, then for every level `k ≥ k₀`, the unique level-`k` cube containing `z`
belongs to `T.mem`. -/
lemma FlatTree.goodSet_mem_tree {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ T.goodSet) :
    ∀ k ≥ k₀, ∃ x ∈ H.net k, z ∈ H.cube k x ∧ T.mem k x := by
  intro k hk
  have hzK : z ∈ K := H.cube_subset_K hK k₀ x₀ hz.1
  have hz_cov := H.biUnion_cube_eq hK k
  have hz_in : z ∈ ⋃ x ∈ H.net k, H.cube k x := hz_cov.symm ▸ hzK
  simp only [mem_iUnion] at hz_in
  obtain ⟨x, hx_net, hzx⟩ := hz_in
  refine ⟨x, hx_net, hzx, ?_⟩
  have hanc_mem : ∀ j, k₀ ≤ j → j ≤ k → T.mem j (H.ancUp j k x) := by
    intro j hj₀ hjk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₀
    induction m with
    | zero =>
      simp only [add_zero]
      have hz_anc : z ∈ H.cube k₀ (H.ancUp k₀ k x) :=
        H.cube_subset_ancUp hk hx_net hzx
      have hnet_anc : H.ancUp k₀ k x ∈ H.net k₀ := H.ancUp_mem_net hk hx_net
      have heq : H.ancUp k₀ k x = x₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (H.pairwiseDisjoint_cube k₀ hnet_anc T.root_net hne)
          hz_anc hz.1
      rw [heq]
      exact T.root_mem
    | succ m ih =>
      have hprev : T.mem (k₀ + m) (H.ancUp (k₀ + m) k x) :=
        ih (Nat.le_add_right k₀ m) (Nat.le_of_succ_le hjk)
      by_contra hnot
      have hstop : T.IsStop (k₀ + m + 1) (H.ancUp (k₀ + m + 1) k x) := by
        refine ⟨by omega, H.ancUp_mem_net hjk hx_net, hnot, ?_⟩
        rw [show k₀ + m + 1 - 1 = k₀ + m by omega,
          H.ancUp_trans (show k₀ + m ≤ k₀ + m + 1 by omega) hjk x]
        exact hprev
      have hz_stop : z ∈ H.cube (k₀ + m + 1) (H.ancUp (k₀ + m + 1) k x) :=
        H.cube_subset_ancUp hjk hx_net hzx
      exact hz.2 (mem_iUnion.mpr ⟨k₀ + m + 1, mem_iUnion.mpr ⟨H.ancUp (k₀ + m + 1) k x,
        mem_iUnion.mpr ⟨hstop, hz_stop⟩⟩⟩)
  simpa [H.ancUp_self k x] using hanc_mem k hk le_rfl

/-- Core Lipschitz-angle inequality on `T.goodSet ∪ {x | ∃ k, T.IsStop k x}`:
every pair of points `(y, z)` in this union has `|⟪y - z, ν₀⟫| ≤ 2 * α * ‖y - z‖`,
provided `K ⊆ E`, `0 ≤ ε₂`, and `2000 * ε₂ ≤ α`. -/
lemma FlatTree.inner_sub_le {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂)
    (hεα : 2000 * ε₂ ≤ α) (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) :
    ∀ y z : EuclideanSpace ℝ (Fin (n + 1)),
      (y ∈ T.goodSet ∨ ∃ k, T.IsStop k y) →
      (z ∈ T.goodSet ∨ ∃ k, T.IsStop k z) →
      |⟪y - z, ν₀⟫| ≤ 2 * α * ‖y - z‖ := by
  intro y z hy hz
  by_cases hyz : y = z
  · subst hyz; simp
  have hd_pos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hy_in_root : y ∈ H.cube k₀ x₀ := by
    rcases hy with hyG | ⟨k, hk⟩
    · exact hyG.1
    · exact T.isStop_subset_root hk (H.self_mem_cube hK hk.2.1)
  have hz_in_root : z ∈ H.cube k₀ x₀ := by
    rcases hz with hzG | ⟨k, hk⟩
    · exact hzG.1
    · exact T.isStop_subset_root hk (H.self_mem_cube hK hk.2.1)
  have hyE : y ∈ E := hKE (H.cube_subset_K hK k₀ x₀ hy_in_root)
  have hzE : z ∈ E := hKE (H.cube_subset_K hK k₀ x₀ hz_in_root)
  have hfrom_cube : ∀ k w, T.mem k w →
      y ∈ Metric.closedBall w (10 * tenScale k) →
      z ∈ Metric.closedBall w (10 * tenScale k) →
      tenScale k ≤ 100 * ‖y - z‖ →
      |⟪y - z, ν₀⟫| ≤ 2 * α * ‖y - z‖ := by
    intro k w hw hyB hzB hsc
    obtain ⟨p, ν, _, hflat, hang⟩ := T.flat_and_angle k w hw
    have hyf : |⟪y - p, ν⟫| ≤ ε₂ * (10 * tenScale k) := hflat y ⟨hyE, hyB⟩
    have hzf : |⟪z - p, ν⟫| ≤ ε₂ * (10 * tenScale k) := hflat z ⟨hzE, hzB⟩
    have hyz_ν : |⟪y - z, ν⟫| ≤ 20 * ε₂ * tenScale k := by
      have hsub : y - z = (y - p) - (z - p) := by abel
      rw [hsub, inner_sub_left]
      exact (abs_sub _ _).trans (by linarith)
    have hrot : |⟪y - z, ν₀⟫| ≤ |⟪y - z, ν⟫| + α * ‖y - z‖ := by
      rcases hang with hminus | hplus
      · have h1 : ⟪y - z, ν₀⟫ = ⟪y - z, ν⟫ - ⟪y - z, ν - ν₀⟫ := by
          rw [inner_sub_right]; ring
        rw [h1]
        have hcs : |⟪y - z, ν - ν₀⟫| ≤ ‖y - z‖ * ‖ν - ν₀‖ := abs_real_inner_le_norm _ _
        have hmul : ‖y - z‖ * ‖ν - ν₀‖ ≤ ‖y - z‖ * α :=
          mul_le_mul_of_nonneg_left hminus (norm_nonneg _)
        linarith [abs_sub ⟪y - z, ν⟫ ⟪y - z, ν - ν₀⟫]
      · have h1 : ⟪y - z, ν₀⟫ = -⟪y - z, ν⟫ + ⟪y - z, ν + ν₀⟫ := by
          rw [inner_add_right]; ring
        rw [h1]
        have hcs : |⟪y - z, ν + ν₀⟫| ≤ ‖y - z‖ * ‖ν + ν₀‖ := abs_real_inner_le_norm _ _
        have hmul : ‖y - z‖ * ‖ν + ν₀‖ ≤ ‖y - z‖ * α :=
          mul_le_mul_of_nonneg_left hplus (norm_nonneg _)
        have htri := abs_add_le (-⟪y - z, ν⟫) ⟪y - z, ν + ν₀⟫
        rw [abs_neg] at htri
        linarith
    calc |⟪y - z, ν₀⟫| ≤ 20 * ε₂ * tenScale k + α * ‖y - z‖ := by linarith
      _ ≤ 20 * ε₂ * (100 * ‖y - z‖) + α * ‖y - z‖ := by
          have : 0 ≤ 20 * ε₂ := by positivity
          nlinarith
      _ = (2000 * ε₂ + α) * ‖y - z‖ := by ring
      _ ≤ (α + α) * ‖y - z‖ := by nlinarith
      _ = 2 * α * ‖y - z‖ := by ring
  by_cases hbig : tenScale k₀ ≤ 100 * ‖y - z‖
  · refine hfrom_cube k₀ x₀ T.root_mem ?_ ?_ hbig
    · have := H.cube_subset_ball k₀ x₀ hy_in_root
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp this).le.trans (by
        have := tenScale_pos k₀; linarith))
    · have := H.cube_subset_ball k₀ x₀ hz_in_root
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp this).le.trans (by
        have := tenScale_pos k₀; linarith))
  · push Not at hbig
    have hex_m : ∃ m : ℕ, k₀ < m ∧ tenScale m ≤ 100 * ‖y - z‖ ∧
        100 * ‖y - z‖ < tenScale (m - 1) := by
      have htend : Tendsto tenScale atTop (𝓝 0) := by
        convert tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num) using 1
        ext k; exact dyadicScale_eq_pow k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (100 * ‖y - z‖) (by positivity)
      have hN_le : tenScale N ≤ 100 * ‖y - z‖ := by
        have h := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (tenScale_pos N)] at h
        exact h.le
      let P : ℕ → Prop := fun m ↦ tenScale m ≤ 100 * ‖y - z‖
      have hne : ∃ m, P m := ⟨N, hN_le⟩
      let m := @Nat.find P (Classical.decPred P) hne
      have hmP : tenScale m ≤ 100 * ‖y - z‖ := @Nat.find_spec P (Classical.decPred P) hne
      have hm_gt : k₀ < m := by
        by_contra hle
        push Not at hle
        have := dyadicScale_antitone hle
        linarith
      have hprev : 100 * ‖y - z‖ < tenScale (m - 1) := by
        have hnot := @Nat.find_min P (Classical.decPred P) hne (m - 1) (by omega)
        exact lt_of_not_ge hnot
      exact ⟨m, hm_gt, hmP, hprev⟩
    obtain ⟨m, hm_gt, hm_le, hm_prev⟩ := hex_m
    have hy_at_m : ∃ w, T.mem m w ∧ y ∈ H.cube m w := by
      rcases hy with hyG | ⟨ky, hky⟩
      · obtain ⟨w, _, hzw, hmem⟩ := T.goodSet_mem_tree hK hyG m hm_gt.le
        exact ⟨w, hmem, hzw⟩
      · have hnot_in : z ∉ H.cube ky y := by
          rcases hz with hzG | ⟨kz, hkz⟩
          · intro hzin
            exact hzG.2 (mem_iUnion.mpr ⟨ky, mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hky, hzin⟩⟩⟩)
          · intro hzin
            have hne_pair : (ky, y) ≠ (kz, z) := fun h ↦ hyz (congrArg Prod.snd h)
            exact Set.disjoint_left.mp (T.pairwiseDisjoint_stop hky hkz hne_pair)
              hzin (H.self_mem_cube hK hkz.2.1)
        have hsep : tenScale ky / 10 ≤ ‖y - z‖ := by
          by_contra hlt
          push Not at hlt
          have hz_ball : z ∈ K ∩ Metric.ball y (tenScale ky / 10) :=
            ⟨H.cube_subset_K hK k₀ x₀ hz_in_root,
              Metric.mem_ball.mpr (by rwa [dist_comm, dist_eq_norm])⟩
          exact hnot_in (H.inter_tenth_ball_subset_cube hK ky hky.2.1 hz_ball)
        have hsc_parent : tenScale (ky - 1) ≤ 100 * ‖y - z‖ := by
          have hk1 : ky = (ky - 1) + 1 := by have := hky.1; omega
          have h10 : tenScale (ky - 1) = 10 * tenScale ky := by
            conv_rhs => rw [hk1, tenScale_succ]
            ring
          linarith
        have hm_le_parent : m ≤ ky - 1 := by
          by_contra hlt
          push Not at hlt
          have h1 : ky - 1 ≤ m - 1 := by omega
          have h2 : tenScale (m - 1) ≤ tenScale (ky - 1) := dyadicScale_antitone h1
          linarith
        refine ⟨H.ancUp m (ky - 1) (H.ancUp (ky - 1) ky y),
          T.ancestor_closed (ky - 1) _ m hky.2.2.2 hm_gt.le hm_le_parent, ?_⟩
        rw [H.ancUp_trans hm_le_parent (Nat.sub_le ky 1) y]
        exact H.cube_subset_ancUp (le_trans hm_le_parent (Nat.sub_le ky 1)) hky.2.1
          (H.self_mem_cube hK hky.2.1)
    obtain ⟨w, hw_mem, hy_w⟩ := hy_at_m
    have hsc_m : 10 * ‖y - z‖ < tenScale m := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h10 : tenScale (m - 1) = 10 * tenScale m := by
        conv_rhs => rw [hm1, tenScale_succ]
        ring
      linarith
    refine hfrom_cube m w hw_mem ?_ ?_ hm_le
    · have hy_b : dist y w < 2 * tenScale m :=
        Metric.mem_ball.mp (H.cube_subset_ball m w hy_w)
      exact Metric.mem_closedBall.mpr (by have := tenScale_pos m; linarith)
    · have hy_b : dist y w < 2 * tenScale m :=
        Metric.mem_ball.mp (H.cube_subset_ball m w hy_w)
      have htri : dist z w ≤ dist z y + dist y w := dist_triangle z y w
      rw [dist_comm z y, dist_eq_norm y z] at htri
      exact Metric.mem_closedBall.mpr (by have := tenScale_pos m; linarith)

/-- Consequences of `FlatTree.inner_sub_le` when `α ≤ 1 / 8`:
`horizProj ν₀` is `(1/2)`-anti-Lipschitz on `T.goodSet ∪ {x | ∃ k, T.IsStop k x}` and
vertical differences are bounded by `4 α` times horizontal differences. -/
lemma FlatTree.horizProj_separation {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂)
    (hεα : 2000 * ε₂ ≤ α) (hα : α ≤ 1 / 8)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) :
    (∀ y z, (y ∈ T.goodSet ∨ ∃ k, T.IsStop k y) → (z ∈ T.goodSet ∨ ∃ k, T.IsStop k z) →
      (1 / 2 : ℝ) * ‖y - z‖ ≤ ‖horizProj T.hν₀ y - horizProj T.hν₀ z‖ ∧
      |vertCoord T.hν₀ y - vertCoord T.hν₀ z| ≤
        4 * α * ‖horizProj T.hν₀ y - horizProj T.hν₀ z‖) := by
  intro y z hy hz
  have h1 := T.inner_sub_le hK hKE hε₂ hεα y z hy hz
  have hv : vertCoord T.hν₀ y - vertCoord T.hν₀ z = ⟪y - z, ν₀⟫ := by
    rw [vertCoord_eq_inner, vertCoord_eq_inner, inner_sub_left]
  have hsq : ‖y - z‖ ^ 2 = ‖horizProj T.hν₀ y - horizProj T.hν₀ z‖ ^ 2 +
      (vertCoord T.hν₀ y - vertCoord T.hν₀ z) ^ 2 := by
    have h := norm_sq_eq_horizProj_add_vertCoord T.hν₀ (y - z)
    rw [horizProj_sub, vertCoord_eq_inner, ← hv] at h
    exact h
  have h2α : (2 * α) ^ 2 ≤ 1 / 16 := by nlinarith
  have hv_sq : (vertCoord T.hν₀ y - vertCoord T.hν₀ z) ^ 2 ≤ (1 / 16 : ℝ) * ‖y - z‖ ^ 2 := by
    rw [hv, ← sq_abs]
    have hnn : 0 ≤ 2 * α * ‖y - z‖ := by linarith [abs_nonneg ⟪y - z, ν₀⟫]
    calc |⟪y - z, ν₀⟫| ^ 2 ≤ (2 * α * ‖y - z‖) ^ 2 := by nlinarith [abs_nonneg ⟪y - z, ν₀⟫]
      _ = (2 * α) ^ 2 * ‖y - z‖ ^ 2 := by ring
      _ ≤ (1 / 16 : ℝ) * ‖y - z‖ ^ 2 := by nlinarith [sq_nonneg ‖y - z‖]
  have hhor : (1 / 2 : ℝ) * ‖y - z‖ ≤ ‖horizProj T.hν₀ y - horizProj T.hν₀ z‖ := by
    nlinarith [norm_nonneg (y - z), norm_nonneg (horizProj T.hν₀ y - horizProj T.hν₀ z)]
  refine ⟨hhor, ?_⟩
  rw [hv]
  have hα_nn : 0 ≤ α := by linarith
  calc |⟪y - z, ν₀⟫| ≤ 2 * α * ‖y - z‖ := h1
    _ = 4 * α * ((1 / 2 : ℝ) * ‖y - z‖) := by ring
    _ ≤ 4 * α * ‖horizProj T.hν₀ y - horizProj T.hν₀ z‖ := by gcongr

/-- Disjointness of projected balls `ball (horizProj x_Q) (tenScale k / 40)` for stopping
cubes of a `FlatTree`, and disjointness from `horizProj '' T.goodSet`. -/
lemma FlatTree.stop_proj_balls_disjoint {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂)
    (hεα : 2000 * ε₂ ≤ α) (hα : α ≤ 1 / 8)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) :
    (∀ k₁ x₁ k₂ x₂, T.IsStop k₁ x₁ → T.IsStop k₂ x₂ → (k₁, x₁) ≠ (k₂, x₂) →
      (1 / 20 : ℝ) * max (tenScale k₁) (tenScale k₂) ≤
        ‖horizProj T.hν₀ x₁ - horizProj T.hν₀ x₂‖) ∧
    (∀ k x y, T.IsStop k x → y ∈ T.goodSet →
      (1 / 20 : ℝ) * tenScale k ≤ ‖horizProj T.hν₀ y - horizProj T.hν₀ x‖) := by
  have hsep := T.horizProj_separation hK hKE hε₂ hεα hα
  constructor
  · intro k₁ x₁ k₂ x₂ h1 h2 hne
    have hdisj := T.pairwiseDisjoint_stop h1 h2 hne
    have h1ge : tenScale k₁ / 10 ≤ ‖x₁ - x₂‖ := by
      by_contra hlt
      push Not at hlt
      have hx2_in : x₂ ∈ H.cube k₁ x₁ :=
        H.inter_tenth_ball_subset_cube hK k₁ h1.2.1
          ⟨H.cube_subset_K hK k₂ x₂ (H.self_mem_cube hK h2.2.1),
            Metric.mem_ball.mpr (by rwa [dist_comm, dist_eq_norm])⟩
      exact Set.disjoint_left.mp hdisj hx2_in (H.self_mem_cube hK h2.2.1)
    have h2ge : tenScale k₂ / 10 ≤ ‖x₁ - x₂‖ := by
      by_contra hlt
      push Not at hlt
      have hx1_in : x₁ ∈ H.cube k₂ x₂ :=
        H.inter_tenth_ball_subset_cube hK k₂ h2.2.1
          ⟨H.cube_subset_K hK k₁ x₁ (H.self_mem_cube hK h1.2.1),
            Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
      exact Set.disjoint_left.mp hdisj (H.self_mem_cube hK h1.2.1) hx1_in
    have hmax : max (tenScale k₁) (tenScale k₂) / 10 ≤ ‖x₁ - x₂‖ := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
      exact max_le (by linarith) (by linarith)
    have hhor := (hsep x₁ x₂ (Or.inr ⟨k₁, h1⟩) (Or.inr ⟨k₂, h2⟩)).1
    linarith
  · intro k x y hk hy
    have hnot : y ∉ H.cube k x := fun hin ↦
      hy.2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hk, hin⟩⟩⟩)
    have hge : tenScale k / 10 ≤ ‖y - x‖ := by
      by_contra hlt
      push Not at hlt
      have hy_in : y ∈ H.cube k x :=
        H.inter_tenth_ball_subset_cube hK k hk.2.1
          ⟨H.cube_subset_K hK k₀ x₀ hy.1, Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
      exact hnot hy_in
    have hhor := (hsep y x (Or.inl hy) (Or.inr ⟨k, hk⟩)).1
    linarith

/-- Global `(4 α)`-Lipschitz graph function `A_T : ℝ^n → ℝ` containing `T.goodSet` and all
stopping-cube centers `x_Q`. -/
lemma FlatTree.exists_lipschitz_graph {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂)
    (hεα : 2000 * ε₂ ≤ α) (hα : α ≤ 1 / 8)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) :
    ∃ A : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzWith (Real.toNNReal (4 * α)) A ∧
      ∀ y, (y ∈ T.goodSet ∨ ∃ k, T.IsStop k y) →
        A (horizProj T.hν₀ y) = vertCoord T.hν₀ y := by
  have hsep := T.horizProj_separation hK hKE hε₂ hεα hα
  have hα_nn : 0 ≤ α := by linarith
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {y | y ∈ T.goodSet ∨ ∃ k, T.IsStop k y}
  let P : Set (EuclideanSpace ℝ (Fin n)) := horizProj T.hν₀ '' S
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    @dite _ (∃ y ∈ S, horizProj T.hν₀ y = u) (Classical.propDecidable _)
      (fun hu ↦ vertCoord T.hν₀ (Classical.choose hu))
      (fun _ ↦ 0)
  have hf₀_val : ∀ y ∈ S, f₀ (horizProj T.hν₀ y) = vertCoord T.hν₀ y := by
    intro y hy
    have hex : ∃ w ∈ S, horizProj T.hν₀ w = horizProj T.hν₀ y := ⟨y, hy, rfl⟩
    simp only [f₀, hex, ↓reduceDIte]
    obtain ⟨hwS, hw_eq⟩ := Classical.choose_spec hex
    have hdiff := (hsep (Classical.choose hex) y hwS hy).2
    rw [hw_eq, sub_self, norm_zero, mul_zero] at hdiff
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)
  have hf₀_lip : LipschitzOnWith (Real.toNNReal (4 * α)) f₀ P := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    obtain ⟨y, hyS, rfl⟩ := hu
    obtain ⟨z, hzS, rfl⟩ := hv
    rw [hf₀_val y hyS, hf₀_val z hzS, Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity)]
    exact (hsep y z hyS hzS).2
  obtain ⟨A, hA_lip, hA_eq⟩ := hf₀_lip.extend_real
  refine ⟨A, hA_lip, fun y hy ↦ ?_⟩
  rw [← hA_eq ⟨y, hy, rfl⟩, hf₀_val y hy]

end FlatTreeGraph

end MeasureTheory
