module

public import PaperLib.Geometry.Sphere.LambertProjection.CapAngle
public import PaperLib.Topology.EMetricSpace.RectifiableCurve

import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Lambert Preimages of Spherical Cap Boundaries: Inflection Root Bounds and Length `≤ 3`

This module establishes the quartic inflection-root bounds on `lambertCapSecondDerivPoly` over
`(lambertZMin w.1 t, lambertZMax w.1 t)` (at most `1` root when `|t| ≤ |w₂|` with
`(t, w₂) ≠ (0, 0)`, and at most `2` roots when `|w₂| < |t|`), proves that each branch
`lambertBranchPlus` and `lambertBranchMinus` has curve length at most `3 / 2`, proves the sharp
global bound `μHE[1] (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t) ≤ ENNReal.ofReal 3`,
and provides concrete evaluation and length witnesses.

## Main declarations

- `Geometry.Sphere.lambertCapSecondDerivPoly_ncard_roots_Ioo_le_one`,
  `Geometry.Sphere.lambertCapSecondDerivPoly_ncard_roots_Ioo_le_two`: inflection-root bounds.
- `Geometry.Sphere.curveLength_lambertBranchPlus_le`,
  `Geometry.Sphere.curveLength_lambertBranchMinus_le`,
  `Geometry.Sphere.curveLength_lambertBranches_add_le`,
  `Geometry.Sphere.curveLength_lambertHorizontalBranch`: branch curve-length bounds.
- `Geometry.Sphere.euclideanHausdorffMeasure_preimage_sphericalCapBoundary_le_three`: sharp
  `1`-dimensional Hausdorff measure bound `≤ 3`.
- `Geometry.Sphere.lambertMap_zero_half`, `Geometry.Sphere.lambertMap_quarter_half`,
  `Geometry.Sphere.euclideanHausdorffMeasure_preimage_sphericalCapBoundary_northPole_zero`,
  `Geometry.Sphere.curveLength_lambertBranches_east_zero`,
  `Geometry.Sphere.lambertCapAngle_east_half_at_zero`: concrete witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Geometry.Sphere

private lemma sphere_fin3_coord_sq_sum (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simpa [Real.norm_eq_abs, sq_abs] using hn

private lemma eVariationOn_neg_eq {α : Type*} [LinearOrder α] (f : α → ℝ) (s : Set α) :
    eVariationOn (fun x ↦ -f x) s = eVariationOn f s := by
  unfold eVariationOn; congr 1 with p; congr 1 with i
  simp [edist_dist, Real.dist_eq, abs_sub_comm]

private lemma ncard_filter_isRoot_Ioo_le {p : Polynomial ℝ} (hp : p ≠ 0) {d : ℕ} {a b : ℝ}
    (hdeg : p.natDegree ≤ d) {S : Finset ℝ}
    (hS : ∀ x ∈ S, p.IsRoot x ∧ x ∉ Ioo a b) :
    {z ∈ Ioo a b | p.IsRoot z}.ncard ≤ d - S.card := by
  classical
  let R : Finset ℝ := p.roots.toFinset.filter (· ∈ Ioo a b)
  have hset : {z ∈ Ioo a b | p.IsRoot z} = (R : Set ℝ) := by
    ext z; simp only [R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hp, mem_ofPred_eq, and_comm]
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun z hzR hzS ↦
    (hS z hzS).2 (Finset.mem_filter.mp hzR).2
  have hsub : R ∪ S ⊆ p.roots.toFinset := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzR | hzS
    · exact (Finset.mem_filter.mp hzR).1
    · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hS z hzS).1)
  have hcard : R.card + S.card ≤ d := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' p).trans hdeg))
  rw [hset, Set.ncard_coe_finset]; omega

private lemma ivt_isRoot_Ioo {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0 ∧ 0 < p.eval b ∨ 0 < p.eval a ∧ p.eval b < 0) :
    ∃ z ∈ Ioo a b, p.IsRoot z := by
  rcases ha with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha0.le, hb0.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 (fun h ↦ by linarith [h ▸ hzr]),
      lt_of_le_of_ne hz.2 (fun h ↦ by linarith [h ▸ hzr])⟩, hzr⟩
  · obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb0.le, ha0.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 (fun h ↦ by linarith [h ▸ hzr]),
      lt_of_le_of_ne hz.2 (fun h ↦ by linarith [h ▸ hzr])⟩, hzr⟩

private lemma poly_eval_endpoints_of_pos_t {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (lambertCapSecondDerivPoly w.1 t).eval (-1) = 2 * (t + w.1 2) ^ 3 ∧
    (lambertCapSecondDerivPoly w.1 t).eval 1 = 2 * (t - w.1 2) ^ 3 ∧
    (lambertCapSecondDerivPoly w.1 t).eval (lambertZMin w.1 t) =
      -(1 - lambertZMin w.1 t ^ 2) * lambertCapRadius w.1 * (1 - t ^ 2) *
        (w.1 2 * Real.sqrt (1 - t ^ 2) + t * lambertCapRadius w.1) ∧
    (lambertCapSecondDerivPoly w.1 t).eval (lambertZMax w.1 t) =
      (1 - lambertZMax w.1 t ^ 2) * lambertCapRadius w.1 * (1 - t ^ 2) *
        (w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1) := by
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hr2 := lambertCapRadius_sq w
  have hQ_eval (z : ℝ) : (lambertCapSecondDerivPoly w.1 t).eval z =
      (-t * (1 - z ^ 2) + 2 * z * (w.1 2 - t * z)) * lambertCapQuad w.1 t z -
        (1 - z ^ 2) * (w.1 2 - t * z) * (t * w.1 2 - z) := by
    simp only [lambertCapSecondDerivPoly_eval, lambertCapQuad_def, hr2]; ring
  have hQmin : lambertCapQuad w.1 t (lambertZMin w.1 t) = 0 := by
    rw [lambertCapQuad_eq_mul w ht']; simp
  have hQmax : lambertCapQuad w.1 t (lambertZMax w.1 t) = 0 := by
    rw [lambertCapQuad_eq_mul w ht']; simp
  refine ⟨by simp only [lambertCapSecondDerivPoly_eval]; ring,
    by simp only [lambertCapSecondDerivPoly_eval]; ring, ?_, ?_⟩
  · have h1 : t * w.1 2 - lambertZMin w.1 t = lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2) := by
      simp [lambertZMin_def]
    have h2 : w.1 2 - t * lambertZMin w.1 t =
        Real.sqrt (1 - t ^ 2) * (w.1 2 * Real.sqrt (1 - t ^ 2) + t * lambertCapRadius w.1) := by
      simp only [lambertZMin_def]; linear_combination -w.1 2 * hs
    rw [hQ_eval, hQmin, mul_zero, zero_sub, h1, h2]
    linear_combination -((1 - lambertZMin w.1 t ^ 2) * lambertCapRadius w.1 *
      (w.1 2 * Real.sqrt (1 - t ^ 2) + t * lambertCapRadius w.1)) * hs
  · have h1 : t * w.1 2 - lambertZMax w.1 t = -(lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2)) := by
      simp [lambertZMax_def]
    have h2 : w.1 2 - t * lambertZMax w.1 t =
        Real.sqrt (1 - t ^ 2) * (w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1) := by
      simp only [lambertZMax_def]; linear_combination -w.1 2 * hs
    rw [hQ_eval, hQmax, mul_zero, zero_sub, h1, h2]
    linear_combination ((1 - lambertZMax w.1 t ^ 2) * lambertCapRadius w.1 *
      (w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1)) * hs

private lemma poly_pos_at_large {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 < t) :
    ∃ M > (1 : ℝ), 0 < (lambertCapSecondDerivPoly w t).eval M := by
  have hcoeff4 : (lambertCapSecondDerivPoly w t).coeff 4 = 2 * t :=
    lambertCapSecondDerivPoly_coeff_four w t
  have hne4 : (lambertCapSecondDerivPoly w t).coeff 4 ≠ 0 := by
    rw [hcoeff4]; positivity
  have hnat : (lambertCapSecondDerivPoly w t).natDegree = 4 :=
    le_antisymm (lambertCapSecondDerivPoly_natDegree_le w t)
      (Polynomial.le_natDegree_of_ne_zero hne4)
  have hdeg : (lambertCapSecondDerivPoly w t).degree = 4 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ hne4 (by simp [h0])), hnat]; rfl
  have hlc : 0 ≤ (lambertCapSecondDerivPoly w t).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hnat, hcoeff4]; positivity
  have hT := (lambertCapSecondDerivPoly w t).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [hdeg]; decide) hlc
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hT 1)
  exact ⟨max b 2, by linarith [le_max_right b 2], by linarith [hb (max b 2) (le_max_left b 2)]⟩

private noncomputable def flipThirdSphere (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![w.1 0, w.1 1, -w.1 2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_one, Matrix.cons_val, norm_neg, Real.sqrt_eq_one]
    exact sphere_fin3_coord_sq_sum w⟩

private lemma flipThird_props (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertCapRadius (flipThirdSphere w).1 = lambertCapRadius w.1 ∧
    (flipThirdSphere w).1 2 = -w.1 2 ∧
    lambertZMin (flipThirdSphere w).1 t = -lambertZMax w.1 t ∧
    lambertZMax (flipThirdSphere w).1 t = -lambertZMin w.1 t ∧
    (lambertCapSecondDerivPoly (flipThirdSphere w).1 t).eval (-z) =
      (lambertCapSecondDerivPoly w.1 t).eval z := by
  have hr : lambertCapRadius (flipThirdSphere w).1 = lambertCapRadius w.1 := by
    simp [lambertCapRadius_def, flipThirdSphere]
  have hw2 : (flipThirdSphere w).1 2 = -w.1 2 := rfl
  refine ⟨hr, hw2, by simp [lambertZMin_def, lambertZMax_def, hr, hw2]; ring,
    by simp [lambertZMin_def, lambertZMax_def, hr, hw2]; ring, ?_⟩
  simp only [lambertCapSecondDerivPoly_eval, hw2]; ring

private lemma roots_Ioo_le_two_of_pos_t {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : |w.1 2| < t) :
    {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 2 := by
  have htIoo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hzmin : -1 < lambertZMin w.1 t :=
    (neg_one_lt_lambertZMin_iff htIoo).mpr (fun h ↦ by simp [h, abs_of_pos ht.1] at hw)
  have hzmax : lambertZMax w.1 t < 1 :=
    (lambertZMax_lt_one_iff htIoo).mpr (fun h ↦ by simp [h, abs_of_pos ht.1] at hw)
  have hzlt := lambertZMin_lt_lambertZMax hr htIoo
  have h1mzmin : 0 < 1 - lambertZMin w.1 t ^ 2 := by nlinarith [hzmin, hzlt, hzmax]
  have h1mzmax : 0 < 1 - lambertZMax w.1 t ^ 2 := by nlinarith [hzmin, hzlt, hzmax]
  have hdiff_sq : (w.1 2 * Real.sqrt (1 - t ^ 2)) ^ 2 < (t * lambertCapRadius w.1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [ht.1, ht.2]), lambertCapRadius_sq w]
    nlinarith [abs_lt.mp hw]
  have htr : 0 < t * lambertCapRadius w.1 := mul_pos ht.1 hr
  have hpos1 : 0 < w.1 2 * Real.sqrt (1 - t ^ 2) + t * lambertCapRadius w.1 := by
    nlinarith [sq_nonneg (w.1 2 * Real.sqrt (1 - t ^ 2) + t * lambertCapRadius w.1)]
  have hneg2 : w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1 < 0 := by
    nlinarith [sq_nonneg (w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1)]
  obtain ⟨hm1, hp1, hpmin, hpmax⟩ := poly_eval_endpoints_of_pos_t ht
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hPm1 : 0 < (lambertCapSecondDerivPoly w.1 t).eval (-1) := by
    rw [hm1]
    have : 0 < t + w.1 2 := by linarith [abs_lt.mp hw]
    positivity
  have hPp1 : 0 < (lambertCapSecondDerivPoly w.1 t).eval 1 := by
    rw [hp1]
    have : 0 < t - w.1 2 := by linarith [abs_lt.mp hw]
    positivity
  have hPmin : (lambertCapSecondDerivPoly w.1 t).eval (lambertZMin w.1 t) < 0 := by
    rw [hpmin]; nlinarith [mul_pos h1mzmin (mul_pos hr h1mt)]
  have hPmax : (lambertCapSecondDerivPoly w.1 t).eval (lambertZMax w.1 t) < 0 := by
    rw [hpmax]; nlinarith [mul_pos h1mzmax (mul_pos hr h1mt)]
  obtain ⟨a, ha, ha_rt⟩ := ivt_isRoot_Ioo hzmin (Or.inr ⟨hPm1, hPmin⟩)
  obtain ⟨b, hb, hb_rt⟩ := ivt_isRoot_Ioo hzmax (Or.inl ⟨hPmax, hPp1⟩)
  have hab : a ≠ b := (ha.2.trans hzlt |>.trans hb.1).ne
  have hp_ne : lambertCapSecondDerivPoly w.1 t ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (-1)) h0; rw [h0] at hPm1; simp at hPm1
  have hdeg : (lambertCapSecondDerivPoly w.1 t).natDegree ≤ 4 :=
    lambertCapSecondDerivPoly_natDegree_le w.1 t
  have hres := ncard_filter_isRoot_Ioo_le hp_ne (d := 4) (a := lambertZMin w.1 t)
    (b := lambertZMax w.1 t) hdeg (S := {a, b}) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨ha_rt, fun h ↦ absurd h.1 ha.2.not_gt⟩
      · exact ⟨hb_rt, fun h ↦ absurd h.2 hb.1.not_gt⟩
  rwa [Finset.card_pair hab] at hres

private lemma roots_Ioo_le_one_of_pos_t_nonneg_w2 {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hwt : t ≤ w.1 2) :
    {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 1 := by
  have htIoo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hzlt := lambertZMin_lt_lambertZMax hr htIoo
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt
  have hdeg : (lambertCapSecondDerivPoly w.1 t).natDegree ≤ 4 :=
    lambertCapSecondDerivPoly_natDegree_le w.1 t
  have hp_ne : lambertCapSecondDerivPoly w.1 t ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0
    simp only [lambertCapSecondDerivPoly_eval, Polynomial.eval_zero] at this
    nlinarith [ht.1, h1mt]
  rcases eq_or_lt_of_le hwt with hweq | hwlt
  · let q : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (1 - 3 * t ^ 2) * Polynomial.X + Polynomial.C (t ^ 2 - 1)
    have hfac : lambertCapSecondDerivPoly w.1 t =
        Polynomial.C t * (Polynomial.X - 1) ^ 2 * q := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun z _ ↦ ?_)
      simp only [mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_add,
        lambertCapSecondDerivPoly_eval, q, ← hweq]; ring
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0; simp [q] at this; nlinarith [ht.1, ht.2]
    have hq_deg : q.natDegree ≤ 2 := by dsimp [q]; compute_degree!
    have hzmin : -1 < lambertZMin w.1 t :=
      (neg_one_lt_lambertZMin_iff htIoo).mpr (by linarith [ht.1, hweq])
    have hq_m1 : 0 < q.eval (-1) := by simp [q]; nlinarith [ht.1]
    have hq_zmin : q.eval (lambertZMin w.1 t) < 0 := by
      have hzm : lambertZMin w.1 t = 2 * t ^ 2 - 1 := by
        have hrn : lambertCapRadius w.1 = Real.sqrt (1 - t ^ 2) := by
          rw [← Real.sqrt_sq hr.le, lambertCapRadius_sq w, ← hweq]
        rw [lambertZMin_def, ← hweq, hrn, Real.mul_self_sqrt h1mt.le]; ring
      rw [hzm]; simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]; nlinarith [sq_pos_of_pos ht.1, h1mt]
    obtain ⟨a, ha, ha_rt⟩ := ivt_isRoot_Ioo hzmin (Or.inr ⟨hq_m1, hq_zmin⟩)
    have hsub : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
        (lambertCapSecondDerivPoly w.1 t).IsRoot z} =
        {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) | q.IsRoot z} := by
      ext z; simp only [mem_ofPred_eq, Polynomial.IsRoot, hfac, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, mul_eq_zero]
      refine and_congr_right fun hz ↦ ⟨fun h ↦ ?_, fun h ↦ Or.inr h⟩
      rcases h with (ht0 | h1) | hq
      · exact absurd ht0 ht.1.ne'
      · have hz1 := hz.2.trans_le (lambertZMax_le_one w (Ioo_subset_Icc_self htIoo))
        exact absurd (eq_zero_of_pow_eq_zero h1) (sub_ne_zero.mpr hz1.ne)
      · exact hq
    rw [hsub]
    exact ncard_filter_isRoot_Ioo_le hq_ne hq_deg (S := {a}) fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx; exact ⟨ha_rt, fun h ↦ absurd h.1 ha.2.not_gt⟩
  · have hzmin : -1 < lambertZMin w.1 t :=
      (neg_one_lt_lambertZMin_iff htIoo).mpr (by linarith [ht.1])
    have hzmax : lambertZMax w.1 t < 1 := (lambertZMax_lt_one_iff htIoo).mpr (by linarith)
    have h1mzmin : 0 < 1 - lambertZMin w.1 t ^ 2 := by nlinarith [hzmin, hzlt, hzmax]
    have h1mzmax : 0 < 1 - lambertZMax w.1 t ^ 2 := by nlinarith [hzmin, hzlt, hzmax]
    obtain ⟨hm1, hp1, hpmin, hpmax⟩ := poly_eval_endpoints_of_pos_t ht
    have hPm1 : 0 < (lambertCapSecondDerivPoly w.1 t).eval (-1) := by
      rw [hm1]
      have : 0 < t + w.1 2 := by linarith [ht.1]
      positivity
    have hPmin : (lambertCapSecondDerivPoly w.1 t).eval (lambertZMin w.1 t) < 0 := by
      rw [hpmin]; nlinarith [mul_pos h1mzmin (mul_pos hr h1mt), mul_pos ht.1 hr,
        mul_pos (by linarith [ht.1] : 0 < w.1 2) hs_pos]
    have hdiff : (t * lambertCapRadius w.1) ^ 2 < (w.1 2 * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1mt.le, lambertCapRadius_sq w]
      nlinarith [ht.1, hwlt]
    have hPmax : 0 < (lambertCapSecondDerivPoly w.1 t).eval (lambertZMax w.1 t) := by
      rw [hpmax]
      have hpos : 0 < w.1 2 * Real.sqrt (1 - t ^ 2) - t * lambertCapRadius w.1 := by
        nlinarith [mul_pos (by linarith [ht.1] : 0 < w.1 2) hs_pos, mul_pos ht.1 hr]
      exact mul_pos (mul_pos (mul_pos h1mzmax hr) h1mt) hpos
    have hPp1 : (lambertCapSecondDerivPoly w.1 t).eval 1 < 0 := by
      rw [hp1]
      have hneg : t - w.1 2 < 0 := by linarith
      have hsq : 0 < (t - w.1 2) ^ 2 := sq_pos_of_neg hneg
      nlinarith
    obtain ⟨M, hM1, hPM⟩ := poly_pos_at_large (w := w.1) ht.1
    obtain ⟨a, ha, ha_rt⟩ := ivt_isRoot_Ioo hzmin (Or.inr ⟨hPm1, hPmin⟩)
    obtain ⟨b, hb, hb_rt⟩ := ivt_isRoot_Ioo hzmax (Or.inr ⟨hPmax, hPp1⟩)
    obtain ⟨c, hc, hc_rt⟩ := ivt_isRoot_Ioo hM1 (Or.inl ⟨hPp1, hPM⟩)
    have hab : a ≠ b := (ha.2.trans hzlt |>.trans hb.1).ne
    have hbc : b ≠ c := (hb.2.trans hc.1).ne
    have hac : a ≠ c := (ha.2.trans hzlt |>.trans hb.1 |>.trans (hb.2.trans hc.1)).ne
    have hres := ncard_filter_isRoot_Ioo_le hp_ne (d := 4) (a := lambertZMin w.1 t)
      (b := lambertZMax w.1 t) hdeg (S := {a, b, c}) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨ha_rt, fun h ↦ absurd h.1 ha.2.not_gt⟩
        · exact ⟨hb_rt, fun h ↦ absurd h.2 hb.1.not_gt⟩
        · exact ⟨hc_rt, fun h ↦ absurd (h.2.trans hzmax) hc.1.not_gt⟩
    have hcard : ({a, b, c} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
    rwa [hcard] at hres

private lemma roots_Ioo_le_one_of_pos_t {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : t ≤ |w.1 2|) :
    {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 1 := by
  rcases le_or_gt 0 (w.1 2) with hw0 | hw0
  · exact roots_Ioo_le_one_of_pos_t_nonneg_w2 hr ht (by rwa [abs_of_nonneg hw0] at hw)
  · have hwt : t ≤ (flipThirdSphere w).1 2 := by
      change t ≤ -w.1 2; rwa [abs_of_neg hw0] at hw
    have hr' : 0 < lambertCapRadius (flipThirdSphere w).1 := by
      rwa [(flipThird_props w t 0).1]
    have hle := roots_Ioo_le_one_of_pos_t_nonneg_w2 hr' ht hwt
    have himg : Neg.neg '' {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
          (lambertCapSecondDerivPoly w.1 t).IsRoot z} =
        {z ∈ Ioo (lambertZMin (flipThirdSphere w).1 t) (lambertZMax (flipThirdSphere w).1 t) |
          (lambertCapSecondDerivPoly (flipThirdSphere w).1 t).IsRoot z} := by
      ext z; obtain ⟨_, _, hzmin, hzmax, hev⟩ := flipThird_props w t (-z)
      rw [neg_neg] at hev
      simp only [mem_image, mem_ofPred_eq, Polynomial.IsRoot, hzmin, hzmax]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨⟨by linarith [hu1.2], by linarith [hu1.1]⟩,
          by have hev' := (flipThird_props w t u).2.2.2.2; exact hev'.trans hu2⟩
      · rintro ⟨hz, hrt⟩
        refine ⟨-z, ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩, neg_neg z⟩
        rwa [← hev]
    rwa [← himg, Set.ncard_image_of_injective _ neg_injective] at hle

/-- When `|t| ≤ |w₂|` and `(t, w₂) ≠ (0, 0)`, `P(z)` has at most `1` root in `(z_min, z_max)`. -/
theorem lambertCapSecondDerivPoly_ncard_roots_Ioo_le_one
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hw : |t| ≤ |w.1 2|) (hnt : t ≠ 0 ∨ w.1 2 ≠ 0) :
    {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 1 := by
  rcases lt_trichotomy t 0 with htneg | rfl | htpos
  · have hw_neg : ((-w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
        -w.1 := rfl
    have hnw : lambertCapRadius (-w.1) = lambertCapRadius w.1 := by
      simp [lambertCapRadius_def]
    have hzmin : lambertZMin (-w.1) (-t) = lambertZMin w.1 t := by
      simp [lambertZMin_def, hnw]
    have hzmax : lambertZMax (-w.1) (-t) = lambertZMax w.1 t := by
      simp [lambertZMax_def, hnw]
    have hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
          (lambertCapSecondDerivPoly w.1 t).IsRoot z} =
        {z ∈ Ioo (lambertZMin (-w).1 (-t)) (lambertZMax (-w).1 (-t)) |
          (lambertCapSecondDerivPoly (-w).1 (-t)).IsRoot z} := by
      ext z
      simp only [mem_ofPred_eq, hw_neg, hzmin, hzmax, lambertCapSecondDerivPoly_neg,
        Polynomial.IsRoot, Polynomial.eval_neg, neg_eq_zero]
    rw [hroots]
    exact roots_Ioo_le_one_of_pos_t (by simpa [hw_neg, hnw] using hr)
      ⟨neg_pos.mpr htneg, by linarith [ht.1]⟩ (by simpa [abs_of_neg htneg, hw_neg] using hw)
  · have hw2 : w.1 2 ≠ 0 := hnt.resolve_left (not_not.mpr rfl)
    have hsub : {z ∈ Ioo (lambertZMin w.1 0) (lambertZMax w.1 0) |
        (lambertCapSecondDerivPoly w.1 0).IsRoot z} ⊆ ({0} : Set ℝ) := fun z hz ↦ by
      rw [mem_singleton_iff]
      have hz' : z ∈ Ioo (-lambertCapRadius w.1) (lambertCapRadius w.1) := by
        simpa [lambertZMin_def, lambertZMax_def] using hz.1
      have hrt : (lambertCapSecondDerivPoly w.1 0).eval z = 0 := hz.2
      simp only [lambertCapSecondDerivPoly_eval, zero_mul, add_zero] at hrt
      rcases mul_eq_zero.mp (show w.1 2 * z * (3 - 2 * w.1 2 ^ 2 - 3 * z ^ 2) = 0 by linarith)
        with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hw2
      · have hz2 : z ^ 2 < lambertCapRadius w.1 ^ 2 := by
          have : |z| < lambertCapRadius w.1 := abs_lt.mpr hz'
          nlinarith [sq_abs z, abs_nonneg z]
        have hr2 := lambertCapRadius_sq w
        linarith [show 0 < 3 - 2 * w.1 2 ^ 2 - 3 * z ^ 2 by nlinarith [sq_nonneg (w.1 2)]]
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
  · exact roots_Ioo_le_one_of_pos_t hr ⟨htpos, ht.2⟩ (by simpa [abs_of_pos htpos] using hw)

/-- When `|w₂| < |t|`, `P(z)` has at most `2` roots in `(z_min, z_max)`. -/
theorem lambertCapSecondDerivPoly_ncard_roots_Ioo_le_two
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hw : |w.1 2| < |t|) :
    {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 2 := by
  have ht0 : t ≠ 0 := fun h0 ↦ by
    simp only [h0, abs_zero] at hw; linarith [abs_nonneg (w.1 2)]
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hw_neg : ((-w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
        -w.1 := rfl
    have hnw : lambertCapRadius (-w.1) = lambertCapRadius w.1 := by
      simp [lambertCapRadius_def]
    have hzmin : lambertZMin (-w.1) (-t) = lambertZMin w.1 t := by
      simp [lambertZMin_def, hnw]
    have hzmax : lambertZMax (-w.1) (-t) = lambertZMax w.1 t := by
      simp [lambertZMax_def, hnw]
    have hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
          (lambertCapSecondDerivPoly w.1 t).IsRoot z} =
        {z ∈ Ioo (lambertZMin (-w).1 (-t)) (lambertZMax (-w).1 (-t)) |
          (lambertCapSecondDerivPoly (-w).1 (-t)).IsRoot z} := by
      ext z
      simp only [mem_ofPred_eq, hw_neg, hzmin, hzmax, lambertCapSecondDerivPoly_neg,
        Polynomial.IsRoot, Polynomial.eval_neg, neg_eq_zero]
    rw [hroots]
    exact roots_Ioo_le_two_of_pos_t (by simpa [hw_neg, hnw] using hr)
      ⟨neg_pos.mpr htneg, by linarith [ht.1]⟩ (by simpa [abs_of_neg htneg, hw_neg] using hw)
  · exact roots_Ioo_le_two_of_pos_t hr ⟨htpos, ht.2⟩ (by simpa [abs_of_pos htpos] using hw)

private lemma eVariationOn_pair_le {α : Type*} [LinearOrder α] (f₁ f₂ : α → ℝ) (s : Set α) :
    eVariationOn (fun z ↦ WithLp.toLp 2 ![f₁ z, f₂ z]) s ≤
      eVariationOn f₁ s + eVariationOn f₂ s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hstep (i : ℕ) : edist (WithLp.toLp 2 ![f₁ (u (i + 1)), f₂ (u (i + 1))] :
        EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![f₁ (u i), f₂ (u i)]) ≤
      edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i)) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.dist_eq, sq_abs]
    have hsq : (f₁ (u (i + 1)) - f₁ (u i)) ^ 2 + (f₂ (u (i + 1)) - f₂ (u i)) ^ 2 ≤
        (|f₁ (u (i + 1)) - f₁ (u i)| + |f₂ (u (i + 1)) - f₂ (u i)|) ^ 2 := by
      nlinarith [abs_nonneg (f₁ (u (i + 1)) - f₁ (u i)), abs_nonneg (f₂ (u (i + 1)) - f₂ (u i)),
        sq_abs (f₁ (u (i + 1)) - f₁ (u i)), sq_abs (f₂ (u (i + 1)) - f₂ (u i))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  calc ∑ i ∈ Finset.range n, edist (WithLp.toLp 2 ![f₁ (u (i + 1)), f₂ (u (i + 1))] :
          EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![f₁ (u i), f₂ (u i)])
      ≤ ∑ i ∈ Finset.range n,
          (edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i))) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (∑ i ∈ Finset.range n, edist (f₁ (u (i + 1))) (f₁ (u i))) +
          (∑ i ∈ Finset.range n, edist (f₂ (u (i + 1))) (f₂ (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f₁ s + eVariationOn f₂ s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma curveLength_lambertBranch_pm_le {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    curveLength ((Icc (lambertZMin w.1 t) (lambertZMax w.1 t)).domRestrict
      (fun z ↦ WithLp.toLp 2 ![lambertAzimuth w + sgn * lambertCapAngle w.1 t z, (1 - z) / 2])) ≤
      ENNReal.ofReal (3 / 2) := by
  rw [curveLength_domRestrict]
  have h1 : eVariationOn (fun z ↦ lambertAzimuth w + sgn * lambertCapAngle w.1 t z)
      (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : eVariationOn (fun z ↦ lambertAzimuth w + sgn * lambertCapAngle w.1 t z)
        (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) =
        eVariationOn (lambertCapAngle w.1 t) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) := by
      unfold eVariationOn; congr 1 with p; congr 1 with i
      rcases hsgn with rfl | rfl <;>
        simp [edist_dist, Real.dist_eq, abs_sub_comm]
    rw [heq]; exact eVariationOn_lambertCapAngle_le hr ht
  have h2 : eVariationOn (fun z ↦ (1 - z) / 2) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) ≤
      ENNReal.ofReal 1 := by
    have ha : AntitoneOn (fun z ↦ (1 - z) / 2) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :=
      fun _ _ _ _ h ↦ by linarith
    have hzlt := (lambertZMin_lt_lambertZMax hr ht).le
    have hev := ha.neg.eVariationOn_eq (left_mem_Icc.mpr hzlt) (right_mem_Icc.mpr hzlt)
    rw [inter_self, eVariationOn_neg_eq, neg_sub_neg] at hev
    rw [hev]; refine ENNReal.ofReal_le_ofReal ?_
    have hmin := neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)
    have hmax := lambertZMax_le_one w (Ioo_subset_Icc_self ht)
    linarith
  calc eVariationOn (fun z ↦ WithLp.toLp 2 ![lambertAzimuth w + sgn * lambertCapAngle w.1 t z,
          (1 - z) / 2]) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t))
      ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal 1 :=
        (eVariationOn_pair_le _ _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal (3 / 2) := by rw [← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num

theorem curveLength_lambertBranchPlus_le {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    curveLength ((Icc (lambertZMin w.1 t) (lambertZMax w.1 t)).domRestrict
      (lambertBranchPlus w t)) ≤ ENNReal.ofReal (3 / 2) := by
  have heq : lambertBranchPlus w t = fun z ↦
      WithLp.toLp 2 ![lambertAzimuth w + 1 * lambertCapAngle w.1 t z, (1 - z) / 2] := by
    ext z i; fin_cases i <;> simp [lambertBranchPlus_def]
  rw [heq]; exact curveLength_lambertBranch_pm_le hr ht 1 (Or.inl rfl)

theorem curveLength_lambertBranchMinus_le {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    curveLength ((Icc (lambertZMin w.1 t) (lambertZMax w.1 t)).domRestrict
      (lambertBranchMinus w t)) ≤ ENNReal.ofReal (3 / 2) := by
  have heq : lambertBranchMinus w t = fun z ↦
      WithLp.toLp 2 ![lambertAzimuth w + (-1) * lambertCapAngle w.1 t z, (1 - z) / 2] := by
    ext z i; fin_cases i <;> simp [lambertBranchMinus_def, sub_eq_add_neg]
  rw [heq]; exact curveLength_lambertBranch_pm_le hr ht (-1) (Or.inr rfl)

/-- **Combined branch length bound `C_L^𝟙 ≤ 3`**. -/
theorem curveLength_lambertBranches_add_le {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    curveLength ((Icc (lambertZMin w.1 t) (lambertZMax w.1 t)).domRestrict
        (lambertBranchPlus w t)) +
      curveLength ((Icc (lambertZMin w.1 t) (lambertZMax w.1 t)).domRestrict
        (lambertBranchMinus w t)) ≤ ENNReal.ofReal 3 := by
  calc _ ≤ ENNReal.ofReal (3 / 2) + ENNReal.ofReal (3 / 2) :=
        add_le_add (curveLength_lambertBranchPlus_le hr ht)
          (curveLength_lambertBranchMinus_le hr ht)
    _ = ENNReal.ofReal 3 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

@[simp]
theorem curveLength_lambertHorizontalBranch (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    curveLength ((Icc (0 : ℝ) 1).domRestrict (lambertHorizontalBranch w t)) = 1 := by
  rw [curveLength_domRestrict]
  have heq : eVariationOn (lambertHorizontalBranch w t) (Icc (0 : ℝ) 1) =
      eVariationOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := by
    unfold eVariationOn; congr 1 with p; congr 1 with i
    simp only [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      lambertHorizontalBranch_apply_zero, lambertHorizontalBranch_apply_one, sub_self,
      Real.dist_eq, id_eq, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (abs_nonneg _)]
  rw [heq, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one]

private noncomputable def wrapLambertX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Int.fract (p 0), p 1]

private lemma euclideanHausdorffMeasure_wrapLambertX_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hSm : MeasurableSet S) (hS : ∀ p ∈ S, p 0 ∈ Ico (-1 : ℝ) 2) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (wrapLambertX '' S) ≤
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) S := by
  let A := S ∩ {p : EuclideanSpace ℝ (Fin 2) | p 0 < 0}
  let B := S ∩ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 < 1}
  let C := S ∩ {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0}
  let ePos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let eNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hcov : wrapLambertX '' S ⊆ ((· + ePos) '' A) ∪ B ∪ ((· + eNeg) '' C) := by
    rintro - ⟨p, hp, rfl⟩
    have hp0 := hS p hp
    rcases lt_or_ge (p 0) 0 with hlt | hge
    · refine Or.inl (Or.inl ⟨p, ⟨hp, hlt⟩, ?_⟩)
      have hfl : ⌊p 0⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hp0.1, hlt⟩)
      ext i; fin_cases i <;> simp [wrapLambertX, ePos, Int.fract, hfl]
    · rcases lt_or_ge (p 0) 1 with hlt1 | hge1
      · refine Or.inl (Or.inr ?_)
        have hfl : ⌊p 0⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hge, hlt1⟩)
        have hwrap : wrapLambertX p = p := by
          ext i; fin_cases i <;> simp [wrapLambertX, Int.fract, hfl]
        rw [hwrap]; exact ⟨hp, hge, hlt1⟩
      · refine Or.inr ⟨p, ⟨hp, hge1⟩, ?_⟩
        have hfl : ⌊p 0⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hge1, hp0.2⟩)
        ext i; fin_cases i
        · simp [wrapLambertX, eNeg, Int.fract, hfl]; ring
        · simp [wrapLambertX, eNeg]
  have h0m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hAm : MeasurableSet A := hSm.inter (measurableSet_lt h0m measurable_const)
  have hBm : MeasurableSet B := hSm.inter ((measurableSet_le measurable_const h0m).inter
    (measurableSet_lt h0m measurable_const))
  have hCm : MeasurableSet C := hSm.inter (measurableSet_le measurable_const h0m)
  have hS_eq : S = A ∪ B ∪ C := by
    ext p; simp only [A, B, C, mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
    · intro hp; rcases lt_or_ge (p 0) 0 with h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · rcases lt_or_ge (p 0) 1 with h1 | h1
        · exact Or.inl (Or.inr ⟨hp, h, h1⟩)
        · exact Or.inr ⟨hp, h1⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdAB : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ not_le_of_gt hA.2 hB.2.1
  have hdABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun x hAB hC ↦ by
    have hC2 : (1 : ℝ) ≤ x 0 := hC.2
    rcases hAB with hA | hB
    · have hA2 : x 0 < 0 := hA.2; linarith
    · exact not_le_of_gt hB.2.2 hC2
  have hiso1 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) ((· + ePos) '' A) = μHE[1] A := by
    simp_rw [Measure.euclideanHausdorffMeasure_one]
    exact (isometry_add_right ePos).hausdorffMeasure_image (Or.inl zero_le_one) A
  have hiso2 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) ((· + eNeg) '' C) = μHE[1] C := by
    simp_rw [Measure.euclideanHausdorffMeasure_one]
    exact (isometry_add_right eNeg).hausdorffMeasure_image (Or.inl zero_le_one) C
  calc (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (wrapLambertX '' S)
      ≤ μHE[1] (((· + ePos) '' A) ∪ B ∪ ((· + eNeg) '' C)) := measure_mono hcov
    _ ≤ μHE[1] ((· + ePos) '' A) + μHE[1] B + μHE[1] ((· + eNeg) '' C) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = μHE[1] A + μHE[1] B + μHE[1] C := by rw [hiso1, hiso2]
    _ = μHE[1] (A ∪ B ∪ C) := by rw [measure_union hdABC hCm, measure_union hdAB hBm]
    _ = μHE[1] S := by rw [← hS_eq]

/-- **Sharp spherical cap boundary length bound `C_L^𝟙 ≤ 3`**. -/
theorem euclideanHausdorffMeasure_preimage_sphericalCapBoundary_le_three
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t) ≤ ENNReal.ofReal 3 := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · by_cases hr : lambertCapRadius w.1 = 0
    · rw [preimage_sphericalCapBoundary_of_radius_zero hr ht]
      calc (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (lambertHorizontalBranch w.1 t '' Ico 0 1)
          ≤ μHE[1] (lambertHorizontalBranch w.1 t '' Icc 0 1) :=
            measure_mono (image_mono Ico_subset_Icc_self)
        _ = μH[1] (lambertHorizontalBranch w.1 t '' Icc 0 1) := by
            rw [Measure.euclideanHausdorffMeasure_one]
        _ ≤ eVariationOn (lambertHorizontalBranch w.1 t) (Icc 0 1) :=
            eVariationOn.hausdorffMeasure_image_le _ _
        _ = 1 := by rw [← curveLength_domRestrict, curveLength_lambertHorizontalBranch]
        _ ≤ ENNReal.ofReal 3 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have hrpos : 0 < lambertCapRadius w.1 :=
        lt_of_le_of_ne (lambertCapRadius_nonneg _) (Ne.symm hr)
      have hcov : lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ⊆
          (wrapLambertX '' (lambertBranchPlus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t))) ∪
          (wrapLambertX '' (lambertBranchMinus w t ''
            Icc (lambertZMin w.1 t) (lambertZMax w.1 t))) := by
        intro p hp
        obtain ⟨_, _, hz, hp0 | hp0⟩ :=
          (mem_preimage_sphericalCapBoundary_iff_of_radius_pos hrpos ht).mp hp
        · refine Or.inl ⟨lambertBranchPlus w t (1 - 2 * p 1), ⟨1 - 2 * p 1, hz, rfl⟩, ?_⟩
          ext i; fin_cases i
          · simp [wrapLambertX, hp0]
          · simp [wrapLambertX]
        · refine Or.inr ⟨lambertBranchMinus w t (1 - 2 * p 1), ⟨1 - 2 * p 1, hz, rfl⟩, ?_⟩
          ext i; fin_cases i
          · simp [wrapLambertX, hp0]
          · simp [wrapLambertX]
      have hcont_ψ := continuousOn_lambertCapAngle hrpos ht
      have hcont_p : ContinuousOn (lambertBranchPlus w t)
          (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
        rw [continuousOn_pi]; intro i; fin_cases i
        · exact continuousOn_const.add hcont_ψ
        · exact (continuousOn_const.sub continuousOn_id).div_const 2
      have hcont_m : ContinuousOn (lambertBranchMinus w t)
          (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
        rw [continuousOn_pi]; intro i; fin_cases i
        · exact continuousOn_const.sub hcont_ψ
        · exact (continuousOn_const.sub continuousOn_id).div_const 2
      have hSp_meas : MeasurableSet (lambertBranchPlus w t ''
          Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :=
        (isCompact_Icc.image_of_continuousOn hcont_p).measurableSet
      have hSm_meas : MeasurableSet (lambertBranchMinus w t ''
          Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :=
        (isCompact_Icc.image_of_continuousOn hcont_m).measurableSet
      have hα := lambertAzimuth_mem_Ico w
      have hp_range : ∀ p ∈ lambertBranchPlus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
          p 0 ∈ Ico (-1 : ℝ) 2 := by
        rintro _ ⟨z, _, rfl⟩
        have hψ := lambertCapAngle_mem_Icc w.1 t z
        rw [lambertBranchPlus_apply_zero]
        exact ⟨by linarith [hα.1, hψ.1], by linarith [hα.2, hψ.2]⟩
      have hm_range : ∀ p ∈ lambertBranchMinus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
          p 0 ∈ Ico (-1 : ℝ) 2 := by
        rintro _ ⟨z, _, rfl⟩
        have hψ := lambertCapAngle_mem_Icc w.1 t z
        rw [lambertBranchMinus_apply_zero]
        exact ⟨by linarith [hα.1, hψ.2], by linarith [hα.2, hψ.1]⟩
      have hlen_p : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
          (lambertBranchPlus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) ≤
          ENNReal.ofReal (3 / 2) := by
        rw [Measure.euclideanHausdorffMeasure_one]
        exact (eVariationOn.hausdorffMeasure_image_le _ _).trans <| by
          rw [← curveLength_domRestrict]; exact curveLength_lambertBranchPlus_le hrpos ht
      have hlen_m : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
          (lambertBranchMinus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) ≤
          ENNReal.ofReal (3 / 2) := by
        rw [Measure.euclideanHausdorffMeasure_one]
        exact (eVariationOn.hausdorffMeasure_image_le _ _).trans <| by
          rw [← curveLength_domRestrict]; exact curveLength_lambertBranchMinus_le hrpos ht
      calc (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
            (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t)
          ≤ μHE[1] ((wrapLambertX '' (lambertBranchPlus w t ''
              Icc (lambertZMin w.1 t) (lambertZMax w.1 t))) ∪
            (wrapLambertX '' (lambertBranchMinus w t ''
              Icc (lambertZMin w.1 t) (lambertZMax w.1 t)))) := measure_mono hcov
        _ ≤ μHE[1] (wrapLambertX '' (lambertBranchPlus w t ''
              Icc (lambertZMin w.1 t) (lambertZMax w.1 t))) +
            μHE[1] (wrapLambertX '' (lambertBranchMinus w t ''
              Icc (lambertZMin w.1 t) (lambertZMax w.1 t))) := measure_union_le _ _
        _ ≤ μHE[1] (lambertBranchPlus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) +
            μHE[1] (lambertBranchMinus w t '' Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :=
            add_le_add (euclideanHausdorffMeasure_wrapLambertX_le hSp_meas hp_range)
              (euclideanHausdorffMeasure_wrapLambertX_le hSm_meas hm_range)
        _ ≤ ENNReal.ofReal (3 / 2) + ENNReal.ofReal (3 / 2) := add_le_add hlen_p hlen_m
        _ = ENNReal.ofReal 3 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · have hzero : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t) = 0 := by
      rcases le_or_gt 1 |t| with hge | hlt
      · rcases eq_or_lt_of_le hge with heq | hlt1
        · obtain ⟨x₀, hsub⟩ :=
            preimage_sphericalCapBoundary_subset_singleton_of_abs_eq_one w heq.symm
          have hs : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {x₀} = 0 := by
            rw [Measure.euclideanHausdorffMeasure_one]
            exact (Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2))
              zero_lt_one).measure_singleton x₀
          exact measure_mono_null hsub hs
        · rw [preimage_sphericalCapBoundary_of_one_lt_abs w hlt1, measure_empty]
      · exact absurd (abs_lt.mp hlt) ht
    rw [hzero]; exact zero_le

/-! ### 4. Concrete Witnesses -/

/-- Witness at `(0, 1 / 2)`: `lambertMap (0, 1 / 2) = (1, 0, 0)`. -/
theorem lambertMap_zero_half :
    (lambertMap (WithLp.toLp 2 ![0, 1 / 2]) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![1, 0, 0] := by
  have h1 : (WithLp.toLp 2 ![0, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have hsq : Real.sqrt ((1 / 2 : ℝ) - (1 / 2) ^ 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) - (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [coe_lambertMap_of_mem_Icc h1]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change lambertMapRaw (WithLp.toLp 2 ![0, 1 / 2]) 0 = 1
    rw [lambertMapRaw_apply_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
    norm_num
  · change lambertMapRaw (WithLp.toLp 2 ![0, 1 / 2]) 1 = 0
    rw [lambertMapRaw_apply_one]; simp
  · change lambertMapRaw (WithLp.toLp 2 ![0, 1 / 2]) 2 = 0
    rw [lambertMapRaw_apply_two]; norm_num

/-- Witness at `(1 / 4, 1 / 2)`: `lambertMap (1 / 4, 1 / 2) = (0, 1, 0)`. -/
theorem lambertMap_quarter_half :
    (lambertMap (WithLp.toLp 2 ![1 / 4, 1 / 2]) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![0, 1, 0] := by
  have h1 : (WithLp.toLp 2 ![1 / 4, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have hsq : Real.sqrt ((1 / 2 : ℝ) - (1 / 2) ^ 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) - (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [coe_lambertMap_of_mem_Icc h1]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change lambertMapRaw (WithLp.toLp 2 ![1 / 4, 1 / 2]) 0 = 0
    rw [lambertMapRaw_apply_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  · change lambertMapRaw (WithLp.toLp 2 ![1 / 4, 1 / 2]) 1 = 1
    rw [lambertMapRaw_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  · change lambertMapRaw (WithLp.toLp 2 ![1 / 4, 1 / 2]) 2 = 0
    rw [lambertMapRaw_apply_two]; norm_num

/-- Concrete cap-boundary length witness: the equator `∂C(northPole, 0)` pulls back to the
horizontal midline `[0, 1) × {1 / 2}` of exact `1`-dimensional Hausdorff measure `1 ≤ 3`. -/
theorem euclideanHausdorffMeasure_preimage_sphericalCapBoundary_northPole_zero :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary lambertNorthPole 0) = 1 ∧
      curveLength ((Icc (0 : ℝ) 1).domRestrict
        (lambertHorizontalBranch lambertNorthPole.1 0)) = 1 := by
  refine ⟨?_, curveLength_lambertHorizontalBranch _ _⟩
  have hr : lambertCapRadius lambertNorthPole.1 = 0 := by
    simp [lambertCapRadius_def, lambertNorthPole_def]
  rw [preimage_sphericalCapBoundary_of_radius_zero hr (by norm_num)]
  let γ := lambertHorizontalBranch lambertNorthPole.1 0
  have hcont : ContinuousOn γ (Icc 0 1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact continuousOn_id
    · exact continuousOn_const
  have hinj : InjOn γ (Ioo 0 1) := fun a _ b _ h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simpa [γ] using this
  have hcc : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (γ '' Icc 0 1) = 1 := by
    rw [Measure.euclideanHausdorffMeasure_one, ← hcont.eVariationOn_eq_hausdorffMeasure_image hinj,
      ← curveLength_domRestrict]
    exact curveLength_lambertHorizontalBranch _ _
  have hdiff : γ '' Icc 0 1 \ γ '' Ico 0 1 ⊆ {γ 1} := by
    rintro y ⟨⟨s, hs, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact mem_singleton_iff.mpr rfl
    · exact absurd ⟨s, ⟨hs.1, hlt⟩, rfl⟩ hnot
  have hnull : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (γ '' Icc 0 1 \ γ '' Ico 0 1) = 0 := by
    refine measure_mono_null hdiff ?_
    rw [Measure.euclideanHausdorffMeasure_one]
    exact (Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2))
      zero_lt_one).measure_singleton (γ 1)
  have heq : γ '' Ico 0 1 = γ '' Icc 0 1 \ (γ '' Icc 0 1 \ γ '' Ico 0 1) := by
    ext y; simp only [mem_sdiff]; constructor
    · intro hy; exact ⟨image_mono Ico_subset_Icc_self hy, fun h ↦ h.2 hy⟩
    · rintro ⟨hy, hnot⟩; by_contra hy'; exact hnot ⟨hy, hy'⟩
  rw [heq, measure_sdiff_null hnull, hcc]

/-- Concrete `r > 0` cap-boundary length witness: for `w = (1, 0, 0)` and `t = 0`,
`lambertCapAngle w 0 z = 1 / 4` identically and both branches have length `1`, summing to
`2 ≤ 3`. -/
theorem curveLength_lambertBranches_east_zero :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
    curveLength ((Icc (lambertZMin e₀.1 0) (lambertZMax e₀.1 0)).domRestrict
        (lambertBranchPlus e₀ 0)) +
      curveLength ((Icc (lambertZMin e₀.1 0) (lambertZMax e₀.1 0)).domRestrict
        (lambertBranchMinus e₀ 0)) = 2 := by
  intro e₀
  have hr : lambertCapRadius e₀.1 = 1 := by simp [e₀, lambertCapRadius_def]
  have hw2 : e₀.1 2 = 0 := by simp [e₀]
  have hzmin : lambertZMin e₀.1 0 = -1 := by simp [lambertZMin_def, hr, hw2]
  have hzmax : lambertZMax e₀.1 0 = 1 := by simp [lambertZMax_def, hr, hw2]
  have hψ : ∀ z, lambertCapAngle e₀.1 0 z = 1 / 4 := fun z ↦ by
    simp only [lambertCapAngle_def, lambertCapCos_def, hw2, zero_mul, sub_zero, zero_div,
      Real.arccos_zero]
    field_simp; ring
  have hlen (c : ℝ) : eVariationOn (fun z ↦ WithLp.toLp 2 ![c, (1 - z) / 2] :
      ℝ → EuclideanSpace ℝ (Fin 2)) (Icc (-1 : ℝ) 1) = 1 := by
    have heq : eVariationOn (fun z ↦ WithLp.toLp 2 ![c, (1 - z) / 2] :
          ℝ → EuclideanSpace ℝ (Fin 2)) (Icc (-1 : ℝ) 1) =
        eVariationOn (fun z : ℝ ↦ -((1 - z) / 2)) (Icc (-1 : ℝ) 1) := by
      unfold eVariationOn; congr 1 with p; congr 1 with i
      simp only [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, Real.dist_eq, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq (abs_nonneg _), neg_sub_neg,
        abs_sub_comm]
    have hm : MonotoneOn (fun z : ℝ ↦ -((1 - z) / 2)) (Icc (-1 : ℝ) 1) :=
      fun _ _ _ _ h ↦ by linarith
    rw [heq]
    have hvar := hm.eVariationOn_eq (left_mem_Icc.mpr (by norm_num))
      (right_mem_Icc.mpr (by norm_num))
    rw [inter_self] at hvar; rw [hvar]; norm_num
  rw [hzmin, hzmax, curveLength_domRestrict, curveLength_domRestrict]
  have hp : lambertBranchPlus e₀ 0 =
      fun z ↦ WithLp.toLp 2 ![lambertAzimuth e₀ + 1 / 4, (1 - z) / 2] :=
    funext fun z ↦ by simp [lambertBranchPlus_def, hψ]
  have hm : lambertBranchMinus e₀ 0 =
      fun z ↦ WithLp.toLp 2 ![lambertAzimuth e₀ - 1 / 4, (1 - z) / 2] :=
    funext fun z ↦ by simp [lambertBranchMinus_def, hψ]
  rw [hp, hm, hlen _, hlen _]; norm_num

/-- Concrete witness with `|w₂| < t`: `lambertCapAngle (1, 0, 0) (1 / 2) 0 = 1 / 6 ≤ 1 / 4`. -/
theorem lambertCapAngle_east_half_at_zero :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
    lambertCapAngle e₀.1 (1 / 2) (e₀.1 2 / (1 / 2)) = 1 / 6 := by
  intro e₀
  have hr : lambertCapRadius e₀.1 = 1 := by simp [e₀, lambertCapRadius_def]
  have hw2 : e₀.1 2 = 0 := by simp [e₀]
  simp only [lambertCapAngle_def, lambertCapCos_def, hw2, zero_div, mul_zero, sub_zero,
    one_mul, hr]
  rw [show (1 / 2 : ℝ) / Real.sqrt (1 - 0 ^ 2) = Real.cos (Real.pi / 3) by
    norm_num [Real.cos_pi_div_three], Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  field_simp; ring

end Geometry.Sphere
