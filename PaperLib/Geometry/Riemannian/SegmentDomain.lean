/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

import PaperLib.Geometry.Riemannian.ConjugateIndex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

/-!
# Segment Domain and Cut Locus Measure Zero

On a complete boundaryless smooth Riemannian manifold `(M, g)`, the **segment domain** at `p ∈ M`
is the closed star-shaped set `segmentDomain I p = {v ∈ T_p M | dist p (exp_p v) = ‖v‖}` of tangent
vectors whose radial geodesics `t ↦ exp_p (t • v)` minimize Riemannian distance on `[0, 1]`. Its
topological interior `segmentDomainInterior I p` coincides with `TauCeti.Manifold.cutDomain I M p`,
so `exp_p` restricts to a diffeomorphism on `segmentDomainInterior I p`, while the image of its
frontier `segmentDomainBoundary I p` lies in `TauCeti.Manifold.cutLocus I M p` and has Riemannian
volume zero, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Geometry.Riemannian.segmentDomain`,
  `PaperLib.Geometry.Riemannian.segmentDomainInterior`,
  `PaperLib.Geometry.Riemannian.segmentDomainBoundary`: the closed segment domain, its interior,
  and its topological frontier in `TangentSpace I p`.

## Main results

- `PaperLib.Geometry.Riemannian.mem_segmentDomain_iff`,
  `PaperLib.Geometry.Riemannian.segmentDomainBoundary_eq_diff`: membership and boundary-difference
  characterizations.
- `PaperLib.Geometry.Riemannian.isClosed_segmentDomain`,
  `PaperLib.Geometry.Riemannian.zero_mem_segmentDomain`,
  `PaperLib.Geometry.Riemannian.zero_mem_segmentDomainInterior`,
  `PaperLib.Geometry.Riemannian.segmentDomainInterior_subset_cutDomain`,
  `PaperLib.Geometry.Riemannian.isLocalDiffeomorphAt_riemannianExp_of_mem_cutDomain`,
  `PaperLib.Geometry.Riemannian.segmentDomainInterior_eq_cutDomain`: closedness, non-emptiness of
  the interior, local diffeomorphism on `cutDomain`, and coincidence of `segmentDomainInterior` with
  `TauCeti.Manifold.cutDomain`.
- `PaperLib.Geometry.Riemannian.injOn_riemannianExp_segmentDomainInterior`,
  `PaperLib.Geometry.Riemannian.isLocalDiffeomorphOn_riemannianExp_segmentDomainInterior`,
  `PaperLib.Geometry.Riemannian.isOpen_riemannianExp_image_segmentDomainInterior`,
  `PaperLib.Geometry.Riemannian.riemannianExp_image_segmentDomainBoundary_subset_cutLocus`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_riemannianExp_image_segmentDomainBoundary`:
  injectivity, local diffeomorphism, and open image of `exp_p` on `segmentDomainInterior I p`, and
  Riemannian volume zero of `exp_p '' segmentDomainBoundary I p`.

## References

- P. Petersen, *Riemannian Geometry*, 2nd ed., Graduate Texts in Mathematics **171**, Springer,
  New York, 2006. DOI: `10.1007/978-0-387-29403-2`.
- I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press,
  Cambridge, 2006. DOI: `10.1017/cbo9780511616822`.
- J.-I. Itoh and M. Tanaka, *The dimension of a cut locus on a smooth Riemannian manifold*,
  Tohoku Math. J. (2) **50** (1998), 571–575. DOI: `10.2748/tmj/1178224899`.
- J. Cheeger and D. Gromoll, *The splitting theorem for manifolds of nonnegative Ricci curvature*,
  J. Differential Geom. **6** (1971), 119–128. DOI: `10.4310/jdg/1214430220`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace PaperLib.Geometry.Riemannian

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **segment domain** at `p ∈ M` is the set of tangent vectors `v ∈ T_p M` for which the
radial geodesic `t ↦ exp_p(t • v)` minimizes Riemannian distance on `[0, 1]`. -/
@[expose] def segmentDomain (p : M) : Set (TangentSpace I p) :=
  {v : TangentSpace I p | dist p (riemannianExp I M p v) = ‖v‖}

omit [I.Boundaryless] in
/-- Membership characterization of `segmentDomain`. -/
@[simp, grind =]
theorem mem_segmentDomain_iff {p : M} {v : TangentSpace I p} :
    v ∈ segmentDomain I p ↔ dist p (riemannianExp I M p v) = ‖v‖ := Iff.rfl

/-- The open interior `U_p = interior (segmentDomain I p)` of the segment domain at `p`. -/
@[expose] def segmentDomainInterior (p : M) : Set (TangentSpace I p) :=
  interior (segmentDomain I p)

/-- The topological boundary (frontier) `C_p = frontier (segmentDomain I p)` of the segment
domain at `p`. -/
@[expose] def segmentDomainBoundary (p : M) : Set (TangentSpace I p) :=
  frontier (segmentDomain I p)

end Definitions

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- The segment domain `segmentDomain I p` is closed in `TangentSpace I p`. -/
theorem isClosed_segmentDomain (p : M) : IsClosed (segmentDomain I p) :=
  isClosed_setOf_dist_riemannianExp_eq_norm (expDomain_eq_univ_of_completeSpace (I := I) p)

omit [IsRiemannianManifold I M] [CompleteSpace M] in
/-- The zero vector belongs to `segmentDomain I p`. -/
theorem zero_mem_segmentDomain (p : M) : (0 : TangentSpace I p) ∈ segmentDomain I p := by
  rw [mem_segmentDomain_iff, riemannianExp_zero, dist_self, norm_zero]

/-- `segmentDomainBoundary I p` equals `segmentDomain I p \ segmentDomainInterior I p`. -/
theorem segmentDomainBoundary_eq_diff (p : M) :
    segmentDomainBoundary I p = segmentDomain I p \ segmentDomainInterior I p := by
  rw [segmentDomainBoundary, segmentDomainInterior, frontier,
    (isClosed_segmentDomain p).closure_eq]

omit [CompleteSpace M] in
/-- The origin `0 ∈ T_p M` lies in the open interior `segmentDomainInterior I p`. -/
theorem zero_mem_segmentDomainInterior (p : M) :
    (0 : TangentSpace I p) ∈ segmentDomainInterior I p := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  refine mem_interior.mpr ⟨Metric.ball 0 r, fun v hv ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  rw [mem_segmentDomain_iff]
  exact hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
/-- `segmentDomainInterior I p` is contained in `TauCeti.Manifold.cutDomain I M p`. -/
theorem segmentDomainInterior_subset_cutDomain (p : M) :
    segmentDomainInterior I p ⊆ cutDomain I M p := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · exact zero_mem_cutDomain p
  right
  have hcont : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
  have hnhds : (fun t : ℝ ↦ t • w) ⁻¹' segmentDomainInterior I p ∈ 𝓝 (1 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [segmentDomainInterior] using isOpen_interior.mem_nhds hw)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  set t' : ℝ := 1 + δ / 2
  have ht'1 : 1 < t' := by dsimp [t']; linarith
  have ht'mem : t' ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t' - 1 = δ / 2 by dsimp [t']; ring,
      abs_of_pos (half_pos hδ)]
    linarith
  have ht'seg : t' • w ∈ segmentDomain I p := interior_subset (hball ht'mem)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have ht'pos : 0 < t' := zero_lt_one.trans ht'1
  have hdist : dist p (riemannianExp I M p ((t' * ‖w‖) • (‖w‖⁻¹ • w))) = t' * ‖w‖ := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hwnorm.ne', mul_one]
    have h1 : dist p (riemannianExp I M p (t' • w)) = ‖t' • w‖ := ht'seg
    rwa [norm_smul, Real.norm_of_nonneg ht'pos.le] at h1
  have hle_cut : ENNReal.ofReal (t' * ‖w‖) ≤ cutTime I M p (‖w‖⁻¹ • w) :=
    le_cutTime_of_dist_eq (mul_nonneg ht'pos.le (norm_nonneg w)) hdist
  exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos ht'pos hwnorm)).mpr
    (lt_mul_of_one_lt_left hwnorm ht'1)).trans_le hle_cut

private theorem eq_of_mem_segmentDomain_of_mem_cutDomain {p : M} {w w' : TangentSpace I p}
    (hw : w ∈ segmentDomain I p) (hw' : w' ∈ cutDomain I M p)
    (heq : riemannianExp I M p w = riemannianExp I M p w') : w = w' := by
  have hn : ‖w‖ = ‖w'‖ := by
    have hw_dist : dist p (riemannianExp I M p w) = ‖w‖ := hw
    rw [← hw_dist, ← dist_riemannianExp_eq_norm_of_mem_cutDomain hw', heq]
  rcases eq_or_ne w' 0 with rfl | hw'0
  · rw [norm_zero] at hn; exact norm_eq_zero.mp hn
  rcases hw' with h0 | hlt; · exact absurd h0 hw'0
  obtain ⟨r', hrr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime (norm_nonneg w') hlt
  let r : ℝ := ‖w'‖
  have hr : 0 < r := norm_pos_iff.mpr hw'0
  let v₁ := r⁻¹ • w'
  let v₂ := r⁻¹ • w
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hn, inv_mul_cancel₀ hr.ne']
  have hw'eq : r • v₁ = w' := by simp [v₁, smul_smul, mul_inv_cancel₀ hr.ne']
  have hweq : r • v₂ = w := by simp [v₂, smul_smul, mul_inv_cancel₀ hr.ne']
  have hgeo : ∀ (x : M) (u : TangentSpace I x), geodesicInterval I M x u = univ := fun x u ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  let q : M := riemannianExp I M p w'
  have hγ₁ : maximalGeodesic I M p v₁ r = q := by rw [← riemannianExp_smul, hw'eq]
  have hγ₂ : maximalGeodesic I M p v₂ r = q := by rw [← riemannianExp_smul, hweq, heq]
  let u₁q : TangentSpace I q :=
    hγ₁ ▸ curveVelocityWithin I (maximalGeodesic I M p v₁) (geodesicInterval I M p v₁) r
  let u₂q : TangentSpace I q :=
    hγ₂ ▸ curveVelocityWithin I (maximalGeodesic I M p v₂) (geodesicInterval I M p v₂) r
  have hnc : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁),
      ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := fun {q₁ q₂} hq _ ↦ by subst hq; rfl
  have hnu1 : ‖u₁q‖ = 1 := (hnc hγ₁ _).trans <| by
    simpa [hv₁] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₁)
      (hgeo p v₁ ▸ mem_univ r)
  have hnu2 : ‖u₂q‖ = 1 := (hnc hγ₂ _).trans <| by
    simpa [hv₂] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₂)
      (hgeo p v₂ ▸ mem_univ r)
  have hcast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) (s : ℝ),
      maximalGeodesic I M q₁ u s = maximalGeodesic I M q₂ (hq ▸ u) s := by
    intro q₁ q₂ hq _ _; subst hq; rfl
  have hsame : SameRay ℝ ((-r) • u₂q) (-((r' - r) • u₁q)) := by
    by_contra hnot
    have hlt' := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((-r) • u₂q))
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((r' - r) • u₁q)) hnot
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := -r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := r' - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    rw [add_neg_cancel, maximalGeodesic_zero, hcast hγ₂] at hf2
    rw [add_sub_cancel, ← riemannianExp_smul, hcast hγ₁] at hf1
    rw [riemannianExp_smul, ← hf2, riemannianExp_smul, ← hf1, hmin, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr, Real.norm_of_nonneg (sub_pos.mpr hrr').le,
      hnu1, hnu2, mul_one, mul_one] at hlt'
    linarith
  have hu_eq : u₁q = u₂q := by
    rw [show (-r) • u₂q = r • (-u₂q) by rw [smul_neg, neg_smul],
      show -((r' - r) • u₁q) = (r' - r) • (-u₁q) by rw [smul_neg]] at hsame
    rcases hsame with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
    · have hu2z : u₂q = 0 := neg_eq_zero.mp ((smul_eq_zero_iff_right hr.ne').mp h0)
      rw [hu2z, norm_zero] at hnu2; exact absurd hnu2 zero_ne_one
    · have hu1z : u₁q = 0 :=
        neg_eq_zero.mp ((smul_eq_zero_iff_right (sub_pos.mpr hrr').ne').mp h0)
      rw [hu1z, norm_zero] at hnu1; exact absurd hnu1 zero_ne_one
    · rw [smul_smul, smul_smul] at hce
      have hrr'_pos : 0 < r' - r := sub_pos.mpr hrr'
      have hc : c₁ * r = c₂ * (r' - r) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hr, abs_of_pos hc₂,
          abs_of_pos hrr'_pos, hnu1, hnu2] using congrArg norm hce
      rw [← hc] at hce
      have hneg := congrArg ((c₁ * r)⁻¹ • ·) hce
      simp only [smul_smul, inv_mul_cancel₀ (mul_pos hc₁ hr).ne', one_smul] at hneg
      exact (neg_inj.mp hneg).symm
  have hfun : (fun s : ℝ ↦ riemannianExp I M p (s • v₂)) =
      fun s : ℝ ↦ riemannianExp I M p (s • v₁) := funext fun s ↦ by
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := s - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := s - r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    rw [add_sub_cancel, hcast hγ₁] at hf1
    rw [add_sub_cancel, hcast hγ₂] at hf2
    rw [riemannianExp_smul, riemannianExp_smul, hf2, hf1]
    change maximalGeodesic I M q u₂q (s - r) = maximalGeodesic I M q u₁q (s - r)
    rw [hu_eq]
  rw [← hweq, ← hw'eq, ← curveVelocity_riemannianExp_smul_zero (I := I) p v₂,
    ← curveVelocity_riemannianExp_smul_zero (I := I) p v₁, hfun]

/-- `riemannianExp I M p` is a local diffeomorphism at every point of `cutDomain I M p`. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_mem_cutDomain {p : M} {w : TangentSpace I p}
    (hw : w ∈ cutDomain I M p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact isLocalDiffeomorphAt_riemannianExp_zero p
  rcases hw with h0 | hlt; · exact absurd h0 hw0
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
  have hwu : ‖w‖ • u = w := by simp [u, smul_smul, mul_inv_cancel₀ hwnorm.ne']
  have hconj : ENNReal.ofReal ‖w‖ < firstConjugateTime I M p u :=
    hlt.trans_le (cutTime_le_firstConjugateTime (I := I) (M := M) p hu)
  have hinj := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime
    (I := I) (M := M) (p := p) (v := u) hwnorm
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _) hconj
  rw [hwu] at hinj
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_riemannianExp p)
    (isOpen_expDomain (I := I) p) (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ w)
    ((𝓘(ℝ, TangentSpace I p)).isInteriorPoint_iff.mpr (by simp)) (by simp) hinj
    ((TauCeti.finrank_tangentSpace (I := I) p).trans
      (TauCeti.finrank_tangentSpace (I := I) (riemannianExp I M p w)).symm)

/-- On a complete boundaryless smooth Riemannian manifold, the interior `segmentDomainInterior I p`
of the segment domain coincides with `TauCeti.Manifold.cutDomain I M p`. -/
theorem segmentDomainInterior_eq_cutDomain (p : M) :
    segmentDomainInterior I p = cutDomain I M p := by
  refine Subset.antisymm (segmentDomainInterior_subset_cutDomain p) fun w₀ hw₀ ↦ ?_
  have hloc := isLocalDiffeomorphAt_riemannianExp_of_mem_cutDomain hw₀
  obtain ⟨V, hVnhds, hVinj⟩ := hloc.exists_mem_nhds_injOn
  by_contra hnot
  rw [segmentDomainInterior, mem_interior_iff_mem_nhds] at hnot
  have hseq : ∀ n : ℕ, ∃ w ∈ Metric.ball w₀ (1 / ((n : ℝ) + 1)), w ∉ segmentDomain I p := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hall
    push Not at hall
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds w₀ hpos) hall)
  choose w hw_ball hw_not using hseq
  have hex : ∀ n : ℕ, ∃ z : TangentSpace I p,
      riemannianExp I M p z = riemannianExp I M p (w n) ∧
        ‖z‖ = dist p (riemannianExp I M p (w n)) :=
    fun n ↦ exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) p) (riemannianExp I M p (w n))
  choose z hz_exp hz_norm using hex
  have hz_mem_seg : ∀ n : ℕ, z n ∈ segmentDomain I p := fun n ↦ by
    rw [mem_segmentDomain_iff, hz_exp, hz_norm]
  have hz_bdd : ∀ n : ℕ, z n ∈ Metric.closedBall w₀ (2 * ‖w₀‖ + 1) := fun n ↦ by
    have hwn : dist (w n) w₀ < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hw_ball n)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hzn_le : ‖z n‖ ≤ ‖w n‖ := by
      rw [hz_norm]
      exact dist_riemannianExp_le p (w n)
    have hwn_le : ‖w n‖ ≤ ‖w₀‖ + 1 := by
      have htri : ‖w n‖ ≤ ‖w₀‖ + ‖w n - w₀‖ := norm_le_insert' (w n) w₀
      rw [← dist_eq_norm] at htri
      linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z n - w₀‖ ≤ ‖z n‖ + ‖w₀‖ := norm_sub_le _ _
      _ ≤ 2 * ‖w₀‖ + 1 := by linarith
  obtain ⟨z₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall w₀ (2 * ‖w₀‖ + 1)).tendsto_subseq hz_bdd
  have hw_lim : Tendsto w atTop (𝓝 w₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hN' : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      have := (div_lt_iff₀ hε).mp hN'
      linarith
    exact (Metric.mem_ball.mp (hw_ball n)).trans hlt
  have hw_sub_lim : Tendsto (w ∘ φ) atTop (𝓝 w₀) := hw_lim.comp hφ_mono.tendsto_atTop
  have hexp_cont : Continuous (riemannianExp I M p) := by
    rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
    exact (contMDiffOn_riemannianExp p).continuousOn
  have hz₀_seg : z₀ ∈ segmentDomain I p :=
    (isClosed_segmentDomain p).mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hz_mem_seg (φ n))
  have hz₀_exp : riemannianExp I M p z₀ = riemannianExp I M p w₀ :=
    tendsto_nhds_unique (hexp_cont.continuousAt.tendsto.comp hφ_lim)
      ((hexp_cont.continuousAt.tendsto.comp hw_sub_lim).congr fun n ↦ (hz_exp (φ n)).symm)
  have hz₀_eq : z₀ = w₀ := eq_of_mem_segmentDomain_of_mem_cutDomain hz₀_seg hw₀ hz₀_exp
  rw [hz₀_eq] at hφ_lim
  have hev_z : ∀ᶠ n in atTop, z (φ n) ∈ V := hφ_lim.eventually hVnhds
  have hev_w : ∀ᶠ n in atTop, w (φ n) ∈ V := hw_sub_lim.eventually hVnhds
  obtain ⟨n, hznV, hwnV⟩ := (hev_z.and hev_w).exists
  have heq_zw : z (φ n) = w (φ n) := hVinj hznV hwnV (hz_exp (φ n))
  exact hw_not (φ n) (heq_zw ▸ hz_mem_seg (φ n))

/-- `riemannianExp I M p` is injective on `segmentDomainInterior I p`. -/
theorem injOn_riemannianExp_segmentDomainInterior (p : M) :
    InjOn (riemannianExp I M p) (segmentDomainInterior I p) := by
  rw [segmentDomainInterior_eq_cutDomain]
  exact injOn_riemannianExp_cutDomain p

/-- `riemannianExp I M p` is a local diffeomorphism on `segmentDomainInterior I p`. -/
theorem isLocalDiffeomorphOn_riemannianExp_segmentDomainInterior (p : M) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (segmentDomainInterior I p) := fun x ↦
  isLocalDiffeomorphAt_riemannianExp_of_mem_cutDomain
    (segmentDomainInterior_subset_cutDomain p x.2)

/-- The image `riemannianExp I M p '' segmentDomainInterior I p` is open in `M`. -/
theorem isOpen_riemannianExp_image_segmentDomainInterior (p : M) :
    IsOpen (riemannianExp I M p '' segmentDomainInterior I p) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  have hloc := isLocalDiffeomorphOn_riemannianExp_segmentDomainInterior p ⟨v, hv⟩
  let W := segmentDomainInterior I p ∩ hloc.localInverse.target
  have hWopen : IsOpen W := isOpen_interior.inter hloc.localInverse.open_target
  have hvW : v ∈ W := ⟨hv, hloc.localInverse_mem_target⟩
  have hsub : hloc.localInverse ⁻¹' W ∩ hloc.localInverse.source ⊆
      riemannianExp I M p '' segmentDomainInterior I p := by
    rintro y ⟨hyW, hysrc⟩
    refine ⟨hloc.localInverse y, hyW.1, ?_⟩
    exact hloc.localInverse_right_inv hysrc
  have hsrc : riemannianExp I M p v ∈ hloc.localInverse.source := hloc.localInverse_mem_source
  have hcontAt : ContinuousAt hloc.localInverse (riemannianExp I M p v) :=
    hloc.localInverse.toOpenPartialHomeomorph.continuousAt hsrc
  have hmemW : hloc.localInverse (riemannianExp I M p v) ∈ W := by
    rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
    exact hvW
  refine Filter.mem_of_superset
    (Filter.inter_mem (hcontAt.preimage_mem_nhds (hWopen.mem_nhds hmemW))
      (hloc.localInverse.open_source.mem_nhds hsrc)) ?_
  intro y hy
  exact hsub hy

/-- The image of the segment-domain boundary `segmentDomainBoundary I p` under `riemannianExp I M p`
lies inside `TauCeti.Manifold.cutLocus I M p`. -/
theorem riemannianExp_image_segmentDomainBoundary_subset_cutLocus (p : M) :
    riemannianExp I M p '' segmentDomainBoundary I p ⊆ cutLocus I M p := by
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', heq⟩
  rw [segmentDomainBoundary_eq_diff, segmentDomainInterior_eq_cutDomain] at hw
  exact hw.2 ((eq_of_mem_segmentDomain_of_mem_cutDomain hw.1 hw' heq.symm).symm ▸ hw')

/-- The image `riemannianExp I M p '' segmentDomainBoundary I p` has measure zero with respect to
the Riemannian volume measure `TauCeti.riemannianVolume I M`. -/
theorem riemannianVolume_riemannianExp_image_segmentDomainBoundary
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) :
    TauCeti.riemannianVolume I M (riemannianExp I M p '' segmentDomainBoundary I p) = 0 :=
  measure_mono_null (riemannianExp_image_segmentDomainBoundary_subset_cutLocus p)
    (riemannianVolume_cutLocus_eq_zero p)

end Properties

end PaperLib.Geometry.Riemannian
