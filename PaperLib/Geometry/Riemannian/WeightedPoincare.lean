/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WeightedBishopGromov.VolumeComparison

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Local Weighted `(1, 1)`-Poincaré Inequality on Geodesic Balls

Proves a local weighted `(1, 1)`-Poincaré inequality on geodesic balls $B(x, r)$ of complete
boundaryless smooth Riemannian manifolds $(M, g)$ of dimension $n \ge 2$ satisfying the synthetic
Bakry–Émery Ricci curvature lower bound $\mathrm{Ric}_h^{N-n} \ge -\kappa g$ ($\kappa \ge 0$,
$N \ge n$, with $\nabla h \equiv 0$ when $N = n$) with respect to the weighted volume measure
$d\mu_h = e^{-h}\,dV_g$.

The proof avoids Liouville geodesic-flow machinery by combining symmetric uniqueness of minimizing
geodesics off the cut locus with a measurable symmetric metric midpoint selection, the fundamental
theorem of calculus on both halves of the geodesic segment (each staying inside $B(x, 2r)$),
Qian's weighted radial area comparison, Tonelli's theorem, and weighted Bishop–Gromov doubling.

## Main declarations

- `TauCeti.Manifold.symmetric_geodesic_of_mem_cutDomain`,
  `TauCeti.Manifold.midpoint_eq_riemannianExp_half_of_mem_cutDomain`: symmetric uniqueness of
  minimizing geodesics and characterization of metric midpoints before the cut locus.
- `TauCeti.Manifold.weightedPoincareConst`, `TauCeti.Manifold.weightedPoincareConst_def`,
  `TauCeti.Manifold.weightedPoincareConst_pos`,
  `TauCeti.Manifold.weightedPoincareConst_zero_right`,
  `TauCeti.Manifold.weightedPoincareConst_mono_right`: dimensionless Poincaré constant
  $4^N \exp(2\sqrt{(N - 1) t})$.
- `TauCeti.Manifold.weightedVolumeMeasure_lintegral_abs_sub_le`: double `lintegral` oscillation
  bound on $B(x, r) \times B(x, r)$ by the gradient integral on $B(x, 2r)$.
- `TauCeti.Manifold.weightedVolumeMeasure_setAverage_abs_sub_setAverage_le_of_contMDiffOn`,
  `TauCeti.Manifold.weightedVolumeMeasure_setAverage_abs_sub_setAverage_le`,
  `TauCeti.Manifold.weightedVolumeMeasure_setAverage_abs_sub_setAverage_comp_le_of_contMDiffOn`,
  `TauCeti.Manifold.weightedVolumeMeasure_setAverage_abs_sub_setAverage_comp_le`: local weighted
  `(1, 1)`-Poincaré inequality on geodesic balls and its monotone $C^1$ composition corollaries.
- `TauCeti.Manifold.exists_weightedPoincare_witness_euclideanSpace`: `[Nontrivial]` non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` with $h = 0$, $\kappa = 0$, $N = 2$.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Symmetric uniqueness of minimizing geodesics and midpoints -/

section SymmetricGeodesic

private theorem norm_cast_tangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := by subst hq; rfl

private theorem maximalGeodesic_cast_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) (s : ℝ) :
    maximalGeodesic I M q₁ u s = maximalGeodesic I M q₂ (hq ▸ u) s := by subst hq; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem unit_eq_of_sameRay_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : SameRay ℝ (a • u) (b • v)) : u = v := by
  rcases hs with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
  · exfalso; rw [(smul_eq_zero_iff_right ha.ne').mp h0, norm_zero] at hu; exact zero_ne_one hu
  · exfalso; rw [(smul_eq_zero_iff_right hb.ne').mp h0, norm_zero] at hv; exact zero_ne_one hv
  · rw [smul_smul, smul_smul] at hce
    have hc : c₁ * a = c₂ * b := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos ha, abs_of_pos hc₂,
        abs_of_pos hb, hu, hv] using congrArg norm hce
    rw [← hc] at hce
    have hinv := congrArg ((c₁ * a)⁻¹ • ·) hce
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_pos hc₁ ha).ne', one_smul, one_smul] at hinv
    exact hinv

/-- **Symmetric uniqueness of minimizing geodesics before the cut locus**: if
`w₁ ∈ cutDomain I M p₁` is nonzero, `p₂ = exp_{p₁}(w₁)`, and `w₂ ∈ T_{p₂} M` satisfies
`exp_{p₂}(w₂) = p₁` with `dist p₂ p₁ = ‖w₂‖`, then the unit-speed geodesic from `p₂` in
direction `‖w₂‖⁻¹ • w₂` is the exact time-reversal of the unit-speed geodesic from `p₁` in
direction `‖w₁‖⁻¹ • w₁`. -/
theorem symmetric_geodesic_of_mem_cutDomain {p₁ p₂ : M} {w₁ : TangentSpace I p₁}
    (hw₁ : w₁ ∈ cutDomain I M p₁) (hw₁0 : w₁ ≠ 0) (hp₂ : riemannianExp I M p₁ w₁ = p₂)
    {w₂ : TangentSpace I p₂} (hp₁ : riemannianExp I M p₂ w₂ = p₁) (hw₂_dist : dist p₂ p₁ = ‖w₂‖)
    (t : ℝ) :
    riemannianExp I M p₂ (t • (‖w₂‖⁻¹ • w₂)) =
      riemannianExp I M p₁ ((‖w₁‖ - t) • (‖w₁‖⁻¹ • w₁)) := by
  let d : ℝ := ‖w₁‖
  have hd : 0 < d := norm_pos_iff.mpr hw₁0
  have hd_eq : dist p₁ p₂ = d := by rw [← hp₂, dist_riemannianExp_eq_norm_of_mem_cutDomain hw₁]
  have hw₂_norm : ‖w₂‖ = d := by rw [← hw₂_dist, dist_comm, hd_eq]
  let v₁ : TangentSpace I p₁ := d⁻¹ • w₁
  let v₂ : TangentSpace I p₂ := d⁻¹ • w₂
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hw₂_norm, inv_mul_cancel₀ hd.ne']
  have hlt : ENNReal.ofReal d < cutTime I M p₁ v₁ := hw₁.elim (fun h ↦ absurd h hw₁0) id
  obtain ⟨r', hdr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime hd.le hlt
  have hgeo : ∀ (x : M) (u : TangentSpace I x), geodesicInterval I M x u = univ := fun x u ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hγ₁ : maximalGeodesic I M p₁ v₁ d = p₂ := by
    rw [← riemannianExp_smul]; simp only [v₁, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, hp₂]
  let u₁ : TangentSpace I p₂ :=
    hγ₁ ▸ curveVelocityWithin I (maximalGeodesic I M p₁ v₁) (geodesicInterval I M p₁ v₁) d
  have hnu₁ : ‖u₁‖ = 1 := (norm_cast_tangentSpace hγ₁ _).trans <| by
    simpa [hv₁] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p₁) (v := v₁)
      (hgeo p₁ v₁ ▸ mem_univ d)
  have hsame : SameRay ℝ w₂ (-((r' - d) • u₁)) := by
    by_contra hnot
    have hlt' := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) p₂ ▸ mem_univ w₂)
      (expDomain_eq_univ_of_completeSpace (I := I) p₂ ▸ mem_univ ((r' - d) • u₁)) hnot
    have hf1 := maximalGeodesic_add (I := I) (p := p₁) (v := v₁) (t := d) (s := r' - d)
      (hgeo p₁ v₁ ▸ mem_univ _) (hgeo p₁ v₁ ▸ mem_univ _)
    rw [add_sub_cancel, ← riemannianExp_smul, maximalGeodesic_cast_eq hγ₁] at hf1
    rw [hp₁, riemannianExp_smul, ← hf1, hmin, hw₂_norm, norm_smul,
      Real.norm_of_nonneg (sub_pos.mpr hdr').le, hnu₁, mul_one] at hlt'
    linarith
  have hv₂_eq : v₂ = -u₁ := unit_eq_of_sameRay_smul hd (sub_pos.mpr hdr') hv₂
    (by simpa using hnu₁) (by simpa [v₂, smul_smul, mul_inv_cancel₀ hd.ne', smul_neg] using hsame)
  have hadd := maximalGeodesic_add (I := I) (p := p₁) (v := v₁) (t := d) (s := -t)
    (hgeo p₁ v₁ ▸ mem_univ _) (hgeo p₁ v₁ ▸ mem_univ _)
  rw [maximalGeodesic_cast_eq hγ₁, ← sub_eq_add_neg] at hadd
  calc riemannianExp I M p₂ (t • (‖w₂‖⁻¹ • w₂))
      = maximalGeodesic I M p₂ v₂ t := by rw [hw₂_norm, riemannianExp_smul]
    _ = maximalGeodesic I M p₂ ((-1 : ℝ) • u₁) t := by rw [hv₂_eq, neg_one_smul]
    _ = maximalGeodesic I M p₂ u₁ (-t) := by
          rw [maximalGeodesic_smul (hgeo p₂ ((-1 : ℝ) • u₁) ▸ mem_univ _), neg_one_mul]
    _ = maximalGeodesic I M p₁ v₁ (d - t) := hadd.symm
    _ = riemannianExp I M p₁ ((‖w₁‖ - t) • (‖w₁‖⁻¹ • w₁)) := by rw [← riemannianExp_smul]

/-- **Uniqueness of metric midpoints before the cut locus**: if `w₁ ∈ cutDomain I M p₁`,
`p₂ = exp_{p₁}(w₁)`, and `m : M` is a metric midpoint (`dist p₁ m = dist p₁ p₂ / 2` and
`dist m p₂ = dist p₁ p₂ / 2`), then `m = exp_{p₁}((1 / 2) • w₁)`. -/
theorem midpoint_eq_riemannianExp_half_of_mem_cutDomain {p₁ p₂ m : M} {w₁ : TangentSpace I p₁}
    (hw₁ : w₁ ∈ cutDomain I M p₁) (hp₂ : riemannianExp I M p₁ w₁ = p₂)
    (hm₁ : dist p₁ m = dist p₁ p₂ / 2) (hm₂ : dist m p₂ = dist p₁ p₂ / 2) :
    m = riemannianExp I M p₁ ((1 / 2 : ℝ) • w₁) := by
  rcases eq_or_ne w₁ 0 with rfl | hw₁0
  · have hp : p₂ = p₁ := by rw [← hp₂, riemannianExp_zero]
    rw [hp, dist_self, zero_div] at hm₁
    rw [smul_zero, riemannianExp_zero, (dist_eq_zero.mp hm₁).symm]
  let d : ℝ := ‖w₁‖
  have hd : 0 < d := norm_pos_iff.mpr hw₁0
  have hd_eq : dist p₁ p₂ = d := by rw [← hp₂, dist_riemannianExp_eq_norm_of_mem_cutDomain hw₁]
  rw [hd_eq] at hm₁ hm₂
  obtain ⟨u, hu_exp, hu_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) m) p₁
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) m) p₂
  have hun : ‖u‖ = d / 2 := by rw [hu_norm, dist_comm, hm₁]
  have hvn : ‖v‖ = d / 2 := by rw [hv_norm, hm₂]
  have hsame : SameRay ℝ u (-v) := by
    by_contra hnot
    have hlt := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ u)
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ v) hnot
    rw [hu_exp, hv_exp, hd_eq, hun, hvn] at hlt; linarith
  have hd2 : 0 < d / 2 := half_pos hd
  let v₀ : TangentSpace I m := (d / 2)⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd2.le), hvn, inv_mul_cancel₀ hd2.ne']
  have huv : u = -v := by
    have hsame' : SameRay ℝ ((d / 2) • ((d / 2)⁻¹ • u)) ((d / 2) • (-v₀)) := by
      rw [smul_smul, mul_inv_cancel₀ hd2.ne', one_smul, smul_neg,
        show (d / 2) • v₀ = v by dsimp only [v₀]; rw [smul_smul, mul_inv_cancel₀ hd2.ne', one_smul]]
      exact hsame
    have h1 := unit_eq_of_sameRay_smul hd2 hd2
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd2.le), hun, inv_mul_cancel₀ hd2.ne'])
      (by simpa using hv₀) hsame'
    have h2 := congrArg ((d / 2) • ·) h1
    dsimp only [v₀] at h2
    rw [smul_smul, mul_inv_cancel₀ hd2.ne', one_smul, smul_neg, smul_smul,
      mul_inv_cancel₀ hd2.ne', one_smul] at h2
    exact h2
  have hgeo : ∀ (x : M) (w : TangentSpace I x), geodesicInterval I M x w = univ := fun x w ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hγd : maximalGeodesic I M m v₀ (d / 2) = p₂ := by
    rw [← riemannianExp_smul]; simp only [v₀, smul_smul, mul_inv_cancel₀ hd2.ne', one_smul, hv_exp]
  let u₂ : TangentSpace I p₂ :=
    hγd ▸ curveVelocityWithin I (maximalGeodesic I M m v₀) (geodesicInterval I M m v₀) (d / 2)
  have hnu₂ : ‖u₂‖ = 1 := (norm_cast_tangentSpace hγd _).trans <| by
    simpa [hv₀] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := m) (v := v₀)
      (hgeo m v₀ ▸ mem_univ (d / 2))
  have hexp_p₂ : ∀ s : ℝ, riemannianExp I M p₂ (s • u₂) =
      maximalGeodesic I M m v₀ (d / 2 + s) := fun s ↦ by
    have ha := maximalGeodesic_add (I := I) (p := m) (v := v₀) (t := d / 2) (s := s)
      (hgeo m v₀ ▸ mem_univ _) (hgeo m v₀ ▸ mem_univ _)
    rw [maximalGeodesic_cast_eq hγd] at ha; rw [riemannianExp_smul, ha]
  have hp₁_eq : riemannianExp I M p₂ ((-d) • u₂) = p₁ := by
    rw [hexp_p₂, show d / 2 + -d = -(d / 2) by ring, ← riemannianExp_smul,
      show -(d / 2) • v₀ = -((d / 2) * (d / 2)⁻¹) • v by simp [v₀, smul_smul],
      mul_inv_cancel₀ hd2.ne', neg_one_smul, ← huv, hu_exp]
  have hnorm_w₂ : ‖(-d) • u₂‖ = d := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, hnu₂, mul_one]
  have hsym := symmetric_geodesic_of_mem_cutDomain hw₁ hw₁0 hp₂ hp₁_eq
    (by rw [dist_comm, hd_eq, hnorm_w₂]) (d / 2)
  have hLHS : riemannianExp I M p₂ ((d / 2) • (‖(-d) • u₂‖⁻¹ • ((-d) • u₂))) = m := by
    rw [hnorm_w₂, smul_smul, smul_smul,
      show (d / 2) * d⁻¹ * -d = -(d / 2) by field_simp [hd.ne'], hexp_p₂,
      show d / 2 + -(d / 2) = 0 by ring, maximalGeodesic_zero]
  rw [hLHS] at hsym; rw [hsym, smul_smul]; congr 2; dsimp only [d]; field_simp [hd.ne']; ring

include I in
private theorem exists_metric_midpoint (p : M × M) :
    ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2 := by
  obtain ⟨w, hw_exp, hw_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p.1) p.2
  refine ⟨riemannianExp I M p.1 ((1 / 2 : ℝ) • w), ?_, ?_⟩
  · have h := dist_riemannianExp_smul_riemannianExp_smul (by rw [hw_exp, hw_norm])
      (left_mem_Icc.2 zero_le_one) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    simpa [abs_of_nonpos (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0), ← hw_norm, div_eq_inv_mul] using h
  · have h := dist_riemannianExp_smul_riemannianExp_smul (by rw [hw_exp, hw_norm])
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1) (right_mem_Icc.2 zero_le_one)
    simpa [hw_exp, abs_of_nonpos (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0), ← hw_norm] using
      h.trans (by ring)

end SymmetricGeodesic

/-! ### 2. Measurable symmetric metric midpoint -/

section MeasurableMidpoint

variable {M : Type*} [MetricSpace M]

private def midBallInter (q : ℕ → M) (L : List ℕ) : Set M :=
  ⋂ i : Fin L.length, Metric.closedBall (q L[i]) ((1 / 2 : ℝ) ^ (i : ℕ))

private def midHasIn (q : ℕ → M) (L : List ℕ) : Set (M × M) :=
  {p : M × M |
    ∃ m ∈ midBallInter q L, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2}

private theorem midHasIn_swap (q : ℕ → M) (L : List ℕ) (p : M × M) :
    p ∈ midHasIn q L ↔ p.swap ∈ midHasIn q L := by
  simp only [midHasIn, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨m, hm, h1, h2⟩ <;> refine ⟨m, hm, ?_, ?_⟩
  · rwa [dist_comm p.2 m, dist_comm p.2 p.1]
  · rwa [dist_comm m p.1, dist_comm p.2 p.1]
  · rwa [dist_comm p.1 m, dist_comm p.1 p.2]
  · rwa [dist_comm m p.2, dist_comm p.1 p.2]

private theorem isClosed_midHasIn [ProperSpace M]
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2)
    (q : ℕ → M) (L : List ℕ) :
    IsClosed (midHasIn q L) := by
  rcases eq_or_ne L.length 0 with h0 | hpos
  · have huniv : midHasIn q L = univ := eq_univ_of_forall fun p ↦
      let ⟨m, h1, h2⟩ := hmid p; ⟨m, by simp [midBallInter, h0], h1, h2⟩
    rw [huniv]; exact isClosed_univ
  have hcomp : IsCompact (midBallInter q L) :=
    (isCompact_closedBall (q L[0]) 1).of_isClosed_subset
      (isClosed_iInter fun _ ↦ isClosed_closedBall)
      fun m hm ↦ by simpa using (mem_iInter.mp hm) ⟨0, Nat.pos_of_ne_zero hpos⟩
  refine isSeqClosed_iff_isClosed.mp fun u p hu_mem hu_tend ↦ ?_
  choose y hy_mem hy1 hy2 using fun n ↦ hu_mem n
  obtain ⟨m, hm_mem, φ, hφ_mono, hm_tend⟩ := hcomp.isSeqCompact hy_mem
  have h1 := continuous_fst.continuousAt.tendsto.comp (hu_tend.comp hφ_mono.tendsto_atTop)
  have h2 := continuous_snd.continuousAt.tendsto.comp (hu_tend.comp hφ_mono.tendsto_atTop)
  exact ⟨m, hm_mem,
    tendsto_nhds_unique (h1.dist hm_tend) ((h1.dist h2).div_const 2 |>.congr'
      (Eventually.of_forall fun n ↦ (hy1 (φ n)).symm)),
    tendsto_nhds_unique (hm_tend.dist h2) ((h1.dist h2).div_const 2 |>.congr'
      (Eventually.of_forall fun n ↦ (hy2 (φ n)).symm))⟩

private def midStep (q : ℕ → M) (L : List ℕ) (p : M × M) : List ℕ := by
  classical
  exact L ++ [if h : ∃ k, p ∈ midHasIn q (L ++ [k]) then Nat.find h else 0]

private def midSeq (q : ℕ → M) : ℕ → M × M → List ℕ
  | 0, _ => []
  | n + 1, p => midStep q (midSeq q n p) p

private theorem midSeq_length (q : ℕ → M) (n : ℕ) (p : M × M) : (midSeq q n p).length = n := by
  induction n with | zero => rfl | succ n ih => simp [midSeq, midStep, ih]

private theorem midSeq_swap (q : ℕ → M) (n : ℕ) (p : M × M) :
    midSeq q n p.swap = midSeq q n p := by
  classical
  have hswap : ∀ L', (if h : ∃ k, p.swap ∈ midHasIn q (L' ++ [k]) then Nat.find h else 0) =
      if h : ∃ k, p ∈ midHasIn q (L' ++ [k]) then Nat.find h else 0 := fun L' ↦ by
    have heq := exists_congr fun k ↦ (midHasIn_swap q (L' ++ [k]) p).symm
    by_cases h₁ : ∃ k, p.swap ∈ midHasIn q (L' ++ [k])
    · have h₂ := heq.mp h₁; simp only [h₁, h₂, ↓reduceDIte]
      exact le_antisymm (Nat.find_le ((midHasIn_swap q _ p).mp (Nat.find_spec h₂)))
        (Nat.find_le ((midHasIn_swap q _ p).mpr (Nat.find_spec h₁)))
    · have h₂ : ¬ ∃ k, p ∈ midHasIn q (L' ++ [k]) := fun h ↦ h₁ (heq.mpr h)
      simp only [h₁, h₂, ↓reduceDIte]
  induction n with | zero => rfl | succ n ih => simp only [midSeq, midStep, ih, hswap]

private theorem mem_midHasIn_midSeq
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2)
    (q : ℕ → M) (hq : DenseRange q) (n : ℕ) (p : M × M) :
    p ∈ midHasIn q (midSeq q n p) := by
  classical
  induction n with
  | zero => obtain ⟨m, hm1, hm2⟩ := hmid p; exact ⟨m, by simp [midBallInter, midSeq], hm1, hm2⟩
  | succ n ih =>
    obtain ⟨m, hm_inter, hm1, hm2⟩ := ih
    obtain ⟨k, hk⟩ :=
      hq.exists_dist_lt m (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (midSeq q n p).length)
    have hex : ∃ k, p ∈ midHasIn q (midSeq q n p ++ [k]) := by
      refine ⟨k, m, mem_iInter.mpr fun i ↦ ?_, hm1, hm2⟩
      rcases lt_or_ge (i : ℕ) (midSeq q n p).length with hi | hi
      · have hidx : (midSeq q n p ++ [k])[i] = (midSeq q n p)[i.1]'hi :=
          List.getElem_append_left hi
        rw [Metric.mem_closedBall, dist_comm, hidx]
        simpa [Metric.mem_closedBall, dist_comm] using mem_iInter.mp hm_inter ⟨i.1, hi⟩
      · have hieq : i.1 = (midSeq q n p).length := by have := i.2; simp at this; omega
        simpa [Metric.mem_closedBall, hieq] using hk.le
    simp only [midSeq, midStep, hex, ↓reduceDIte]
    exact Nat.find_spec hex

private theorem measurableSet_midSeq_eq [ProperSpace M] [MeasurableSpace M] [BorelSpace M]
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2)
    (q : ℕ → M) (n : ℕ) (L : List ℕ) :
    MeasurableSet {p : M × M | midSeq q n p = L} := by
  classical
  induction n generalizing L with
  | zero =>
    by_cases hL : L = []
    · subst hL; simp [midSeq]
    · have hemp : {p : M × M | midSeq q 0 p = L} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp ↦ hL hp.symm
      rw [hemp]; exact MeasurableSet.empty
  | succ n ih =>
    rw [show {p : M × M | midSeq q (n + 1) p = L} =
        ⋃ L₀ : List ℕ, {p : M × M | midSeq q n p = L₀} ∩ {p : M × M | midStep q L₀ p = L} by
      ext p; simp [midSeq]]
    refine MeasurableSet.iUnion fun L₀ ↦ (ih L₀).inter ?_
    rcases eq_or_ne L.length (L₀.length + 1) with hlen | hlen
    · let k := L[L₀.length]'(by omega)
      by_cases hpref : L = L₀ ++ [k]
      · rw [hpref]
        simp only [midStep, List.append_cancel_left_eq, List.cons.injEq, and_true]
        by_cases hk0 : k = 0
        · rw [show {p : M × M |
              (if h : ∃ j, p ∈ midHasIn q (L₀ ++ [j]) then Nat.find h else 0) = k} =
              midHasIn q (L₀ ++ [0]) ∪ (⋃ j : ℕ, midHasIn q (L₀ ++ [j]))ᶜ by
            ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, not_exists, hk0]
            by_cases h : ∃ j, p ∈ midHasIn q (L₀ ++ [j])
            · simp only [h, ↓reduceDIte, Nat.find_eq_zero]
              exact ⟨Or.inl, fun hp ↦ hp.elim id fun hne ↦ by
                obtain ⟨j, hj⟩ := h; exact (hne j hj).elim⟩
            · simp only [h, ↓reduceDIte, true_iff]; exact Or.inr fun j hj ↦ h ⟨j, hj⟩]
          exact (isClosed_midHasIn hmid q _).measurableSet.union
            (MeasurableSet.iUnion fun j ↦ (isClosed_midHasIn hmid q _).measurableSet).compl
        · rw [show {p : M × M |
              (if h : ∃ j, p ∈ midHasIn q (L₀ ++ [j]) then Nat.find h else 0) = k} =
              midHasIn q (L₀ ++ [k]) \ ⋃ j ∈ Finset.range k, midHasIn q (L₀ ++ [j]) by
            ext p
            simp only [mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists]
            by_cases h : ∃ j, p ∈ midHasIn q (L₀ ++ [j])
            · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
            · simp only [h, ↓reduceDIte]
              exact ⟨fun h0 ↦ absurd h0.symm hk0, fun ⟨hm, _⟩ ↦ absurd ⟨k, hm⟩ h⟩]
          exact (isClosed_midHasIn hmid q _).measurableSet.diff (MeasurableSet.iUnion fun j ↦
            MeasurableSet.iUnion fun _ ↦ (isClosed_midHasIn hmid q _).measurableSet)
      · have hemp : {p : M × M | midStep q L₀ p = L} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun p hp ↦ hpref (by
            have h1 := congrArg (·[L₀.length]?) hp
            simp only [midStep, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_singleton,
              List.getElem?_eq_getElem (by omega : L₀.length < L.length)] at h1
            have hk_eq : k = if h : ∃ j, p ∈ midHasIn q (L₀ ++ [j]) then Nat.find h else 0 := by
              simpa using Option.some.inj h1.symm
            rw [← hp, midStep, hk_eq])
        rw [hemp]; exact MeasurableSet.empty
    · have hemp : {p : M × M | midStep q L₀ p = L} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp ↦ hlen (by rw [← hp, midStep]; simp)
      rw [hemp]; exact MeasurableSet.empty

private def approxMid (q : ℕ → M) (n : ℕ) (p : M × M) : M :=
  q ((midSeq q (n + 1) p)[n]'(by rw [midSeq_length]; omega))

private theorem measurable_approxMid [ProperSpace M] [MeasurableSpace M] [BorelSpace M]
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2)
    (q : ℕ → M) (n : ℕ) :
    Measurable (approxMid q n) := by
  intro s _
  rw [show approxMid q n ⁻¹' s = ⋃ L ∈ {L : List ℕ | ∃ h : n < L.length, q (L[n]'h) ∈ s},
      {p : M × M | midSeq q (n + 1) p = L} by
    ext p; simp only [mem_preimage, approxMid, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨midSeq q (n + 1) p, ⟨by rw [midSeq_length]; omega, hp⟩, rfl⟩,
      fun ⟨L, ⟨hL, hqL⟩, hpL⟩ ↦ by simpa [hpL] using hqL⟩]
  exact MeasurableSet.iUnion fun L ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_midSeq_eq hmid q (n + 1) L

private theorem midSeq_prefix_eq (q : ℕ → M) (n N : ℕ) (hnN : n ≤ N) (p : M × M) :
    (midSeq q N p)[n]? = if n < N then (midSeq q (n + 1) p)[n]? else none := by
  induction N with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [midSeq]
  | succ N ih =>
    rcases lt_or_eq_of_le hnN with hlt | rfl
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · have hlen : n < (midSeq q N p).length := by rw [midSeq_length]; exact hlt'
        simp only [hlt, ↓reduceIte, midSeq, midStep, List.getElem?_append_left hlen,
          ih hlt'.le, hlt']
      · simp only [hlt, ↓reduceIte]
    · simp only [Nat.lt_irrefl, ↓reduceIte]; exact List.getElem?_eq_none (by rw [midSeq_length])

private theorem dist_approxMid_le
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2)
    (q : ℕ → M) (hq : DenseRange q) {n N : ℕ} (hnN : n ≤ N) (p : M × M) :
    dist (approxMid q n p) (approxMid q N p) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  obtain ⟨m, hm_inter, _⟩ := mem_midHasIn_midSeq hmid q hq (N + 1) p
  have hN_len : N < (midSeq q (N + 1) p).length := by rw [midSeq_length]; omega
  have hn_len : n < (midSeq q (N + 1) p).length := by rw [midSeq_length]; omega
  have hn_len' : n < (midSeq q (n + 1) p).length := by rw [midSeq_length]; omega
  have hmN : dist m (approxMid q N p) ≤ (1 / 2 : ℝ) ^ N := by
    simpa [Metric.mem_closedBall, dist_comm, approxMid] using mem_iInter.mp hm_inter ⟨N, hN_len⟩
  have hmn : dist m (approxMid q n p) ≤ (1 / 2 : ℝ) ^ n := by
    have h1 := midSeq_prefix_eq q n (N + 1) (by omega) p
    simp only [show n < N + 1 by omega, ↓reduceIte, List.getElem?_eq_getElem hn_len,
      List.getElem?_eq_getElem hn_len'] at h1
    simpa [Metric.mem_closedBall, dist_comm, approxMid, Option.some.inj h1] using
      mem_iInter.mp hm_inter ⟨n, hn_len⟩
  have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN
  calc dist (approxMid q n p) (approxMid q N p)
      ≤ dist (approxMid q n p) m + dist m (approxMid q N p) := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ N := by rw [dist_comm (approxMid q n p) m]; linarith
    _ ≤ 2 * (1 / 2 : ℝ) ^ n := by linarith

private theorem exists_measurable_symmetric_midpoint [CompleteSpace M] [ProperSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hmid : ∀ p : M × M, ∃ m : M, dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2) :
    ∃ mid : M × M → M, Measurable mid ∧ (∀ y₁ y₂, mid (y₁, y₂) = mid (y₂, y₁)) ∧
      (∀ y₁ y₂, dist y₁ (mid (y₁, y₂)) = dist y₁ y₂ / 2 ∧
        dist (mid (y₁, y₂)) y₂ = dist y₁ y₂ / 2) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨Prod.fst, measurable_fst, fun y₁ ↦ (IsEmpty.false y₁).elim,
      fun y₁ ↦ (IsEmpty.false y₁).elim⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq M
  let mid : M × M → M := fun p ↦ limUnder atTop (fun n ↦ approxMid q n p)
  have hconv : ∀ p : M × M, Tendsto (fun n ↦ approxMid q n p) atTop (𝓝 (mid p)) := fun p ↦ by
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (approxMid q m p) (approxMid q n p)
        ≤ dist (approxMid q m p) (approxMid q N p) + dist (approxMid q N p) (approxMid q n p) :=
          dist_triangle _ _ _
      _ ≤ 2 * (1 / 2 : ℝ) ^ N + 2 * (1 / 2 : ℝ) ^ N := by
          rw [dist_comm (approxMid q m p) (approxMid q N p)]
          exact add_le_add (dist_approxMid_le hmid q hq hm p) (dist_approxMid_le hmid q hq hn p)
      _ < ε := by linarith
  have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨mid, measurable_of_tendsto_metrizable (fun n ↦ measurable_approxMid hmid q n)
    (tendsto_pi_nhds.mpr hconv), fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · simp only [mid]; congr 1; ext n
    simp only [approxMid, show (y₂, y₁) = (y₁, y₂).swap from rfl, midSeq_swap]
  · refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp ?_), sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
    · refine le_of_tendsto_of_tendsto
        ((tendsto_const_nhds.dist (hconv (y₁, y₂))).sub_const _).abs hpow0
        (Eventually.of_forall fun n ↦ ?_)
      obtain ⟨m, hm_inter, hm1, _⟩ := mem_midHasIn_midSeq hmid q hq (n + 1) (y₁, y₂)
      have hm_ball := mem_iInter.mp hm_inter ⟨n, by rw [midSeq_length]; omega⟩
      rw [Metric.mem_closedBall, dist_comm] at hm_ball
      dsimp only; rw [← hm1, dist_comm y₁ (approxMid q n (y₁, y₂)), dist_comm y₁ m]
      exact (abs_dist_sub_le (approxMid q n (y₁, y₂)) m y₁).trans hm_ball
    · refine le_of_tendsto_of_tendsto
        (((hconv (y₁, y₂)).dist tendsto_const_nhds).sub_const _).abs hpow0
        (Eventually.of_forall fun n ↦ ?_)
      obtain ⟨m, hm_inter, _, hm2⟩ := mem_midHasIn_midSeq hmid q hq (n + 1) (y₁, y₂)
      have hm_ball := mem_iInter.mp hm_inter ⟨n, by rw [midSeq_length]; omega⟩
      rw [Metric.mem_closedBall, dist_comm] at hm_ball
      dsimp only; rw [← hm2]
      exact (abs_dist_sub_le (approxMid q n (y₁, y₂)) m y₂).trans hm_ball

end MeasurableMidpoint

/-! ### 3. Poincaré constant, model-sine ratio, and radial FTC on `[t / 2, t]` -/

section RadialHelpers

/-- Dimensionless weighted `(1, 1)`-Poincaré constant `4^N exp(2 √((N - 1) t))`, where
`t = κ r²` for Bakry–Émery Ricci lower bound `Ric_h^{N - n} ≥ -κ g` on a geodesic ball of radius
`r`. -/
def weightedPoincareConst (N t : ℝ) : ℝ :=
  4 ^ N * Real.exp (2 * Real.sqrt ((N - 1) * t))

/-- Definitional unfolding of `TauCeti.Manifold.weightedPoincareConst`. -/
theorem weightedPoincareConst_def (N t : ℝ) :
    weightedPoincareConst N t = 4 ^ N * Real.exp (2 * Real.sqrt ((N - 1) * t)) :=
  rfl

/-- `weightedPoincareConst N t` is strictly positive for all real `N` and `t`. -/
theorem weightedPoincareConst_pos (N t : ℝ) : 0 < weightedPoincareConst N t := by
  unfold weightedPoincareConst; positivity

@[simp]
theorem weightedPoincareConst_zero_right (N : ℝ) :
    weightedPoincareConst N 0 = 4 ^ N := by
  simp [weightedPoincareConst]

/-- `weightedPoincareConst N` is monotone nondecreasing in `t ≥ 0` (in fact all `t : ℝ`) when
`1 ≤ N`. -/
theorem weightedPoincareConst_mono_right {N : ℝ} (hN : 1 ≤ N) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    weightedPoincareConst N t₁ ≤ weightedPoincareConst N t₂ := by
  unfold weightedPoincareConst; gcongr

private theorem sinh_mul_le_mul_exp_sinh {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.exp ((c - 1) * x) * Real.sinh x := by
  let φ : ℝ → ℝ := fun t ↦ c * (1 - Real.exp (-2 * t)) - (1 - Real.exp (-2 * c * t))
  have hφd : ∀ t : ℝ, HasDerivAt φ (2 * c * (Real.exp (-2 * t) - Real.exp (-2 * c * t))) t := by
    intro t
    have h1 := ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-2 * t)).comp t
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2))))).const_mul c
    have h2 := (hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-2 * c * t)).comp t
      (((hasDerivAt_id t).const_mul (-2 * c)).congr_deriv (mul_one (-2 * c))))
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hφd t).deriv]
      exact mul_nonneg (by linarith)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ t from interior_subset ht]))))
  have hφ0 : 0 ≤ φ x := by simpa [φ] using hmono (mem_Ici.mpr le_rfl) hx hx
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hφ0)
    (by positivity : 0 ≤ Real.exp (c * x) / 2)
  have hexp1 : Real.exp (c * x) * Real.exp (-2 * c * x) = Real.exp (-(c * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (c * x) = Real.exp ((c - 1) * x) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp3 : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [show Real.exp (c * x) / 2 * (1 - Real.exp (-2 * c * x)) =
      (Real.exp (c * x) - Real.exp (-(c * x))) / 2 by rw [← hexp1]; ring,
    show Real.exp (c * x) / 2 * (c * (1 - Real.exp (-2 * x))) =
      c * Real.exp ((c - 1) * x) * ((Real.exp x - Real.exp (-x)) / 2) by
      rw [← hexp3, hexp2]; ring]

private theorem modelSine_div_rpow_le {N κ r t s : ℝ} (hN : 1 < N) (hκ : 0 ≤ κ)
    (htr : t < 2 * r) (hts : t / 2 < s) (hst : s < t) :
    (modelSine (-κ / (N - 1)) t / modelSine (-κ / (N - 1)) s) ^ (N - 1) ≤
      2 ^ (N - 1) * Real.exp (Real.sqrt ((N - 1) * κ) * r) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := hs0.trans hst
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  set K : ℝ := -κ / (N - 1)
  have hK : K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hN1.le
  have hms_s : 0 < modelSine K s := modelSine_pos hs0 fun hK' ↦ absurd hK' (not_lt.mpr hK)
  have hdiv_le : modelSine K t / modelSine K s ≤ 2 * Real.exp (Real.sqrt (κ / (N - 1)) * r) := by
    have hc_le2 : t / s ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
    rcases hκ.eq_or_lt with rfl | hκpos
    · simpa [K, modelSine_zero_left] using hc_le2
    · have hKneg : K < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hκpos) hN1
      set a : ℝ := Real.sqrt (κ / (N - 1))
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hκpos hN1)
      have hsinh_s : 0 < Real.sinh (a * s) := by
        rw [Real.sinh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr
          (by linarith [mul_pos ha_pos hs0]))) two_pos
      rw [modelSine_of_neg hKneg, modelSine_of_neg hKneg,
        show -K = κ / (N - 1) by simp [K, neg_div], div_div_div_cancel_right₀ ha_pos.ne']
      have hmul : Real.sinh (a * t) ≤ (t / s) * Real.exp (a * r) * Real.sinh (a * s) := by
        rw [show a * t = (t / s) * (a * s) by field_simp [hs0.ne']]
        refine (sinh_mul_le_mul_exp_sinh ((one_le_div hs0).mpr hst.le)
          (mul_nonneg ha_pos.le hs0.le)).trans ?_
        have hexp : (t / s - 1) * (a * s) ≤ a * r := by
          rw [show (t / s - 1) * (a * s) = a * (t - s) by field_simp [hs0.ne']]
          exact mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
        gcongr
      exact ((div_le_iff₀ hsinh_s).mpr hmul).trans
        (mul_le_mul_of_nonneg_right hc_le2 (Real.exp_pos _).le)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (modelSine_pos ht0 fun hK' ↦ absurd hK' (not_lt.mpr hK)).le hms_s.le) hdiv_le hN1.le
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  have h1 : Real.sqrt (κ / (N - 1)) * (N - 1) = Real.sqrt ((N - 1) * κ) := by
    calc Real.sqrt (κ / (N - 1)) * (N - 1)
        = Real.sqrt (κ / (N - 1)) * Real.sqrt ((N - 1) ^ 2) := by rw [Real.sqrt_sq hN1.le]
      _ = Real.sqrt (κ / (N - 1) * (N - 1) ^ 2) :=
            (Real.sqrt_mul (div_nonneg hκ hN1.le) ((N - 1) ^ 2)).symm
      _ = Real.sqrt ((N - 1) * κ) := by congr 1; field_simp [hN1.ne']
  rwa [show Real.sqrt (κ / (N - 1)) * r * (N - 1) = (Real.sqrt (κ / (N - 1)) * (N - 1)) * r by
    ring, h1] at hpow

private theorem continuousOn_norm_mgradient_of_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn I 𝓘(ℝ) 1 f s) :
    ContinuousOn (fun z ↦ ‖mgradient I f z‖) s := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  intro z hz
  have hgrad := contMDiffAt_mgradient (I := I) (n := 0)
    (by simpa only [zero_add] using hf.contMDiffAt (hs.mem_nhds hz))
  have hsq : ContMDiffAt I 𝓘(ℝ) 0 (fun y ↦ ⟪mgradient I f y, mgradient I f y⟫_ℝ) z :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hgrad hgrad
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.comp hsq.continuousAt).continuousWithinAt

private theorem radial_ftc_half_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {x y₁ : M} {r t : ℝ} (hy₁ : y₁ ∈ Metric.ball x r) {u : TangentSpace I y₁} (hu : ‖u‖ = 1)
    (ht : 0 < t) (hcut : ENNReal.ofReal t < cutTime I M y₁ u)
    (hy₂ : riemannianExp I M y₁ (t • u) ∈ Metric.ball x r)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f (Metric.ball x (2 * r))) :
    t < 2 * r ∧ (∀ s ∈ Icc (t / 2) t, riemannianExp I M y₁ (s • u) ∈ Metric.ball x (2 * r)) ∧
      ENNReal.ofReal |f (riemannianExp I M y₁ ((t / 2) • u)) - f (riemannianExp I M y₁ (t • u))| ≤
        ∫⁻ s in Ioi (0 : ℝ), (if t / 2 < s ∧ s < t
          then ENNReal.ofReal ‖mgradient I f (riemannianExp I M y₁ (s • u))‖ else 0) ∂volume := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M y₁ (s • u)
  have hmem_t : t • u ∈ cutDomain I M y₁ := Or.inr (by
    rwa [norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one, smul_smul, inv_mul_cancel₀ ht.ne',
      one_smul])
  have hnorm_t : ‖t • u‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one]
  have hdist_t : dist y₁ (γ t) = t := by
    simpa [γ, hnorm_t] using dist_riemannianExp_eq_norm_of_mem_cutDomain hmem_t
  have ht2r : t < 2 * r := by
    calc t = dist y₁ (γ t) := hdist_t.symm
      _ ≤ dist y₁ x + dist x (γ t) := dist_triangle _ _ _
      _ < r + r := add_lt_add (Metric.mem_ball.mp hy₁) (Metric.mem_ball'.mp hy₂)
      _ = 2 * r := by ring
  have hγ_ball : ∀ s ∈ Icc (t / 2) t, γ s ∈ Metric.ball x (2 * r) := fun s hs ↦ by
    have h1 := dist_riemannianExp_smul_riemannianExp_smul (I := I) (M := M)
      (by rw [show riemannianExp I M y₁ (t • u) = γ t from rfl, hdist_t, hnorm_t])
      ⟨div_nonneg (by linarith [hs.1]) ht.le, (div_le_one ht).mpr hs.2⟩
      (right_mem_Icc.mpr zero_le_one)
    rw [smul_smul, div_mul_cancel₀ _ ht.ne', one_smul, hnorm_t,
      abs_of_nonpos (sub_nonpos.mpr ((div_le_one ht).mpr hs.2))] at h1
    have hst : dist (γ s) (γ t) = t - s := by rw [h1]; field_simp [ht.ne']; ring
    rw [Metric.mem_ball]
    calc dist (γ s) x ≤ dist (γ s) (γ t) + dist (γ t) x := dist_triangle _ _ _
      _ = (t - s) + dist (γ t) x := by rw [hst]
      _ < t / 2 + r := add_lt_add_of_le_of_lt (by linarith [hs.1]) (Metric.mem_ball.mp hy₂)
      _ < 2 * r := by linarith
  refine ⟨ht2r, hγ_ball, ?_⟩
  have hexp_univ : expDomain I M y₁ = univ := expDomain_eq_univ_of_completeSpace y₁
  have hgeo_univ : geodesicInterval I M y₁ u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp y₁ :
      ContMDiff 𝓘(ℝ, TangentSpace I y₁) I ∞ (riemannianExp I M y₁)).comp
      (contMDiff_id.smul contMDiff_const)
  let U : Set ℝ := γ ⁻¹' Metric.ball x (2 * r)
  have hcomp_cd : ContDiffOn ℝ 1 (f ∘ γ) U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp (hγ_sm.contMDiffOn.of_le (by simp)) (fun _ hs ↦ hs)
  have hcont_g : ContinuousOn (fun s ↦ ‖mgradient I f (γ s)‖) U :=
    (continuousOn_norm_mgradient_of_contMDiffOn Metric.isOpen_ball hf).comp
      hγ_sm.continuous.continuousOn (fun _ hs ↦ hs)
  have hderiv : ∀ s ∈ Icc (t / 2) t, HasDerivAt (f ∘ γ)
      (⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ) s := fun s hs ↦ by
    rw [inner_mgradient]
    exact hasDerivAt_comp_curve ((hf.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hγ_ball s hs))).mdifferentiableAt one_ne_zero)
      (hasMFDerivAt_curveVelocity (hγ_sm.mdifferentiable (by simp) s))
  have hspeed : ∀ s : ℝ, ‖curveVelocity I γ s‖ = 1 := fun s ↦ by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (p := y₁) (v := u)
      (hgeo_univ ▸ mem_univ s)
    rw [hgeo_univ, curveVelocityWithin_univ, show maximalGeodesic I M y₁ u = γ from
      funext fun s ↦ (riemannianExp_smul y₁ u s).symm] at h1
    exact h1.trans hu
  have hderiv_int : IntervalIntegrable (fun s ↦ ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ)
      volume (t / 2) t :=
    (((hcomp_cd.continuousOn_deriv_of_isOpen (Metric.isOpen_ball.preimage hγ_sm.continuous)
      le_rfl).mono hγ_ball).congr fun s hs ↦ (hderiv s hs).deriv.symm).intervalIntegrable_of_Icc
      (by linarith)
  have hftc : |f (γ (t / 2)) - f (γ t)| ≤ ∫ s in (t / 2)..t, ‖mgradient I f (γ s)‖ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (by rwa [uIcc_of_le (by linarith)] at hs)) hderiv_int
    calc |f (γ (t / 2)) - f (γ t)|
        = |∫ s in (t / 2)..t, ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| := by
          rw [abs_sub_comm]; exact congrArg abs hsub.symm
      _ ≤ ∫ s in (t / 2)..t, |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ s in (t / 2)..t, ‖mgradient I f (γ s)‖ :=
          intervalIntegral.integral_mono_on (by linarith) hderiv_int.abs
            ((hcont_g.mono hγ_ball).intervalIntegrable_of_Icc (by linarith)) fun s _ ↦
            (abs_real_inner_le_norm _ _).trans_eq (by rw [hspeed s, mul_one])
  calc ENNReal.ofReal |f (γ (t / 2)) - f (γ t)|
      ≤ ENNReal.ofReal (∫ s in (t / 2)..t, ‖mgradient I f (γ s)‖) := ENNReal.ofReal_le_ofReal hftc
    _ = ∫⁻ s in Ioc (t / 2) t, ENNReal.ofReal ‖mgradient I f (γ s)‖ ∂volume := by
        rw [intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal
          ((hcont_g.mono hγ_ball).intervalIntegrable_of_Icc (by linarith)).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
    _ = ∫⁻ s in Ioi (0 : ℝ), (if t / 2 < s ∧ s < t
          then ENNReal.ofReal ‖mgradient I f (γ s)‖ else 0) ∂volume := by
        rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs0 : 0 < s
        · by_cases hst : t / 2 < s ∧ s < t <;>
            simp [indicator_of_mem (show s ∈ Ioi 0 from hs0), hst]
        · have hnot : ¬ (t / 2 < s ∧ s < t) := fun h ↦ hs0 (by linarith [h.1])
          simp [indicator_of_notMem (fun h : s ∈ Ioo (t / 2) t ↦ hnot h),
            indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]

end RadialHelpers

/-! ### 4. Local weighted `(1, 1)`-Poincaré inequalities on geodesic balls -/

section WeightedPoincareMain

private theorem integrableOn_ball_of_continuous {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [ProperSpace M] (μ : Measure M)
    (x : M) (r : ℝ) (hμ : μ (Metric.ball x r) < ⊤) {g : M → ℝ} (hg : Continuous g) :
    IntegrableOn g (Metric.ball x r) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hg.continuousOn
  have : Fact (μ (Metric.ball x r) < ⊤) := ⟨hμ⟩
  exact (integrableOn_const hμ.ne (C := C)).mono' hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz ↦
      by simpa [Real.norm_eq_abs] using hC z (Metric.ball_subset_closedBall hz))

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instContRiem_wpm :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Double oscillation bound on geodesic balls**: under `Ric_h^{N - n} ≥ -κ g`, for any `C¹`
function `f` on `B(x, 2 r)` (`r > 0`),
`∫_{B(x,r)} ∫_{B(x,r)} |f y₁ - f y₂| dμ_h(y₂) dμ_h(y₁)` is at most
`2 ^ N * exp (√((N - 1) κ) r) * r * μ_h(B(x, r)) * ∫_{B(x, 2r)} ‖∇f‖ dμ_h`. -/
theorem weightedVolumeMeasure_lintegral_abs_sub_le
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (x : M) {r : ℝ} (hr : 0 < r)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f (Metric.ball x (2 * r))) :
    let μ := weightedVolumeMeasure I M h
    ∫⁻ y₁ in Metric.ball x r, ∫⁻ y₂ in Metric.ball x r, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ ≤
      ENNReal.ofReal (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r) *
        μ (Metric.ball x r) *
        ∫⁻ z in Metric.ball x (2 * r), ENNReal.ofReal ‖mgradient I f z‖ ∂μ := by
  intro μ
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  have hN_gt1 : 1 < N := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  let B₁ : Set M := Metric.ball x r
  let B₂ : Set M := Metric.ball x (2 * r)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  let f₀ : M → ℝ := B₂.indicator f
  let g₀ : M → ℝ≥0∞ := B₂.indicator (fun z ↦ ENNReal.ofReal ‖mgradient I f z‖)
  have hf₀_meas : Measurable f₀ := by
    rw [show f₀ = B₂.piecewise f 0 from funext fun z ↦ by simp [f₀, Set.piecewise, Set.indicator]]
    exact ContinuousOn.measurable_piecewise hf.continuousOn continuous_zero.continuousOn hB₂_meas
  have hg₀_meas : Measurable g₀ := by
    rw [show g₀ = B₂.piecewise (fun z ↦ ENNReal.ofReal ‖mgradient I f z‖) 0 from
      funext fun z ↦ by simp [g₀, Set.piecewise, Set.indicator]]
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.continuousOn.comp
        (continuousOn_norm_mgradient_of_contMDiffOn Metric.isOpen_ball hf) (mapsTo_univ _ _))
      continuous_zero.continuousOn hB₂_meas
  obtain ⟨mid, hmid_meas, hmid_sym, hmid_dist⟩ :=
    exists_measurable_symmetric_midpoint (exists_metric_midpoint (I := I) (M := M))
  have hμ1_lt : μ B₁ < ⊤ := weightedVolumeMeasure_ball_lt_top hh.continuous x r
  have : Fact (μ B₁ < ⊤) := ⟨hμ1_lt⟩
  let ν : Measure M := μ.restrict B₁
  have hsplit : ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ ≤
      2 * ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂μ ∂μ := by
    have hm1 : Measurable (fun p : M × M ↦ ENNReal.ofReal |f₀ p.1 - f₀ (mid p)|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        ((hf₀_meas.comp measurable_fst).sub (hf₀_meas.comp hmid_meas)))
    have hmono : ∫⁻ y₁, ∫⁻ y₂, ENNReal.ofReal |f y₁ - f y₂| ∂ν ∂ν ≤
        ∫⁻ y₁, ∫⁻ y₂, (ENNReal.ofReal |f₀ y₁ - f₀ (mid (y₁, y₂))| +
          ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂|) ∂ν ∂ν := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem hB₁_meas fun y₁ hy₁ ↦
        lintegral_mono_ae (ae_restrict_of_forall_mem hB₁_meas fun y₂ hy₂ ↦ ?_))
      rw [← indicator_of_mem (Metric.ball_subset_ball (show r ≤ 2 * r by linarith) hy₁) f,
        ← indicator_of_mem (Metric.ball_subset_ball (show r ≤ 2 * r by linarith) hy₂) f,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le (f₀ y₁) (f₀ (mid (y₁, y₂))) (f₀ y₂))
    have h1 : ∀ y₁, ∫⁻ y₂, (ENNReal.ofReal |f₀ y₁ - f₀ (mid (y₁, y₂))| +
          ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂|) ∂ν =
        (∫⁻ y₂, ENNReal.ofReal |f₀ y₁ - f₀ (mid (y₁, y₂))| ∂ν) +
        (∫⁻ y₂, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂ν) := fun y₁ ↦
      lintegral_add_left (ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp (measurable_const.sub
          (hf₀_meas.comp (hmid_meas.comp (measurable_const.prodMk measurable_id)))))) _
    have hswap : (∫⁻ y₁, ∫⁻ y₂, ENNReal.ofReal |f₀ y₁ - f₀ (mid (y₁, y₂))| ∂ν ∂ν) =
        ∫⁻ y₁, ∫⁻ y₂, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂ν ∂ν := by
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      exact lintegral_congr fun y₂ ↦ lintegral_congr fun y₁ ↦ by rw [hmid_sym y₁ y₂, abs_sub_comm]
    calc ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ
        ≤ (∫⁻ y₁, ∫⁻ y₂, ENNReal.ofReal |f₀ y₁ - f₀ (mid (y₁, y₂))| ∂ν ∂ν) +
          (∫⁻ y₁, ∫⁻ y₂, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂ν ∂ν) :=
          hmono.trans_eq (by
            simp_rw [h1]; exact lintegral_add_left (Measurable.lintegral_prod_right' hm1) _)
      _ = 2 * ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂μ ∂μ := by
          rw [hswap, two_mul]
  let C₁ : ℝ := 2 ^ (N - 1) * Real.exp (Real.sqrt ((N - 1) * κ) * r)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hinner : ∀ y₁ ∈ B₁,
      ∫⁻ y₂ in B₁, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂μ ≤
        ENNReal.ofReal (C₁ * r) * ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ := by
    intro y₁ hy₁
    have hexp_meas : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (-h z))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp hh.continuous.neg).measurable
    have hmid_y₁_meas : Measurable (fun z ↦ ENNReal.ofReal |f₀ (mid (y₁, z)) - f₀ z|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        ((hf₀_meas.comp (hmid_meas.comp (measurable_const.prodMk measurable_id))).sub hf₀_meas))
    have hpol := lintegral_riemannianVolume_eq_polar (I := I) (by omega) y₁
      (hexp_meas.mul (hmid_y₁_meas.indicator hB₁_meas))
    have h_rew : ∫⁻ y₂ in B₁, ENNReal.ofReal |f₀ (mid (y₁, y₂)) - f₀ y₂| ∂μ =
        ∫⁻ y₂, ((fun z ↦ ENNReal.ofReal (Real.exp (-h z))) *
          B₁.indicator (fun z ↦ ENNReal.ofReal |f₀ (mid (y₁, z)) - f₀ z|)) y₂
          ∂TauCeti.riemannianVolume I M := by
      dsimp only [μ]
      rw [← lintegral_indicator hB₁_meas, weightedVolumeMeasure_def,
        lintegral_withDensity_eq_lintegral_mul _ hexp_meas (hmid_y₁_meas.indicator hB₁_meas)]
    rw [h_rew, hpol]
    set e := tangentEquivEuclidean (I := I) y₁
    have h_g_pol : ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ =
        ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
          ∫⁻ s in Ioi (0 : ℝ),
            (if ENNReal.ofReal s < cutTime I M y₁ (e v.1)
             then ENNReal.ofReal (Real.exp (-h (riemannianExp I M y₁ (s • e v.1))) *
               radialAreaDensity I M y₁ (e v.1) s) * g₀ (riemannianExp I M y₁ (s • e v.1))
             else 0) ∂volume ∂volume.toSphere := by
      dsimp only [μ]
      rw [← lintegral_indicator hB₂_meas, show B₂.indicator
          (fun z ↦ ENNReal.ofReal ‖mgradient I f z‖) = g₀ from rfl, weightedVolumeMeasure_def,
        lintegral_withDensity_eq_lintegral_mul _ hexp_meas hg₀_meas,
        lintegral_riemannianVolume_eq_polar (I := I) (by omega) y₁ (hexp_meas.mul hg₀_meas)]
      refine lintegral_congr fun v ↦ setLIntegral_congr_fun measurableSet_Ioi fun s hs0 ↦ ?_
      split_ifs
      · rw [Pi.mul_apply, ← mul_assoc,
          ← ENNReal.ofReal_mul (radialAreaDensity_nonneg _ _ (mem_Ioi.mp hs0).le),
          mul_comm (radialAreaDensity I M y₁ (e v.1) s)]
      · rfl
    rw [h_g_pol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    set u := e v.1
    have hu : ‖u‖ = 1 := by
      rw [show u = e v.1 from rfl, e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hexp_u : expDomain I M y₁ = univ := expDomain_eq_univ_of_completeSpace y₁
    have hγ_cont : Continuous fun s : ℝ ↦ riemannianExp I M y₁ (s • u) :=
      ((by rw [← contMDiffOn_univ, ← hexp_u]; exact contMDiffOn_riemannianExp y₁ :
        ContMDiff 𝓘(ℝ, TangentSpace I y₁) I ∞ (riemannianExp I M y₁)).continuous).comp
        (continuous_id.smul continuous_const)
    have hA_cont : Continuous fun s : ℝ ↦ radialAreaDensity I M y₁ u s := by
      rw [show (fun s : ℝ ↦ radialAreaDensity I M y₁ u s) = fun s ↦
          s ^ (Module.finrank ℝ E - 1) * LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I y₁) I
            (riemannianExp I M y₁) (e (s • v.1))).toLinearMap from
        funext fun s ↦ by rw [radialAreaDensity_def, map_smul]]
      exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) y₁).comp
        (continuous_id.smul continuous_const))
    let wA : ℝ → ℝ := fun s ↦
      Real.exp (-h (riemannianExp I M y₁ (s • u))) * radialAreaDensity I M y₁ u s
    let K2 : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
      if ENNReal.ofReal s < cutTime I M y₁ u ∧ s < t ∧ t < min (2 * r) (2 * s)
      then ENNReal.ofReal (wA s) * g₀ (riemannianExp I M y₁ (s • u)) else 0
    have hK2_meas : Measurable (Function.uncurry K2) :=
      Measurable.ite (((isOpen_lt (ENNReal.continuous_ofReal.comp continuous_snd)
        continuous_const).inter ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst
            (continuous_const.min (continuous_const.mul continuous_snd)))))).measurableSet
        ((ENNReal.continuous_ofReal.measurable.comp (((Real.continuous_exp.comp
          (hh.continuous.comp hγ_cont).neg).mul hA_cont).comp continuous_snd).measurable).mul
          (hg₀_meas.comp (hγ_cont.comp continuous_snd).measurable)) measurable_const
    have hanti :=
      antitoneOn_weightedRadialAreaDensity_div_modelSine_rpow hdim hh hN hN_eq hκ hRic y₁ hu
    have hstep_t : ∀ t ∈ Ioi (0 : ℝ),
        (if ENNReal.ofReal t < cutTime I M y₁ u then ENNReal.ofReal (radialAreaDensity I M y₁ u t) *
          (ENNReal.ofReal (Real.exp (-h (riemannianExp I M y₁ (t • u)))) *
            B₁.indicator (fun z ↦ ENNReal.ofReal |f₀ (mid (y₁, z)) - f₀ z|)
              (riemannianExp I M y₁ (t • u))) else 0) ≤
        ENNReal.ofReal C₁ * ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume := fun t (ht0 : 0 < t) ↦ by
      split_ifs with hcut_t
      · by_cases hy₂ : riemannianExp I M y₁ (t • u) ∈ B₁
        · rw [indicator_of_mem hy₂]
          obtain ⟨ht2r, hγ_ball, hftc⟩ := radial_ftc_half_segment hy₁ hu ht0 hcut_t hy₂ hf
          have hmem_t : t • u ∈ cutDomain I M y₁ := Or.inr (by
            rwa [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one, smul_smul,
              inv_mul_cancel₀ ht0.ne', one_smul])
          have hmid_eq : mid (y₁, riemannianExp I M y₁ (t • u)) =
              riemannianExp I M y₁ ((t / 2) • u) := by
            have hm := hmid_dist y₁ (riemannianExp I M y₁ (t • u))
            rw [midpoint_eq_riemannianExp_half_of_mem_cutDomain hmem_t rfl hm.1 hm.2, smul_smul]
            ring_nf
          dsimp only [f₀]
          rw [hmid_eq, indicator_of_mem (hγ_ball (t / 2) ⟨le_rfl, by linarith⟩) f,
            indicator_of_mem (Metric.ball_subset_ball (show r ≤ 2 * r by linarith) hy₂) f,
            ← mul_assoc, ← ENNReal.ofReal_mul (radialAreaDensity_nonneg _ _ ht0.le),
            mul_comm (radialAreaDensity I M y₁ u t)]
          refine (by gcongr : ENNReal.ofReal (wA t) * ENNReal.ofReal
              |f (riemannianExp I M y₁ ((t / 2) • u)) - f (riemannianExp I M y₁ (t • u))| ≤
              ENNReal.ofReal (wA t) * ∫⁻ s in Ioi (0 : ℝ), (if t / 2 < s ∧ s < t
                then ENNReal.ofReal ‖mgradient I f (riemannianExp I M y₁ (s • u))‖
                else 0) ∂volume).trans ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
          by_cases hst : t / 2 < s ∧ s < t
          · have hcut_s : ENNReal.ofReal s < cutTime I M y₁ u :=
              ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hst.2).trans hcut_t
            have hK : (-κ / (N - 1)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (by linarith)
            have hms_s := modelSine_pos hs0 fun hK' ↦ absurd hK' (not_lt.mpr hK)
            have hms_t := modelSine_pos ht0 fun hK' ↦ absurd hK' (not_lt.mpr hK)
            have hbg := hanti ⟨hs0, hcut_s⟩ ⟨ht0, hcut_t⟩ hst.2.le
            dsimp only at hbg
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hms_t _)
              (Real.rpow_pos_of_pos hms_s _)] at hbg
            have hwAt : wA t ≤ (modelSine (-κ / (N - 1)) t / modelSine (-κ / (N - 1)) s) ^
                (N - 1) * wA s := by
              rw [Real.div_rpow hms_t.le hms_s.le, div_mul_eq_mul_div,
                le_div_iff₀ (Real.rpow_pos_of_pos hms_s _)]
              linarith
            have hwAt' : wA t ≤ C₁ * wA s := hwAt.trans (mul_le_mul_of_nonneg_right
              (modelSine_div_rpow_le hN_gt1 hκ ht2r hst.1 hst.2)
              (mul_nonneg (Real.exp_pos _).le (radialAreaDensity_nonneg _ _ hs0.le)))
            have hs_ball : riemannianExp I M y₁ (s • u) ∈ B₂ := hγ_ball s ⟨hst.1.le, hst.2.le⟩
            have hmin : t < min (2 * r) (2 * s) := lt_min ht2r (by linarith [hst.1])
            simp only [hst, and_self, ↓reduceIte, K2, hcut_s, hmin,
              show g₀ (riemannianExp I M y₁ (s • u)) =
                ENNReal.ofReal ‖mgradient I f (riemannianExp I M y₁ (s • u))‖ from
                indicator_of_mem hs_ball _]
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_nn]; gcongr
          · simp only [hst, ↓reduceIte, mul_zero]; exact bot_le
        · simp [indicator_of_notMem hy₂]
      · exact bot_le
    calc ∫⁻ t in Ioi (0 : ℝ), (if ENNReal.ofReal t < cutTime I M y₁ u then
            ENNReal.ofReal (radialAreaDensity I M y₁ u t) *
              (ENNReal.ofReal (Real.exp (-h (riemannianExp I M y₁ (t • u)))) *
                B₁.indicator (fun z ↦ ENNReal.ofReal |f₀ (mid (y₁, z)) - f₀ z|)
                  (riemannianExp I M y₁ (t • u))) else 0) ∂volume
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C₁ * ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume ∂volume :=
          setLIntegral_mono' measurableSet_Ioi hstep_t
      _ = ENNReal.ofReal C₁ * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K2 t s ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hK2_meas.aemeasurable]
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal r * ∫⁻ s in Ioi (0 : ℝ),
            (if ENNReal.ofReal s < cutTime I M y₁ u
             then ENNReal.ofReal (wA s) * g₀ (riemannianExp I M y₁ (s • u)) else 0) ∂volume) := by
          gcongr; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
          by_cases hcut_s : ENNReal.ofReal s < cutTime I M y₁ u
          · have hK2_s : ∀ t, K2 t s = (if s < t ∧ t < min (2 * r) (2 * s) then (1 : ℝ≥0∞) else 0) *
                (ENNReal.ofReal (wA s) * g₀ (riemannianExp I M y₁ (s • u))) := fun t ↦ by
              simp only [K2, hcut_s, true_and]; split_ifs <;> simp
            have hmul_ne : ENNReal.ofReal (wA s) * g₀ (riemannianExp I M y₁ (s • u)) ≠ ⊤ := by
              refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
              dsimp only [g₀]
              by_cases hm : riemannianExp I M y₁ (s • u) ∈ B₂ <;> simp [hm]
            simp_rw [hK2_s]
            rw [lintegral_mul_const' _ _ hmul_ne]
            simp only [hcut_s, ↓reduceIte]; gcongr
            calc ∫⁻ t in Ioi (0 : ℝ),
                  (if s < t ∧ t < min (2 * r) (2 * s) then (1 : ℝ≥0∞) else 0) ∂volume
                ≤ volume (Ioo s (s + r)) := by
                  rw [← setLIntegral_one (Ioo s (s + r)), ← lintegral_indicator measurableSet_Ioo,
                    ← lintegral_indicator measurableSet_Ioi]
                  refine lintegral_mono fun t ↦ ?_
                  by_cases ht_i : s < t ∧ t < min (2 * r) (2 * s)
                  · have htsr : t < s + r := by
                      rcases le_or_gt s r with _ | _ <;>
                        linarith [(lt_min_iff.mp ht_i.2).1, (lt_min_iff.mp ht_i.2).2]
                    rw [indicator_of_mem (show t ∈ Ioi 0 from hs0.trans ht_i.1),
                      indicator_of_mem (show t ∈ Ioo s (s + r) from ⟨ht_i.1, htsr⟩)]
                    split_ifs; exact le_rfl
                  · by_cases ht0 : t ∈ Ioi 0
                    · rw [indicator_of_mem ht0, ite_eq_right_iff.mpr fun hc ↦ (ht_i hc).elim]
                      exact bot_le
                    · rw [indicator_of_notMem ht0]; exact bot_le
              _ = ENNReal.ofReal r := by rw [Real.volume_Ioo, add_sub_cancel_left]
          · simp [K2, hcut_s]
      _ = ENNReal.ofReal (C₁ * r) * ∫⁻ s in Ioi (0 : ℝ),
            (if ENNReal.ofReal s < cutTime I M y₁ u
             then ENNReal.ofReal (wA s) * g₀ (riemannianExp I M y₁ (s • u)) else 0) ∂volume := by
          rw [← mul_assoc, ENNReal.ofReal_mul hC₁_nn]
  have houter := setLIntegral_mono' (μ := μ) hB₁_meas hinner
  rw [setLIntegral_const] at houter
  have h2N : (2 : ℝ) * 2 ^ (N - 1) = 2 ^ N := by
    calc (2 : ℝ) * 2 ^ (N - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (N - 1) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (N - 1)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = 2 ^ N := by ring_nf
  calc ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ
      ≤ 2 * ((ENNReal.ofReal (C₁ * r) *
          ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ) * μ B₁) :=
        hsplit.trans (mul_le_mul_right houter 2)
    _ = ENNReal.ofReal (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r) * μ B₁ *
          ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ := by
        rw [← mul_assoc (2 : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num),
          show 2 * (C₁ * r) = 2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r by
            dsimp only [C₁]; rw [← mul_assoc, ← mul_assoc, h2N]]
        ring

/-- **Local weighted `(1, 1)`-Poincaré inequality on geodesic balls** (local `C¹` form):
under `Ric_h^{N - n} ≥ -κ g`, for any `f` that is `C¹` on `B(x, 2 r)` (`r > 0`) with
`‖∇f‖ ∈ L¹(B(x, 2 r), μ_h)`,
`⨍ y in B(x, r), |f y - ⨍ w in B(x, r), f w ∂μ_h| ∂μ_h ≤`
`weightedPoincareConst N (κ * r²) * r * ⨍ z in B(x, 2 r), ‖∇f z‖ ∂μ_h`. -/
theorem weightedVolumeMeasure_setAverage_abs_sub_setAverage_le_of_contMDiffOn
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (x : M) {r : ℝ} (hr : 0 < r)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f (Metric.ball x (2 * r)))
    (hg_int : IntegrableOn (fun z ↦ ‖mgradient I f z‖) (Metric.ball x (2 * r))
      (weightedVolumeMeasure I M h)) :
    let μ := weightedVolumeMeasure I M h
    ⨍ y in Metric.ball x r, |f y - ⨍ w in Metric.ball x r, f w ∂μ| ∂μ ≤
      weightedPoincareConst N (κ * r ^ 2) * r *
        ⨍ z in Metric.ball x (2 * r), ‖mgradient I f z‖ ∂μ := by
  intro μ
  have : ProperSpace M := properSpace_of_completeSpace I
  let B₁ : Set M := Metric.ball x r
  let B₂ : Set M := Metric.ball x (2 * r)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hμ1_pos : 0 < μ B₁ := weightedVolumeMeasure_ball_pos hh.continuous.measurable x hr
  have hμ1_lt : μ B₁ < ⊤ := weightedVolumeMeasure_ball_lt_top hh.continuous x r
  have hμ2_pos : 0 < μ B₂ := weightedVolumeMeasure_ball_pos hh.continuous.measurable x (by linarith)
  have hμ2_lt : μ B₂ < ⊤ := weightedVolumeMeasure_ball_lt_top hh.continuous x (2 * r)
  have hμ1_real : 0 < μ.real B₁ := ENNReal.toReal_pos hμ1_pos.ne' hμ1_lt.ne
  have hμ2_real : 0 < μ.real B₂ := ENNReal.toReal_pos hμ2_pos.ne' hμ2_lt.ne
  have hf_int : IntegrableOn f B₁ μ := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
    have : Fact (μ B₁ < ⊤) := ⟨hμ1_lt⟩
    exact (integrableOn_const hμ1_lt.ne (C := C)).mono'
      ((hf.continuousOn.mono
        (Metric.ball_subset_ball (show r ≤ 2 * r by linarith))).aestronglyMeasurable hB₁_meas)
      (ae_restrict_of_forall_mem hB₁_meas fun y hy ↦
        by simpa [Real.norm_eq_abs] using hC y (Metric.ball_subset_closedBall hy))
  have hpt : ∀ y₁ : M, ENNReal.ofReal |f y₁ - ⨍ y₂ in B₁, f y₂ ∂μ| ≤
      (μ B₁)⁻¹ * ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ := fun y₁ ↦ by
    have hsub_eq : f y₁ - ⨍ y₂ in B₁, f y₂ ∂μ = (μ.real B₁)⁻¹ * ∫ y₂ in B₁, (f y₁ - f y₂) ∂μ := by
      rw [integral_sub (integrableOn_const hμ1_lt.ne) hf_int, setIntegral_const, smul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hμ1_real.ne', one_mul, setAverage_eq, smul_eq_mul]
    have hle : |f y₁ - ⨍ y₂ in B₁, f y₂ ∂μ| ≤ (μ.real B₁)⁻¹ * ∫ y₂ in B₁, |f y₁ - f y₂| ∂μ := by
      rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hμ1_real.le)]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hμ1_real.le)
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hμ1_real.le), ENNReal.ofReal_inv_of_pos hμ1_real,
      Measure.real, ENNReal.ofReal_toReal hμ1_lt.ne]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_const hμ1_lt.ne (C := f y₁)).sub hf_int).abs
      (ae_restrict_of_forall_mem hB₁_meas fun _ _ ↦ abs_nonneg _)
  have hlint_avg : ENNReal.ofReal (⨍ y₁ in B₁, |f y₁ - ⨍ w in B₁, f w ∂μ| ∂μ) ≤
      (μ B₁)⁻¹ * (ENNReal.ofReal (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r) *
        ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ) := by
    rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hμ1_real.le),
      ENNReal.ofReal_inv_of_pos hμ1_real, Measure.real, ENNReal.ofReal_toReal hμ1_lt.ne]
    have hosc_eq : ENNReal.ofReal (∫ y₁ in B₁, |f y₁ - ⨍ w in B₁, f w ∂μ| ∂μ) =
        ∫⁻ y₁ in B₁, ENNReal.ofReal |f y₁ - ⨍ w in B₁, f w ∂μ| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hf_int.sub (integrableOn_const hμ1_lt.ne)).abs
        (ae_restrict_of_forall_mem hB₁_meas fun _ _ ↦ abs_nonneg _)
    rw [hosc_eq]
    have hdbl := weightedVolumeMeasure_lintegral_abs_sub_le hdim hh hN hN_eq hκ hRic x hr hf
    calc (μ B₁)⁻¹ * ∫⁻ y₁ in B₁, ENNReal.ofReal |f y₁ - ⨍ w in B₁, f w ∂μ| ∂μ
        ≤ (μ B₁)⁻¹ * ∫⁻ y₁ in B₁, (μ B₁)⁻¹ * ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ := by
          gcongr with y₁; exact hpt y₁
      _ = (μ B₁)⁻¹ * ((μ B₁)⁻¹ * ∫⁻ y₁ in B₁, ∫⁻ y₂ in B₁, ENNReal.ofReal |f y₁ - f y₂| ∂μ ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hμ1_pos.ne')]
      _ ≤ (μ B₁)⁻¹ * ((μ B₁)⁻¹ *
            (ENNReal.ofReal (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r) *
            μ B₁ * ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ)) := by gcongr
      _ = (μ B₁)⁻¹ * (ENNReal.ofReal (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r) *
            ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ) := by
          rw [show (μ B₁)⁻¹ * ((μ B₁)⁻¹ * (ENNReal.ofReal (2 ^ N * Real.exp
              (Real.sqrt ((N - 1) * κ) * r) * r) * μ B₁ *
              ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ)) =
            ((μ B₁)⁻¹ * μ B₁) * ((μ B₁)⁻¹ * (ENNReal.ofReal (2 ^ N * Real.exp
              (Real.sqrt ((N - 1) * κ) * r) * r) *
              ∫⁻ z in B₂, ENNReal.ofReal ‖mgradient I f z‖ ∂μ)) by ring,
            ENNReal.inv_mul_cancel hμ1_pos.ne' hμ1_lt.ne, one_mul]
  dsimp only [B₂, μ] at hlint_avg ⊢
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem hB₂_meas fun _ _ ↦ norm_nonneg _),
    ← ENNReal.ofReal_toReal hμ1_lt.ne, ← Measure.real_def, ← ENNReal.ofReal_inv_of_pos hμ1_real,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hμ1_real.le)]
    at hlint_avg
  have hreal_avg := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_avg
  have hdoub := weightedVolumeMeasure_ball_doubling_exp hdim hh hN hN_eq hκ hRic x hr
  have hN1 : 0 ≤ N - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hsqrt_eq : Real.sqrt ((N - 1) * (κ * r ^ 2)) = Real.sqrt ((N - 1) * κ) * r := by
    rw [show (N - 1) * (κ * r ^ 2) = ((N - 1) * κ) * r ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg hN1 hκ), Real.sqrt_sq hr.le]
  have hgrad_nn : 0 ≤ ⨍ z in B₂, ‖mgradient I f z‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hμ2_real.le)
      (setIntegral_nonneg hB₂_meas fun _ _ ↦ norm_nonneg _)
  have hratio : μ.real B₂ / μ.real B₁ ≤ 2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) :=
    (div_le_iff₀ hμ1_real).mpr hdoub
  calc ⨍ y in B₁, |f y - ⨍ w in B₁, f w ∂μ| ∂μ
      ≤ (μ.real B₁)⁻¹ * (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) * r *
          ∫ z in B₂, ‖mgradient I f z‖ ∂μ) := hreal_avg
    _ = (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r)) * (μ.real B₂ / μ.real B₁) * r *
          ⨍ z in B₂, ‖mgradient I f z‖ ∂μ := by
        rw [setAverage_eq, smul_eq_mul]; field_simp [hμ1_real.ne', hμ2_real.ne']
    _ ≤ (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r)) *
          (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r)) * r *
          ⨍ z in B₂, ‖mgradient I f z‖ ∂μ := by gcongr
    _ = weightedPoincareConst N (κ * r ^ 2) * r * ⨍ z in B₂, ‖mgradient I f z‖ ∂μ := by
        rw [weightedPoincareConst_def, hsqrt_eq,
          show (2 : ℝ) ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) *
            (2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r)) =
            (2 ^ N * 2 ^ N) * (Real.exp (Real.sqrt ((N - 1) * κ) * r) *
              Real.exp (Real.sqrt ((N - 1) * κ) * r)) by ring,
          ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.exp_add]
        norm_num [← two_mul]

/-- **Local weighted `(1, 1)`-Poincaré inequality on geodesic balls** (global `C¹` form):
under `Ric_h^{N - n} ≥ -κ g`, every globally `C¹` function `f : M → ℝ` satisfies
`⨍ y in B(x, r), |f y - ⨍ w in B(x, r), f w ∂μ_h| ∂μ_h ≤ weightedPoincareConst N (κ * r²) * r *`
`⨍ z in B(x, 2 r), ‖∇f z‖ ∂μ_h` for all `x ∈ M` and `r > 0`. -/
theorem weightedVolumeMeasure_setAverage_abs_sub_setAverage_le
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (x : M) {r : ℝ} (hr : 0 < r) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    let μ := weightedVolumeMeasure I M h
    ⨍ y in Metric.ball x r, |f y - ⨍ w in Metric.ball x r, f w ∂μ| ∂μ ≤
      weightedPoincareConst N (κ * r ^ 2) * r *
        ⨍ z in Metric.ball x (2 * r), ‖mgradient I f z‖ ∂μ := by
  have : ProperSpace M := properSpace_of_completeSpace I
  exact weightedVolumeMeasure_setAverage_abs_sub_setAverage_le_of_contMDiffOn
    hdim hh hN hN_eq hκ hRic x hr hf.contMDiffOn
    (integrableOn_ball_of_continuous _ x (2 * r)
      (weightedVolumeMeasure_ball_lt_top hh.continuous x (2 * r)) (continuous_norm_mgradient hf))

/-- **Monotone `C¹` postcomposition weighted `(1, 1)`-Poincaré inequality on geodesic balls**
(local `C¹` form): for `T : ℝ → ℝ` with `ContDiff ℝ 1 T` and `0 ≤ deriv T`, matching
`DoublingSobolev.saloffCoste_sobolev_ball_of_doubling_poincare`. -/
theorem weightedVolumeMeasure_setAverage_abs_sub_setAverage_comp_le_of_contMDiffOn
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (x : M) {r : ℝ} (hr : 0 < r)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f (Metric.ball x (2 * r)))
    {T : ℝ → ℝ} (hT : ContDiff ℝ 1 T) (hT_nn : ∀ t, 0 ≤ deriv T t)
    (hg_int : IntegrableOn (fun z ↦ deriv T (f z) * ‖mgradient I f z‖) (Metric.ball x (2 * r))
      (weightedVolumeMeasure I M h)) :
    let μ := weightedVolumeMeasure I M h
    ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
      weightedPoincareConst N (κ * r ^ 2) * r *
        ⨍ z in Metric.ball x (2 * r), deriv T (f z) * ‖mgradient I f z‖ ∂μ := by
  have hgrad_eq : EqOn (fun z ↦ ‖mgradient I (T ∘ f) z‖)
      (fun z ↦ deriv T (f z) * ‖mgradient I f z‖) (Metric.ball x (2 * r)) := fun z hz ↦ by
    dsimp only
    rw [mgradient_comp_deriv (hT.differentiable one_ne_zero (f z))
      ((hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt one_ne_zero),
      norm_smul, Real.norm_of_nonneg (hT_nn (f z))]
  refine (weightedVolumeMeasure_setAverage_abs_sub_setAverage_le_of_contMDiffOn
    hdim hh hN hN_eq hκ hRic x hr ((hT.contMDiff.of_le le_rfl).comp_contMDiffOn hf)
    (hg_int.congr_fun hgrad_eq.symm Metric.isOpen_ball.measurableSet)).trans_eq ?_
  congr 1; rw [setAverage_eq, setAverage_eq,
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ hgrad_eq hz]

/-- **Monotone `C¹` postcomposition weighted `(1, 1)`-Poincaré inequality on geodesic balls**
(global `C¹` form). -/
theorem weightedVolumeMeasure_setAverage_abs_sub_setAverage_comp_le
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (x : M) {r : ℝ} (hr : 0 < r) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {T : ℝ → ℝ} (hT : ContDiff ℝ 1 T) (hT_nn : ∀ t, 0 ≤ deriv T t) :
    let μ := weightedVolumeMeasure I M h
    ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
      weightedPoincareConst N (κ * r ^ 2) * r *
        ⨍ z in Metric.ball x (2 * r), deriv T (f z) * ‖mgradient I f z‖ ∂μ := by
  have : ProperSpace M := properSpace_of_completeSpace I
  exact weightedVolumeMeasure_setAverage_abs_sub_setAverage_comp_le_of_contMDiffOn
    hdim hh hN hN_eq hκ hRic x hr hf.contMDiffOn hT hT_nn
    (integrableOn_ball_of_continuous _ x (2 * r)
      (weightedVolumeMeasure_ball_lt_top hh.continuous x (2 * r))
      (((hT.continuous_deriv le_rfl).comp hf.continuous).mul (continuous_norm_mgradient hf)))

end WeightedPoincareMain

/-! ### 5. Non-vacuity Euclidean witness -/

section EuclideanWitness

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: with `h = 0`, `κ = 0`, `N = 2`,
`x = 0`, `r = 1`, and the first coordinate projection `f(y) = y₀`, all hypotheses of
`weightedVolumeMeasure_setAverage_abs_sub_setAverage_le` hold, the oscillation average on
`B(0, 1)` is strictly positive, and the weighted `(1, 1)`-Poincaré inequality holds. -/
theorem exists_weightedPoincare_witness_euclideanSpace :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      let μ := weightedVolumeMeasure I (EuclideanSpace ℝ (Fin 2)) 0
      ContMDiff I 𝓘(ℝ) 1 f ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (w : TangentSpace I x),
        -(0 : ℝ) * ‖w‖ ^ 2 ≤
          bakryEmeryRicciDim I 0 (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) x w w) ∧
      0 < ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |f y - ⨍ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∂μ| ∂μ ∧
      ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |f y - ⨍ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∂μ| ∂μ ≤
        weightedPoincareConst 2 (0 * (1 : ℝ) ^ 2) * 1 *
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * 1), ‖mgradient I f z‖ ∂μ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let I := 𝓘(ℝ, E)
  have : IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let μ := weightedVolumeMeasure I E 0
  let f : E → ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hf_cd : ContMDiff I 𝓘(ℝ) 1 f :=
    (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff.contMDiff.of_le le_top
  have hdim : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]
  have hN_eq : (Module.finrank ℝ E : ℝ) = 2 → ∀ x : E, mgradient I (0 : E → ℝ) x = 0 := fun _ x ↦ by
    change mgradient I (fun _ ↦ (0 : ℝ)) x = 0
    rw [mgradient_const]; rfl
  have hRic : ∀ (x : E) (w : TangentSpace I x), -(0 : ℝ) * ‖w‖ ^ 2 ≤
      bakryEmeryRicciDim I (0 : E → ℝ) (2 - (Module.finrank ℝ E : ℝ)) x w w := fun x w ↦ by
    rw [neg_zero, zero_mul, bakryEmeryRicciDim_apply, bakryEmeryRicci_zero,
      show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl]
    have h0 : mvfderiv I (fun _ : E ↦ (0 : ℝ)) x = 0 := mvfderiv_const 0
    rw [h0, zero_apply, mul_zero, mul_zero, sub_zero,
      ricciTensor_leviCivitaConnection_model_space x]
    simp
  have hN_le : (Module.finrank ℝ E : ℝ) ≤ 2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hpoinc := weightedVolumeMeasure_setAverage_abs_sub_setAverage_le
    (I := I) (M := E) (N := 2) (κ := 0) hdim contMDiff_const hN_le hN_eq le_rfl hRic 0
    zero_lt_one hf_cd
  have hpos :
      0 < ⨍ y in Metric.ball (0 : E) 1, |f y - ⨍ w in Metric.ball (0 : E) 1, f w ∂μ| ∂μ := by
    let a : ℝ := ⨍ w in Metric.ball (0 : E) 1, f w ∂μ
    have hμ1_lt := weightedVolumeMeasure_ball_lt_top (I := I) (M := E) (h := 0) continuous_const 0 1
    have hμ1_real := ENNReal.toReal_pos
      (weightedVolumeMeasure_ball_pos (I := I) (M := E) (h := 0) measurable_const 0 zero_lt_one).ne'
      hμ1_lt.ne
    have hosc_int : IntegrableOn (fun y ↦ |f y - a|) (Metric.ball (0 : E) 1) μ :=
      integrableOn_ball_of_continuous μ (0 : E) 1 hμ1_lt
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs
    let s : ℝ := if a ≤ 0 then 1 / 2 else -1 / 2
    let p : E := EuclideanSpace.single (0 : Fin 2) s
    have hp_norm : ‖p‖ = 1 / 2 := by
      dsimp only [p, EuclideanSpace.single]
      rw [PiLp.norm_single, Real.norm_eq_abs]
      dsimp only [s]; split_ifs <;> norm_num
    have hsub : Metric.ball p (1 / 4) ⊆ Metric.ball (0 : E) 1 := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y p + dist p 0 := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy)
            (by rw [dist_zero_right, hp_norm])
        _ < 1 := by norm_num
    have hlow : ∀ y ∈ Metric.ball p (1 / 4), (1 / 4 : ℝ) ≤ |f y - a| := fun y hy ↦ by
      have hdiff : |f y - f p| < 1 / 4 := by
        calc |f y - f p| = ‖(y - p) (0 : Fin 2)‖ := by rw [← Real.norm_eq_abs]; rfl
          _ ≤ ‖y - p‖ := PiLp.norm_apply_le _ _
          _ < 1 / 4 := Metric.mem_ball.mp hy
      have hfp : f p = s := by simp [f, p]
      dsimp only [s] at hfp
      by_cases ha : a ≤ 0
      · simp only [ha, ↓reduceIte] at hfp
        exact (le_abs_self _).trans' (by linarith [(abs_lt.mp hdiff).1])
      · simp only [ha, ↓reduceIte] at hfp
        exact (neg_le_abs _).trans' (by linarith [(abs_lt.mp hdiff).2])
    have hμp_lt :=
      weightedVolumeMeasure_ball_lt_top (I := I) (M := E) (h := 0) continuous_const p (1 / 4)
    have hμp_real := ENNReal.toReal_pos
      (weightedVolumeMeasure_ball_pos (I := I) (M := E) (h := 0) measurable_const p
        (by norm_num)).ne' hμp_lt.ne
    have h1 := setIntegral_mono_on (integrableOn_const hμp_lt.ne) (hosc_int.mono_set hsub)
      Metric.isOpen_ball.measurableSet hlow
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    rw [setAverage_eq, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hμ1_real) (lt_of_lt_of_le (mul_pos (by norm_num) hμp_real)
      (h1.trans (setIntegral_mono_set hosc_int
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _)
        hsub.eventuallySubset)))
  exact ⟨f, hf_cd, hRic, hpos, hpoinc⟩

end EuclideanWitness

end TauCeti.Manifold
