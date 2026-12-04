/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Radial
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Myers–Steenrod Theorem and Exterior-Square Area Distortion in Dimension 2

Standard Lean axioms formalization of two foundational geometric-analytic ingredients for
Lipschitz and area-contracting rigidity on Riemannian manifolds:

1. **The Myers–Steenrod theorem**: every distance-preserving map `f : M → N` (`Isometry f`) from a
   boundaryless smooth finite-dimensional Riemannian manifold `M` into a complete boundaryless
   smooth finite-dimensional Riemannian manifold `N` is automatically smooth (`C^∞`) and a smooth
   isometric immersion (`TauCeti.IsIsometricImmersion I J ∞ f`, hence an isometric embedding
   `TauCeti.IsIsometricEmbedding I J ∞ f`). At each point `p : M`, the rescaled radial map
   `v ↦ t⁻¹ • log_{f p} (f (exp_p (t • v)))` is independent of small `t > 0`, preserves norms and
   pairwise distances via local `(c⁻¹, c)` normal-ball distortion estimates as `c → 1⁺`, and is
   therefore a `LinearIsometry` by inner-product polarization; near `p`, `f` factors smoothly as
   `exp_{f p} ∘ A_p ∘ log_p`. Consequently, every bijective metric isometry `e : M ≃ᵢ N` between
   complete boundaryless smooth Riemannian manifolds upgrades to a smooth `RiemannianIsometry`
   (`IsometryEquiv.toRiemannianIsometry`). Includes an explicit 1D sharpness witness `x ↦ |x|` on
   `ℝ` showing that `1`-Lipschitz piecewise-isometric maps failing global distance preservation need
   not be smooth.
2. **2-vector exterior-square norm vs `LinearMap.normDet` in dimension 2**: for a linear map
   `A : V →ₗ[ℝ] W` from a `k`-dimensional (in particular `2`-dimensional) real inner product space
   `V` into a finite-dimensional real inner product space `W`, every top exterior vector `η`
   satisfies `‖exteriorPower.map k A η‖ = A.normDet * ‖η‖`; in dimension `2`,
   `exteriorPower.map 2 A` is norm-nonincreasing on all `2`-vectors if and only if
   `A.normDet ≤ 1`.

## Main declarations

* `Isometry.tangentLinearIsometry`, `Isometry.contMDiff`, `Isometry.inner_mfderiv`,
  `Isometry.norm_mfderiv`, `Isometry.isIsometricImmersion`, `Isometry.isIsometricEmbedding`:
  Myers–Steenrod smoothness and isometric-immersion theorem for metric isometries.
* `IsometryEquiv.toRiemannianIsometry`, `IsometryEquiv.coe_toRiemannianIsometry`,
  `IsometryEquiv.toRiemannianIsometry_apply`, `IsometryEquiv.toRiemannianIsometry_symm`,
  `Isometry.exists_riemannianIsometry_of_surjective`: upgrade of surjective/bijective metric
  isometries to smooth `TauCeti.RiemannianIsometry` equivalences.
* `Isometry.lipschitzWith_one_abs_not_contMDiff_not_isometry`: sharpness counterexample
  `x ↦ |x|` on `ℝ`.
* `LinearMap.norm_exteriorPower_map_eq_normDet_mul`,
  `LinearMap.norm_exteriorPower_map_two_eq_normDet_mul`,
  `LinearMap.forall_norm_exteriorPower_map_two_le_iff_normDet_le_one`,
  `LinearMap.forall_norm_exteriorPower_map_two_le_iff_abs_det_toMatrix_le_one`:
  exterior-power norm identity and `2`-vector contraction criterion for `LinearMap.normDet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Function Manifold Metric Module Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Inner-Product Polarization and Normal-Ball Bi-Lipschitz Estimates -/

section Polarization

/-- **Inner-product polarization for norm- and distance-preserving maps**: any map `g : V → W`
between real inner product spaces satisfying `‖g u‖ = ‖u‖` and `‖g u - g v‖ = ‖u - v‖` for all
`u, v` is an ℝ-linear isometry `V →ₗᵢ[ℝ] W`. -/
private def linearIsometryOfNormAndDistEq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : V → W) (hnorm : ∀ u, ‖g u‖ = ‖u‖) (hdist : ∀ u v, ‖g u - g v‖ = ‖u - v‖) :
    V →ₗᵢ[ℝ] W where
  toLinearMap :=
    { toFun := g
      map_add' := fun u v ↦ by
        have hinner : ∀ x y : V, ⟪g x, g y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
          have h1 := norm_sub_sq_real (g x) (g y)
          have h2 := norm_sub_sq_real x y
          rw [hdist x y, hnorm x, hnorm y] at h1
          linarith
        suffices ‖g (u + v) - (g u + g v)‖ ^ 2 = 0 by
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hinner]
        ring
      map_smul' := fun c u ↦ by
        have hinner : ∀ x y : V, ⟪g x, g y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
          have h1 := norm_sub_sq_real (g x) (g y)
          have h2 := norm_sub_sq_real x y
          rw [hdist x y, hnorm x, hnorm y] at h1
          linarith
        suffices ‖g (c • u) - c • g u‖ ^ 2 = 0 by
          simpa only [RingHom.id_apply] using
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hinner, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hnorm, mul_pow, sq_abs]
        ring }
  norm_map' := hnorm

end Polarization

section NormalBallBiLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- On a sufficiently small normal ball at any point `p : M`, `riemannianExp I M p` is `(c⁻¹, c)`
bi-Lipschitz for any prescribed `c > 1`. -/
private theorem exists_normalBall_biLipschitz_riemannianExp (p : M) {c : ℝ} (hc : 1 < c) :
    ∃ r > 0, IsNormalDomain I M p (Metric.ball 0 r) ∧
      ∀ a ∈ Metric.ball (0 : TangentSpace I p) r,
        ∀ b ∈ Metric.ball (0 : TangentSpace I p) r,
          dist (riemannianExp I M p a) (riemannianExp I M p b) ≤ c * ‖a - b‖ ∧
            ‖a - b‖ ≤ c * dist (riemannianExp I M p a) (riemannianExp I M p b) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨R, hR, hn, hexp, hlog⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p hc
  refine ⟨R / 4, by positivity,
    hn.ball (Metric.ball_subset_ball (by linarith)) (by positivity),
    fun a ha b hb ↦ ⟨?_, ?_⟩⟩
  · have haR : a ∈ Metric.ball (0 : TangentSpace I p) R :=
      Metric.ball_subset_ball (by linarith) ha
    have hbR : b ∈ Metric.ball (0 : TangentSpace I p) R :=
      Metric.ball_subset_ball (by linarith) hb
    have hseg := (convex_ball (0 : TangentSpace I p) R).segment_subset haR hbR
    have hle := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := I) (f := riemannianExp I M p)
      (fun z hz ↦ (contMDiffAt_riemannianExp (hn.subset_expDomain (hseg hz))).of_le (by simp))
      (fun z hz ↦ (hexp z (hseg hz) (b - a)).2)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg hc0.le (norm_nonneg _)), norm_sub_rev] at hreal
  · set q₁ := riemannianExp I M p a
    set q₂ := riemannianExp I M p b
    have ha_norm : ‖a‖ < R / 4 := mem_ball_zero_iff.mp ha
    have hb_norm : ‖b‖ < R / 4 := mem_ball_zero_iff.mp hb
    have haR : a ∈ Metric.ball (0 : TangentSpace I p) R :=
      Metric.ball_subset_ball (by linarith) ha
    have hbR : b ∈ Metric.ball (0 : TangentSpace I p) R :=
      Metric.ball_subset_ball (by linarith) hb
    have hd₁ : dist p q₁ = ‖a‖ := hn.dist_riemannianExp_eq_of_mem_ball Subset.rfl haR
    have hd₂ : dist p q₂ = ‖b‖ := hn.dist_riemannianExp_eq_of_mem_ball Subset.rfl hbR
    have hd₁₂ : dist q₁ q₂ < R / 2 := by
      calc dist q₁ q₂ ≤ dist q₁ p + dist p q₂ := dist_triangle q₁ p q₂
        _ = ‖a‖ + ‖b‖ := by rw [dist_comm q₁ p, hd₁, hd₂]
        _ < R / 2 := by linarith
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ := min (ε / (2 * c)) ((R / 2 - dist q₁ q₂) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    set L := dist q₁ q₂ + δ
    have hL_gt : dist q₁ q₂ < L := lt_add_of_pos_right _ hδ_pos
    have hL_lt : L < R / 2 := by
      have : δ ≤ (R / 2 - dist q₁ q₂) / 2 := min_le_right _ _
      linarith
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) hL_gt
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ riemannianExp I M p '' Metric.ball 0 R := by
      intro s hs
      rw [hn.image_riemannianExp_ball Subset.rfl, Metric.mem_eball']
      calc edist p (γ s) ≤ edist p (γ 0) + edist (γ 0) (γ s) := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal (R / 4) + pathELength I γ 0 s := by
            gcongr
            · rw [hγ0, edist_dist, hd₁]
              exact ENNReal.ofReal_le_ofReal ha_norm.le
            · exact TauCeti.IsRiemannianManifold.edist_le_pathELength
                (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hs.1
        _ ≤ ENNReal.ofReal (R / 4) + pathELength I γ 0 1 :=
            add_le_add le_rfl (pathELength_mono le_rfl hs.2)
        _ < ENNReal.ofReal (R / 4) + ENNReal.ofReal L :=
            ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hlen
        _ = ENNReal.ofReal (R / 4 + L) :=
            (ENNReal.ofReal_add (by positivity) (dist_nonneg.trans_lt hL_gt).le).symm
        _ < ENNReal.ofReal R :=
            (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)
    let logp := riemannianLog I M p (Metric.ball 0 R)
    let Cnn : ℝ≥0 := ⟨c, hc0.le⟩
    have hdisp := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := I) (f := logp)
      zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      ((hn.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hγ_mem)
      (fun s hs ↦ hn.mdifferentiableAt_riemannianLog (hγ_mem s hs))
      (C := Cnn) (fun s hs ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          show (Cnn : ℝ) = c from rfl, ← ENNReal.ofReal_mul hc0.le]
        exact ENNReal.ofReal_le_ofReal (hlog (γ s) (hγ_mem s hs) _).2)
    have hlog0 : logp (γ 0) = a := by
      rw [hγ0]; exact hn.riemannianLog_riemannianExp haR
    have hlog1 : logp (γ 1) = b := by
      rw [hγ1]; exact hn.riemannianLog_riemannianExp hbR
    rw [hlog0, hlog1, ← ofReal_norm, norm_sub_rev] at hdisp
    have hdisp' : ENNReal.ofReal ‖a - b‖ < ENNReal.ofReal (c * L) := by
      have hC0 : (Cnn : ℝ≥0∞) ≠ 0 := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_pos.mpr hc0).ne'
      calc ENNReal.ofReal ‖a - b‖ ≤ (Cnn : ℝ≥0∞) * pathELength I γ 0 1 := hdisp
        _ < (Cnn : ℝ≥0∞) * ENNReal.ofReal L :=
            ENNReal.mul_lt_mul_right hC0 ENNReal.coe_ne_top hlen
        _ = ENNReal.ofReal (c * L) := by
            rw [← ENNReal.ofReal_coe_nnreal, show (Cnn : ℝ) = c from rfl,
              ← ENNReal.ofReal_mul hc0.le]
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hc0 (dist_nonneg.trans_lt hL_gt))] at hdisp'
    have hδ_le : c * δ ≤ ε / 2 := by
      have : δ ≤ ε / (2 * c) := min_le_left _ _
      calc c * δ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left this hc0.le
        _ = ε / 2 := by field_simp
    linarith

end NormalBallBiLipschitz

/-! ### 2. The Myers–Steenrod Theorem (Standard Lean Axioms) -/

namespace Isometry

section MyersSteenrod

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [CompleteSpace N]

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
variable (I J) in
private def commonNormalRadius (f : M → N) (p : M) : ℝ :=
  min (exists_isNormalDomain_ball (I := I) (M := M) p).choose
    (exists_isNormalDomain_ball (I := J) (M := N) (f p)).choose

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private theorem commonNormalRadius_pos {f : M → N} (p : M) :
    0 < commonNormalRadius I J f p :=
  lt_min (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.1
    (exists_isNormalDomain_ball (I := J) (M := N) (f p)).choose_spec.1

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private theorem isNormalDomain_source_commonNormalRadius {f : M → N} (p : M) :
    IsNormalDomain I M p (Metric.ball 0 (commonNormalRadius I J f p)) :=
  (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2.ball
    (Metric.ball_subset_ball (min_le_left _ _)) (commonNormalRadius_pos p)

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private theorem isNormalDomain_target_commonNormalRadius {f : M → N} (p : M) :
    IsNormalDomain J N (f p) (Metric.ball 0 (commonNormalRadius I J f p)) :=
  (exists_isNormalDomain_ball (I := J) (M := N) (f p)).choose_spec.2.ball
    (Metric.ball_subset_ball (min_le_right _ _)) (commonNormalRadius_pos p)

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private def radialScale {f : M → N} (p : M) (v : TangentSpace I p) : ℝ :=
  commonNormalRadius I J f p / (2 * (‖v‖ + 1))

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private theorem radialScale_pos {f : M → N} (p : M) (v : TangentSpace I p) :
    0 < radialScale (I := I) (J := J) (f := f) p v := by
  have hr := commonNormalRadius_pos (I := I) (J := J) (f := f) p
  have hv : 0 < 2 * (‖v‖ + 1) := by positivity
  exact div_pos hr hv

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private theorem norm_radialScale_smul_lt {f : M → N} (p : M) (v : TangentSpace I p) :
    ‖radialScale (I := I) (J := J) (f := f) p v • v‖ < commonNormalRadius I J f p := by
  have hr := commonNormalRadius_pos (I := I) (J := J) (f := f) p
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  rw [norm_smul, Real.norm_of_nonneg (radialScale_pos (I := I) (J := J) (f := f) p v).le,
    radialScale, div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith [norm_nonneg v]

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [CompleteSpace N] in
private def rawTangentMap {f : M → N} (_hf : Isometry f) (p : M)
    (v : TangentSpace I p) : TangentSpace J (f p) :=
  (radialScale (I := I) (J := J) (f := f) p v)⁻¹ •
    riemannianLog J N (f p) (Metric.ball 0 (commonNormalRadius I J f p))
      (f (riemannianExp I M p (radialScale (I := I) (J := J) (f := f) p v • v)))

private theorem rawTangentMap_eq_of_pos {f : M → N} (hf : Isometry f) (p : M)
    (v : TangentSpace I p) {s : ℝ} (hs : 0 < s)
    (hsv : ‖s • v‖ < commonNormalRadius I J f p) :
    rawTangentMap (I := I) (J := J) hf p v =
      s⁻¹ • riemannianLog J N (f p) (Metric.ball 0 (commonNormalRadius I J f p))
        (f (riemannianExp I M p (s • v))) := by
  set r₀ := commonNormalRadius I J f p
  set t := radialScale (I := I) (J := J) (f := f) p v
  have ht : 0 < t := radialScale_pos p v
  have htv : ‖t • v‖ < r₀ := norm_radialScale_smul_lt p v
  set m := max s t
  have hm : 0 < m := lt_max_of_lt_left hs
  have hmv : ‖m • v‖ < r₀ := by
    rcases max_choice s t with h | h <;> simpa [m, h]
  have hmin : ‖m • v‖ ≤ dist p (riemannianExp I M p (m • v)) :=
    ((isNormalDomain_source_commonNormalRadius (I := I) (J := J)
      (f := f) p).dist_riemannianExp_eq_of_mem_ball
      Subset.rfl (mem_ball_zero_iff.mpr hmv)).ge
  have hN₂ := isNormalDomain_target_commonNormalRadius (I := I) (J := J) (f := f) p
  have hscale : ∀ u : ℝ, 0 < u → u ≤ m →
      u⁻¹ • riemannianLog J N (f p) (Metric.ball 0 r₀) (f (riemannianExp I M p (u • v))) =
        m⁻¹ • riemannianLog J N (f p) (Metric.ball 0 r₀) (f (riemannianExp I M p (m • v))) := by
    intro u hu hum
    have hdiv : u / m ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hm).mpr hum⟩
    have huv : u • v = (u / m) • (m • v) := by
      rw [smul_smul, div_mul_cancel₀ _ hm.ne']
    have hdiv_eq : u⁻¹ * (u / m) = m⁻¹ := by field_simp
    rw [huv, hf.riemannianLog_apply_riemannianExp_smul hN₂ Subset.rfl hmin hmv hdiv, smul_smul,
      hdiv_eq]
  exact (hscale t ht (le_max_right s t)).trans (hscale s hs (le_max_left s t)).symm

omit [CompleteSpace N] in
private theorem norm_rawTangentMap {f : M → N} (hf : Isometry f) (p : M)
    (v : TangentSpace I p) :
    ‖rawTangentMap (I := I) (J := J) hf p v‖ = ‖v‖ := by
  set r₀ := commonNormalRadius I J f p
  set t := radialScale (I := I) (J := J) (f := f) p v
  have ht : 0 < t := radialScale_pos p v
  have htv : ‖t • v‖ < r₀ := norm_radialScale_smul_lt p v
  have hmin : ‖t • v‖ ≤ dist p (riemannianExp I M p (t • v)) :=
    ((isNormalDomain_source_commonNormalRadius (I := I) (J := J)
      (f := f) p).dist_riemannianExp_eq_of_mem_ball
      Subset.rfl (mem_ball_zero_iff.mpr htv)).ge
  have hN₂ := isNormalDomain_target_commonNormalRadius (I := I) (J := J) (f := f) p
  rw [rawTangentMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    hf.norm_riemannianLog_apply_riemannianExp hN₂ Subset.rfl hmin htv,
    norm_smul, Real.norm_of_nonneg ht.le, inv_mul_cancel_left₀ ht.ne']

private theorem riemannianExp_smul_rawTangentMap {f : M → N} (hf : Isometry f) (p : M)
    (v : TangentSpace I p) {s : ℝ} (hs : 0 < s)
    (hsv : ‖s • v‖ < commonNormalRadius I J f p) :
    riemannianExp J N (f p) (s • rawTangentMap (I := I) (J := J) hf p v) =
      f (riemannianExp I M p (s • v)) := by
  set r₀ := commonNormalRadius I J f p
  have hN₁ := isNormalDomain_source_commonNormalRadius (I := I) (J := J) (f := f) p
  have hN₂ := isNormalDomain_target_commonNormalRadius (I := I) (J := J) (f := f) p
  rw [rawTangentMap_eq_of_pos hf p v hs hsv, smul_inv_smul₀ hs.ne']
  refine riemannianExp_riemannianLog ?_
  rw [hN₂.image_riemannianExp_ball Subset.rfl, Metric.eball_ofReal, Metric.mem_ball, dist_comm,
    hf.dist_eq, hN₁.dist_riemannianExp_eq_of_mem_ball Subset.rfl (mem_ball_zero_iff.mpr hsv)]
  exact hsv

private theorem dist_rawTangentMap {f : M → N} (hf : Isometry f) (p : M)
    (u v : TangentSpace I p) :
    ‖rawTangentMap (I := I) (J := J) hf p u - rawTangentMap (I := I) (J := J) hf p v‖ =
      ‖u - v‖ := by
  set Au := rawTangentMap (I := I) (J := J) hf p u
  set Av := rawTangentMap (I := I) (J := J) hf p v
  have hbound : ∀ c : ℝ, 1 < c →
      ‖Au - Av‖ ≤ c ^ 2 * ‖u - v‖ ∧ ‖u - v‖ ≤ c ^ 2 * ‖Au - Av‖ := by
    intro c hc
    have hc0 : 0 < c := zero_lt_one.trans hc
    obtain ⟨r₁, hr₁, _, hlip₁⟩ := exists_normalBall_biLipschitz_riemannianExp (I := I) p hc
    obtain ⟨r₂, hr₂, _, hlip₂⟩ := exists_normalBall_biLipschitz_riemannianExp (I := J) (f p) hc
    set r := min (commonNormalRadius I J f p) (min r₁ r₂)
    have hr : 0 < r := lt_min (commonNormalRadius_pos p) (lt_min hr₁ hr₂)
    set s := r / (2 * (‖u‖ + ‖v‖ + 1))
    have hs : 0 < s := div_pos hr (by positivity)
    have hsu_r : ‖s • u‖ < r := by
      have hden : 0 < 2 * (‖u‖ + ‖v‖ + 1) := by positivity
      rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hsv_r : ‖s • v‖ < r := by
      have hden : 0 < 2 * (‖u‖ + ‖v‖ + 1) := by positivity
      rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hsu₀ : ‖s • u‖ < commonNormalRadius I J f p := hsu_r.trans_le (min_le_left _ _)
    have hsv₀ : ‖s • v‖ < commonNormalRadius I J f p := hsv_r.trans_le (min_le_left _ _)
    have hsu₁ : s • u ∈ Metric.ball (0 : TangentSpace I p) r₁ :=
      mem_ball_zero_iff.mpr (hsu_r.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsv₁ : s • v ∈ Metric.ball (0 : TangentSpace I p) r₁ :=
      mem_ball_zero_iff.mpr (hsv_r.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsAu₂ : s • Au ∈ Metric.ball (0 : TangentSpace J (f p)) r₂ := by
      rw [mem_ball_zero_iff, norm_smul, norm_rawTangentMap, ← norm_smul]
      exact hsu_r.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsAv₂ : s • Av ∈ Metric.ball (0 : TangentSpace J (f p)) r₂ := by
      rw [mem_ball_zero_iff, norm_smul, norm_rawTangentMap, ← norm_smul]
      exact hsv_r.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hexp_eq : dist (riemannianExp J N (f p) (s • Au)) (riemannianExp J N (f p) (s • Av)) =
        dist (riemannianExp I M p (s • u)) (riemannianExp I M p (s • v)) := by
      rw [riemannianExp_smul_rawTangentMap hf p u hs hsu₀,
        riemannianExp_smul_rawTangentMap hf p v hs hsv₀, hf.dist_eq]
    have hb₁ := hlip₁ (s • u) hsu₁ (s • v) hsv₁
    have hb₂ := hlip₂ (s • Au) hsAu₂ (s • Av) hsAv₂
    have h1 : s * ‖Au - Av‖ ≤ s * (c ^ 2 * ‖u - v‖) := by
      have hlhs : s * ‖Au - Av‖ = ‖s • Au - s • Av‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
      have hrhs : c * (c * ‖s • u - s • v‖) = s * (c ^ 2 * ‖u - v‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; ring
      calc s * ‖Au - Av‖ = ‖s • Au - s • Av‖ := hlhs
        _ ≤ c * dist (riemannianExp J N (f p) (s • Au)) (riemannianExp J N (f p) (s • Av)) := hb₂.2
        _ = c * dist (riemannianExp I M p (s • u)) (riemannianExp I M p (s • v)) := by rw [hexp_eq]
        _ ≤ c * (c * ‖s • u - s • v‖) := mul_le_mul_of_nonneg_left hb₁.1 hc0.le
        _ = s * (c ^ 2 * ‖u - v‖) := hrhs
    have h2 : s * ‖u - v‖ ≤ s * (c ^ 2 * ‖Au - Av‖) := by
      have hlhs : s * ‖u - v‖ = ‖s • u - s • v‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
      have hrhs : c * (c * ‖s • Au - s • Av‖) = s * (c ^ 2 * ‖Au - Av‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; ring
      calc s * ‖u - v‖ = ‖s • u - s • v‖ := hlhs
        _ ≤ c * dist (riemannianExp I M p (s • u)) (riemannianExp I M p (s • v)) := hb₁.2
        _ = c * dist (riemannianExp J N (f p) (s • Au)) (riemannianExp J N (f p) (s • Av)) := by
            rw [hexp_eq]
        _ ≤ c * (c * ‖s • Au - s • Av‖) := mul_le_mul_of_nonneg_left hb₂.1 hc0.le
        _ = s * (c ^ 2 * ‖Au - Av‖) := hrhs
    exact ⟨le_of_mul_le_mul_left h1 hs, le_of_mul_le_mul_left h2 hs⟩
  have hc₁ : Continuous (fun c : ℝ ↦ c ^ 2 * ‖u - v‖) := by fun_prop
  have hc₂ : Continuous (fun c : ℝ ↦ c ^ 2 * ‖Au - Av‖) := by fun_prop
  have hle₁ : ‖Au - Av‖ ≤ (1 : ℝ) ^ 2 * ‖u - v‖ := by
    refine ge_of_tendsto
      (hc₁.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc using (hbound c hc).1
  have hle₂ : ‖u - v‖ ≤ (1 : ℝ) ^ 2 * ‖Au - Av‖ := by
    refine ge_of_tendsto
      (hc₂.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc using (hbound c hc).2
  linarith

variable (I J) in
/-- **Myers–Steenrod tangent linear isometry**: for a metric isometry `f : M → N` into a complete
Riemannian manifold, the rescaled radial map at `p : M` is a linear isometry
`TangentSpace I p →ₗᵢ[ℝ] TangentSpace J (f p)`. -/
def tangentLinearIsometry {f : M → N} (hf : Isometry f) (p : M) :
    TangentSpace I p →ₗᵢ[ℝ] TangentSpace J (f p) :=
  linearIsometryOfNormAndDistEq
    (rawTangentMap (I := I) (J := J) hf p)
    (norm_rawTangentMap hf p)
    (dist_rawTangentMap hf p)

/-- On a sufficiently small normal ball at `p`, `f ∘ exp_p = exp_{f p} ∘ hf.tangentLinearIsometry`.
-/
private theorem apply_riemannianExp_eq_tangentLinearIsometry {f : M → N} (hf : Isometry f)
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ < commonNormalRadius I J f p) :
    f (riemannianExp I M p v) =
      riemannianExp J N (f p) (hf.tangentLinearIsometry I J p v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [map_zero]
  · change f (riemannianExp I M p v) =
      riemannianExp J N (f p) (rawTangentMap (I := I) (J := J) hf p v)
    simpa only [one_smul] using
      (riemannianExp_smul_rawTangentMap hf p v zero_lt_one (by simpa only [one_smul] using hv)).symm

/-- **The Myers–Steenrod Theorem (smoothness)**: every distance-preserving map `f : M → N`
(`Isometry f`) from a boundaryless smooth finite-dimensional Riemannian manifold `M` into a
complete boundaryless smooth finite-dimensional Riemannian manifold `N` is `C^∞`-smooth. -/
theorem contMDiff {f : M → N} (hf : Isometry f) : ContMDiff I J ∞ f := by
  intro p
  set r₀ := commonNormalRadius I J f p
  have hN₁ := isNormalDomain_source_commonNormalRadius (I := I) (J := J) (f := f) p
  set A := hf.tangentLinearIsometry I J p
  have hA_smooth : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (f p)) ∞ A :=
    A.toContinuousLinearMap.contDiff.contMDiff
  have hlog_at : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞
      (riemannianLog I M p (Metric.ball 0 r₀)) p :=
    hN₁.contMDiffOn_riemannianLog.contMDiffAt hN₁.image_mem_nhds
  have hexp_at : ContMDiffAt 𝓘(ℝ, TangentSpace J (f p)) J ∞ (riemannianExp J N (f p))
      (A (riemannianLog I M p (Metric.ball 0 r₀) p)) := by
    rw [hN₁.riemannianLog_self, map_zero]
    exact contMDiffAt_riemannianExp (zero_mem_expDomain (f p))
  have hcomp : ContMDiffAt I J ∞
      (fun q ↦ riemannianExp J N (f p) (A (riemannianLog I M p (Metric.ball 0 r₀) q))) p :=
    hexp_at.comp p (hA_smooth.contMDiffAt.comp p hlog_at)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hN₁.image_mem_nhds] with q hq
  have hv : ‖riemannianLog I M p (Metric.ball 0 r₀) q‖ < r₀ :=
    mem_ball_zero_iff.mp (riemannianLog_mem hq)
  have heq := apply_riemannianExp_eq_tangentLinearIsometry hf p hv
  rwa [riemannianExp_riemannianLog hq] at heq

/-- The manifold differential `mfderiv I J f p` of a metric isometry coincides with
`hf.tangentLinearIsometry I J p`. -/
@[simp]
theorem mfderiv_apply_eq_tangentLinearIsometry {f : M → N} (hf : Isometry f) (p : M)
    (v : TangentSpace I p) :
    mfderiv I J f p v = hf.tangentLinearIsometry I J p v := by
  set r₀ := commonNormalRadius I J f p
  have hr₀ : 0 < r₀ := commonNormalRadius_pos (I := I) (J := J) (f := f) p
  set δ := r₀ / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hr₀ (by positivity)
  have hcurve_eq : (f ∘ fun s : ℝ ↦ riemannianExp I M p (s • v)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ riemannianExp J N (f p) (s • hf.tangentLinearIsometry I J p v) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hs
    have hsv : ‖s • v‖ < r₀ := by
      have habs : |s| < δ := abs_lt.mpr hs
      have hden : 0 < ‖v‖ + 1 := by positivity
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg v)
        _ = r₀ * ‖v‖ / (‖v‖ + 1) := div_mul_eq_mul_div r₀ (‖v‖ + 1) ‖v‖
        _ < r₀ := (div_lt_iff₀ hden).mpr (by nlinarith [norm_nonneg v])
    simp only [Function.comp_apply,
      apply_riemannianExp_eq_tangentLinearIsometry hf p hsv, map_smul]
  have hvel : curveVelocity J (f ∘ fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 =
      curveVelocity J (fun s : ℝ ↦ riemannianExp J N (f p)
        (s • hf.tangentLinearIsometry I J p v)) 0 :=
    hcurve_eq.curveVelocity_eq
  have hfd : MDifferentiableAt I J f (riemannianExp I M p ((0 : ℝ) • v)) := by
    rw [zero_smul, riemannianExp_zero]
    exact (hf.contMDiff (I := I) (J := J) p).mdifferentiableAt (by simp)
  have hexpd : MDifferentiableAt 𝓘(ℝ) I (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 :=
    (contMDiffAt_riemannianExp_smul_zero p v).mdifferentiableAt (by simp)
  have hcomp : curveVelocity J (f ∘ fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 =
      mfderiv I J f (riemannianExp I M p ((0 : ℝ) • v))
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 hfd hexpd (show TangentSpace 𝓘(ℝ, ℝ) 0 from (1 : ℝ))
  rw [hcomp, curveVelocity_riemannianExp_smul_zero, curveVelocity_riemannianExp_smul_zero] at hvel
  generalize hq : riemannianExp I M p ((0 : ℝ) • v) = q at hvel
  obtain rfl : q = p := hq.symm.trans (by rw [zero_smul, riemannianExp_zero])
  exact hvel

/-- The differential of a metric isometry into a complete Riemannian manifold preserves Riemannian
inner products. -/
theorem inner_mfderiv {f : M → N} (hf : Isometry f) (x : M) (v w : TangentSpace I x) :
    inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w := by
  rw [hf.mfderiv_apply_eq_tangentLinearIsometry, hf.mfderiv_apply_eq_tangentLinearIsometry,
    LinearIsometry.inner_map_map]

/-- The differential of a metric isometry into a complete Riemannian manifold preserves tangent
norms. -/
theorem norm_mfderiv {f : M → N} (hf : Isometry f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = ‖v‖ := by
  rw [hf.mfderiv_apply_eq_tangentLinearIsometry, LinearIsometry.norm_map]

/-- **The Myers–Steenrod Theorem (isometric immersion)**: every distance-preserving map `f : M → N`
into a complete boundaryless smooth finite-dimensional Riemannian manifold is a `C^∞` isometric
immersion. -/
theorem isIsometricImmersion {f : M → N} (hf : Isometry f) :
    PaperLib.Geometry.Riemannian.IsIsometricImmersion I J ∞ f :=
  (PaperLib.Geometry.Riemannian.isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
    ⟨hf.contMDiff, hf.inner_mfderiv⟩

/-- Every distance-preserving map `f : M → N` into a complete boundaryless smooth
finite-dimensional Riemannian manifold is a `C^∞` isometric embedding. -/
theorem isIsometricEmbedding {f : M → N} (hf : Isometry f) :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding I J ∞ f :=
  PaperLib.Geometry.Riemannian.isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨hf.isIsometricImmersion, hf.isEmbedding⟩

end MyersSteenrod

end Isometry

/-! ### 3. Bijective and Surjective Metric Isometries as Smooth `RiemannianIsometry` -/

namespace IsometryEquiv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [CompleteSpace N]

/-- **Myers–Steenrod Equivalence Upgrade**: every bijective metric isometry `e : M ≃ᵢ N` between
complete boundaryless smooth finite-dimensional Riemannian manifolds is a smooth
`TauCeti.RiemannianIsometry`. -/
def toRiemannianIsometry (e : M ≃ᵢ N) : TauCeti.RiemannianIsometry I J M N where
  toEquiv := e.toEquiv
  contMDiff_toFun := e.isometry.contMDiff
  contMDiff_invFun := e.symm.isometry.contMDiff
  inner_mfderiv' := e.isometry.inner_mfderiv

@[simp]
theorem coe_toRiemannianIsometry (e : M ≃ᵢ N) :
    ⇑(e.toRiemannianIsometry (I := I) (J := J)) = ⇑e := by
  rfl

/-- Pointwise evaluation of `IsometryEquiv.toRiemannianIsometry` (`simp` already proves this via
`coe_toRiemannianIsometry`). -/
theorem toRiemannianIsometry_apply (e : M ≃ᵢ N) (x : M) :
    e.toRiemannianIsometry (I := I) (J := J) x = e x := by
  rfl

@[simp, grind =]
theorem toRiemannianIsometry_symm (e : M ≃ᵢ N) :
    (e.toRiemannianIsometry (I := I) (J := J)).symm =
      e.symm.toRiemannianIsometry (I := J) (J := I) := by
  ext y
  apply e.injective
  have h := (e.toRiemannianIsometry (I := I) (J := J)).apply_symm_apply y
  simpa only [coe_toRiemannianIsometry, IsometryEquiv.apply_symm_apply] using h

@[simp]
theorem toRiemannianIsometry_refl :
    (IsometryEquiv.refl M).toRiemannianIsometry (I := I) (J := I) =
      TauCeti.RiemannianIsometry.refl I M := by
  ext x
  simp only [coe_toRiemannianIsometry, TauCeti.RiemannianIsometry.refl_apply,
    IsometryEquiv.coe_eq_toEquiv, IsometryEquiv.refl, Equiv.refl_apply]

@[simp]
theorem toIsometryEquiv_toRiemannianIsometry (e : M ≃ᵢ N) :
    ((e.toRiemannianIsometry (I := I) (J := J) : TauCeti.RiemannianIsometry I J M N) : M ≃ᵢ N) =
      e := by
  ext x
  simp

end IsometryEquiv

namespace Isometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [CompleteSpace N]

/-- Unbundled Myers–Steenrod upgrade: every surjective metric isometry `f : M → N` between complete
boundaryless smooth finite-dimensional Riemannian manifolds is the underlying map of a smooth
`TauCeti.RiemannianIsometry`. -/
theorem exists_riemannianIsometry_of_surjective {f : M → N} (hf : Isometry f)
    (hsurj : Surjective f) :
    ∃ Φ : TauCeti.RiemannianIsometry I J M N, ⇑Φ = f := by
  let e : M ≃ᵢ N :=
    { toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
      isometry_toFun := hf }
  exact ⟨e.toRiemannianIsometry, e.coe_toRiemannianIsometry⟩

end Isometry

/-! ### 4. Sharpness Witness: Piecewise Isometric `1`-Lipschitz Folding `x ↦ |x|` -/

namespace Isometry

/-- **Sharpness of global distance preservation in Myers–Steenrod**: the folding map `x ↦ |x|` on
`ℝ` (`𝓘(ℝ, ℝ)`) is `1`-Lipschitz everywhere and restricts to a genuine distance-preserving map on
both open rays `(0, ∞)` and `(-∞, 0)`, yet is neither globally distance-preserving nor smooth at
`0`. -/
theorem lipschitzWith_one_abs_not_contMDiff_not_isometry :
    LipschitzWith 1 (abs : ℝ → ℝ) ∧
      (∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), dist |x| |y| = dist x y) ∧
      (∀ x ∈ Iio (0 : ℝ), ∀ y ∈ Iio (0 : ℝ), dist |x| |y| = dist x y) ∧
      ¬Isometry (abs : ℝ → ℝ) ∧
      ¬ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (abs : ℝ → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  · intro x hx y hy
    rw [abs_of_pos hx, abs_of_pos hy]
  · intro x hx y hy
    rw [abs_of_neg hx, abs_of_neg hy, dist_neg_neg]
  · intro hiso
    have h := hiso.dist_eq (1 : ℝ) (-1 : ℝ)
    norm_num [Real.dist_eq] at h
  · intro hsmooth
    have hdiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
      ((contMDiff_iff_contDiff.mp hsmooth).differentiable (by simp)) 0
    exact not_differentiableAt_abs_zero hdiff

end Isometry

/-! ### 5. Top/2-Vector Exterior-Power Norm vs `LinearMap.normDet` (Standard Lean Axioms) -/

namespace LinearMap

section ExteriorNormDet

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- In top exterior degree `k = Module.finrank ℝ V`, the induced exterior-power map
`exteriorPower.map k A` of any linear map `A : V →ₗ[ℝ] W` scales the norm of every `k`-vector `η`
by `A.normDet`. -/
theorem norm_exteriorPower_map_eq_normDet_mul {k : ℕ} (hV : finrank ℝ V = k)
    (A : V →ₗ[ℝ] W) (η : ⋀[ℝ]^k V) :
    ‖exteriorPower.map k A η‖ = A.normDet * ‖η‖ := by
  let b : OrthonormalBasis (Fin k) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (Fintype.equivOfCardEq (by simp [hV]))
  let e₀ : ⋀[ℝ]^k V := exteriorPower.ιMulti ℝ k b
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self,
        (Matrix.gram_eq_one_iff_orthonormal (𝕜 := ℝ)).mpr b.orthonormal, Matrix.det_one, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hmap_norm : ‖exteriorPower.map k A e₀‖ = A.normDet := by
    have hsq : ‖exteriorPower.map k A e₀‖ ^ 2 = A.normDet ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show e₀ = exteriorPower.ιMulti ℝ k b from rfl,
        exteriorPower.map_apply_ιMulti, exteriorPower.inner_ιMulti_self,
        show (⇑A ∘ ⇑b) = (fun i ↦ A (b i)) from rfl, ← A.normDet_sq_eq_det_gram b]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) A.normDet_nonneg).mp hsq
  have hdim1 : finrank ℝ (⋀[ℝ]^k V) = 1 := by
    rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have htop : Submodule.span ℝ ({e₀} : Set (⋀[ℝ]^k V)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton he₀_ne).trans hdim1.symm)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : η ∈ _)
  rw [map_smul, norm_smul, norm_smul, hmap_norm, he₀_norm, mul_one, mul_comm]

/-- **2-vector exterior-square norm identity in dimension 2**: when `Module.finrank ℝ V = 2`,
`‖exteriorPower.map 2 A η‖ = A.normDet * ‖η‖` for every `2`-vector `η : ⋀[ℝ]^2 V`. -/
theorem norm_exteriorPower_map_two_eq_normDet_mul (hV : finrank ℝ V = 2)
    (A : V →ₗ[ℝ] W) (η : ⋀[ℝ]^2 V) :
    ‖exteriorPower.map 2 A η‖ = A.normDet * ‖η‖ :=
  norm_exteriorPower_map_eq_normDet_mul hV A η

/-- **2-vector contraction vs `normDet ≤ 1` in dimension 2**: when `Module.finrank ℝ V = 2`,
`exteriorPower.map 2 A` is norm-nonincreasing on all `2`-vectors `η : ⋀[ℝ]^2 V` if and only if
`A.normDet ≤ 1`. -/
theorem forall_norm_exteriorPower_map_two_le_iff_normDet_le_one (hV : finrank ℝ V = 2)
    (A : V →ₗ[ℝ] W) :
    (∀ η : ⋀[ℝ]^2 V, ‖exteriorPower.map 2 A η‖ ≤ ‖η‖) ↔ A.normDet ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h η ↦ ?_⟩
  · let b : OrthonormalBasis (Fin 2) ℝ V :=
      (stdOrthonormalBasis ℝ V).reindex (Fintype.equivOfCardEq (by simp [hV]))
    let e₀ : ⋀[ℝ]^2 V := exteriorPower.ιMulti ℝ 2 b
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self,
          (Matrix.gram_eq_one_iff_orthonormal (𝕜 := ℝ)).mpr b.orthonormal, Matrix.det_one, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have h0 := h e₀
    rwa [norm_exteriorPower_map_two_eq_normDet_mul hV A e₀, he₀_norm, mul_one] at h0
  · rw [norm_exteriorPower_map_two_eq_normDet_mul hV A η]
    exact mul_le_of_le_one_left (norm_nonneg η) h

/-- Equidimensional `2 × 2` orthonormal-matrix specialization: for `2`-dimensional real inner
product spaces `V` and `W` equipped with `Fin 2`-indexed orthonormal bases `bV` and `bW`,
`exteriorPower.map 2 A` contracts `2`-vector norms if and only if
`|(A.toMatrix bV.toBasis bW.toBasis).det| ≤ 1`. -/
theorem forall_norm_exteriorPower_map_two_le_iff_abs_det_toMatrix_le_one
    (bV : OrthonormalBasis (Fin 2) ℝ V) (bW : OrthonormalBasis (Fin 2) ℝ W)
    (A : V →ₗ[ℝ] W) :
    (∀ η : ⋀[ℝ]^2 V, ‖exteriorPower.map 2 A η‖ ≤ ‖η‖) ↔
      |(A.toMatrix bV.toBasis bW.toBasis).det| ≤ 1 := by
  have hV : finrank ℝ V = 2 := by simpa using finrank_eq_card_basis bV.toBasis
  rw [forall_norm_exteriorPower_map_two_le_iff_normDet_le_one hV A,
    A.normDet_eq_norm_det_toMatrix bV bW, Real.norm_eq_abs]

end ExteriorNormDet

end LinearMap
