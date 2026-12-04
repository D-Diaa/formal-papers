/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.GrowingWeak

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality

/-!
# Local `L^∞` Smoothing Estimate for the Slow-Diffusion Porous Medium Equation

Formalizes Lemma 2.1 of Bénilan, Crandall, and Pierre (1984) under standard Lean axioms: for
dimension `d ≥ 1` and slow-diffusion exponent `m > 1`, any nonnegative `u ∈ L^∞(ℝ^d)` whose
power `u^(m - 1)` satisfies the distributional Laplacian lower bound `Δ(u^(m - 1)) ≥ -C` (`C > 0`)
obeys the scale-invariant local `L^∞` estimate
`(‖u‖_{L^∞(B_R)})^(m - 1) / R² ≤ K (C^(δ (m - 1)) ‖u‖_r^(2 δ (m - 1) / d) + ‖u‖_r^(m - 1))`
for all `1 ≤ r ≤ R`, where `δ = d / (d (m - 1) + 2)` and `K = K(d, m) > 0`.

## Main results

- `PaperLib.PorousMedium.bcp_linfty_smoothing`: complete standard-Lean-axioms proof of the
  Bénilan–Crandall–Pierre local `L^∞` smoothing estimate.

## References

- P. Bénilan, M. G. Crandall, M. Pierre, *Solutions of the porous medium equation in ℝ^N under
  optimal conditions on initial values*, Indiana Univ. Math. J. 33 (1984), no. 1, 51–87,
  Lemma 2.1.
- J. L. Vázquez, *The Porous Medium Equation*, Oxford Math. Monogr., Oxford Univ. Press, 2007,
  DOI: 10.1093/acprof:oso/9780198569039.001.0001.
-/

public section

open ContinuousLinearMap Filter Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace PaperLib.PorousMedium

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma laplacian_mollified_ge {d : ℕ} {m C : ℝ} {u : E d → ℝ}
    (hu : _root_.PorousMedium.IsDistributionalLaplacianLowerBound d m C u)
    (φ : ContDiffBump (0 : E d)) (x : E d) :
    -C ≤ Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y) ^ (m - 1)) x := by
  let w : E d → ℝ := fun y ↦ (u y) ^ (m - 1)
  have hlap : Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) x =
      ∫ y, w y * Δ (φ.normed volume) (x - y) := by
    rw [← convolution_flip,
      φ.hasCompactSupport_normed.laplacian_convolution_right _ hu.1 φ.contDiff_normed,
      convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [flip_apply, lsmul_apply, smul_eq_mul, mul_comm, w]
  let ψ : E d → ℝ := fun y ↦ φ.normed volume (x - y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : HasCompactSupport ψ := by
    let e : E d ≃ₜ E d := Homeomorph.subLeft x
    simpa [ψ, e, Function.comp_def] using φ.hasCompactSupport_normed.comp_homeomorph e
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y ↦ φ.nonneg_normed (x - y)
  have hψ_lap : ∀ y, Δ ψ y = Δ (φ.normed volume) (x - y) := fun y ↦
    congrFun (TauCeti.laplacian_comp_sub_left (φ.normed volume) x) y
  have htest := hu.2 ψ hψ_cd hψ_supp hψ_nonneg
  have hint_lhs : ∫ y, C * ψ y = C := by
    rw [integral_const_mul]
    have hsub : ∫ y, ψ y = ∫ z, φ.normed volume z :=
      integral_sub_left_eq_self (φ.normed volume) volume x
    rw [hsub, φ.integral_normed, mul_one]
  rw [hlap]
  calc -C = -∫ y, C * ψ y := by rw [hint_lhs]
    _ ≤ ∫ y, w y * Δ ψ y := htest
    _ = ∫ y, w y * Δ (φ.normed volume) (x - y) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [hψ_lap y]

private lemma setIntegral_mollified_ball_le {d : ℕ} {w : E d → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_loc : LocallyIntegrable w volume)
    (φ : ContDiffBump (0 : E d)) (x₀ : E d) {ρ : ℝ} (_hρ : 0 < ρ) :
    ∫ y in ball x₀ ρ, (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y ≤
      ∫ z in closedBall x₀ (ρ + φ.rOut), w z := by
  let η : E d → ℝ := φ.normed volume
  have hη_nonneg : ∀ t, 0 ≤ η t := φ.nonneg_normed
  have hη_cont : Continuous η := φ.continuous_normed
  have hη_supp : Function.support η ⊆ closedBall 0 φ.rOut :=
    φ.support_normed_eq.subset.trans ball_subset_closedBall
  have hconv_eq : ∀ y, (η ⋆[lsmul ℝ ℝ, volume] w) y =
      ∫ t in closedBall 0 φ.rOut, η t * w (y - t) := fun y ↦ by
    rw [convolution_def]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have h0 : η t = 0 := by
      by_contra hne
      exact ht (hη_supp (Function.mem_support.mpr hne))
    simp [h0]
  change ∫ y in ball x₀ ρ, (η ⋆[lsmul ℝ ℝ, volume] w) y ≤ _
  simp_rw [hconv_eq]
  have hprod_int : IntegrableOn (fun p : E d × E d ↦ η p.2 * w (p.1 - p.2))
      (ball x₀ ρ ×ˢ closedBall (0 : E d) φ.rOut) (volume.prod volume) := by
    obtain ⟨Mη, hMη⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous hη_cont
    have hK_w : IntegrableOn w (closedBall x₀ (ρ + φ.rOut)) volume :=
      hw_loc.integrableOn_isCompact (isCompact_closedBall x₀ (ρ + φ.rOut))
    have hmaps : Set.MapsTo (fun p : E d × E d ↦ p.1 - p.2)
        (ball x₀ ρ ×ˢ closedBall (0 : E d) φ.rOut) (closedBall x₀ (ρ + φ.rOut)) := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      rw [mem_closedBall]
      rw [mem_ball] at hy
      rw [mem_closedBall, dist_zero_right] at ht
      have htri : dist (y - t) x₀ ≤ dist y x₀ + ‖t‖ := by
        rw [dist_eq_norm, dist_eq_norm, sub_right_comm]
        exact norm_sub_le (y - x₀) t
      linarith
    have hmeas : AEStronglyMeasurable (fun p : E d × E d ↦ η p.2 * w (p.1 - p.2))
        ((volume.prod volume).restrict (ball x₀ ρ ×ˢ closedBall (0 : E d) φ.rOut)) := by
      refine ((hη_cont.comp continuous_snd).aestronglyMeasurable.restrict).mul ?_
      have hsub_meas : QuasiMeasurePreserving (fun p : E d × E d ↦ p.1 - p.2)
          (volume.prod volume) volume := by
        have hcomp : (fun p : E d × E d ↦ p.1 - p.2) =
            Prod.fst ∘ (fun p : E d × E d ↦ (p.1 - p.2, p.2)) := rfl
        have hshear : MeasurePreserving (fun p : E d × E d ↦ (p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) :=
          measurePreserving_sub_prod volume volume
        exact Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving
      exact (hw_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hsub_meas).restrict
    refine Integrable.mono' (g := fun p : E d × E d ↦ Mη * w (p.1 - p.2)) ?_ hmeas ?_
    · have hshear : MeasurePreserving (fun p : E d × E d ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have hrect_int : IntegrableOn (fun q : E d × E d ↦ Mη * w q.1)
          (closedBall x₀ (ρ + φ.rOut) ×ˢ closedBall (0 : E d) φ.rOut) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        have hmul : Integrable (fun q : E d × E d ↦ (Mη * w q.1) * (1 : ℝ))
            ((volume.restrict (closedBall x₀ (ρ + φ.rOut))).prod
              (volume.restrict (closedBall (0 : E d) φ.rOut))) :=
          Integrable.mul_prod (hK_w.const_mul Mη)
            (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := (1 : ℝ)))
        simpa only [mul_one] using hmul
      have hsub_pre : ball x₀ ρ ×ˢ closedBall (0 : E d) φ.rOut ⊆
          (fun p : E d × E d ↦ (p.1 - p.2, p.2)) ⁻¹'
            (closedBall x₀ (ρ + φ.rOut) ×ˢ closedBall (0 : E d) φ.rOut) :=
        fun p hp ↦ ⟨hmaps hp, hp.2⟩
      have hcomp_int : IntegrableOn (fun p : E d × E d ↦ Mη * w (p.1 - p.2))
          ((fun p : E d × E d ↦ (p.1 - p.2, p.2)) ⁻¹'
            (closedBall x₀ (ρ + φ.rOut) ×ˢ closedBall (0 : E d) φ.rOut)) (volume.prod volume) := by
        let hme : MeasurableEquiv (E d × E d) (E d × E d) :=
          { toFun := fun p ↦ (p.1 - p.2, p.2)
            invFun := fun q ↦ (q.1 + q.2, q.2)
            left_inv := fun ⟨a, b⟩ ↦ by simp
            right_inv := fun ⟨a, b⟩ ↦ by simp
            measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
            measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
        exact ((hshear.restrict_preimage
          (isClosed_closedBall.measurableSet.prod
            isClosed_closedBall.measurableSet)).integrable_comp_emb
          hme.measurableEmbedding).mpr hrect_int
      exact hcomp_int.mono_set hsub_pre
    · filter_upwards [ae_restrict_mem (measurableSet_ball.prod isClosed_closedBall.measurableSet)]
        with p _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMη p.2) (hw_nonneg _)
  have hswap : ∫ y in ball x₀ ρ, ∫ t in closedBall (0 : E d) φ.rOut, η t * w (y - t) =
      ∫ t in closedBall (0 : E d) φ.rOut, ∫ y in ball x₀ ρ, η t * w (y - t) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
    exact integral_integral_swap hprod_int
  rw [hswap]
  have hinner : ∀ t ∈ closedBall (0 : E d) φ.rOut,
      ∫ y in ball x₀ ρ, η t * w (y - t) ≤ η t * ∫ z in closedBall x₀ (ρ + φ.rOut), w z := by
    intro t ht
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hη_nonneg t)
    have hshift : ∫ y in ball x₀ ρ, w (y - t) = ∫ z in ball (x₀ - t) ρ, w z := by
      have himg : (fun y : E d ↦ y - t) ⁻¹' ball (x₀ - t) ρ = ball x₀ ρ := by
        ext y; simp [Metric.mem_ball, dist_eq_norm]
      rw [← himg]
      exact (measurePreserving_sub_right volume t).setIntegral_preimage_emb
        (measurableEmbedding_subRight t) w (ball (x₀ - t) ρ)
    rw [hshift]
    have hsub : ball (x₀ - t) ρ ⊆ closedBall x₀ (ρ + φ.rOut) := by
      intro z hz
      rw [mem_closedBall]
      rw [mem_ball] at hz
      rw [mem_closedBall, dist_zero_right] at ht
      have htri : dist z x₀ ≤ dist z (x₀ - t) + dist (x₀ - t) x₀ := dist_triangle z (x₀ - t) x₀
      have hdt : dist (x₀ - t) x₀ = ‖t‖ := by simp
      linarith
    exact setIntegral_mono_set (hw_loc.integrableOn_isCompact (isCompact_closedBall _ _))
      (ae_of_all _ hw_nonneg) hsub.eventuallySubset
  have hIntL : IntegrableOn (fun t ↦ ∫ y in ball x₀ ρ, η t * w (y - t))
      (closedBall (0 : E d) φ.rOut) volume := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
    exact hprod_int.swap.integral_prod_left
  have hIntR : IntegrableOn (fun t ↦ η t * ∫ z in closedBall x₀ (ρ + φ.rOut), w z)
      (closedBall (0 : E d) φ.rOut) volume :=
    (hη_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mul_const _
  calc ∫ t in closedBall (0 : E d) φ.rOut, ∫ y in ball x₀ ρ, η t * w (y - t)
      ≤ ∫ t in closedBall (0 : E d) φ.rOut, η t * ∫ z in closedBall x₀ (ρ + φ.rOut), w z :=
        setIntegral_mono_on hIntL hIntR isClosed_closedBall.measurableSet hinner
    _ = (∫ t in closedBall (0 : E d) φ.rOut, η t) * ∫ z in closedBall x₀ (ρ + φ.rOut), w z :=
        integral_mul_const _ _
    _ = (∫ t, η t) * ∫ z in closedBall x₀ (ρ + φ.rOut), w z := by
        congr 1
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        by_contra hne
        exact ht (hη_supp (Function.mem_support.mpr hne))
    _ = ∫ z in closedBall x₀ (ρ + φ.rOut), w z := by rw [φ.integral_normed, one_mul]

private lemma ae_mean_value_bound_of_distributional_laplacian_lower_bound
    {d : ℕ} {m C ρ : ℝ} {u : E d → ℝ}
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_lap : _root_.PorousMedium.IsDistributionalLaplacianLowerBound d m C u)
    (hρ : 0 < ρ) :
    ∀ᵐ x₀ ∂volume,
      volume.real (ball x₀ ρ) * (u x₀) ^ (m - 1) ≤
        (∫ z in closedBall x₀ ρ, (u z) ^ (m - 1)) +
          C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) * volume.real (ball x₀ ρ) := by
  let w : E d → ℝ := fun y ↦ (u y) ^ (m - 1)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y ↦ Real.rpow_nonneg (hu_nonneg y) _
  let φ : ℕ → ContDiffBump (0 : E d) := fun k ↦
    { rIn := ((k : ℝ) + 1)⁻¹ / 2
      rOut := ((k : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith }
  have hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hφ_ratio : ∀ᶠ k in atTop, (φ k).rOut ≤ (2 : ℝ) * (φ k).rIn :=
    Eventually.of_forall fun k ↦ by dsimp [φ]; ring_nf; exact le_rfl
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) hφ_tend hφ_ratio hu_lap.1] with x₀ hx₀
  have hstep : ∀ k : ℕ,
      volume.real (ball x₀ ρ) * ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] w) x₀ ≤
        (∫ z in closedBall x₀ (ρ + (φ k).rOut), w z) +
          C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) * volume.real (ball x₀ ρ) := fun k ↦ by
    have hcd : ContDiff ℝ 2 ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] w) :=
      ((φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((φ k).contDiff_normed.of_le (by exact_mod_cast le_top)) hu_lap.1)
    have hmv := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume)
      (w := (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] w) (x₀ := x₀) (R := ρ) (K := C)
      hcd.contDiffOn hcd.continuous.continuousOn
      fun x _ ↦ laplacian_mollified_ge hu_lap (φ k) x
    rw [finrank_euclideanSpace_fin] at hmv
    have hball := setIntegral_mollified_ball_le hw_nonneg hu_lap.1 (φ k) x₀ hρ
    linarith
  have hlhs_tend : Tendsto
      (fun k ↦ volume.real (ball x₀ ρ) * ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] w) x₀)
      atTop (𝓝 (volume.real (ball x₀ ρ) * w x₀)) :=
    hx₀.const_mul _
  have hint_tend : Tendsto (fun k ↦ ∫ z in closedBall x₀ (ρ + (φ k).rOut), w z)
      atTop (𝓝 (∫ z in closedBall x₀ ρ, w z)) := by
    have hbound : Integrable (Set.indicator (closedBall x₀ (ρ + 1)) w) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (hu_lap.1.integrableOn_isCompact (isCompact_closedBall _ _))
    have hrew : ∀ k, (∫ z in closedBall x₀ (ρ + (φ k).rOut), w z) =
        ∫ z, Set.indicator (closedBall x₀ (ρ + (φ k).rOut)) w z := fun k ↦
      (integral_indicator isClosed_closedBall.measurableSet).symm
    have hrew0 : (∫ z in closedBall x₀ ρ, w z) = ∫ z, Set.indicator (closedBall x₀ ρ) w z :=
      (integral_indicator isClosed_closedBall.measurableSet).symm
    simp_rw [hrew]
    rw [hrew0]
    refine tendsto_integral_of_dominated_convergence
      (bound := Set.indicator (closedBall x₀ (ρ + 1)) w) ?_ hbound ?_ ?_
    · intro k
      exact (hu_lap.1.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet)
    · intro k
      refine ae_of_all _ fun z ↦ ?_
      have hrle : (φ k).rOut ≤ 1 := by
        dsimp [φ]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      by_cases hz : z ∈ closedBall x₀ (ρ + (φ k).rOut)
      · have hz1 : z ∈ closedBall x₀ (ρ + 1) := closedBall_subset_closedBall (by linarith) hz
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz1, Real.norm_eq_abs,
          abs_of_nonneg (hw_nonneg z)]
      · simp only [Set.indicator_of_notMem hz, norm_zero]
        exact Set.indicator_nonneg (fun y _ ↦ hw_nonneg y) z
    · refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ closedBall x₀ ρ
      · have hev : ∀ k, Set.indicator (closedBall x₀ (ρ + (φ k).rOut)) w z = w z := fun k ↦
          Set.indicator_of_mem (closedBall_subset_closedBall (by linarith [(φ k).rOut_pos]) hz) _
        simp_rw [hev, Set.indicator_of_mem hz]
        exact tendsto_const_nhds
      · rw [mem_closedBall, not_le] at hz
        have hgap : 0 < dist z x₀ - ρ := sub_pos.mpr hz
        have hev : ∀ᶠ k in atTop, Set.indicator (closedBall x₀ (ρ + (φ k).rOut)) w z = 0 := by
          filter_upwards [hφ_tend.eventually (gt_mem_nhds hgap)] with k hk
          refine Set.indicator_of_notMem ?_ _
          rw [mem_closedBall, not_le]
          linarith
        rw [Set.indicator_of_notMem (by rwa [mem_closedBall, not_le])]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hrhs_tend := hint_tend.add_const (C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) * volume.real (ball x₀ ρ))
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep)

private lemma setIntegral_rpow_le_of_le_one {d : ℕ} {p : ℝ} {u : E d → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_nonneg : ∀ x, 0 ≤ u x) (hu_loc : LocallyIntegrable u volume)
    (x₀ : E d) {ρ : ℝ} (_hρ : 0 < ρ) :
    ∫ z in closedBall x₀ ρ, (u z) ^ p ≤
      (volume.real (closedBall x₀ ρ)) ^ (1 - p) * (∫ z in closedBall x₀ ρ, u z) ^ p := by
  rcases hp1.eq_or_lt with rfl | hplt
  · simp [Real.rpow_one, sub_self, Real.rpow_zero]
  · have hq : 1 < 1 / p := one_lt_one_div hp0 hplt
    have h1p : 0 < 1 - p := sub_pos.mpr hplt
    have hconj : (1 / p).HolderConjugate (1 / (1 - p)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq, ?_⟩
      field_simp [hp0.ne', h1p.ne']
      ring
    have hu_int : IntegrableOn u (closedBall x₀ ρ) volume :=
      hu_loc.integrableOn_isCompact (isCompact_closedBall x₀ ρ)
    have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal (u z))
        (volume.restrict (closedBall x₀ ρ)) :=
      hu_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (μ := volume.restrict (closedBall x₀ ρ)) hconj
      (f := fun z ↦ ENNReal.ofReal (u z) ^ p) (g := fun _ ↦ (1 : ℝ≥0∞))
      (hmeas.pow_const p) aemeasurable_const
    have hpow_eq : ∀ z, (ENNReal.ofReal (u z) ^ p) ^ (1 / p) = ENNReal.ofReal (u z) := fun z ↦ by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, mul_one, hpow_eq, ENNReal.one_rpow] at hholder
    rw [setLIntegral_const, one_mul, one_div_one_div, one_div_one_div] at hholder
    have hup_int : IntegrableOn (fun z ↦ (u z) ^ p) (closedBall x₀ ρ) volume := by
      refine Integrable.mono' (g := fun z ↦ u z + 1)
        (hu_int.add (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := (1 : ℝ))))
        (hu_int.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable ?_
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nonneg z) _)]
      by_cases h1 : u z ≤ 1
      · exact (Real.rpow_le_one (hu_nonneg z) h1 hp0.le).trans (by linarith [hu_nonneg z])
      · have hgt : 1 ≤ u z := le_of_not_ge h1
        exact (Real.rpow_le_rpow_of_exponent_le hgt hp1).trans (by rw [Real.rpow_one]; linarith)
    have hlhs_eq : ENNReal.ofReal (∫ z in closedBall x₀ ρ, (u z) ^ p) =
        ∫⁻ z in closedBall x₀ ρ, ENNReal.ofReal (u z) ^ p := by
      rw [ofReal_integral_eq_lintegral_ofReal hup_int
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (hu_nonneg z) _)]
      refine lintegral_congr fun z ↦ (ENNReal.ofReal_rpow_of_nonneg (hu_nonneg z) hp0.le).symm
    have hrhs_u : ∫⁻ z in closedBall x₀ ρ, ENNReal.ofReal (u z) =
        ENNReal.ofReal (∫ z in closedBall x₀ ρ, u z) :=
      (ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nonneg)).symm
    have hvol_eq : volume (closedBall x₀ ρ) = ENNReal.ofReal (volume.real (closedBall x₀ ρ)) :=
      (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
    rw [← hlhs_eq, hrhs_u, hvol_eq] at hholder
    have hint_nonneg : 0 ≤ ∫ z in closedBall x₀ ρ, u z :=
      setIntegral_nonneg isClosed_closedBall.measurableSet fun z _ ↦ hu_nonneg z
    rw [ENNReal.ofReal_rpow_of_nonneg hint_nonneg hp0.le,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1p.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_nonneg _), mul_comm] at hholder
    have hle := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg hint_nonneg _))).mp
      (by simpa [mul_comm] using hholder)
    exact hle

private lemma setIntegral_closedBall_le_bcpNorm {d : ℕ} {m r s : ℝ} {u : E d → ℝ}
    (hm : 1 < m) (hu_nonneg : ∀ x, 0 ≤ u x) (hu_Lp : MemLp u ⊤ volume)
    (hr : 1 ≤ r) (hs : r < s) :
    ∫ z in closedBall (0 : E d) s, u z ≤
      s ^ (_root_.PorousMedium.bcpExponent d m) * (_root_.PorousMedium.bcpNorm d m r u).toReal := by
  have hs0 : 0 < s := by linarith
  have hfin : _root_.PorousMedium.bcpNorm d m r u < ⊤ :=
    (_root_.PorousMedium.bcpNorm_lt_top_of_memLp_top hm (by linarith) hu_Lp).1
  have hu_int : IntegrableOn u (closedBall (0 : E d) s) volume :=
    (hu_Lp.locallyIntegrable le_top).integrableOn_isCompact (isCompact_closedBall 0 s)
  have hle_sup : ENNReal.ofReal (s ^ (-(_root_.PorousMedium.bcpExponent d m))) *
      ∫⁻ x in closedBall (0 : E d) s, ENNReal.ofReal |u x| ≤
        _root_.PorousMedium.bcpNorm d m r u := by
    rw [_root_.PorousMedium.bcpNorm_def]
    exact le_iSup₂_of_le s hs le_rfl
  have hlint : ∫⁻ x in closedBall (0 : E d) s, ENNReal.ofReal |u x| =
      ENNReal.ofReal (∫ x in closedBall (0 : E d) s, u x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nonneg)]
    refine lintegral_congr fun x ↦ by rw [abs_of_nonneg (hu_nonneg x)]
  rw [hlint, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
    ← ENNReal.ofReal_toReal hfin.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_sup
  have hpow_pos : 0 < s ^ (_root_.PorousMedium.bcpExponent d m) := Real.rpow_pos_of_pos hs0 _
  calc ∫ z in closedBall (0 : E d) s, u z
      = s ^ (_root_.PorousMedium.bcpExponent d m) *
          (s ^ (-(_root_.PorousMedium.bcpExponent d m)) * ∫ z in closedBall (0 : E d) s, u z) := by
        rw [← mul_assoc, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ s ^ (_root_.PorousMedium.bcpExponent d m) * (_root_.PorousMedium.bcpNorm d m r u).toReal :=
        mul_le_mul_of_nonneg_left hle_sup hpow_pos.le

private lemma eLpNorm_rpow_le_of_ae_le {d : ℕ} {m s M : ℝ} {u : E d → ℝ}
    (hm : 1 < m) (hu_nonneg : ∀ x, 0 ≤ u x) (hu_Lp : MemLp u ⊤ volume) (hM : 0 ≤ M)
    (hae : ∀ᵐ x ∂(volume.restrict (closedBall (0 : E d) s)), (u x) ^ (m - 1) ≤ M) :
    ((eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal) ^ (m - 1) ≤ M := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hu_le : ∀ᵐ x ∂(volume.restrict (closedBall (0 : E d) s)),
      ‖u x‖ₑ ≤ ENNReal.ofReal (M ^ (1 / (m - 1))) := by
    filter_upwards [hae] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nonneg x)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc u x = ((u x) ^ (m - 1)) ^ (1 / (m - 1)) := by
          rw [← Real.rpow_mul (hu_nonneg x), mul_one_div_cancel hm1.ne', Real.rpow_one]
      _ ≤ M ^ (1 / (m - 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hu_nonneg x) _) hx (by positivity)
  have hnorm_le : eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s)) ≤
      ENNReal.ofReal (M ^ (1 / (m - 1))) := by
    rw [eLpNorm_exponent_top hu_Lp.aestronglyMeasurable.restrict, eLpNormEssSup]
    exact essSup_le_of_ae_le _ hu_le
  have hreal_le : (eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal ≤
      M ^ (1 / (m - 1)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hM _)] at h1
  calc ((eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal) ^ (m - 1)
      ≤ (M ^ (1 / (m - 1))) ^ (m - 1) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hreal_le hm1.le
    _ = M := by rw [← Real.rpow_mul hM, one_div_mul_cancel hm1.ne', Real.rpow_one]

private lemma optimize_lambda_bound {d : ℕ} [NeZero d] {m C A X c₁ c₂ : ℝ}
    (hm : 1 < m) (hC : 0 < C) (hA : 0 ≤ A) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hX : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      X ≤ c₁ * C * lam ^ 2 + c₂ * A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1)))) :
    let δ : ℝ := (d : ℝ) / ((d : ℝ) * (m - 1) + 2)
    X ≤ (c₁ + c₂) * (C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) + A ^ (m - 1)) := by
  intro δ
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hden_pos : 0 < (d : ℝ) * (m - 1) + 2 := by positivity
  rcases hA.eq_or_lt with rfl | hApos
  · have h0 : X ≤ 0 := by
      by_contra hgt
      have hXpos : 0 < X := not_le.mp hgt
      let lam : ℝ := min 1 (Real.sqrt (X / (2 * c₁ * C)))
      have hlam_pos : 0 < lam := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
      have hlam_le1 : lam ≤ 1 := min_le_left _ _
      have hlam_sq : lam ^ 2 ≤ X / (2 * c₁ * C) := by
        have hle : lam ≤ Real.sqrt (X / (2 * c₁ * C)) := min_le_right _ _
        calc lam ^ 2 ≤ (Real.sqrt (X / (2 * c₁ * C))) ^ 2 := by nlinarith [hlam_pos.le]
          _ = X / (2 * c₁ * C) := Real.sq_sqrt (by positivity)
      have hstep := hX lam hlam_pos hlam_le1
      rw [Real.zero_rpow hm1.ne', mul_zero, zero_mul, add_zero] at hstep
      have hbound : c₁ * C * lam ^ 2 ≤ X / 2 := by
        calc c₁ * C * lam ^ 2 ≤ c₁ * C * (X / (2 * c₁ * C)) :=
              mul_le_mul_of_nonneg_left hlam_sq (by positivity)
          _ = X / 2 := by field_simp [hc₁.ne', hC.ne']
      linarith
    have hrhs_nonneg : 0 ≤ (c₁ + c₂) *
        (C ^ (δ * (m - 1)) * (0 : ℝ) ^ (2 * δ * (m - 1) / (d : ℝ)) + (0 : ℝ) ^ (m - 1)) := by
      have h1 : 0 ≤ C ^ (δ * (m - 1)) := Real.rpow_nonneg hC.le _
      have h2 : 0 ≤ (0 : ℝ) ^ (2 * δ * (m - 1) / (d : ℝ)) := Real.rpow_nonneg le_rfl _
      have h3 : 0 ≤ (0 : ℝ) ^ (m - 1) := Real.rpow_nonneg le_rfl _
      positivity
    exact h0.trans hrhs_nonneg
  · by_cases hcmp : A ^ (m - 1) < C
    · let lam : ℝ := (A ^ (m - 1) / C) ^ (1 / ((d : ℝ) * (m - 1) + 2))
      have hratio_pos : 0 < A ^ (m - 1) / C := div_pos (Real.rpow_pos_of_pos hApos _) hC
      have hratio_le1 : A ^ (m - 1) / C ≤ 1 := (div_le_one hC).mpr hcmp.le
      have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hratio_pos _
      have hlam_le1 : lam ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le1 (by positivity)
      have hstep := hX lam hlam_pos hlam_le1
      have hterm1 : C * lam ^ 2 = C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) := by
        have hsq : lam ^ 2 = (A ^ (m - 1) / C) ^ (2 / ((d : ℝ) * (m - 1) + 2)) := by
          dsimp [lam]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
          congr 1; push_cast; ring
        have he1 : 1 + -(2 / ((d : ℝ) * (m - 1) + 2)) = δ * (m - 1) := by
          dsimp [δ]; field_simp [hden_pos.ne']; ring
        have he2 : (m - 1) * (2 / ((d : ℝ) * (m - 1) + 2)) = 2 * δ * (m - 1) / (d : ℝ) := by
          dsimp [δ]; field_simp [hden_pos.ne', hd_pos.ne']
        have hCpow : C * C ^ (-(2 / ((d : ℝ) * (m - 1) + 2))) = C ^ (δ * (m - 1)) := by
          calc C * C ^ (-(2 / ((d : ℝ) * (m - 1) + 2)))
              = C ^ (1 : ℝ) * C ^ (-(2 / ((d : ℝ) * (m - 1) + 2))) := by rw [Real.rpow_one]
            _ = C ^ (1 + -(2 / ((d : ℝ) * (m - 1) + 2))) := (Real.rpow_add hC _ _).symm
            _ = C ^ (δ * (m - 1)) := by rw [he1]
        rw [hsq, Real.div_rpow (Real.rpow_nonneg hApos.le _) hC.le,
          ← Real.rpow_mul hApos.le, div_eq_mul_inv, ← Real.rpow_neg hC.le, he2]
        calc C * (A ^ (2 * δ * (m - 1) / (d : ℝ)) * C ^ (-(2 / ((d : ℝ) * (m - 1) + 2))))
            = (C * C ^ (-(2 / ((d : ℝ) * (m - 1) + 2)))) * A ^ (2 * δ * (m - 1) / (d : ℝ)) := by
              ring
          _ = C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) := by rw [hCpow]
      have hterm2 : A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1))) =
          C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) := by
        have hpow : lam ^ (-((d : ℝ) * (m - 1))) =
            (A ^ (m - 1) / C) ^ (-((d : ℝ) * (m - 1) / ((d : ℝ) * (m - 1) + 2))) := by
          dsimp [lam]
          rw [← Real.rpow_mul hratio_pos.le]
          congr 1; ring
        rw [hpow, Real.div_rpow (Real.rpow_nonneg hApos.le _) hC.le,
          ← Real.rpow_mul hApos.le, div_eq_mul_inv, ← Real.rpow_neg hC.le, neg_neg,
          ← mul_assoc, ← Real.rpow_add hApos]
        have he1 : (d : ℝ) * (m - 1) / ((d : ℝ) * (m - 1) + 2) = δ * (m - 1) := by
          dsimp [δ]; field_simp [hden_pos.ne']
        have he2 : (m - 1) + (m - 1) * -((d : ℝ) * (m - 1) / ((d : ℝ) * (m - 1) + 2)) =
            2 * δ * (m - 1) / (d : ℝ) := by
          dsimp [δ]; field_simp [hden_pos.ne', hd_pos.ne']; ring
        rw [he2, he1, mul_comm]
      have hnonnegA : 0 ≤ A ^ (m - 1) := Real.rpow_nonneg hApos.le _
      calc X ≤ c₁ * (C * lam ^ 2) + c₂ * (A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1)))) := by
            linarith [hstep]
        _ = (c₁ + c₂) * (C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ))) := by
            rw [hterm1, hterm2]; ring
        _ ≤ (c₁ + c₂) * (C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) + A ^ (m - 1)) := by
            nlinarith [hc₁, hc₂, hnonnegA]
    · have hCle : C ≤ A ^ (m - 1) := not_lt.mp hcmp
      have hstep := hX 1 one_pos le_rfl
      rw [one_pow, mul_one, Real.one_rpow, mul_one] at hstep
      have hnonneg1 : 0 ≤ C ^ (δ * (m - 1)) * A ^ (2 * δ * (m - 1) / (d : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hApos.le _)
      nlinarith [hstep, hCle, hc₁, hc₂, hnonneg1]

private lemma volume_ball_eq_omega {d : ℕ} [NeZero d] (x₀ : E d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball x₀ ρ) =
      ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * ρ ^ d := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [measureReal_def, EuclideanSpace.volume_ball (ι := Fin d) x₀ ρ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

private lemma volume_closedBall_eq_omega {d : ℕ} [NeZero d] (x₀ : E d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (closedBall x₀ ρ) =
      ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * ρ ^ d := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [measureReal_def, EuclideanSpace.volume_closedBall (ι := Fin d) x₀ ρ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- **Bénilan–Crandall–Pierre Local `L^∞` Estimate from `bcpNorm` under Distributional Laplacian
Lower Bound** (Bénilan–Crandall–Pierre 1984, Lemma 2.1, *Indiana Univ. Math. J.* 33, 51–87),
proved completely under standard Lean axioms. -/
theorem bcp_linfty_smoothing
    (d : ℕ) [NeZero d] {m : ℝ} (hm : 1 < m) :
    let δ : ℝ := (d : ℝ) / ((d : ℝ) * (m - 1) + 2)
    ∃ K > 0, ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ} {C r R : ℝ},
      (∀ x, 0 ≤ u x) →
      MemLp u ⊤ volume →
      0 < C →
      _root_.PorousMedium.IsDistributionalLaplacianLowerBound d m C u →
      1 ≤ r →
      r ≤ R →
        ((eLpNorm u ⊤ (volume.restrict (Metric.closedBall 0 R))).toReal) ^ (m - 1) / R ^ 2 ≤
          K * (C ^ (δ * (m - 1)) * (_root_.PorousMedium.bcpNorm d m r u).toReal ^
              (2 * δ * (m - 1) / (d : ℝ)) +
            (_root_.PorousMedium.bcpNorm d m r u).toReal ^ (m - 1)) := by
  intro δ
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let vUnit : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hvUnit_pos : 0 < vUnit :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  by_cases hm2 : m ≤ 2
  · let c₁ : ℝ := 1 / (2 * ((d : ℝ) + 2))
    let c₂ : ℝ := ((2 : ℝ) ^ (_root_.PorousMedium.bcpExponent d m) / vUnit) ^ (m - 1)
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ :=
      Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos two_pos _) hvUnit_pos) _
    refine ⟨c₁ + c₂, add_pos hc₁ hc₂, fun {u C r R} hu_nonneg hu_Lp hC hu_lap hr hR ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    let A : ℝ := (_root_.PorousMedium.bcpNorm d m r u).toReal
    have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
    refine optimize_lambda_bound (d := d) hm hC hA_nonneg hc₁ hc₂ fun lam hlam_pos hlam_le1 ↦ ?_
    let ρ : ℝ := lam * R
    have hρ_pos : 0 < ρ := mul_pos hlam_pos hRpos
    have h2R_gt : r < 2 * R := by linarith
    have hint_2R : ∫ z in closedBall (0 : E d) (2 * R), u z ≤
        (2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A :=
      setIntegral_closedBall_le_bcpNorm hm hu_nonneg hu_Lp hr h2R_gt
    have hae_mv : ∀ᵐ x₀ ∂(volume.restrict (closedBall (0 : E d) R)),
        (u x₀) ^ (m - 1) ≤
          c₁ * C * ρ ^ 2 +
            ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) := by
      filter_upwards [ae_restrict_of_ae (ae_mean_value_bound_of_distributional_laplacian_lower_bound
        hu_nonneg hu_lap hρ_pos), ae_restrict_mem isClosed_closedBall.measurableSet] with x₀ hmv hx₀
      have hvol_b : volume.real (ball x₀ ρ) = vUnit * ρ ^ d := volume_ball_eq_omega x₀ hρ_pos.le
      have hvol_cb : volume.real (closedBall x₀ ρ) = vUnit * ρ ^ d :=
        volume_closedBall_eq_omega x₀ hρ_pos.le
      have hvol_pos : 0 < vUnit * ρ ^ d := mul_pos hvUnit_pos (pow_pos hρ_pos d)
      have hjensen := setIntegral_rpow_le_of_le_one hm1 (by linarith) hu_nonneg
        (hu_Lp.locallyIntegrable le_top) x₀ hρ_pos
      have hsub_ball : closedBall x₀ ρ ⊆ closedBall (0 : E d) (2 * R) := by
        intro z hz
        rw [mem_closedBall, dist_zero_right]
        rw [mem_closedBall] at hz
        rw [mem_closedBall, dist_zero_right] at hx₀
        have htri : ‖z‖ ≤ dist z x₀ + ‖x₀‖ := by
          simpa [dist_eq_norm] using norm_add_le (z - x₀) x₀
        have hρR : ρ ≤ R := mul_le_of_le_one_left hRpos.le hlam_le1
        linarith
      have hint_mono : ∫ z in closedBall x₀ ρ, u z ≤ ∫ z in closedBall (0 : E d) (2 * R), u z :=
        setIntegral_mono_set
          ((hu_Lp.locallyIntegrable le_top).integrableOn_isCompact (isCompact_closedBall _ _))
          (ae_of_all _ hu_nonneg) hsub_ball.eventuallySubset
      have hint_nonneg : 0 ≤ ∫ z in closedBall x₀ ρ, u z :=
        setIntegral_nonneg isClosed_closedBall.measurableSet fun z _ ↦ hu_nonneg z
      have havg_bound : (∫ z in closedBall x₀ ρ, (u z) ^ (m - 1)) / (vUnit * ρ ^ d) ≤
          ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) := by
        calc (∫ z in closedBall x₀ ρ, (u z) ^ (m - 1)) / (vUnit * ρ ^ d)
            ≤ ((vUnit * ρ ^ d) ^ (1 - (m - 1)) * (∫ z in closedBall x₀ ρ, u z) ^ (m - 1)) /
                (vUnit * ρ ^ d) := by
              rw [← hvol_cb]; exact div_le_div_of_nonneg_right hjensen measureReal_nonneg
          _ = ((∫ z in closedBall x₀ ρ, u z) / (vUnit * ρ ^ d)) ^ (m - 1) := by
              rw [Real.div_rpow hint_nonneg hvol_pos.le, div_eq_mul_inv, div_eq_mul_inv,
                mul_comm ((vUnit * ρ ^ d) ^ (1 - (m - 1))) _, mul_assoc]
              congr 1
              rw [← Real.rpow_neg hvol_pos.le, ← Real.rpow_neg_one,
                ← Real.rpow_add hvol_pos]
              congr 1; ring
          _ ≤ ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) :=
              Real.rpow_le_rpow (div_nonneg hint_nonneg hvol_pos.le)
                (div_le_div_of_nonneg_right (hint_mono.trans hint_2R) hvol_pos.le) hm1.le
      rw [hvol_b] at hmv
      have hdiv := (le_div_iff₀' hvol_pos).mpr hmv
      rw [add_div, mul_div_cancel_right₀ _ hvol_pos.ne'] at hdiv
      calc (u x₀) ^ (m - 1)
          ≤ (∫ z in closedBall x₀ ρ, (u z) ^ (m - 1)) / (vUnit * ρ ^ d) +
              C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) := hdiv
        _ ≤ ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) +
              c₁ * C * ρ ^ 2 := by
            have hc1eq : C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) = c₁ * C * ρ ^ 2 := by dsimp [c₁]; ring
            linarith
        _ = c₁ * C * ρ ^ 2 +
              ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A /
                (vUnit * ρ ^ d)) ^ (m - 1) := by
            ring
    have hrhs_nonneg : 0 ≤ c₁ * C * ρ ^ 2 +
        ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) :=
      add_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    have hnorm := eLpNorm_rpow_le_of_ae_le hm hu_nonneg hu_Lp hrhs_nonneg hae_mv
    have hdivR : ((eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) R))).toReal) ^ (m - 1) /
        R ^ 2 ≤ (c₁ * C * ρ ^ 2 +
          ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1)) /
            R ^ 2 :=
      div_le_div_of_nonneg_right hnorm (sq_nonneg R)
    refine hdivR.trans_eq ?_
    rw [add_div]
    have h1 : c₁ * C * ρ ^ 2 / R ^ 2 = c₁ * C * lam ^ 2 := by
      dsimp [ρ]; field_simp [hRpos.ne']
    have h2 : ((2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * ρ ^ d)) ^ (m - 1) /
        R ^ 2 = c₂ * A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1))) := by
      dsimp [ρ, c₂]
      have hfactor : (2 * R) ^ (_root_.PorousMedium.bcpExponent d m) * A / (vUnit * (lam * R) ^ d) =
          ((2 : ℝ) ^ (_root_.PorousMedium.bcpExponent d m) / vUnit) * A *
            (R ^ (2 / (m - 1)) * lam ^ (-(d : ℝ))) := by
        rw [Real.mul_rpow two_pos.le hRpos.le, mul_pow,
          ← Real.rpow_natCast R d, ← Real.rpow_natCast lam d, _root_.PorousMedium.bcpExponent_def,
          Real.rpow_add hRpos, Real.rpow_neg hlam_pos.le]
        field_simp [hvUnit_pos.ne', (Real.rpow_pos_of_pos hRpos (d : ℝ)).ne',
          (Real.rpow_pos_of_pos hlam_pos (d : ℝ)).ne']
      rw [hfactor,
        Real.mul_rpow (mul_nonneg (by positivity) hA_nonneg) (by positivity),
        Real.mul_rpow (by positivity) hA_nonneg,
        Real.mul_rpow (Real.rpow_nonneg hRpos.le _) (Real.rpow_nonneg hlam_pos.le _),
        ← Real.rpow_mul hRpos.le, ← Real.rpow_mul hlam_pos.le,
        div_mul_cancel₀ _ hm1.ne', Real.rpow_two]
      have hexp : -(d : ℝ) * (m - 1) = -((d : ℝ) * (m - 1)) := by ring
      rw [hexp]
      field_simp [hRpos.ne']
    rw [h1, h2]
  · have hm2gt : 2 < m := not_le.mp hm2
    have hm2pos : 0 < m - 2 := sub_pos.mpr hm2gt
    let p : ℝ := (m - 1) / (m - 2)
    let q : ℝ := m - 1
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [p]; rw [one_lt_div hm2pos]; linarith, ?_⟩
      dsimp [p, q]
      field_simp [hm1.ne', hm2pos.ne']
      ring
    let c₀ : ℝ :=
      (4 : ℝ) ^ ((m - 2) / (m - 1)) * (2 : ℝ) ^ (_root_.PorousMedium.bcpExponent d m) / vUnit
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let c_half : ℝ := (p / 2) ^ ((m - 2) / (m - 1))
    have hchalf : 0 < c_half := Real.rpow_pos_of_pos (by dsimp [p]; positivity) _
    let c₁ : ℝ := 1 / ((d : ℝ) + 2)
    let c₂ : ℝ := 2 * (c₀ / c_half) ^ (m - 1) / q
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp [c₂, q]; positivity
    refine ⟨c₁ + c₂, add_pos hc₁ hc₂, fun {u C r R} hu_nonneg hu_Lp hC hu_lap hr hR ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    let A : ℝ := (_root_.PorousMedium.bcpNorm d m r u).toReal
    have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
    let f : ℝ → ℝ := fun s ↦
      ((eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal) ^ (m - 1) / s ^ 2
    have hf_bdd : BddAbove (f '' Set.Ici R) := by
      refine ⟨((eLpNorm u ⊤ volume).toReal) ^ (m - 1) / R ^ 2, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs' : R ≤ s := hs
      have hspos : 0 < s := lt_of_lt_of_le hRpos hs'
      have hmono : (eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal ≤
          (eLpNorm u ⊤ volume).toReal :=
        ENNReal.toReal_mono hu_Lp.eLpNorm_lt_top.ne
          (eLpNorm_mono_measure u Measure.restrict_le_self)
      have hpow : ((eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) s))).toReal) ^ (m - 1) ≤
          ((eLpNorm u ⊤ volume).toReal) ^ (m - 1) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hmono hm1.le
      exact (div_le_div_of_nonneg_right hpow (sq_nonneg s)).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (sq_pos_of_pos hRpos) (by nlinarith [hs', hRpos]))
    let S : ℝ := sSup (f '' Set.Ici R)
    have hS_ge : ∀ s ≥ R, f s ≤ S := fun s hs ↦ le_csSup hf_bdd ⟨s, hs, rfl⟩
    have hS_nonneg : 0 ≤ S :=
      (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (sq_nonneg R)).trans
        (hS_ge R le_rfl)
    refine (hS_ge R le_rfl).trans ?_
    refine optimize_lambda_bound (d := d) hm hC hA_nonneg hc₁ hc₂ fun lam hlam_pos hlam_le1 ↦ ?_
    have hS_step : ∀ s ≥ R, f s ≤
        C * lam ^ 2 / (2 * ((d : ℝ) + 2)) +
          c₀ * S ^ ((m - 2) / (m - 1)) * A * lam ^ (-(d : ℝ)) := by
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hRpos hs
      let ρ : ℝ := lam * s
      have hρ_pos : 0 < ρ := mul_pos hlam_pos hspos
      have h2s_gt : r < 2 * s := by linarith
      have hint_2s : ∫ z in closedBall (0 : E d) (2 * s), u z ≤
          (2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A :=
        setIntegral_closedBall_le_bcpNorm hm hu_nonneg hu_Lp hr h2s_gt
      let M2 : ℝ := (eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) (2 * s)))).toReal
      have hM2_nonneg : 0 ≤ M2 := ENNReal.toReal_nonneg
      have hM2_lt : eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) (2 * s))) < ⊤ :=
        lt_of_le_of_lt (eLpNorm_mono_measure u Measure.restrict_le_self) hu_Lp.eLpNorm_lt_top
      have hu_le_M2 : ∀ᵐ z ∂(volume.restrict (closedBall (0 : E d) (2 * s))), u z ≤ M2 := by
        filter_upwards [ae_le_essSup (f := fun z ↦ ‖u z‖ₑ)
          (μ := volume.restrict (closedBall (0 : E d) (2 * s)))] with z hz
        have hz' : ‖u z‖ₑ ≤ eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) (2 * s))) := by
          rw [eLpNorm_exponent_top hu_Lp.aestronglyMeasurable.restrict, eLpNormEssSup]
          exact hz
        have h1 : ENNReal.ofReal (u z) ≤ ENNReal.ofReal M2 := by
          rw [ENNReal.ofReal_toReal hM2_lt.ne]
          calc ENNReal.ofReal (u z) = ‖u z‖ₑ := by
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nonneg z)]
            _ ≤ eLpNorm u ⊤ (volume.restrict (closedBall (0 : E d) (2 * s))) := hz'
        exact (ENNReal.ofReal_le_ofReal_iff hM2_nonneg).mp h1
      have hM2_pow : M2 ^ (m - 2) ≤ (4 : ℝ) ^ ((m - 2) / (m - 1)) *
          s ^ (2 * (m - 2) / (m - 1)) * S ^ ((m - 2) / (m - 1)) := by
        have hfs2 : M2 ^ (m - 1) / (2 * s) ^ 2 ≤ S := hS_ge (2 * s) (by linarith)
        have hM2m1 : M2 ^ (m - 1) ≤ (4 * s ^ 2) * S := by
          have h4s : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          rw [h4s, div_le_iff₀ (by positivity)] at hfs2
          linarith
        calc M2 ^ (m - 2) = (M2 ^ (m - 1)) ^ ((m - 2) / (m - 1)) := by
              rw [← Real.rpow_mul hM2_nonneg, mul_div_cancel₀ _ hm1.ne']
          _ ≤ (4 * s ^ 2 * S) ^ ((m - 2) / (m - 1)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hM2_nonneg _) hM2m1 (by positivity)
          _ = (4 : ℝ) ^ ((m - 2) / (m - 1)) * (s ^ 2) ^ ((m - 2) / (m - 1)) *
                S ^ ((m - 2) / (m - 1)) := by
              rw [Real.mul_rpow (by positivity) hS_nonneg,
                Real.mul_rpow (by positivity) (sq_nonneg s)]
          _ = (4 : ℝ) ^ ((m - 2) / (m - 1)) * s ^ (2 * (m - 2) / (m - 1)) *
                S ^ ((m - 2) / (m - 1)) := by
              congr 2
              rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hspos.le]
              congr 1; push_cast; ring
      have hae_mv : ∀ᵐ x₀ ∂(volume.restrict (closedBall (0 : E d) s)),
          (u x₀) ^ (m - 1) ≤
            C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) +
              M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) /
                (vUnit * ρ ^ d) := by
        have hmv_ae := ae_restrict_of_ae (s := closedBall (0 : E d) s)
          (ae_mean_value_bound_of_distributional_laplacian_lower_bound hu_nonneg hu_lap hρ_pos)
        filter_upwards [hmv_ae, ae_restrict_mem isClosed_closedBall.measurableSet] with x₀ hmv hx₀
        have hvol_b : volume.real (ball x₀ ρ) = vUnit * ρ ^ d := volume_ball_eq_omega x₀ hρ_pos.le
        have hvol_pos : 0 < vUnit * ρ ^ d := mul_pos hvUnit_pos (pow_pos hρ_pos d)
        have hsub_ball : closedBall x₀ ρ ⊆ closedBall (0 : E d) (2 * s) := by
          intro z hz
          rw [mem_closedBall, dist_zero_right]
          rw [mem_closedBall] at hz
          rw [mem_closedBall, dist_zero_right] at hx₀
          have htri : ‖z‖ ≤ dist z x₀ + ‖x₀‖ := by
            simpa [dist_eq_norm] using norm_add_le (z - x₀) x₀
          have hρs : ρ ≤ s := mul_le_of_le_one_left hspos.le hlam_le1
          linarith
        have hu_le_sub : ∀ᵐ z ∂(volume.restrict (closedBall x₀ ρ)), (u z) ^ (m - 1) ≤
            M2 ^ (m - 2) * u z := by
          filter_upwards [ae_mono (Measure.restrict_mono hsub_ball le_rfl) hu_le_M2] with z hz
          have hsplit : (u z) ^ (m - 1) = (u z) ^ (m - 2) * u z := by
            rcases (hu_nonneg z).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hm1.ne', mul_zero]
            · calc (u z) ^ (m - 1) = (u z) ^ ((m - 2) + 1) := by ring_nf
                _ = (u z) ^ (m - 2) * (u z) ^ (1 : ℝ) := Real.rpow_add hpos _ _
                _ = (u z) ^ (m - 2) * u z := by rw [Real.rpow_one]
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hu_nonneg z) hz hm2pos.le) (hu_nonneg z)
        have hint_u : IntegrableOn u (closedBall x₀ ρ) volume :=
          (hu_Lp.locallyIntegrable le_top).integrableOn_isCompact (isCompact_closedBall _ _)
        have hint_le : ∫ z in closedBall x₀ ρ, (u z) ^ (m - 1) ≤
            M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) := by
          calc ∫ z in closedBall x₀ ρ, (u z) ^ (m - 1)
              ≤ ∫ z in closedBall x₀ ρ, M2 ^ (m - 2) * u z :=
                integral_mono_ae (hu_lap.1.integrableOn_isCompact (isCompact_closedBall _ _))
                  (hint_u.const_mul _) hu_le_sub
            _ = M2 ^ (m - 2) * ∫ z in closedBall x₀ ρ, u z := integral_const_mul _ _
            _ ≤ M2 ^ (m - 2) * ∫ z in closedBall (0 : E d) (2 * s), u z :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set
                    ((hu_Lp.locallyIntegrable le_top).integrableOn_isCompact
                      (isCompact_closedBall _ _))
                    (ae_of_all _ hu_nonneg) hsub_ball.eventuallySubset)
                  (Real.rpow_nonneg hM2_nonneg _)
            _ ≤ M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) :=
                mul_le_mul_of_nonneg_left hint_2s (Real.rpow_nonneg hM2_nonneg _)
        rw [hvol_b] at hmv
        have hdiv := (le_div_iff₀' hvol_pos).mpr hmv
        rw [add_div, mul_div_cancel_right₀ _ hvol_pos.ne'] at hdiv
        linarith [div_le_div_of_nonneg_right hint_le hvol_pos.le]
      have hrhs_nonneg : 0 ≤ C * ρ ^ 2 / (2 * ((d : ℝ) + 2)) +
          M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) / (vUnit * ρ ^ d) :=
        add_nonneg (by positivity) (div_nonneg (mul_nonneg (Real.rpow_nonneg hM2_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) hA_nonneg)) (by positivity))
      have hnorm := eLpNorm_rpow_le_of_ae_le hm hu_nonneg hu_Lp hrhs_nonneg hae_mv
      have hdiv_s : f s ≤ (C * ρ ^ 2 / (2 * ((d : ℝ) + 2))) / s ^ 2 +
          (M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) / (vUnit * ρ ^ d)) /
            s ^ 2 := by
        dsimp [f]; rw [← add_div]; exact div_le_div_of_nonneg_right hnorm (sq_nonneg s)
      have h1 : (C * ρ ^ 2 / (2 * ((d : ℝ) + 2))) / s ^ 2 = C * lam ^ 2 / (2 * ((d : ℝ) + 2)) := by
        dsimp [ρ]; field_simp [hspos.ne']
      have h2 : (M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) /
            (vUnit * ρ ^ d)) / s ^ 2 ≤ c₀ * S ^ ((m - 2) / (m - 1)) * A * lam ^ (-(d : ℝ)) := by
        have hstep2 : (M2 ^ (m - 2) * ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) /
            (vUnit * ρ ^ d)) / s ^ 2 ≤
            (((4 : ℝ) ^ ((m - 2) / (m - 1)) * s ^ (2 * (m - 2) / (m - 1)) *
                S ^ ((m - 2) / (m - 1))) *
              ((2 * s) ^ (_root_.PorousMedium.bcpExponent d m) * A) / (vUnit * ρ ^ d)) / s ^ 2 := by
          gcongr
        refine hstep2.trans_eq ?_
        dsimp [ρ, c₀]
        rw [Real.mul_rpow two_pos.le hspos.le, mul_pow, ← Real.rpow_natCast s d,
          ← Real.rpow_natCast lam d, Real.rpow_neg hlam_pos.le,
          _root_.PorousMedium.bcpExponent_def, Real.rpow_add hspos]
        have hspow : s ^ (2 * (m - 2) / (m - 1)) * s ^ (2 / (m - 1)) = s ^ 2 := by
          rw [← Real.rpow_add hspos, ← Real.rpow_two]
          congr 1; field_simp [hm1.ne']; ring
        have hsd : (s ^ (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hspos _).ne'
        have hlamd : (lam ^ (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
        field_simp [hvUnit_pos.ne', hsd, hlamd, hspos.ne']
        calc s ^ (2 * (m - 2) / (m - 1)) * S ^ ((m - 2) / (m - 1)) * s ^ (2 / (m - 1)) * A
            = S ^ ((m - 2) / (m - 1)) * A *
                (s ^ (2 * (m - 2) / (m - 1)) * s ^ (2 / (m - 1))) := by ring
          _ = S ^ ((m - 2) / (m - 1)) * A * s ^ 2 := by rw [hspow]
      linarith
    have hS_le : S ≤ C * lam ^ 2 / (2 * ((d : ℝ) + 2)) +
        c₀ * S ^ ((m - 2) / (m - 1)) * A * lam ^ (-(d : ℝ)) :=
      csSup_le ⟨f R, ⟨R, le_rfl, rfl⟩⟩ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hS_step s hs
    have hyoung : c₀ * S ^ ((m - 2) / (m - 1)) * A * lam ^ (-(d : ℝ)) ≤
        S / 2 + (c₀ / c_half) ^ (m - 1) / q * A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1))) := by
      let a : ℝ := c_half * S ^ ((m - 2) / (m - 1))
      let b : ℝ := (c₀ / c_half) * (A * lam ^ (-(d : ℝ)))
      have ha : 0 ≤ a := mul_nonneg hchalf.le (Real.rpow_nonneg hS_nonneg _)
      have hb : 0 ≤ b := mul_nonneg (by positivity)
        (mul_nonneg hA_nonneg (Real.rpow_nonneg hlam_pos.le _))
      have hab : c₀ * S ^ ((m - 2) / (m - 1)) * A * lam ^ (-(d : ℝ)) = a * b := by
        dsimp [a, b]; field_simp [hchalf.ne']
      have hy := Real.young_inequality_of_nonneg ha hb hpq
      have hap : a ^ p / p = S / 2 := by
        dsimp [a, c_half, p]
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS_nonneg _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hS_nonneg]
        have he2 : (m - 2) / (m - 1) * ((m - 1) / (m - 2)) = 1 := by
          field_simp [hm1.ne', hm2pos.ne']
        rw [he2, Real.rpow_one, Real.rpow_one]
        have hp_pos : 0 < (m - 1) / (m - 2) := div_pos hm1 hm2pos
        field_simp [hp_pos.ne']
      have hbq : b ^ q / q = (c₀ / c_half) ^ (m - 1) / q * A ^ (m - 1) *
          lam ^ (-((d : ℝ) * (m - 1))) := by
        dsimp [b, q]
        rw [Real.mul_rpow (by positivity) (mul_nonneg hA_nonneg (Real.rpow_nonneg hlam_pos.le _)),
          Real.mul_rpow hA_nonneg (Real.rpow_nonneg hlam_pos.le _),
          ← Real.rpow_mul hlam_pos.le]
        have he : -(d : ℝ) * (m - 1) = -((d : ℝ) * (m - 1)) := by ring
        rw [he]; ring
      rw [hab, ← hap, ← hbq]
      exact hy
    have hc1_eq : 2 * (C * lam ^ 2 / (2 * ((d : ℝ) + 2))) = c₁ * C * lam ^ 2 := by
      dsimp [c₁]
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hd2]
    have hc2_eq : 2 * ((c₀ / c_half) ^ (m - 1) / q * A ^ (m - 1) *
        lam ^ (-((d : ℝ) * (m - 1)))) = c₂ * A ^ (m - 1) * lam ^ (-((d : ℝ) * (m - 1))) := by
      dsimp [c₂]; ring
    linarith

end PaperLib.PorousMedium
