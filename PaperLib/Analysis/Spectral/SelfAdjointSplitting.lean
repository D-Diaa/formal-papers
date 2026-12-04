/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactRiesz

import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
import PaperLib.Optimization.RobustControl.Rellich.Global
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Self-Adjoint Compact Riesz Splitting and Real-Analytic Rellich Perturbation

Real-analytic perturbation theory under standard Lean axioms for circle Riesz projections,
finite-rank projections, Hermitian matrix families, compact self-adjoint operators on complex
Hilbert spaces, and shifted resolvents:

## Main results

* `PaperLib.ContinuousLinearMap.analyticAt_circleRieszProjection_real`,
  `PaperLib.ContinuousLinearMap.analyticOnNhd_circleRieszProjection_real`: real-analyticity of
  `circleRieszProjection (T t) c R` via local power-series complexification and
  `ContinuousLinearMap.differentiableAt_circleRieszProjection`.
* `PaperLib.ContinuousLinearMap.exists_analyticOnNhd_orthonormal_frame_of_isStarProjection`:
  real-analytic orthonormal frame `e : Fin m → ℝ → H` of `range (P t)` near a finite-rank star
  projection.
* `PaperLib.Matrix.exists_analyticOnNhd_orthonormal_eigenvectors_of_isHermitian`: local Rellich
  eigenvalue and orthonormal eigenvector splitting via Lagrange spectral projectors and removable
  quotients.
* `PaperLib.IsCompactOperator.exists_analyticOnNhd_rellich_eigenvalues_of_isSelfAdjoint`: local
  real-analytic Rellich splitting for isolated nonzero eigenvalues of compact self-adjoint
  operators.
* `PaperLib.IsCompactOperator.exists_analyticOnNhd_shifted_resolvent_eigenvalues`,
  `PaperLib.ContinuousLinearMap.shifted_resolvent_eigenpair_iff`,
  `PaperLib.ContinuousLinearMap.shifted_resolvent_eigenpair_iff_of_mul_eq_one`: shifted-resolvent
  eigenvalue splitting (`μ⁻¹ - c`) and eigenpair equivalences for arbitrary shifts `c`.
* `PaperLib.Matrix.nonHermitian_branchPoint_not_analyticAt`: sharpness counterexample showing
  non-Hermitian analytic matrix families need not admit real-analytic eigenvalue branches.

## References

* F. Rellich, *Störungstheorie der Spektralzerlegung*, Math. Ann. **113** (1937), 600–619.
  DOI: `10.1007/bf01571652`.
* L. C. Rogers, *Derivatives of eigenvalues and eigenvectors*, AIAA J. **8** (1970), 943–944.
  DOI: `10.2514/3.5795`.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Berlin, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* R. Bhatia, *Matrix Analysis*, Springer, New York, 1997.
  DOI: `10.1007/978-1-4612-0653-8`.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Submodule Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ENNReal NNReal Real

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section AnalyticCircleRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Real-analyticity of the circle Riesz projection `t ↦ circleRieszProjection (T t) c R` at
`t₀ ∈ ℝ` whenever `T : ℝ → E →L[ℂ] E` is real-analytic at `t₀` and `Metric.sphere c R` lies in
`resolventSet ℂ (T t₀)` (`0 ≤ R`). -/
theorem analyticAt_circleRieszProjection_real {T : ℝ → E →L[ℂ] E} {t₀ : ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hT : AnalyticAt ℝ T t₀)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (T t₀)) :
    AnalyticAt ℝ (fun t ↦ circleRieszProjection (T t) c R) t₀ := by
  obtain ⟨p, r, hp⟩ := hT
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs0' : (0 : ℝ≥0) < s := ENNReal.coe_pos.mp hs0
  have hs_real : (0 : ℝ) < (s : ℝ) := hs0'
  have hsp : (s : ℝ≥0∞) < p.radius := hsr.trans_le hp.r_le
  let q : FormalMultilinearSeries ℂ ℂ (E →L[ℂ] E) :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p n fun _ ↦ (1 : ℝ))
  have hq_norm : ∀ n, ‖q n‖ ≤ ‖p n‖ := fun n ↦ by
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    calc ‖p n fun _ ↦ (1 : ℝ)‖
        ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ := (p n).le_opNorm _
      _ = ‖p n‖ := by simp
  have hq_sum : Summable fun n ↦ ‖q n‖ * (s : ℝ) ^ n :=
    (p.summable_norm_mul_pow hsp).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ mul_le_mul_of_nonneg_right (hq_norm n) (by positivity)
  have hs_le_q : (s : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable_norm hq_sum
  have hq_pos : 0 < q.radius := lt_of_lt_of_le hs0 hs_le_q
  let Ttilde : ℂ → E →L[ℂ] E := fun z ↦ q.sum (z - (t₀ : ℂ))
  have hq_ana : AnalyticOnNhd ℂ q.sum (Metric.eball 0 q.radius) :=
    (q.hasFPowerSeriesOnBall hq_pos).analyticOnNhd
  have hTtilde_ana : AnalyticOnNhd ℂ Ttilde (Metric.ball (t₀ : ℂ) s) := fun z hz ↦ by
    have hz_sub : z - (t₀ : ℂ) ∈ Metric.eball (0 : ℂ) q.radius := by
      refine Metric.eball_subset_eball hs_le_q ?_
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact Metric.mem_ball.mp hz
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - (t₀ : ℂ)) z := analyticAt_id.sub analyticAt_const
    exact (hq_ana _ hz_sub).comp_of_eq (g := q.sum) hsub rfl
  have hTtilde_eq : ∀ t ∈ Metric.ball t₀ s, Ttilde (t : ℂ) = T t := fun t ht ↦ by
    have ht_eb : t ∈ Metric.eball t₀ r :=
      Metric.eball_subset_eball hsr.le ((Metric.eball_coe (x := t₀) (ε := s)).symm ▸ ht)
    have hp_sum : HasSum (fun n ↦ (t - t₀) ^ n • (p n fun _ ↦ (1 : ℝ))) (T t) := by
      refine (hp.hasSum_sub ht_eb).congr_fun fun n ↦ ?_
      have hsm := (p n).map_smul_univ (fun _ ↦ t - t₀) (fun _ ↦ (1 : ℝ))
      simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] using hsm.symm
    have hz_eb : (t : ℂ) - (t₀ : ℂ) ∈ Metric.eball (0 : ℂ) q.radius := by
      refine Metric.eball_subset_eball hs_le_q ?_
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, ← Complex.ofReal_sub,
        Complex.norm_real, ← dist_eq_norm]
      exact Metric.mem_ball.mp ht
    have hq_sum_t : HasSum (fun n ↦ (t - t₀) ^ n • (p n fun _ ↦ (1 : ℝ))) (Ttilde (t : ℂ)) := by
      have h0 := (q.hasFPowerSeriesOnBall hq_pos).hasSum hz_eb
      rw [zero_add] at h0
      refine h0.congr_fun fun n ↦ ?_
      dsimp only [q]
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
        ← Complex.ofReal_sub, ← Complex.ofReal_pow]
      simpa only [Complex.coe_algebraMap] using
        (IsScalarTower.algebraMap_smul ℂ ((t - t₀) ^ n) (p n fun _ ↦ (1 : ℝ))).symm
    exact hq_sum_t.unique hp_sum
  have hTtilde_t₀ : Ttilde (t₀ : ℂ) = T t₀ := hTtilde_eq t₀ (Metric.mem_ball_self hs_real)
  have hres_t₀ : spectrum ℂ (Ttilde (t₀ : ℂ)) ⊆ (Metric.sphere c R)ᶜ := fun z hz hzs ↦ by
    rw [hTtilde_t₀] at hz
    exact (spectrum.notMem_iff.mpr (hres hzs)) hz
  obtain ⟨ε, hε, hsp_stab⟩ :=
    exists_pos_forall_spectrum_subset_of_isOpen Metric.isClosed_sphere.isOpen_compl hres_t₀
  have hTtilde_cont : ContinuousAt Ttilde (t₀ : ℂ) :=
    (hTtilde_ana (t₀ : ℂ) (Metric.mem_ball_self hs_real)).continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp <|
    hTtilde_cont.eventually (Metric.ball_mem_nhds (Ttilde (t₀ : ℂ)) hε)
  let δ := min (s : ℝ) δ₀
  have hδ : 0 < δ := lt_min hs_real hδ₀
  have hdiff_on : DifferentiableOn ℂ Ttilde (Metric.ball (t₀ : ℂ) δ) :=
    (hTtilde_ana.mono (Metric.ball_subset_ball (min_le_left _ _))).differentiableOn
  have hproj_diff : DifferentiableOn ℂ (fun z ↦ circleRieszProjection (Ttilde z) c R)
      (Metric.ball (t₀ : ℂ) δ) := fun z hz ↦
    (differentiableAt_circleRieszProjection Metric.isOpen_ball hdiff_on hz hR fun w hw ↦
      spectrum.notMem_iff.mp fun hsp ↦
        hsp_stab (Ttilde z) (by
          rw [← dist_eq_norm]
          exact hδ₀_ball z (Metric.ball_subset_ball (min_le_right _ _) hz)) hsp
          hw).differentiableWithinAt
  have hproj_ana_C : AnalyticAt ℂ (fun z ↦ circleRieszProjection (Ttilde z) c R) (t₀ : ℂ) :=
    (hproj_diff.analyticOnNhd Metric.isOpen_ball) (t₀ : ℂ) (Metric.mem_ball_self hδ)
  have hofReal : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) t₀ := Complex.ofRealCLM.analyticAt t₀
  have hproj_ana_R : AnalyticAt ℝ (fun t : ℝ ↦ circleRieszProjection (Ttilde (t : ℂ)) c R) t₀ :=
    (hproj_ana_C.restrictScalars (𝕜 := ℝ)).comp_of_eq hofReal rfl
  refine hproj_ana_R.congr ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  rw [hTtilde_eq t (Metric.ball_subset_ball (min_le_left _ _) ht)]

/-- `AnalyticOnNhd ℝ` form of `analyticAt_circleRieszProjection_real` on a subset `U ⊆ ℝ`. -/
theorem analyticOnNhd_circleRieszProjection_real {T : ℝ → E →L[ℂ] E} {U : Set ℝ} {c : ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hT : AnalyticOnNhd ℝ T U)
    (hres : ∀ t ∈ U, Metric.sphere c R ⊆ _root_.resolventSet ℂ (T t)) :
    AnalyticOnNhd ℝ (fun t ↦ circleRieszProjection (T t) c R) U :=
  fun t ht ↦ analyticAt_circleRieszProjection_real hR (hT t ht) (hres t ht)

end AnalyticCircleRiesz

section OrthonormalRieszFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- Given a real-analytic operator family `P : ℝ → H →L[ℂ] H` that is idempotent near `t₀` with
`P t₀` a finite-rank star projection of rank `m`, projecting a basis of `range (P t₀)` via `P t`
and applying complex Gram–Schmidt yields a real-analytic orthonormal frame spanning `range (P t)`
on `(t₀ - δ, t₀ + δ)`. -/
theorem exists_analyticOnNhd_orthonormal_frame_of_isStarProjection
    {P : ℝ → H →L[ℂ] H} {t₀ : ℝ} (hP_ana : AnalyticAt ℝ P t₀)
    (hP₀ : IsStarProjection (P t₀)) (hidem : ∀ᶠ t in 𝓝 t₀, P t * P t = P t)
    [FiniteDimensional ℂ (LinearMap.range (P t₀).toLinearMap)] :
    let m := Module.finrank ℂ (LinearMap.range (P t₀).toLinearMap)
    ∃ δ > 0, ∃ e : Fin m → ℝ → H,
      (∀ j, AnalyticOnNhd ℝ (e j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        Orthonormal ℂ (fun j ↦ e j t) ∧
        Submodule.span ℂ (Set.range fun j ↦ e j t) = LinearMap.range (P t).toLinearMap := by
  intro m
  let M₀ := LinearMap.range (P t₀).toLinearMap
  let b₀ : Module.Basis (Fin m) ℂ M₀ := Module.finBasis ℂ M₀
  let v : Fin m → H := fun j ↦ (b₀ j : H)
  have hv_li : LinearIndependent ℂ v := b₀.linearIndependent.map' M₀.subtype (ker_subtype M₀)
  have hv_fix : ∀ w ∈ M₀, P t₀ w = w := by
    rintro _ ⟨u, rfl⟩; simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP₀.isIdempotentElem u
  have hev_norm : ∀ᶠ t in 𝓝 t₀, ‖P t - P t₀‖ < 1 :=
    ((hP_ana.continuousAt.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hP_ana.eventually_analyticAt.and (hev_norm.and hidem))
  have hIoo : Ioo (t₀ - δ) (t₀ + δ) = Metric.ball t₀ δ := (Real.ball_eq_Ioo t₀ δ).symm
  let I := Ioo (t₀ - δ) (t₀ + δ)
  let x : Fin m → ℝ → H := fun j t ↦ P t (v j)
  have hx_ana : ∀ j, AnalyticOnNhd ℝ (x j) I := fun j t ht ↦
    analyticAt_clm_apply_complex (hball t (hIoo ▸ ht)).1 analyticAt_const
  have hx_li : ∀ t ∈ I, LinearIndependent ℂ (fun j ↦ x j t) := fun t ht ↦ by
    obtain ⟨_, hnorm_t, _⟩ := hball t (hIoo ▸ ht)
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ Fintype.linearIndependent_iff.mp hv_li c ?_
    let w : H := ∑ j : Fin m, c j • v j
    have hw_mem : w ∈ M₀ := sum_mem fun j _ ↦ smul_mem M₀ (c j) (b₀ j).2
    have hPw : P t w = 0 := by simpa only [w, map_sum, map_smul, x] using hc
    by_contra hw_ne
    have h1 : ‖w‖ = ‖(P t - P t₀) w‖ := by
      rw [sub_apply, hPw, hv_fix w hw_mem, zero_sub, norm_neg]
    have h2 := (P t - P t₀).le_opNorm w
    have h3 := mul_lt_mul_of_pos_right hnorm_t (norm_pos_iff.mpr hw_ne)
    linarith
  obtain ⟨he_ana, he_orth, he_span⟩ := analyticOnNhd_gramSchmidtNormed_complex hx_ana hx_li
  refine ⟨δ, hδ, fun j t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) j, he_ana,
    fun t ht ↦ ⟨he_orth t ht, ?_⟩⟩
  obtain ⟨_, hnorm_t, hidem_t⟩ := hball t (hIoo ▸ ht)
  rw [he_span t ht]
  have hspan_le : Submodule.span ℂ (Set.range fun k ↦ x k t) ≤ LinearMap.range (P t).toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact ⟨v k, rfl⟩)
  have hdim_Pt : Module.finrank ℂ (LinearMap.range (P t).toLinearMap) = m :=
    finrank_range_eq_of_isStarProjection_norm_sub_lt hidem_t hP₀ hnorm_t
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have : IsEmpty (Fin m) := hm0 ▸ Fin.isEmpty
    have hP₀_zero : P t₀ = 0 := by
      ext y
      have hy : (⟨P t₀ y, ⟨y, rfl⟩⟩ : M₀) = 0 := by rw [← b₀.sum_repr ⟨P t₀ y, ⟨y, rfl⟩⟩]; simp
      exact congrArg Subtype.val hy
    have hPt_zero : P t = 0 := by
      ext y
      by_contra hy_ne
      have h1 : ‖P t y‖ = ‖P t (P t y)‖ :=
        congrArg norm (by simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hidem_t y).symm)
      have h2 : ‖P t (P t y)‖ ≤ ‖P t‖ * ‖P t y‖ := (P t).le_opNorm (P t y)
      have h3 : ‖P t‖ < 1 := by simpa [hP₀_zero] using hnorm_t
      nlinarith [norm_pos_iff.mpr hy_ne]
    simp [hPt_zero, Set.range_eq_empty]
  · have : Module.Finite ℂ (LinearMap.range (P t).toLinearMap) :=
      Module.finite_of_finrank_pos (hdim_Pt.symm ▸ hm_pos)
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    rw [finrank_span_eq_card (hx_li t ht), Fintype.card_fin, hdim_Pt]

end OrthonormalRieszFrame

end PaperLib.ContinuousLinearMap

namespace PaperLib.Matrix

open _root_.Matrix

section RemovableQuotient

private lemma nhdsNE_neBot_real (t₀ : ℝ) : (𝓝[≠] t₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨t₀ + ε / 2, ne_of_gt (by linarith), by
      rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith⟩

private lemma eventually_eq_nhds_of_nhdsNE {β : Type*} [TopologicalSpace β] [T2Space β]
    {f g : ℝ → β} {t₀ : ℝ} (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀)
    (h : ∀ᶠ t in 𝓝[≠] t₀, f t = g t) : ∀ᶠ t in 𝓝 t₀, f t = g t := by
  have := nhdsNE_neBot_real t₀
  have h0 : f t₀ = g t₀ := tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.EventuallyEq.symm h))
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with t ht
  rcases eq_or_ne t t₀ with rfl | hne
  · exact h0
  · exact ht hne

private lemma exists_analyticAt_of_inv_smul_bounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℝ → ℝ} {f : ℝ → F} {t₀ C : ℝ}
    (hd : AnalyticAt ℝ d t₀) (hf : AnalyticAt ℝ f t₀) (hd_nz : ¬ ∀ᶠ t in 𝓝 t₀, d t = 0)
    (hbdd : ∀ᶠ t in 𝓝[≠] t₀, ‖(d t)⁻¹ • f t‖ ≤ C) :
    ∃ q : ℝ → F, AnalyticAt ℝ q t₀ ∧ ∀ᶠ t in 𝓝[≠] t₀, q t = (d t)⁻¹ • f t := by
  have := nhdsNE_neBot_real t₀
  obtain ⟨p, u, hu_ana, hu_ne, hu_eq⟩ := hd.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hd_nz
  have hu_nz : ∀ᶠ t in 𝓝 t₀, u t ≠ 0 := hu_ana.continuousAt.eventually_ne hu_ne
  have hfu_ana : AnalyticAt ℝ (fun t ↦ (u t)⁻¹ • f t) t₀ := (hu_ana.inv hu_ne).smul hf
  by_cases hfu_zero : ∀ᶠ t in 𝓝 t₀, (u t)⁻¹ • f t = 0
  · refine ⟨0, analyticAt_const, ?_⟩
    filter_upwards [hu_nz.filter_mono nhdsWithin_le_nhds,
      hfu_zero.filter_mono nhdsWithin_le_nhds] with t hut hfut
    have hf0 : f t = 0 := by
      rw [← one_smul ℝ (f t), ← mul_inv_cancel₀ hut, mul_smul, hfut, smul_zero]
    simp [hf0]
  · obtain ⟨n, v, hv_ana, hv_ne, hv_eq⟩ :=
      hfu_ana.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hfu_zero
    have hquot : ∀ᶠ t in 𝓝[≠] t₀,
        (d t)⁻¹ • f t = ((t - t₀) ^ p)⁻¹ • (t - t₀) ^ n • v t := by
      filter_upwards [hu_eq.filter_mono nhdsWithin_le_nhds,
        hv_eq.filter_mono nhdsWithin_le_nhds, hu_nz.filter_mono nhdsWithin_le_nhds]
        with t hdt hvt hut
      have hf_eq : f t = u t • ((t - t₀) ^ n • v t) := by
        rw [← hvt, smul_smul, mul_inv_cancel₀ hut, one_smul]
      have hu_c : (u t)⁻¹ • (u t • ((t - t₀) ^ n • v t)) = (t - t₀) ^ n • v t := by
        rw [smul_smul, inv_mul_cancel₀ hut, one_smul]
      rw [hdt, smul_eq_mul, hf_eq, mul_inv, mul_smul, hu_c]
    have hp_le_n : p ≤ n := by
      by_contra! hlt
      have hv_ub : ∀ᶠ t in 𝓝[≠] t₀, ‖v t‖ ≤ |t - t₀| ^ (p - n) * max C 0 := by
        filter_upwards [self_mem_nhdsWithin, hquot, hbdd] with t ht_ne hqt hbd
        have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
        have hsc : (t - t₀) ^ (p - n) * ((t - t₀) ^ p)⁻¹ * (t - t₀) ^ n = 1 := by
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hlt.le,
            mul_inv_cancel₀ (pow_ne_zero p hsub)]
        have h1 : v t = (t - t₀) ^ (p - n) • ((d t)⁻¹ • f t) := by
          symm; rw [hqt, smul_smul, smul_smul, hsc, one_smul]
        calc ‖v t‖ = |t - t₀| ^ (p - n) * ‖(d t)⁻¹ • f t‖ := by
              rw [h1, norm_smul, norm_pow, Real.norm_eq_abs]
          _ ≤ |t - t₀| ^ (p - n) * max C 0 :=
              mul_le_mul_of_nonneg_left (hbd.trans (le_max_left C 0)) (by positivity)
      have hlim_v : Tendsto (fun t ↦ ‖v t‖) (𝓝[≠] t₀) (𝓝 ‖v t₀‖) :=
        hv_ana.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_0 : Tendsto (fun t : ℝ ↦ |t - t₀| ^ (p - n) * max C 0) (𝓝[≠] t₀) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ |t - t₀| ^ (p - n) * max C 0) t₀ :=
          (((continuousAt_id.sub continuousAt_const).abs).pow (p - n)).mul continuousAt_const
        simpa [zero_pow (Nat.sub_pos_of_lt hlt).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (norm_pos_iff.mpr hv_ne).not_ge (le_of_tendsto_of_tendsto hlim_v hlim_0 hv_ub)
    refine ⟨fun t ↦ (t - t₀) ^ (n - p) • v t,
      ((analyticAt_id.sub analyticAt_const).pow (n - p)).smul hv_ana, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hquot] with t ht_ne hqt
    have hn_split : (t - t₀) ^ n = (t - t₀) ^ p * (t - t₀) ^ (n - p) := by
      rw [← pow_add, Nat.add_sub_of_le hp_le_n]
    rw [hqt, hn_split, mul_smul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero p (sub_ne_zero.mpr ht_ne)), one_smul]

private lemma aeval_diagonal {m : ℕ} (d : Fin m → ℂ) (p : ℂ[X]) :
    Polynomial.aeval (diagonal d) p = diagonal (fun k ↦ p.eval (d k)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq, diagonal_add]
  | monomial n a =>
    ext i j
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      diagonal_pow, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private lemma count_charpoly_eq_card_filter {m : ℕ} {a b : Fin m → ℝ}
    (h : ∏ i : Fin m, (X - C (a i : ℂ)) = ∏ j : Fin m, (X - C (b j : ℂ))) (x : ℝ) :
    (Finset.univ.filter fun i ↦ a i = x).card = (Finset.univ.filter fun j ↦ b j = x).card := by
  have hroots : ∀ c : Fin m → ℝ, (∏ i : Fin m, (X - C (c i : ℂ))).roots =
      (Finset.univ : Finset (Fin m)).val.map fun i ↦ (c i : ℂ) := fun c ↦ by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hcnt : ∀ (s : Finset (Fin m)) (c : Fin m → ℝ),
      Multiset.count (x : ℂ) (s.val.map fun i ↦ (c i : ℂ)) = (s.filter fun i ↦ c i = x).card := by
    intro s c; induction s using Finset.induction with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.insert_val_of_notMem hk, Multiset.map_cons, Multiset.count_cons,
        Finset.filter_insert]
      by_cases hx : c k = x <;> simp [hk, ih, hx, Ne.symm, Complex.ofReal_inj]
  have hc := congrArg (Multiset.count (x : ℂ)) ((hroots a).symm.trans (h ▸ hroots b))
  rwa [hcnt, hcnt] at hc

private lemma analyticAt_aeval_matrix {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ}
    (hA : AnalyticAt ℝ (fun t ↦ toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A t)) t₀)
    {s : Finset (Fin m)} {μ : Fin m → ℝ → ℝ} (hμ : ∀ r ∈ s, AnalyticAt ℝ (μ r) t₀) :
    AnalyticAt ℝ (fun t ↦ toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
      (Polynomial.aeval (A t) (∏ r ∈ s, (X - C (μ r t : ℂ))))) t₀ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, map_one]; exact analyticAt_const
  | @insert a s ha ih =>
    have hrec : ∀ t, toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
        (Polynomial.aeval (A t) (∏ r ∈ insert a s, (X - C (μ r t : ℂ)))) =
        (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A t) -
          (μ a t : ℂ) • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) *
        toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
          (Polynomial.aeval (A t) (∏ r ∈ s, (X - C (μ r t : ℂ)))) := fun t ↦ by
      rw [Finset.prod_insert ha, map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
    simp_rw [hrec]
    exact (hA.sub (analyticAt_complex_smul ((Complex.ofRealCLM.analyticAt _).comp
      (hμ a (Finset.mem_insert_self a s))) analyticAt_const)).mul
      (ih fun r hr ↦ hμ r (Finset.mem_insert_of_mem hr))

/-- **Local Rellich Hermitian Eigenvector Theorem**: if `A : ℝ → Matrix (Fin m) (Fin m) ℂ` is
entrywise real-analytic at `t₀` and Hermitian in a neighborhood of `t₀`, there exist `δ > 0`,
real-analytic eigenvalue branches `μ : Fin m → ℝ → ℝ`, and a real-analytic orthonormal eigenbasis
`u : Fin m → ℝ → EuclideanSpace ℂ (Fin m)` on `(t₀ - δ, t₀ + δ)` such that
`(A t).charpoly = ∏ j, (X - C (μ j t : ℂ))` and `A t *ᵥ (u j t).ofLp = (μ j t : ℂ) • (u j t).ofLp`
for all `t ∈ (t₀ - δ, t₀ + δ)` and `j : Fin m`. -/
theorem exists_analyticOnNhd_orthonormal_eigenvectors_of_isHermitian {m : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t ↦ A t i j) t₀)
    (hHerm : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian) :
    ∃ δ > 0, ∃ (μ : Fin m → ℝ → ℝ) (u : Fin m → ℝ → EuclideanSpace ℂ (Fin m)),
      (∀ j, AnalyticOnNhd ℝ (μ j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, AnalyticOnNhd ℝ (u j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        Orthonormal ℂ (fun j ↦ u j t) ∧
        (A t).charpoly = ∏ j : Fin m, (X - C (μ j t : ℂ)) ∧
        ∀ j : Fin m, A t *ᵥ (u j t).ofLp = (μ j t : ℂ) • (u j t).ofLp := by
  classical
  have := nhdsNE_neBot_real t₀
  obtain ⟨δ₀, hδ₀, μ, hμ_ana, hμ_fac⟩ :=
    RobustControl.exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian hA hHerm
  have ht₀_I₀ : t₀ ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := ⟨by linarith, by linarith⟩
  let E_m := EuclideanSpace ℂ (Fin m)
  let A_op : ℝ → E_m →L[ℂ] E_m := fun t ↦ toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A t)
  have hA_op_ana : AnalyticAt ℝ A_op t₀ := by
    let Llin : (Fin m → Fin m → ℂ) →ₗ[ℝ] (E_m →L[ℂ] E_m) :=
      { toFun := fun M ↦ toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (_root_.Matrix.of M)
        map_add' := fun M₁ M₂ ↦ map_add (toEuclideanCLM (n := Fin m) (𝕜 := ℂ))
          (_root_.Matrix.of M₁) (_root_.Matrix.of M₂)
        map_smul' := fun r M ↦ map_smul (toEuclideanCLM (n := Fin m) (𝕜 := ℂ))
          (r : ℂ) (_root_.Matrix.of M) }
    exact (Llin.toContinuousLinearMap.analyticAt _).comp_of_eq
      (analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ hA i j) (by ext t x; rfl)
  let sameBranch : Fin m → Fin m → Prop := fun i j ↦ ∀ᶠ t in 𝓝 t₀, μ i t = μ j t
  have hsb_refl : ∀ i, sameBranch i i := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hsb_symm : ∀ {i j}, sameBranch i j → sameBranch j i := fun h ↦ h.mono fun _ ↦ Eq.symm
  have hsb_trans : ∀ {i j k}, sameBranch i j → sameBranch j k → sameBranch i k :=
    fun h1 h2 ↦ (h1.and h2).mono fun _ ⟨a, b⟩ ↦ a.trans b
  let repOf : Fin m → Fin m := fun j ↦ (Finset.univ.filter (sameBranch j)).min'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsb_refl j⟩⟩
  let reps : Finset (Fin m) := Finset.univ.filter fun r ↦ repOf r = r
  have hrep_sb : ∀ j, sameBranch (repOf j) j := fun j ↦
    hsb_symm (Finset.mem_filter.mp ((Finset.univ.filter (sameBranch j)).min'_mem _)).2
  have hrep_idem : ∀ j, repOf (repOf j) = repOf j := fun j ↦ le_antisymm
    (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb_refl _⟩))
    (Finset.le_min' _ _ _ fun k hk ↦ Finset.min'_le _ k <| Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hsb_trans (hsb_symm (hrep_sb j)) (Finset.mem_filter.mp hk).2⟩)
  have hrep_mem : ∀ j, repOf j ∈ reps := fun j ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_idem j⟩
  have hrep_eq_iff : ∀ i j, repOf i = repOf j ↔ sameBranch i j := fun i j ↦ by
    refine ⟨fun heq ↦ hsb_trans (hsb_symm (hrep_sb i)) (heq ▸ hrep_sb j), fun hij ↦ ?_⟩
    have hfilt : Finset.univ.filter (sameBranch i) = Finset.univ.filter (sameBranch j) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsb_trans (hsb_symm hij), hsb_trans hij⟩
    simp only [repOf, hfilt]
  have hsep_ev : ∀ᶠ t in 𝓝[≠] t₀, ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → μ r₁ t ≠ μ r₂ t := by
    refine (Filter.eventually_all_finset reps).mpr fun r₁ hr₁ ↦
      (Filter.eventually_all_finset reps).mpr fun r₂ hr₂ ↦ ?_
    by_cases hne : r₁ = r₂
    · exact Eventually.of_forall fun _ h ↦ (h hne).elim
    · have hnot_sb : ¬ sameBranch r₁ r₂ := fun hsb ↦ hne <| by
        rw [← (Finset.mem_filter.mp hr₁).2, ← (Finset.mem_filter.mp hr₂).2,
          (hrep_eq_iff r₁ r₂).mpr hsb]
      have hsub_ana := (hμ_ana r₁ t₀ ht₀_I₀).sub (hμ_ana r₂ t₀ ht₀_I₀)
      rcases hsub_ana.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
      · exact (hnot_sb (heq0.mono fun _ h ↦ sub_eq_zero.mp h)).elim
      · exact hne0.mono fun _ h _ ↦ sub_ne_zero.mp h
  let d_poly : Fin m → ℝ → ℝ := fun r t ↦ ∏ r' ∈ reps.erase r, (μ r t - μ r' t)
  let N_op : Fin m → ℝ → E_m →L[ℂ] E_m := fun r t ↦
    toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
      (Polynomial.aeval (A t) (∏ r' ∈ reps.erase r, (X - C (μ r' t : ℂ))))
  have hd_ana : ∀ r ∈ reps, AnalyticAt ℝ (d_poly r) t₀ := fun r _ ↦
    Finset.analyticAt_fun_prod _ fun r' _ ↦ (hμ_ana r t₀ ht₀_I₀).sub (hμ_ana r' t₀ ht₀_I₀)
  have hN_ana : ∀ r ∈ reps, AnalyticAt ℝ (N_op r) t₀ := fun r _ ↦
    analyticAt_aeval_matrix hA_op_ana fun r' _ ↦ hμ_ana r' t₀ ht₀_I₀
  have hpunct : ∀ᶠ t in 𝓝[≠] t₀,
      (∀ r ∈ reps, d_poly r t ≠ 0 ∧ IsStarProjection ((d_poly r t)⁻¹ • N_op r t) ∧
        A_op t * ((d_poly r t)⁻¹ • N_op r t) = (μ r t : ℂ) • ((d_poly r t)⁻¹ • N_op r t) ∧
        Module.finrank ℂ (LinearMap.range ((d_poly r t)⁻¹ • N_op r t).toLinearMap) =
          (Finset.univ.filter fun j ↦ repOf j = r).card) ∧
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ →
        ((d_poly r₁ t)⁻¹ • N_op r₁ t) * ((d_poly r₂ t)⁻¹ • N_op r₂ t) = 0) := by
    have hsb_all : ∀ᶠ t in 𝓝 t₀, ∀ j : Fin m, μ (repOf j) t = μ j t :=
      Filter.eventually_all.mpr hrep_sb
    have hI₀_ev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := isOpen_Ioo.mem_nhds ht₀_I₀
    filter_upwards [hsep_ev, hI₀_ev.filter_mono nhdsWithin_le_nhds,
      hHerm.filter_mono nhdsWithin_le_nhds, hsb_all.filter_mono nhdsWithin_le_nhds]
      with t hsep ht_I₀ hHt hsb_t
    have hchart : (A t).charpoly = ∏ j : Fin m, (X - C (μ j t : ℂ)) := hμ_fac t ht_I₀
    let ev := hHt.eigenvalues
    have hev_char : (∏ i : Fin m, (X - C (ev i : ℂ))) = ∏ j : Fin m, (X - C (μ j t : ℂ)) := by
      have h1 : (A t).charpoly = ∏ i : Fin m, (X - C (ev i : ℂ)) := by
        simpa only [Complex.coe_algebraMap] using hHt.charpoly_eq
      exact h1.symm.trans hchart
    have hd_ne : ∀ r ∈ reps, d_poly r t ≠ 0 := fun r hr ↦ Finset.prod_ne_zero_iff.mpr fun r' hr' ↦
      sub_ne_zero.mpr <|
        hsep r hr r' (Finset.mem_of_mem_erase hr') (Finset.ne_of_mem_erase hr').symm
    let U := hHt.eigenvectorUnitary
    let Φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin m) (Fin m) ℂ) U
    have hspec_eq : A t = Φ (diagonal fun k ↦ (ev k : ℂ)) := hHt.spectral_theorem
    have hev_in_reps : ∀ k : Fin m, ∃ r ∈ reps, ev k = μ r t := fun k ↦ by
      have hcnt : 0 < (Finset.univ.filter fun i ↦ ev i = ev k).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
      rw [count_charpoly_eq_card_filter hev_char] at hcnt
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcnt
      exact ⟨repOf j, hrep_mem j, ((Finset.mem_filter.mp hj).2.symm.trans (hsb_t j).symm)⟩
    let ind : Fin m → Fin m → ℂ := fun r k ↦ if ev k = μ r t then 1 else 0
    have hQr_eq : ∀ r ∈ reps, (d_poly r t)⁻¹ • N_op r t =
        toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Φ (diagonal (ind r))) := fun r hr ↦ by
      have hd_c : ((d_poly r t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_ne r hr)
      let L_r : ℂ[X] := C (((d_poly r t : ℝ) : ℂ)⁻¹) * ∏ r' ∈ reps.erase r, (X - C (μ r' t : ℂ))
      have h1 : (d_poly r t)⁻¹ • N_op r t =
          toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Polynomial.aeval (A t) L_r) := by
        dsimp only [N_op, L_r]
        rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          ← Complex.ofReal_inv, map_smul]
        ext x; exact (algebraMap_smul ℂ (d_poly r t)⁻¹ _).symm
      rw [h1]; congr 1
      have h2 : Polynomial.aeval (A t) L_r = Φ (diagonal fun k ↦ L_r.eval (ev k : ℂ)) := by
        let φ : Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
          Φ.toAlgEquiv.toAlgHom
        conv_lhs => rw [hspec_eq]
        change Polynomial.aeval (φ (diagonal fun k ↦ (ev k : ℂ))) L_r =
          φ (diagonal fun k ↦ L_r.eval (ev k : ℂ))
        rw [← aeval_diagonal]
        exact Polynomial.aeval_algHom_apply φ _ L_r
      rw [h2]; congr 2; ext k
      simp only [L_r, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, ind]
      split_ifs with hevk
      · rw [hevk, show (∏ x ∈ reps.erase r, ((μ r t : ℂ) - (μ x t : ℂ))) = (d_poly r t : ℂ) by
          simp [d_poly], inv_mul_cancel₀ hd_c]
      · obtain ⟨r₁, hr₁, hr₁_eq⟩ := hev_in_reps k
        have hr₁_ne : r₁ ≠ r := fun h ↦ hevk (hr₁_eq.trans (h ▸ rfl))
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr₁_ne, hr₁⟩) (by rw [hr₁_eq, sub_self]),
          mul_zero]
    refine ⟨fun r hr ↦ ⟨hd_ne r hr, ?_⟩, fun r₁ hr₁ r₂ hr₂ hr_ne ↦ ?_⟩
    · rw [hQr_eq r hr]
      have hind_idem : IsIdempotentElem (diagonal (ind r)) := by
        rw [IsIdempotentElem, diagonal_mul_diagonal]
        congr 1; ext k; dsimp only [ind]; by_cases hk : ev k = μ r t <;> simp [hk]
      have hind_sa : IsSelfAdjoint (diagonal (ind r)) := by
        rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
        congr 1; ext k; dsimp only [ind]; by_cases hk : ev k = μ r t <;> simp [hk]
      have hstar_mat : IsStarProjection (Φ (diagonal (ind r))) :=
        ⟨show Φ _ * Φ _ = Φ _ by rw [← map_mul, hind_idem.eq],
         show star (Φ _) = Φ _ by rw [← map_star, hind_sa.star_eq]⟩
      have hstar_clm : IsStarProjection
          (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Φ (diagonal (ind r)))) :=
        ⟨show _ * _ = _ by rw [← map_mul, hstar_mat.isIdempotentElem],
         show star _ = _ by rw [← map_star, hstar_mat.isSelfAdjoint]⟩
      have heig_clm : A_op t *
          toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Φ (diagonal (ind r))) =
          (μ r t : ℂ) •
            toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Φ (diagonal (ind r))) := by
        dsimp only [A_op]; rw [← map_mul, ← map_smul]; congr 1
        conv_lhs => rw [hspec_eq]
        rw [← map_mul, diagonal_mul_diagonal, ← map_smul]; congr 1; ext i j
        simp only [diagonal_apply, ind]
        split_ifs <;> simp_all
      have hrank : Module.finrank ℂ (LinearMap.range
          (toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
            (Φ (diagonal (ind r)))).toLinearMap) =
          (Finset.univ.filter fun j ↦ repOf j = r).card := by
        rw [coe_toEuclideanCLM_eq_toEuclideanLin,
          ← rank_eq_finrank_range_toEuclideanLin]
        have hu_det : IsUnit U.1.det := isUnit_iff_exists_inv.mpr
          ⟨(star U.1).det, by rw [← det_mul, mem_unitaryGroup_iff.mp U.2, det_one]⟩
        have hsu_det : IsUnit (star U.1).det := isUnit_iff_exists_inv'.mpr
          ⟨U.1.det, by rw [← det_mul, mem_unitaryGroup_iff.mp U.2, det_one]⟩
        have hrk1 : (Φ (diagonal (ind r))).rank = (diagonal (ind r)).rank := by
          rw [Unitary.conjStarAlgAut_apply, rank_mul_eq_left_of_isUnit_det _ _ hsu_det,
            rank_mul_eq_right_of_isUnit_det _ _ hu_det]
        rw [hrk1, rank_diagonal]
        have hcard1 : Fintype.card {i : Fin m // ind r i ≠ 0} =
            (Finset.univ.filter fun k ↦ ev k = μ r t).card := by
          rw [Fintype.card_subtype]; congr 1; ext k; dsimp only [ind]
          by_cases hk : ev k = μ r t <;> simp [hk]
        rw [hcard1, count_charpoly_eq_card_filter hev_char]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun heq ↦ by_contra fun hne_r ↦ hsep (repOf j) (hrep_mem j) r hr hne_r
          ((hsb_t j).trans heq), fun hrep ↦ (hsb_t j).symm.trans (hrep ▸ rfl)⟩
      exact ⟨hstar_clm, heig_clm, hrank⟩
    · rw [hQr_eq r₁ hr₁, hQr_eq r₂ hr₂, ← map_mul, ← map_mul, diagonal_mul_diagonal]
      have hdiag0 : (fun k ↦ ind r₁ k * ind r₂ k) = 0 := by
        ext k; dsimp only [ind, Pi.zero_apply]
        by_cases h1 : ev k = μ r₁ t
        · simp [h1, hsep r₁ hr₁ r₂ hr₂ hr_ne]
        · simp [h1]
      rw [hdiag0]; simp
  have hQ_ext : ∀ r : {x // x ∈ reps}, ∃ Qr : ℝ → E_m →L[ℂ] E_m,
      AnalyticAt ℝ Qr t₀ ∧ ∀ᶠ t in 𝓝[≠] t₀, Qr t = (d_poly r.1 t)⁻¹ • N_op r.1 t := fun r ↦ by
    have hd_nz : ¬ ∀ᶠ t in 𝓝 t₀, d_poly r.1 t = 0 := fun hz ↦ by
      obtain ⟨s, hs1, hs2⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hpunct).exists
      exact (hs2.1 r.1 r.2).1 hs1
    exact exists_analyticAt_of_inv_smul_bounded (hd_ana r.1 r.2) (hN_ana r.1 r.2) hd_nz
      (hpunct.mono fun t ht ↦
        ContinuousLinearMap.norm_le_one_of_isStarProjection (ht.1 r.1 r.2).2.1)
  choose Qr hQr_ana hQr_punct using hQ_ext
  have hcont_star : Continuous (star : (E_m →L[ℂ] E_m) → (E_m →L[ℂ] E_m)) :=
    ContinuousLinearMap.adjoint.continuous.congr fun B ↦
      (ContinuousLinearMap.star_eq_adjoint B).symm
  have hQr_nhds : ∀ r : {x // x ∈ reps}, ∀ᶠ t in 𝓝 t₀,
      IsStarProjection (Qr r t) ∧ A_op t * Qr r t = (μ r.1 t : ℂ) • Qr r t := fun r ↦ by
    have hcQ := (hQr_ana r).continuousAt
    have hidem : ∀ᶠ t in 𝓝 t₀, Qr r t * Qr r t = Qr r t :=
      eventually_eq_nhds_of_nhdsNE (hcQ.mul hcQ) hcQ <| (hQr_punct r).and hpunct |>.mono
        fun t ⟨hq, hp⟩ ↦ by rw [hq]; exact (hp.1 r.1 r.2).2.1.isIdempotentElem
    have hsa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (Qr r t) :=
      eventually_eq_nhds_of_nhdsNE (hcont_star.continuousAt.comp hcQ) hcQ <|
        (hQr_punct r).and hpunct |>.mono fun t ⟨hq, hp⟩ ↦ by
          rw [hq]; exact (hp.1 r.1 r.2).2.1.isSelfAdjoint
    have heig : ∀ᶠ t in 𝓝 t₀, A_op t * Qr r t = (μ r.1 t : ℂ) • Qr r t :=
      eventually_eq_nhds_of_nhdsNE (hA_op_ana.continuousAt.mul hcQ)
        ((Complex.continuous_ofReal.continuousAt.comp
          (hμ_ana r.1 t₀ ht₀_I₀).continuousAt).smul hcQ) <|
        (hQr_punct r).and hpunct |>.mono fun t ⟨hq, hp⟩ ↦ by rw [hq]; exact (hp.1 r.1 r.2).2.2.1
    exact (hidem.and hsa).and heig |>.mono fun _ ⟨⟨hi, hs⟩, he⟩ ↦ ⟨⟨hi, hs⟩, he⟩
  have hQr_orth_nhds : ∀ r₁ r₂ : {x // x ∈ reps}, r₁ ≠ r₂ →
      ∀ᶠ t in 𝓝 t₀, Qr r₁ t * Qr r₂ t = 0 := fun r₁ r₂ hne ↦
    eventually_eq_nhds_of_nhdsNE ((hQr_ana r₁).continuousAt.mul (hQr_ana r₂).continuousAt)
      continuousAt_const <| ((hQr_punct r₁).and (hQr_punct r₂)).and hpunct |>.mono
      fun t ⟨⟨hq1, hq2⟩, hp⟩ ↦ by
        rw [hq1, hq2]; exact hp.2 r₁.1 r₁.2 r₂.1 r₂.2 (fun h ↦ hne (Subtype.ext h))
  have hQr_rank0 : ∀ r : {x // x ∈ reps},
      Module.finrank ℂ (LinearMap.range (Qr r t₀).toLinearMap) =
        (Finset.univ.filter fun j ↦ repOf j = r.1).card := fun r ↦ by
    have hlt : ∀ᶠ t in 𝓝 t₀, ‖Qr r t - Qr r t₀‖ < 1 :=
      (((hQr_ana r).continuousAt.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simp))
    have hcomb := (((hlt.and (hQr_nhds r)).filter_mono nhdsWithin_le_nhds).and (hQr_punct r)).and
      hpunct
    obtain ⟨s, ⟨⟨hlt_s, hpr_s⟩, hq_s⟩, hp_s⟩ := hcomb.exists
    rw [← ContinuousLinearMap.finrank_range_eq_of_isStarProjection_norm_sub_lt
      hpr_s.1.isIdempotentElem (hQr_nhds r).self_of_nhds.1 hlt_s, hq_s]
    exact (hp_s.1 r.1 r.2).2.2.2
  have hframes : ∀ r : {x // x ∈ reps}, ∃ δr > 0,
      ∃ wr : Fin (Module.finrank ℂ (LinearMap.range (Qr r t₀).toLinearMap)) → ℝ → E_m,
        (∀ l, AnalyticOnNhd ℝ (wr l) (Ioo (t₀ - δr) (t₀ + δr))) ∧
        ∀ t ∈ Ioo (t₀ - δr) (t₀ + δr), Orthonormal ℂ (fun l ↦ wr l t) ∧
          Submodule.span ℂ (Set.range fun l ↦ wr l t) = LinearMap.range (Qr r t).toLinearMap :=
    fun r ↦
      PaperLib.ContinuousLinearMap.exists_analyticOnNhd_orthonormal_frame_of_isStarProjection
        (hQr_ana r) (hQr_nhds r).self_of_nhds.1
        ((hQr_nhds r).mono fun _ h ↦ h.1.isIdempotentElem)
  choose δr hδr wr hwr_ana hwr_prop using hframes
  have hev_all : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) ∧
      (∀ r : {x // x ∈ reps}, t ∈ Ioo (t₀ - δr r) (t₀ + δr r)) ∧
      (∀ j : Fin m, μ (repOf j) t = μ j t) ∧
      (∀ r : {x // x ∈ reps}, IsStarProjection (Qr r t) ∧
        A_op t * Qr r t = (μ r.1 t : ℂ) • Qr r t) ∧
      (∀ r₁ r₂ : {x // x ∈ reps}, r₁ ≠ r₂ → Qr r₁ t * Qr r₂ t = 0) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := isOpen_Ioo.mem_nhds ht₀_I₀
    have h2 : ∀ᶠ t in 𝓝 t₀, ∀ r : {x // x ∈ reps}, t ∈ Ioo (t₀ - δr r) (t₀ + δr r) :=
      Filter.eventually_all.mpr fun r ↦
        isOpen_Ioo.mem_nhds ⟨by linarith [hδr r], by linarith [hδr r]⟩
    have h5 : ∀ᶠ t in 𝓝 t₀, ∀ r₁ r₂ : {x // x ∈ reps}, r₁ ≠ r₂ → Qr r₁ t * Qr r₂ t = 0 :=
      Filter.eventually_all.mpr fun r₁ ↦ Filter.eventually_all.mpr fun r₂ ↦ by
        by_cases hne : r₁ = r₂
        · exact Eventually.of_forall fun _ h ↦ (h hne).elim
        · exact (hQr_orth_nhds r₁ r₂ hne).mono fun _ h _ ↦ h
    exact h1.and (h2.and ((Filter.eventually_all.mpr hrep_sb).and
      ((Filter.eventually_all.mpr hQr_nhds).and h5)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  have hIoo : Ioo (t₀ - δ) (t₀ + δ) = Metric.ball t₀ δ := (Real.ball_eq_Ioo t₀ δ).symm
  let eqv : ∀ r : {x // x ∈ reps}, {j : Fin m // repOf j = r.1} ≃
      Fin (Module.finrank ℂ (LinearMap.range (Qr r t₀).toLinearMap)) :=
    fun r ↦ Fintype.equivFinOfCardEq (by rw [hQr_rank0 r, Fintype.card_subtype])
  let u : Fin m → ℝ → E_m := fun j t ↦
    let r : {x // x ∈ reps} := ⟨repOf j, hrep_mem j⟩
    wr r (eqv r ⟨j, rfl⟩) t
  refine ⟨δ, hδ, μ, u,
    fun j ↦ (hμ_ana j).mono fun t ht ↦ (hball t (hIoo.subset ht)).1,
    fun j ↦ (hwr_ana ⟨repOf j, hrep_mem j⟩ _).mono fun t ht ↦ (hball t (hIoo.subset ht)).2.1 _,
    fun t ht ↦ ?_⟩
  obtain ⟨ht0, htr, hsb_t, hQr_t, hQr_orth_t⟩ := hball t (hIoo.subset ht)
  have hu_fix : ∀ j : Fin m, Qr ⟨repOf j, hrep_mem j⟩ t (u j t) = u j t := fun j ↦ by
    let r : {x // x ∈ reps} := ⟨repOf j, hrep_mem j⟩
    have hmem : u j t ∈ LinearMap.range (Qr r t).toLinearMap := by
      rw [← (hwr_prop r t (htr r)).2]; exact Submodule.subset_span ⟨eqv r ⟨j, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    rw [← (hy : Qr r t y = u j t)]
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hQr_t r).1.isIdempotentElem y
  have hsub_eq : ∀ (r₁ r₂ : {x // x ∈ reps}), r₁ = r₂ →
      ∀ (k : Fin m) (hk1 : repOf k = r₁.1) (hk2 : repOf k = r₂.1),
        wr r₁ (eqv r₁ ⟨k, hk1⟩) t = wr r₂ (eqv r₂ ⟨k, hk2⟩) t := by
    rintro r₁ _ rfl k _ _; rfl
  have horth : Orthonormal ℂ (fun j ↦ u j t) := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hrep : repOf i = repOf j
    · let ri : {x // x ∈ reps} := ⟨repOf i, hrep_mem i⟩
      have hu_j : u j t = wr ri (eqv ri ⟨j, hrep.symm⟩) t :=
        (hsub_eq ri ⟨repOf j, hrep_mem j⟩ (Subtype.ext hrep) j hrep.symm rfl).symm
      change ⟪wr ri (eqv ri ⟨i, rfl⟩) t, u j t⟫_ℂ = if i = j then 1 else 0
      rw [hu_j, orthonormal_iff_ite.mp (hwr_prop ri t (htr ri)).1]
      simp [(eqv ri).injective.eq_iff, Subtype.ext_iff]
    · have hij : i ≠ j := fun h ↦ hrep (h ▸ rfl)
      simp only [hij, ↓reduceIte]
      let ri : {x // x ∈ reps} := ⟨repOf i, hrep_mem i⟩
      let rj : {x // x ∈ reps} := ⟨repOf j, hrep_mem j⟩
      have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hQr_t ri).1.isSelfAdjoint
      rw [← hu_fix i, ← hu_fix j]
      change ⟪(Qr ri t : E_m →ₗ[ℂ] E_m) (u i t), Qr rj t (u j t)⟫_ℂ = 0
      rw [hsymm]
      change ⟪u i t, (Qr ri t * Qr rj t) (u j t)⟫_ℂ = 0
      rw [hQr_orth_t ri rj (fun h ↦ hrep (congrArg Subtype.val h)), zero_apply, inner_zero_right]
  refine ⟨horth, hμ_fac t ht0, fun j ↦ ?_⟩
  let r : {x // x ∈ reps} := ⟨repOf j, hrep_mem j⟩
  have h1 := DFunLike.congr_fun (hQr_t r).2 (u j t)
  change A_op t (Qr r t (u j t)) = (μ r.1 t : ℂ) • Qr r t (u j t) at h1
  rw [hu_fix j, show r.1 = repOf j from rfl, hsb_t j] at h1
  rw [← ofLp_toEuclideanCLM (A t) (u j t)]
  exact congrArg WithLp.ofLp h1

end RemovableQuotient

end PaperLib.Matrix

namespace PaperLib.IsCompactOperator

section SelfAdjointRellichSplitting

private def rankOneBilin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] : H →L[ℝ] H →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ (innerSL ℂ u).smulRight v
          map_add' := fun _ _ ↦ by ext x; simp [smul_add]
          map_smul' := fun r v ↦ by
            ext x
            change ⟪u, x⟫_ℂ • (r • v) = r • (⟪u, x⟫_ℂ • v)
            rw [← algebraMap_smul ℂ r v, smul_comm, algebraMap_smul] }
      map_add' := fun _ _ ↦ by ext v x; simp [add_smul]
      map_smul' := fun r u ↦ by
        ext v x
        change ⟪r • u, x⟫_ℂ • v = r • (⟪u, x⟫_ℂ • v)
        rw [← algebraMap_smul ℂ r u, inner_smul_left, Complex.coe_algebraMap,
          Complex.conj_ofReal, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul] }
    1 fun u v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      change ‖⟪u, x⟫_ℂ • v‖ ≤ 1 * ‖u‖ * ‖v‖ * ‖x‖
      rw [norm_smul, one_mul]
      calc ‖⟪u, x⟫_ℂ‖ * ‖v‖ ≤ (‖u‖ * ‖x‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm u x) (norm_nonneg v)
        _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

private lemma isStarProjection_rankOneBilin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {u : H} (hu : ‖u‖ = 1) : IsStarProjection (rankOneBilin H u u) := by
  have hu2 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  refine ⟨by ext x; change ⟪u, ⟪u, x⟫_ℂ • u⟫_ℂ • u = ⟪u, x⟫_ℂ • u
             rw [inner_smul_right, hu2, mul_one],
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_⟩
  change ⟪⟪u, x⟫_ℂ • u, y⟫_ℂ = ⟪x, ⟪u, y⟫_ℂ • u⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_conj_symm x u, mul_comm]

private lemma sum_inner_smul_of_mem_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] {b : ι → H}
    (hb : Orthonormal ℂ b) (w : H) (hw : w ∈ Submodule.span ℂ (Set.range b)) :
    w = ∑ i : ι, ⟪b i, w⟫_ℂ • b i := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  congr 1; simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp hb]

private lemma mem_spectrum_of_apply_eq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : F →L[ℂ] F} {μ : ℂ} {v : F} (hv : v ≠ 0) (hTv : T v = μ • v) : μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]; intro hu
  have h0 : (algebraMap ℂ (F →L[ℂ] F) μ - T) v = 0 := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hTv, sub_self]
  let ui : F →L[ℂ] F := ((hu.unit⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)
  have h1 := congrArg ui h0
  rw [map_zero, ← mul_apply_eq_comp,
    show ui * (algebraMap ℂ (F →L[ℂ] F) μ - T) = 1 from hu.unit.inv_mul,
    one_apply_eq_self] at h1
  exact hv h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- **Rellich Spectral Splitting for Real-Analytic Compact Self-Adjoint Operators**: let
`K : ℝ → H →L[ℂ] H` be real-analytic at `t₀` and compact and self-adjoint on a neighborhood of
`t₀`, and let `μ₀ ≠ 0` be a real spectral value of `K t₀` of multiplicity
`m := finrank ℂ (eigenspace (K t₀) μ₀)`. Then `0 < m`, and there exist `δ > 0`, an isolating
radius `R > 0`, real-analytic eigenvalue branches `μ : Fin m → ℝ → ℝ`, a real-analytic orthonormal
eigenbasis `ψ : Fin m → ℝ → H` of `range (circleRieszProjection (K t) (μ₀ : ℂ) R)`, and rank-one
real-analytic orthogonal eigenprojections `P : Fin m → ℝ → H →L[ℂ] H` on `(t₀ - δ, t₀ + δ)`. -/
theorem exists_analyticOnNhd_rellich_eigenvalues_of_isSelfAdjoint
    {K : ℝ → H →L[ℂ] H} {t₀ : ℝ} (hK_ana : AnalyticAt ℝ K t₀)
    (hK_cpt : ∀ᶠ t in 𝓝 t₀, IsCompactOperator (K t))
    (hK_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (K t))
    {μ₀ : ℝ} (hμ₀_ne : μ₀ ≠ 0) (hμ₀_spec : (μ₀ : ℂ) ∈ spectrum ℂ (K t₀)) :
    let m := Module.finrank ℂ (Module.End.eigenspace (K t₀).toLinearMap (μ₀ : ℂ))
    0 < m ∧ ∃ (δ R : ℝ) (μ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → H)
        (P : Fin m → ℝ → H →L[ℂ] H),
      0 < δ ∧ 0 < R ∧
      (∀ j, AnalyticOnNhd ℝ (μ j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, AnalyticOnNhd ℝ (ψ j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, AnalyticOnNhd ℝ (P j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, μ j t₀ = μ₀) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        Metric.sphere (μ₀ : ℂ) R ⊆ _root_.resolventSet ℂ (K t) ∧
        Orthonormal ℂ (fun j ↦ ψ j t) ∧
        Submodule.span ℂ (Set.range fun j ↦ ψ j t) =
          LinearMap.range
            (ContinuousLinearMap.circleRieszProjection (K t) (μ₀ : ℂ) R).toLinearMap ∧
        (∀ j, (μ j t : ℂ) ∈ spectrum ℂ (K t) ∧ K t (ψ j t) = (μ j t : ℂ) • ψ j t) ∧
        (∀ j, IsStarProjection (P j t) ∧ (∀ x, P j t x = ⟪ψ j t, x⟫_ℂ • ψ j t) ∧
          K t * P j t = (μ j t : ℂ) • P j t ∧ P j t * K t = (μ j t : ℂ) • P j t) ∧
        (∀ i j, i ≠ j → P i t * P j t = 0) ∧
        ∑ j : Fin m, P j t = ContinuousLinearMap.circleRieszProjection (K t) (μ₀ : ℂ) R ∧
        spectrum ℂ (K t) ∩ Metric.ball (μ₀ : ℂ) R = Set.range (fun j ↦ (μ j t : ℂ)) := by
  intro m
  obtain ⟨R, hR_pos, hres₀, hiso₀, h0_cb⟩ :=
    hK_cpt.self_of_nhds.exists_circle_isIsolated_of_mem_spectrum_ne_zero hμ₀_spec
      (Complex.ofReal_ne_zero.mpr hμ₀_ne)
  have h0_ball : (0 : ℂ) ∉ Metric.ball (μ₀ : ℂ) R := fun h ↦ h0_cb (ball_subset_closedBall h)
  have hgeom₀ := hK_cpt.self_of_nhds.range_circleRieszProjection_eq_eigenspace_of_isSelfAdjoint
    hK_sa.self_of_nhds hμ₀_spec (Complex.ofReal_ne_zero.mpr hμ₀_ne) hR_pos hres₀ hiso₀
  let P_tot : ℝ → H →L[ℂ] H := fun t ↦ ContinuousLinearMap.circleRieszProjection (K t) (μ₀ : ℂ) R
  have hdim₀ : Module.finrank ℂ (LinearMap.range (P_tot t₀).toLinearMap) = m := by
    dsimp only [P_tot, m]; rw [hgeom₀.2.2.2.2.1]
  refine ⟨hdim₀ ▸ hgeom₀.2.2.2.2.2.1, ?_⟩
  obtain ⟨ε_sp, hε_sp, hsp_stab⟩ :=
    ContinuousLinearMap.exists_pos_forall_spectrum_subset_of_isOpen
      Metric.isClosed_sphere.isOpen_compl (fun z hzs hsp ↦ hzs (hres₀ hsp))
  have hev_res : ∀ᶠ t in 𝓝 t₀, Metric.sphere (μ₀ : ℂ) R ⊆ _root_.resolventSet ℂ (K t) :=
    (((hK_ana.continuousAt.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by simpa using hε_sp))).mono fun t ht z hzs ↦
      spectrum.notMem_iff.mp fun hsp ↦ hsp_stab (K t) ht hsp hzs
  have hP_tot_ana : AnalyticAt ℝ P_tot t₀ :=
    PaperLib.ContinuousLinearMap.analyticAt_circleRieszProjection_real hR_pos.le hK_ana hres₀
  have : FiniteDimensional ℂ (LinearMap.range (P_tot t₀).toLinearMap) := hgeom₀.2.2.2.1
  obtain ⟨δ_f, hδ_f, e_raw, he_raw_ana, he_raw_prop⟩ :=
    PaperLib.ContinuousLinearMap.exists_analyticOnNhd_orthonormal_frame_of_isStarProjection
      hP_tot_ana hgeom₀.2.1
      (hev_res.mono fun _ ht ↦ ContinuousLinearMap.circleRieszProjection_mul_self hR_pos ht)
  let eqv_m : Fin m ≃ Fin (Module.finrank ℂ (LinearMap.range (P_tot t₀).toLinearMap)) :=
    finCongr hdim₀.symm
  let e : Fin m → ℝ → H := fun j ↦ e_raw (eqv_m j)
  let A : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ Matrix.of fun i j ↦ ⟪e i t, K t (e j t)⟫_ℂ
  obtain ⟨δ_K, hδ_K, hball_K⟩ := Metric.eventually_nhds_iff_ball.mp hK_ana.eventually_analyticAt
  let δ₁ := min δ_f δ_K
  have hδ₁ : 0 < δ₁ := lt_min hδ_f hδ_K
  have ht₀_1 : t₀ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith, by linarith⟩
  have hI₁_f : Ioo (t₀ - δ₁) (t₀ + δ₁) ⊆ Ioo (t₀ - δ_f) (t₀ + δ_f) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ_f δ_K]) (by linarith [min_le_left δ_f δ_K])
  have hA_ana : ∀ i j, AnalyticAt ℝ (fun t ↦ A t i j) t₀ := fun i j ↦
    analyticOnNhd_frameMatrix (fun t ht ↦ hball_K t (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1, min_le_right δ_f δ_K], by linarith [ht.2, min_le_right δ_f δ_K]⟩))
      (fun k ↦ (he_raw_ana (eqv_m k)).mono hI₁_f) i j t₀ ht₀_1
  obtain ⟨δ_R, hδ_R, μ, u, hμ_ana, hu_ana, hRellich⟩ :=
    PaperLib.Matrix.exists_analyticOnNhd_orthonormal_eigenvectors_of_isHermitian hA_ana
      (hK_sa.mono fun t ht ↦ isHermitian_frameMatrix ht fun j ↦ e j t)
  have hev_f : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ_f) (t₀ + δ_f) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hev_R : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ_R) (t₀ + δ_R) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev_f.and (hev_R.and (hK_cpt.and (hK_sa.and hev_res))))
  have hIoo : Ioo (t₀ - δ) (t₀ + δ) = Metric.ball t₀ δ := (Real.ball_eq_Ioo t₀ δ).symm
  let I := Ioo (t₀ - δ) (t₀ + δ)
  let ψ : Fin m → ℝ → H := fun j t ↦ ∑ i : Fin m, (u j t i) • e i t
  let P : Fin m → ℝ → H →L[ℂ] H := fun j t ↦ rankOneBilin H (ψ j t) (ψ j t)
  have hψ_ana : ∀ j, AnalyticOnNhd ℝ (ψ j) I := fun j t ht ↦
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_complex_smul
      ((((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).analyticAt _).comp
        (hu_ana j t (hball t (hIoo.subset ht)).2.1))
      (he_raw_ana (eqv_m i) t (hball t (hIoo.subset ht)).1)
  have hP_ana : ∀ j, AnalyticOnNhd ℝ (P j) I := fun j t ht ↦
    ((rankOneBilin H).analyticAt_bilinear (ψ j t, ψ j t)).comp₂ (hψ_ana j t ht) (hψ_ana j t ht)
  have hmain : ∀ t ∈ I,
      Metric.sphere (μ₀ : ℂ) R ⊆ _root_.resolventSet ℂ (K t) ∧
      Orthonormal ℂ (fun j ↦ ψ j t) ∧
      Submodule.span ℂ (Set.range fun j ↦ ψ j t) = LinearMap.range (P_tot t).toLinearMap ∧
      (∀ j, (μ j t : ℂ) ∈ spectrum ℂ (K t) ∧ K t (ψ j t) = (μ j t : ℂ) • ψ j t) ∧
      (∀ j, IsStarProjection (P j t) ∧ (∀ x, P j t x = ⟪ψ j t, x⟫_ℂ • ψ j t) ∧
        K t * P j t = (μ j t : ℂ) • P j t ∧ P j t * K t = (μ j t : ℂ) • P j t) ∧
      (∀ i j, i ≠ j → P i t * P j t = 0) ∧
      ∑ j : Fin m, P j t = P_tot t ∧
      spectrum ℂ (K t) ∩ Metric.ball (μ₀ : ℂ) R = Set.range (fun j ↦ (μ j t : ℂ)) := by
    intro t ht
    obtain ⟨ht_f, ht_R, hKt_cpt, hKt_sa, hKt_res⟩ := hball t (hIoo.subset ht)
    obtain ⟨hu_orth, _, hA_eig⟩ := hRellich t ht_R
    obtain ⟨hPtot_star, hPtot_comm, hM_fin, _, hspec_KM, _, _⟩ :=
      hKt_cpt.cluster_spectral_of_isSelfAdjoint_circleRieszProjection hKt_sa hR_pos hKt_res h0_ball
    have he_orth : Orthonormal ℂ (fun j ↦ e j t) :=
      (he_raw_prop t ht_f).1.comp eqv_m eqv_m.injective
    have he_span : Submodule.span ℂ (Set.range fun j ↦ e j t) =
        LinearMap.range (P_tot t).toLinearMap := by
      rw [show (Set.range fun j ↦ e j t) = Set.range fun k ↦ e_raw k t by
        ext x; exact ⟨fun ⟨j, hj⟩ ↦ ⟨eqv_m j, hj⟩, fun ⟨k, hk⟩ ↦
          ⟨eqv_m.symm k, by dsimp only [e]; rw [eqv_m.apply_symm_apply]; exact hk⟩⟩]
      exact (he_raw_prop t ht_f).2
    have hψ_mem : ∀ j, ψ j t ∈ LinearMap.range (P_tot t).toLinearMap := fun j ↦
      sum_mem fun i _ ↦ smul_mem _ _ (he_span ▸ subset_span ⟨i, rfl⟩)
    have hψ_orth : Orthonormal ℂ (fun j ↦ ψ j t) := orthonormal_iff_ite.mpr fun j k ↦ by
      rw [← orthonormal_iff_ite.mp hu_orth j k, PiLp.inner_apply]
      simp only [ψ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp he_orth, mul_ite, mul_one, mul_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hψ_span : Submodule.span ℂ (Set.range fun j ↦ ψ j t) =
        LinearMap.range (P_tot t).toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact hψ_mem j)
        (by rw [finrank_span_eq_card hψ_orth.linearIndependent, ← he_span,
              finrank_span_eq_card he_orth.linearIndependent])
    have hKψ : ∀ j, K t (ψ j t) = (μ j t : ℂ) • ψ j t := fun j ↦ by
      have hK_mem : K t (ψ j t) ∈ LinearMap.range (P_tot t).toLinearMap := by
        obtain ⟨y, hy⟩ := hψ_mem j; rw [← hy]
        exact ⟨K t y, by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPtot_comm y⟩
      rw [sum_inner_smul_of_mem_span he_orth (K t (ψ j t)) (he_span.symm ▸ hK_mem)]
      have hcoord : ∀ i, ⟪e i t, K t (ψ j t)⟫_ℂ = (μ j t : ℂ) * u j t i := fun i ↦ by
        have h1 : ⟪e i t, K t (ψ j t)⟫_ℂ = (A t *ᵥ (u j t).ofLp) i := by
          simp only [ψ, map_sum, map_smul, inner_sum, inner_smul_right, A, Matrix.mulVec,
            dotProduct, Matrix.of_apply, mul_comm]
        rw [h1, hA_eig j, Pi.smul_apply, smul_eq_mul]
      simp_rw [hcoord, mul_smul, ← Finset.smul_sum]; rfl
    have hsymm_K := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hKt_sa
    have hP_props : ∀ j, IsStarProjection (P j t) ∧ (∀ x, P j t x = ⟪ψ j t, x⟫_ℂ • ψ j t) ∧
        K t * P j t = (μ j t : ℂ) • P j t ∧ P j t * K t = (μ j t : ℂ) • P j t := fun j ↦
      ⟨isStarProjection_rankOneBilin (hψ_orth.1 j), fun _ ↦ rfl,
       by ext x; change K t (⟪ψ j t, x⟫_ℂ • ψ j t) = (μ j t : ℂ) • (⟪ψ j t, x⟫_ℂ • ψ j t)
          rw [map_smul, hKψ j, smul_comm],
       by ext x
          change ⟪ψ j t, (K t : H →ₗ[ℂ] H) x⟫_ℂ • ψ j t = (μ j t : ℂ) • (⟪ψ j t, x⟫_ℂ • ψ j t)
          rw [← hsymm_K (ψ j t) x]
          change ⟪K t (ψ j t), x⟫_ℂ • ψ j t = (μ j t : ℂ) • (⟪ψ j t, x⟫_ℂ • ψ j t)
          rw [hKψ j, inner_smul_left, Complex.conj_ofReal, mul_smul]⟩
    have hP_orth : ∀ i j, i ≠ j → P i t * P j t = 0 := fun i j hij ↦ by
      ext x; change ⟪ψ i t, ⟪ψ j t, x⟫_ℂ • ψ j t⟫_ℂ • ψ i t = 0
      rw [inner_smul_right, orthonormal_iff_ite.mp hψ_orth i j]; simp [hij]
    have hP_sum : ∑ j : Fin m, P j t = P_tot t := by
      have hsymm_P := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPtot_star.isSelfAdjoint
      ext x
      have hPx : P_tot t x ∈ Submodule.span ℂ (Set.range fun j ↦ ψ j t) := hψ_span.symm ▸ ⟨x, rfl⟩
      rw [sum_apply, sum_inner_smul_of_mem_span hψ_orth (P_tot t x) hPx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfix : P_tot t (ψ j t) = ψ j t := by
        obtain ⟨y, hy⟩ := hψ_mem j; rw [← (hy : P_tot t y = ψ j t)]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPtot_star.isIdempotentElem y
      change ⟪ψ j t, x⟫_ℂ • ψ j t = ⟪ψ j t, (P_tot t : H →ₗ[ℂ] H) x⟫_ℂ • ψ j t
      rw [← hsymm_P (ψ j t) x]; change _ = ⟪P_tot t (ψ j t), x⟫_ℂ • ψ j t; rw [hfix]
    have hspec_win : spectrum ℂ (K t) ∩ Metric.ball (μ₀ : ℂ) R =
        Set.range (fun j ↦ (μ j t : ℂ)) := by
      let hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR_pos hKt_res
      let Q_r :=
        (K t).toLinearMap.toPMap ⊤ |>.rieszProjection (TauCeti.Contour.circleCycle (μ₀ : ℂ) R)
      let M0 := LinearMap.range Q_r.toLinearMap
      have hM0_eq : LinearMap.range (P_tot t).toLinearMap = M0 := by
        dsimp only [P_tot, M0, Q_r]
        rw [ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR_pos.le hKt_res]
      have : CompleteSpace M0 := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
      let K_M : M0 →L[ℂ] M0 := LinearPMap.spectralPartOnRange hC
      have : FiniteDimensional ℂ M0 := hM0_eq ▸ hM_fin
      rw [← hspec_KM]; ext ν; constructor
      · intro hν_sp
        have hν_eig : Module.End.HasEigenvalue K_M.toLinearMap ν := by
          rw [Module.End.hasEigenvalue_iff_mem_spectrum]
          exact ContinuousLinearMap.spectrum_eq (f := K_M) ▸ hν_sp
        obtain ⟨w, hw_eig⟩ := hν_eig.exists_hasEigenvector
        have hKw : K t (w : H) = ν • (w : H) := by
          have hw1 : (K_M w : H) = ν • (w : H) := congrArg Subtype.val hw_eig.apply_eq_smul
          rwa [LinearPMap.coe_spectralPartOnRange_apply] at hw1
        obtain ⟨j, hj_ne⟩ : ∃ j : Fin m, ⟪ψ j t, (w : H)⟫_ℂ ≠ 0 := by
          by_contra! hall0
          have hp := sum_inner_smul_of_mem_span hψ_orth (w : H)
            (by rw [hψ_span, hM0_eq]; exact w.2)
          have hsum0 : ∑ j : Fin m, ⟪ψ j t, (w : H)⟫_ℂ • ψ j t = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hall0 j, zero_smul]
          exact hw_eig.2 (Subtype.ext (hp.trans hsum0))
        have h1 : ⟪ψ j t, (K t : H →ₗ[ℂ] H) (w : H)⟫_ℂ = ν * ⟪ψ j t, (w : H)⟫_ℂ := by
          change ⟪ψ j t, K t (w : H)⟫_ℂ = _; rw [hKw, inner_smul_right]
        have h2 : ⟪ψ j t, (K t : H →ₗ[ℂ] H) (w : H)⟫_ℂ = (μ j t : ℂ) * ⟪ψ j t, (w : H)⟫_ℂ := by
          rw [← hsymm_K (ψ j t) (w : H)]; change ⟪K t (ψ j t), (w : H)⟫_ℂ = _
          rw [hKψ j, inner_smul_left, Complex.conj_ofReal]
        exact ⟨j, mul_right_cancel₀ hj_ne (h2.symm.trans h1)⟩
      · rintro ⟨j, rfl⟩
        exact mem_spectrum_of_apply_eq_smul (v := (⟨ψ j t, hM0_eq ▸ hψ_mem j⟩ : M0))
          (fun hz ↦ hψ_orth.ne_zero j (congrArg Subtype.val hz))
          (Subtype.ext <| by
            change (K_M ⟨ψ j t, _⟩ : H) = (μ j t : ℂ) • ψ j t
            rw [LinearPMap.coe_spectralPartOnRange_apply]; exact hKψ j)
    exact ⟨hKt_res, hψ_orth, hψ_span,
      fun j ↦ ⟨mem_spectrum_of_apply_eq_smul (hψ_orth.ne_zero j) (hKψ j), hKψ j⟩,
      hP_props, hP_orth, hP_sum, hspec_win⟩
  have ht₀_I : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have hμ_t₀ : ∀ j, μ j t₀ = μ₀ := fun j ↦ Complex.ofReal_inj.mp <| Set.mem_singleton_iff.mp <| by
    rw [← hiso₀, (hmain t₀ ht₀_I).2.2.2.2.2.2.2]; exact ⟨j, rfl⟩
  exact ⟨δ, R, μ, ψ, P, hδ, hR_pos,
    fun j ↦ (hμ_ana j).mono fun t ht ↦ (hball t (hIoo.subset ht)).2.1, hψ_ana, hP_ana,
    hμ_t₀, hmain⟩

/-- **Shifted-Resolvent Eigenvalue Splitting**: if `R_op : ℝ → H →L[ℂ] H` is real-analytic at
`t₀`, compact and self-adjoint near `t₀`, `c : ℝ`, and `μ₀ ≠ 0` belongs to
`spectrum ℂ (R_op t₀)`, then `σ j t := (μ j t)⁻¹ - c` defines `m > 0` real-analytic branches
with `σ j t₀ = μ₀⁻¹ - c`, `0 < μ₀ * (c + σ j t)` (so `c + σ j t ≠ 0` and `-c < σ j t` when
`0 < μ₀`), and `((c + σ j t : ℝ) : ℂ) • R_op t (ψ j t) = ψ j t`. -/
theorem exists_analyticOnNhd_shifted_resolvent_eigenvalues
    {R_op : ℝ → H →L[ℂ] H} {t₀ : ℝ} (hR_ana : AnalyticAt ℝ R_op t₀)
    (hR_cpt : ∀ᶠ t in 𝓝 t₀, IsCompactOperator (R_op t))
    (hR_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (R_op t))
    (c : ℝ) {μ₀ : ℝ} (hμ₀_ne : μ₀ ≠ 0) (hμ₀_spec : (μ₀ : ℂ) ∈ spectrum ℂ (R_op t₀)) :
    let m := Module.finrank ℂ (Module.End.eigenspace (R_op t₀).toLinearMap (μ₀ : ℂ))
    0 < m ∧ ∃ (δ R : ℝ) (σ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → H)
        (P : Fin m → ℝ → H →L[ℂ] H),
      0 < δ ∧ 0 < R ∧
      (∀ j, AnalyticOnNhd ℝ (σ j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, AnalyticOnNhd ℝ (ψ j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, AnalyticOnNhd ℝ (P j) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ j, σ j t₀ = μ₀⁻¹ - c) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        Metric.sphere (μ₀ : ℂ) R ⊆ _root_.resolventSet ℂ (R_op t) ∧
        Orthonormal ℂ (fun j ↦ ψ j t) ∧
        (∀ j, 0 < μ₀ * (c + σ j t) ∧ ((c + σ j t : ℝ) : ℂ) • R_op t (ψ j t) = ψ j t) ∧
        (∀ j, IsStarProjection (P j t) ∧ (∀ x, P j t x = ⟪ψ j t, x⟫_ℂ • ψ j t) ∧
          ((c + σ j t : ℝ) : ℂ) • (R_op t * P j t) = P j t ∧
          ((c + σ j t : ℝ) : ℂ) • (P j t * R_op t) = P j t) ∧
        (∀ i j, i ≠ j → P i t * P j t = 0) ∧
        ∑ j : Fin m, P j t = ContinuousLinearMap.circleRieszProjection (R_op t) (μ₀ : ℂ) R ∧
        spectrum ℂ (R_op t) ∩ Metric.ball (μ₀ : ℂ) R =
          Set.range (fun j ↦ (((c + σ j t)⁻¹ : ℝ) : ℂ)) := by
  intro m
  obtain ⟨hm_pos, δ₀, R, μ, ψ, P, hδ₀, hR_pos, hμ_ana, hψ_ana, hP_ana, hμ₀, hmain⟩ :=
    exists_analyticOnNhd_rellich_eigenvalues_of_isSelfAdjoint hR_ana hR_cpt hR_sa
      hμ₀_ne hμ₀_spec
  refine ⟨hm_pos, ?_⟩
  have ht₀_I₀ : t₀ ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := ⟨by linarith, by linarith⟩
  have hev_I₀ : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := isOpen_Ioo.mem_nhds ht₀_I₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp <| hev_I₀.and <|
    Filter.eventually_all.mpr fun j ↦
      ((continuousAt_const (y := μ₀).mul (hμ_ana j t₀ ht₀_I₀).continuousAt).eventually
        (lt_mem_nhds (by
          change (0 : ℝ) < μ₀ * μ j t₀
          rw [hμ₀ j]
          exact mul_self_pos.mpr hμ₀_ne)))
  have hIoo : Ioo (t₀ - δ) (t₀ + δ) = Metric.ball t₀ δ := (Real.ball_eq_Ioo t₀ δ).symm
  let I := Ioo (t₀ - δ) (t₀ + δ)
  let σ : Fin m → ℝ → ℝ := fun j t ↦ (μ j t)⁻¹ - c
  have hμ_ne : ∀ t ∈ I, ∀ j, μ j t ≠ 0 := fun t ht j ↦
    right_ne_zero_of_mul ((hball t (hIoo.subset ht)).2 j).ne'
  have hσ_ana : ∀ j, AnalyticOnNhd ℝ (σ j) I := fun j t ht ↦
    ((hμ_ana j t (hball t (hIoo.subset ht)).1).inv (hμ_ne t ht j)).sub analyticAt_const
  refine ⟨δ, R, σ, ψ, P, hδ, hR_pos, hσ_ana,
    fun j ↦ (hψ_ana j).mono fun t ht ↦ (hball t (hIoo.subset ht)).1,
    fun j ↦ (hP_ana j).mono fun t ht ↦ (hball t (hIoo.subset ht)).1,
    fun j ↦ by simp [σ, hμ₀ j], fun t ht ↦ ?_⟩
  obtain ⟨ht0, hμ_sign⟩ := hball t (hIoo.subset ht)
  obtain ⟨hres_t, horth_t, _, heig_t, hP_t, hP_orth_t, hP_sum_t, hspec_t⟩ := hmain t ht0
  have hμ_t_ne : ∀ j : Fin m, μ j t ≠ 0 := hμ_ne t ht
  have hcσ : ∀ j : Fin m, c + σ j t = (μ j t)⁻¹ := fun j ↦ by dsimp only [σ]; ring
  have hmul : ∀ j : Fin m, ((c + σ j t : ℝ) : ℂ) * (μ j t : ℂ) = 1 := fun j ↦ by
    rw [hcσ j, ← Complex.ofReal_mul, inv_mul_cancel₀ (hμ_t_ne j), Complex.ofReal_one]
  refine ⟨hres_t, horth_t, fun j ↦ ⟨?_, ?_⟩, fun j ↦ ?_, hP_orth_t, hP_sum_t, ?_⟩
  · have hfac : μ₀ * (c + σ j t) = (μ₀ * μ j t) * ((μ j t)⁻¹) ^ 2 := by
      rw [hcσ j, sq]
      calc μ₀ * (μ j t)⁻¹ = μ₀ * ((μ j t * (μ j t)⁻¹) * (μ j t)⁻¹) := by
            rw [mul_inv_cancel₀ (hμ_t_ne j), one_mul]
        _ = (μ₀ * μ j t) * ((μ j t)⁻¹ * (μ j t)⁻¹) := by ring
    rw [hfac]
    exact mul_pos (hμ_sign j) (sq_pos_of_ne_zero (inv_ne_zero (hμ_t_ne j)))
  · rw [(heig_t j).2, smul_smul, hmul j, one_smul]
  · obtain ⟨hst, happ, hKP, hPK⟩ := hP_t j
    exact ⟨hst, happ, by rw [hKP, smul_smul, hmul j, one_smul],
      by rw [hPK, smul_smul, hmul j, one_smul]⟩
  · rw [hspec_t]; congr 1; ext j; rw [hcσ j, inv_inv]

end SelfAdjointRellichSplitting

end PaperLib.IsCompactOperator

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- **Domain Eigenpair Equivalence for Shifted Resolvents**: if `R_op ((G + c • ι) ξ) = ι ξ` for
all `ξ : D` and `∀ x : H, ∃ w : D, ι w = R_op x ∧ (G + c • ι) w = x`, then for every `σ : 𝕜`
and `x : H`, `(c + σ) • R_op x = x` holds iff `∃ φ : D, ι φ = x ∧ G φ = σ • ι φ`. -/
theorem shifted_resolvent_eigenpair_iff
    {𝕜 D H : Type*} [CommRing 𝕜]
    [AddCommGroup D] [Module 𝕜 D] [TopologicalSpace D]
    [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
    [ContinuousAdd H] [ContinuousConstSMul 𝕜 H]
    {ι G : D →L[𝕜] H} {R_op : H →L[𝕜] H} {c : 𝕜}
    (hleft : ∀ ξ : D, R_op ((G + c • ι) ξ) = ι ξ)
    (hright : ∀ x : H, ∃ w : D, ι w = R_op x ∧ (G + c • ι) w = x)
    (σ : 𝕜) (x : H) :
    (c + σ) • R_op x = x ↔ ∃ φ : D, ι φ = x ∧ G φ = σ • ι φ := by
  constructor
  · intro hx
    obtain ⟨w, hw_ι, hw_G⟩ := hright x
    let φ : D := (c + σ) • w
    have hιφ : ι φ = x := by dsimp only [φ]; rw [map_smul, hw_ι, hx]
    refine ⟨φ, hιφ, ?_⟩
    have hsum : (G + c • ι) φ = (c + σ) • x := by dsimp only [φ]; rw [map_smul, hw_G]
    rw [add_apply, smul_apply, add_smul, add_comm (c • x) (σ • x), ← hιφ] at hsum
    exact add_right_cancel hsum
  · rintro ⟨φ, rfl, hGφ⟩
    have hsum : (G + c • ι) φ = (c + σ) • ι φ := by
      rw [add_apply, smul_apply, hGφ, add_smul, add_comm (c • ι φ) (σ • ι φ)]
    simpa [hsum, map_smul] using hleft φ

/-- **Eigenpair Equivalence for Bounded Shifted Resolvents `(T + c • 1)⁻¹`**: if `R_op` is a
two-sided inverse of `T + c • 1` on `H →L[𝕜] H`, then for every `σ : 𝕜` and `x : H`,
`(c + σ) • R_op x = x` holds iff `T x = σ • x`. -/
theorem shifted_resolvent_eigenpair_iff_of_mul_eq_one
    {𝕜 H : Type*} [CommRing 𝕜]
    [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
    [ContinuousAdd H] [ContinuousConstSMul 𝕜 H]
    {T R_op : H →L[𝕜] H} {c : 𝕜}
    (hleft : R_op * (T + c • 1) = 1) (hright : (T + c • 1) * R_op = 1)
    (σ : 𝕜) (x : H) :
    (c + σ) • R_op x = x ↔ T x = σ • x := by
  have h := shifted_resolvent_eigenpair_iff (ι := (1 : H →L[𝕜] H)) (G := T) (R_op := R_op)
    (c := c)
    (fun ξ ↦ by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hleft ξ)
    (fun y ↦ ⟨R_op y, rfl, by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hright y⟩)
    σ x
  simpa using h

end PaperLib.ContinuousLinearMap

section Witnesses

open PaperLib.OperatorTheory

namespace PaperLib.IsCompactOperator

private theorem selfAdjoint_crossing_l2_witness :
    ∃ (K : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      AnalyticOnNhd ℝ K univ ∧
      (∀ t : ℝ, IsCompactOperator (K t) ∧ IsSelfAdjoint (K t)) ∧
      (1 : ℂ) ∈ spectrum ℂ (K 0) ∧
      Module.finrank ℂ (Module.End.eigenspace (K 0).toLinearMap (1 : ℂ)) = 2 ∧
      ∃ (δ R : ℝ) (μ : Fin 2 → ℝ → ℝ) (ψ : Fin 2 → ℝ → lp (fun _ : ℕ ↦ ℂ) 2)
          (P : Fin 2 → ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        0 < δ ∧ 0 < R ∧
        (∀ j, AnalyticOnNhd ℝ (μ j) (Ioo (-δ) δ)) ∧
        (∀ j, AnalyticOnNhd ℝ (ψ j) (Ioo (-δ) δ)) ∧
        (∀ j, AnalyticOnNhd ℝ (P j) (Ioo (-δ) δ)) ∧
        ∀ t ∈ Ioo (-δ) δ,
          Orthonormal ℂ (fun j ↦ ψ j t) ∧
          (∀ j, K t (ψ j t) = (μ j t : ℂ) • ψ j t ∧ IsStarProjection (P j t)) ∧
          ∑ j : Fin 2, P j t = ContinuousLinearMap.circleRieszProjection (K t) (1 : ℂ) R := by
  let u : ℝ → ℕ → ℝ := fun t ↦ fun | 0 => 1 + t | 1 => 1 - t | k + 2 => 1 / ((k : ℝ) + 3)
  let d : ℕ → ℂ := fun | 0 => 1 | 1 => -1 | _ + 2 => 0
  have hu_zero : ∀ t : ℝ, Tendsto (fun n ↦ (u t n : ℂ)) atTop (𝓝 0) := fun t ↦ by
    rw [← tendsto_add_atTop_iff_nat 2]
    have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 3) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hd_zero : Tendsto d atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mp tendsto_const_nhds
  let K : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun t ↦ diagOp (fun n ↦ (u t n : ℂ)) (memℓp_infty_of_tendsto_zero (hu_zero t))
  let D := diagOp d (memℓp_infty_of_tendsto_zero hd_zero)
  have hK_aff : ∀ t : ℝ, K t = K 0 + (t : ℂ) • D := fun t ↦ by
    ext x n
    change diagOp _ _ x n = (K 0 x + ((t : ℂ) • D x)) n
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      diagOp_apply, diagOp_apply, diagOp_apply]
    rcases n with _ | _ | k <;> simp [u, d] <;> ring
  have hK_ana : AnalyticOnNhd ℝ K univ := fun t _ ↦
    (analyticAt_const.add
      (analyticAt_complex_smul (Complex.ofRealCLM.analyticAt t) analyticAt_const)).congr
      (Eventually.of_forall fun s ↦ (hK_aff s).symm)
  have hK_cpt_sa : ∀ t : ℝ, IsCompactOperator (K t) ∧ IsSelfAdjoint (K t) := fun t ↦
    ⟨isCompactOperator_diagOp_of_tendsto_zero (hu_zero t),
     isSelfAdjoint_diagOp_ofReal (memℓp_infty_of_tendsto_zero (hu_zero t))⟩
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ (K 0) := by
    rw [spectrum_diagOp_of_tendsto_zero (hu_zero 0)]; exact Or.inr ⟨0, by simp [u]⟩
  have hdim2 : Module.finrank ℂ (Module.End.eigenspace (K 0).toLinearMap (1 : ℂ)) = 2 := by
    let e_iso : (Fin 2 → ℂ) ≃ₗ[ℂ] Module.End.eigenspace (K 0).toLinearMap (1 : ℂ) :=
      { toFun := fun c ↦ ⟨c 0 • stdBasisVec 0 + c 1 • stdBasisVec 1, by
          rw [Module.End.mem_eigenspace_iff, one_smul, map_add, map_smul, map_smul]
          change c 0 • K 0 (stdBasisVec 0) + c 1 • K 0 (stdBasisVec 1) = _
          rw [diagOp_stdBasisVec, diagOp_stdBasisVec]; simp [u]⟩
        invFun := fun v ↦ ![v.1 0, v.1 1]
        map_add' := fun a b ↦ Subtype.ext <| by simp [add_smul]; abel
        map_smul' := fun r a ↦ Subtype.ext <| by simp [mul_smul, smul_add]
        left_inv := fun c ↦ by
          have h0 : (c 0 • stdBasisVec 0 + c 1 • stdBasisVec 1 : lp (fun _ : ℕ ↦ ℂ) 2) 0 = c 0 := by
            rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
              Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            simp [stdBasisVec_apply_self, stdBasisVec_apply_ne (by decide : (0 : ℕ) ≠ 1)]
          have h1 : (c 0 • stdBasisVec 0 + c 1 • stdBasisVec 1 : lp (fun _ : ℕ ↦ ℂ) 2) 1 = c 1 := by
            rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
              Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            simp [stdBasisVec_apply_self, stdBasisVec_apply_ne (by decide : (1 : ℕ) ≠ 0)]
          ext i; fin_cases i <;> simp [h0, h1]
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          rw [Module.End.mem_eigenspace_iff, one_smul] at hx
          ext n
          rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          rcases n with _ | _ | k
          · simp [stdBasisVec_apply_self, stdBasisVec_apply_ne (by decide : (0 : ℕ) ≠ 1)]
          · simp [stdBasisVec_apply_self, stdBasisVec_apply_ne (by decide : (1 : ℕ) ≠ 0)]
          · have hxk : K 0 x (k + 2) = x (k + 2) :=
              congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v (k + 2)) hx
            change diagOp _ _ x (k + 2) = x (k + 2) at hxk
            rw [diagOp_apply] at hxk
            have hne1 : (u 0 (k + 2) : ℂ) - 1 ≠ 0 := fun hc ↦ by
              have hr : (1 / ((k : ℝ) + 3) : ℝ) = 1 := Complex.ofReal_inj.mp (sub_eq_zero.mp hc)
              have hle : (1 / ((k : ℝ) + 3) : ℝ) ≤ 1 / 3 :=
                one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            have hmul0 : ((u 0 (k + 2) : ℂ) - 1) * x (k + 2) = 0 := by linear_combination hxk
            simp [(mul_eq_zero.mp hmul0).resolve_left hne1,
              stdBasisVec_apply_ne (by omega : k + 2 ≠ 0),
              stdBasisVec_apply_ne (by omega : k + 2 ≠ 1)] }
    exact e_iso.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)
  obtain ⟨_, δ, R, μ, ψ, P, hδ, hR, hμ_a, hψ_a, hP_a, _, hmain⟩ :=
    exists_analyticOnNhd_rellich_eigenvalues_of_isSelfAdjoint (hK_ana 0 (mem_univ 0))
      (Eventually.of_forall fun t ↦ (hK_cpt_sa t).1)
      (Eventually.of_forall fun t ↦ (hK_cpt_sa t).2) one_ne_zero h1_spec
  let eqv2 : Fin 2 ≃ Fin (Module.finrank ℂ (Module.End.eigenspace (K 0).toLinearMap (1 : ℂ))) :=
    finCongr hdim2.symm
  refine ⟨K, hK_ana, hK_cpt_sa, h1_spec, hdim2, δ, R, fun j ↦ μ (eqv2 j), fun j ↦ ψ (eqv2 j),
    fun j ↦ P (eqv2 j), hδ, hR, fun j ↦ by simpa using hμ_a (eqv2 j),
    fun j ↦ by simpa using hψ_a (eqv2 j), fun j ↦ by simpa using hP_a (eqv2 j), fun t ht ↦ ?_⟩
  obtain ⟨_, horth, _, heig, hP, _, hsum, _⟩ := hmain t (by simpa using ht)
  refine ⟨horth.comp eqv2 eqv2.injective, fun j ↦ ⟨(heig (eqv2 j)).2, (hP (eqv2 j)).1⟩, ?_⟩
  have hsum1 : ∑ j, P j t = ContinuousLinearMap.circleRieszProjection (K t) (1 : ℂ) R := by
    simpa using hsum
  rw [← hsum1]
  exact eqv2.sum_comp (fun k ↦ P k t)

end PaperLib.IsCompactOperator

namespace PaperLib.Matrix

open _root_.Matrix

/-- **Sharpness Counterexample (Non-Hermitian Algebraic Branch Point)**: the entrywise
real-analytic `2 × 2` matrix family `B(t) = Matrix.of ![![1, t], ![1, 1]]` has
`(B 0).charpoly = (X - 1) ^ 2` and fails `(B 0).IsHermitian`, and no complex-valued function
`lam : ℝ → ℂ` real-analytic at `0` satisfies `(B t).charpoly.IsRoot (lam t)` near `0`. -/
theorem nonHermitian_branchPoint_not_analyticAt :
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ _root_.Matrix.of ![![(1 : ℂ), (t : ℂ)], ![(1 : ℂ), (1 : ℂ)]]
    (∀ i j, AnalyticOnNhd ℝ (fun t ↦ B t i j) univ) ∧
    ¬ (B 0).IsHermitian ∧
    (B 0).charpoly = (X - 1) ^ 2 ∧
    ¬ ∃ lam : ℝ → ℂ, AnalyticAt ℝ lam 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), (B t).charpoly.IsRoot (lam t) := by
  intro B
  have hB_ana : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t ↦ B t i j) univ := fun i j t _ ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [B]
    · exact analyticAt_const
    · exact Complex.ofRealCLM.analyticAt t
    · exact analyticAt_const
    · exact analyticAt_const
  have hnot_herm : ¬ (B 0).IsHermitian := fun hh ↦ by
    have h01 := congrFun (congrFun hh 0) 1; simp [B] at h01
  have hchar : ∀ t : ℝ, (B t).charpoly = (X - 1) ^ 2 - C (t : ℂ) := fun t ↦ by
    rw [charpoly, det_fin_two]; simp [B, charmatrix, sq]
  refine ⟨hB_ana, hnot_herm, by rw [hchar 0]; simp, ?_⟩
  rintro ⟨lam, hlam_ana, hroot⟩
  have := nhdsNE_neBot_real 0
  let g : ℝ → ℂ := fun t ↦ lam t - 1
  have hg_ana : AnalyticAt ℝ g 0 := hlam_ana.sub analyticAt_const
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), g t ^ 2 = (t : ℂ) := hroot.mono fun t ht ↦ by
    rw [hchar t, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, sub_eq_zero] at ht
    exact ht
  have h0 : g 0 = 0 := sq_eq_zero_iff.mp (by simpa using heq.self_of_nhds)
  have hg_nz : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), g t = 0 := fun hz ↦ by
    have hev : ∀ᶠ (_ : ℝ) in 𝓝[≠] 0, False := by
      filter_upwards [self_mem_nhdsWithin, (heq.and hz).filter_mono nhdsWithin_le_nhds]
        with t ht_ne ⟨ht, hgt⟩
      exact ht_ne (Complex.ofReal_eq_zero.mp (by rw [← ht, hgt, zero_pow two_ne_zero]))
    exact hev.exists.choose_spec
  obtain ⟨p, u, hu_ana, hu_ne, hu_eq⟩ := hg_ana.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hg_nz
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ hu_ne <| by
    simpa [hp0, h0] using hu_eq.self_of_nhds.symm
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ^ (2 * p - 1) * ‖u t‖ ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin, heq.filter_mono nhdsWithin_le_nhds,
      hu_eq.filter_mono nhdsWithin_le_nhds] with t ht_ne hgt hut
    have hnorm : |t| = |t| ^ (2 * p) * ‖u t‖ ^ 2 := by
      have hn := congrArg norm hgt
      rw [Complex.norm_real, Real.norm_eq_abs, norm_pow, hut, sub_zero, norm_smul, norm_pow,
        Real.norm_eq_abs] at hn
      linarith [show (|t| ^ p * ‖u t‖) ^ 2 = |t| ^ (2 * p) * ‖u t‖ ^ 2 by ring]
    have hpow : |t| ^ (2 * p) = |t| * |t| ^ (2 * p - 1) := by
      conv_lhs => rw [show 2 * p = 1 + (2 * p - 1) by omega, pow_add, pow_one]
    exact mul_left_cancel₀ (abs_ne_zero.mpr ht_ne) (by rw [← mul_assoc, ← hpow, ← hnorm, mul_one])
  have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (2 * p - 1) * ‖u t‖ ^ 2) 0 :=
    (continuous_abs.continuousAt.pow _).mul (hu_ana.continuousAt.norm.pow 2)
  have hlim0 : Tendsto (fun t : ℝ ↦ |t| ^ (2 * p - 1) * ‖u t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : 2 * p - 1 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm h1))
    hlim0)

end PaperLib.Matrix

end Witnesses

end
