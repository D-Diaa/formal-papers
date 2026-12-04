module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Stepanov Differentiability and the Gehring–Lehto Theorem

This module establishes Stepanov's differentiability theorem on finite-dimensional real normed
spaces together with the planar square/ball oscillation estimate and the Gehring–Lehto
almost-everywhere differentiability theorem for continuous injective `ACL` maps with locally
integrable differential.

## Main declarations

- `PaperLib.MeasureTheory.ae_differentiableAt_of_bounded_local_osc_of_isAddHaarMeasure`,
  `PaperLib.MeasureTheory.ae_differentiableAt_of_bounded_local_osc`: Stepanov's theorem showing that
  a map `f : E → F` between finite-dimensional real normed spaces that is continuous on an open set
  `Ω` and satisfies `‖f y - f x‖ ≤ M * ‖y - x‖` locally around almost every `x ∈ Ω` is Fréchet
  differentiable almost everywhere on `Ω`.
- `PaperLib.Complex.norm_sub_le_of_mem_closedComplexRect_of_injOn`,
  `PaperLib.Complex.norm_sub_le_average_of_closedBall_of_injOn`: planar square and ball
  oscillation bounds for continuous injective `IsACLOn` maps with locally integrable
  slice-compatible differential `D`, proved via Brouwer invariance of domain and boundary
  averaging.
- `PaperLib.Complex.ae_differentiableAt_of_isACLOn_injOn`: Gehring–Lehto theorem concluding almost
  everywhere `ℝ`-differentiability on `Ω`, together with positive (`id`,
  `PaperLib.Complex.ae_differentiableAt_id_via_gehringLehto`) and negative
  (`fun z ↦ if z.re ≤ 0 then (0 : ℂ) else 1`,
  `PaperLib.Complex.not_continuousOn_and_not_injOn_and_not_isACLOn_step`) witnesses.

## References

- J. Väisälä, *Lectures on n-Dimensional Quasiconformal Mappings*, Lecture Notes in Mathematics
  229, Springer, Berlin–Heidelberg, 1971, doi:10.1007/bfb0061216.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, doi:10.1201/b18333.
- Z. M. Balogh, K. Rogovin, and T. Zürcher, *The Stepanov differentiability theorem in metric
  measure spaces*, J. Geom. Anal. 14 (2004), no. 3, 405–422, doi:10.1007/bf02922098.
- J. Kauhanen, P. Koskela, and J. Malý, *Mappings of finite distortion: condition N*, Michigan
  Math. J. 49 (2001), no. 1, 169–181, doi:10.1307/mmj/1008719040.
-/

public section

namespace PaperLib.MeasureTheory

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section Stepanov

private lemma exists_countable_ball_cover_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) :
    ∃ T : Set (E × ℝ), T.Countable ∧
      (∀ p ∈ T, 0 < p.2 ∧ closedBall p.1 (2 * p.2) ⊆ Ω) ∧
      Ω = ⋃ p ∈ T, ball p.1 p.2 := by
  let I : Type _ := {p : E × ℝ // 0 < p.2 ∧ closedBall p.1 (2 * p.2) ⊆ Ω}
  let U : I → Set E := fun p ↦ ball p.1.1 p.1.2
  have hcov : ⋃ p : I, U p = Ω := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, hx⟩
      have hx2 : dist x p.1.1 ≤ 2 * p.1.2 := by
        have hlt : dist x p.1.1 < p.1.2 := mem_ball.mp hx
        linarith [p.2.1]
      exact p.2.2 hx2
    · intro hx
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
      refine mem_iUnion.mpr ⟨⟨(x, r₀ / 3), by positivity, ?_⟩, mem_ball_self (by positivity)⟩
      exact (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨T_I, hT_count, hT_eq⟩ := isOpen_iUnion_countable U (fun _ ↦ isOpen_ball)
  refine ⟨Subtype.val '' T_I, hT_count.image _, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact p.2
  · calc Ω = ⋃ i ∈ T_I, U i := hcov.symm.trans hT_eq.symm
      _ = ⋃ p ∈ Subtype.val '' T_I, ball p.1 p.2 := by
          ext x
          simp only [U, mem_iUnion, exists_prop]
          exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i.1, ⟨i, hi, rfl⟩, hx⟩,
            fun ⟨_, ⟨i, hi, rfl⟩, hx⟩ ↦ ⟨i, hi, hx⟩⟩

private lemma isClosed_stepanovPiece {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Ω : Set E} {f : E → F} (hf : ContinuousOn f Ω) (c : E) {r M ρ : ℝ} (hr : 0 < r)
    (hcΩ : closedBall c (2 * r) ⊆ Ω) :
    IsClosed {x ∈ closedBall c r | ∀ y ∈ closedBall c (2 * r),
      dist x y < ρ → ‖f y - f x‖ ≤ M * ‖y - x‖} := by
  have hcr_sub : closedBall c r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hcΩ
  have hf_cr : ContinuousOn f (closedBall c r) := hf.mono hcr_sub
  have heq : {x ∈ closedBall c r | ∀ y ∈ closedBall c (2 * r),
      dist x y < ρ → ‖f y - f x‖ ≤ M * ‖y - x‖} =
      closedBall c r ∩ ⋂ y ∈ closedBall c (2 * r),
        ({x : E | ρ ≤ dist x y} ∪
          (closedBall c r ∩ {x : E | ‖f y - f x‖ - M * ‖y - x‖ ≤ 0})) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, sub_nonpos]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun y hy ↦ ?_⟩
      by_cases hlt : dist x y < ρ
      · exact Or.inr ⟨hx, h y hy hlt⟩
      · exact Or.inl (not_lt.mp hlt)
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun y hy hlt ↦ ?_⟩
      rcases h y hy with hge | ⟨_, hle⟩
      · exact absurd hlt (not_lt.mpr hge)
      · exact hle
  rw [heq]
  refine isClosed_closedBall.inter (isClosed_biInter fun y _ ↦ ?_)
  refine IsClosed.union (isClosed_Ici.preimage (continuous_id.dist continuous_const)) ?_
  have hcont_y : ContinuousOn (fun x : E ↦ ‖f y - f x‖ - M * ‖y - x‖) (closedBall c r) :=
    ((continuousOn_const.sub hf_cr).norm).sub
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).norm)
  exact hcont_y.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic

private lemma ae_differentiableAt_of_stepanovPiece {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} {f : E → F} (hf : ContinuousOn f Ω) {c x₀ : E} {r M ρ : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hρ : 0 < ρ) (hcΩ : closedBall c (2 * r) ⊆ Ω)
    (hx₀ : x₀ ∈ closedBall c r) :
    ∀ᵐ x ∂μ.restrict
      ({x ∈ closedBall c r | ∀ y ∈ closedBall c (2 * r),
          dist x y < ρ → ‖f y - f x‖ ≤ M * ‖y - x‖} ∩
        ball x₀ (min (ρ / 4) (r / 2)) ∩ ball c r),
      DifferentiableAt ℝ f x := by
  let S : Set E := {x ∈ closedBall c r | ∀ y ∈ closedBall c (2 * r),
    dist x y < ρ → ‖f y - f x‖ ≤ M * ‖y - x‖}
  have hS_closed : IsClosed S := isClosed_stepanovPiece hf c hr hcΩ
  let η₀ : ℝ := min (ρ / 4) (r / 2)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  let T : Set E := S ∩ ball x₀ η₀
  have hT_meas : MeasurableSet T := hS_closed.measurableSet.inter isOpen_ball.measurableSet
  let K_lip : ℝ≥0 := ⟨M, hM⟩
  have hLip : LipschitzOnWith K_lip f T := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hy_2r : y ∈ closedBall c (2 * r) := by
      rw [mem_closedBall]
      have hy_x₀ : dist y x₀ < η₀ := mem_ball.mp hy.2
      have hx₀_c : dist x₀ c ≤ r := mem_closedBall.mp hx₀
      have hη₀_r : η₀ ≤ r / 2 := min_le_right _ _
      calc dist y c ≤ dist y x₀ + dist x₀ c := dist_triangle _ _ _
        _ ≤ η₀ + r := by linarith
        _ ≤ 2 * r := by linarith
    have hxy_ρ : dist x y < ρ := by
      have hx_x₀ : dist x x₀ < η₀ := mem_ball.mp hx.2
      have hy_x₀ : dist y x₀ < η₀ := mem_ball.mp hy.2
      have hη₀_ρ : η₀ ≤ ρ / 4 := min_le_left _ _
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ < η₀ + η₀ := add_lt_add hx_x₀ hy_x₀
        _ ≤ ρ / 4 + ρ / 4 := by linarith
        _ < ρ := by linarith
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev x y]
    exact hx.1.2 y hy_2r hxy_ρ
  obtain ⟨g, hg_lip, hfg⟩ := hLip.extend_finite_dimension
  have hg_diff : ∀ᵐ x ∂μ.restrict (T ∩ ball c r), DifferentiableAt ℝ g x :=
    ae_restrict_of_ae (hg_lip.ae_differentiableAt (μ := μ))
  have h_dens_all : ∀ K : ℕ, ∀ᵐ x ∂μ.restrict T,
      ∀ (w : ℕ → E) (δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ n in atTop, x ∈ closedBall (w n) ((K : ℝ) * δ n)) →
        Tendsto (fun n ↦ μ (T ∩ closedBall (w n) (δ n)) / μ (closedBall (w n) (δ n)))
          atTop (𝓝 1) := fun K ↦ by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ T (K : ℝ)]
      with x hx w δ hδ hmem
    exact hx w δ hδ hmem
  have h_dens : ∀ᵐ x ∂μ.restrict (T ∩ ball c r),
      ∀ K : ℕ, ∀ (w : ℕ → E) (δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ n in atTop, x ∈ closedBall (w n) ((K : ℝ) * δ n)) →
        Tendsto (fun n ↦ μ (T ∩ closedBall (w n) (δ n)) / μ (closedBall (w n) (δ n)))
          atTop (𝓝 1) :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (ae_all_iff.mpr h_dens_all)
  have hmem_ae : ∀ᵐ x ∂μ.restrict (T ∩ ball c r), x ∈ T ∩ ball c r :=
    ae_restrict_mem (hT_meas.inter isOpen_ball.measurableSet)
  filter_upwards [hg_diff, h_dens, hmem_ae] with x hxg hxdens hxmem
  have hxT : x ∈ T := hxmem.1
  have hxc : x ∈ ball c r := hxmem.2
  let L : E →L[ℝ] F := fderiv ℝ g x
  have hgL : HasFDerivAt g L x := hxg.hasFDerivAt
  suffices HasFDerivAt f L x from this.differentiableAt
  by_contra hnot
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_seq : ∀ n : ℕ, ∃ y ∈ ball x (1 / ((n : ℝ) + 1)),
      ε ≤ ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ := by
    intro n
    have hmem : ball x (1 / ((n : ℝ) + 1)) ∈ 𝓝 x := ball_mem_nhds x (by positivity)
    obtain ⟨y, hy_dist, hy_ball⟩ := (hfreq.and_eventually hmem).exists
    refine ⟨y, hy_ball, ?_⟩
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] using hy_dist
  choose y hy_ball hy_ineq using hex_seq
  have hy_ne : ∀ n : ℕ, y n ≠ x := by
    intro n heq
    have h0 := hy_ineq n
    rw [heq, sub_self, norm_zero, inv_zero, zero_mul] at h0
    linarith
  have hy_norm_pos : ∀ n : ℕ, 0 < ‖y n - x‖ := fun n ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne n))
  have hy_osc : ∀ n : ℕ, ε * ‖y n - x‖ ≤ ‖f (y n) - f x - L (y n - x)‖ := fun n ↦ by
    simpa [mul_comm] using (le_inv_mul_iff₀ (hy_norm_pos n)).mp (hy_ineq n)
  have hy_tend : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : dist (y n) x < 1 / ((n : ℝ) + 1) := mem_ball.mp (hy_ball n)
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact (h1.trans_le h2).trans hN
  let η : ℝ := ε / (3 * (M + ‖L‖ + 1))
  have hη_pos : 0 < η := by positivity
  let δ_seq : ℕ → ℝ := fun n ↦ η * ‖y n - x‖
  have hδ_pos : ∀ n : ℕ, 0 < δ_seq n := fun n ↦ mul_pos hη_pos (hy_norm_pos n)
  have hδ_tend : Tendsto δ_seq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hδ_pos⟩
    have hyn : Tendsto (fun n ↦ ‖y n - x‖) atTop (𝓝 0) := by
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp hy_tend
    simpa [δ_seq] using tendsto_const_nhds.mul hyn
  obtain ⟨K, hK⟩ := exists_nat_ge η⁻¹
  have hx_mem_ball : ∀ n : ℕ, x ∈ closedBall (y n) ((K : ℝ) * δ_seq n) := fun n ↦ by
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    calc ‖y n - x‖ = η⁻¹ * δ_seq n := by
          dsimp [δ_seq]; rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
      _ ≤ (K : ℝ) * δ_seq n := mul_le_mul_of_nonneg_right hK (hδ_pos n).le
  have hlim_dens := hxdens K y δ_seq hδ_tend (Eventually.of_forall hx_mem_ball)
  let κ : ℝ := ε / (3 * (1 + η))
  have hκ_pos : 0 < κ := by positivity
  have hg_little : ∀ᶠ z in 𝓝 x, ‖g z - g x - L (z - x)‖ ≤ κ * ‖z - x‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hgL).bound hκ_pos
    have h2 : Tendsto (fun z : E ↦ z - x) (𝓝 x) (𝓝 0) := by
      rw [← sub_self x]
      exact continuousAt_id.sub continuousAt_const
    filter_upwards [h2 h1] with z hz
    simpa [add_sub_cancel] using hz
  obtain ⟨s, hs_pos, hs_ball⟩ := Metric.mem_nhds_iff.mp hg_little
  have hev_y_cr : ∀ᶠ n in atTop, y n ∈ closedBall c (2 * r) := by
    have hmem_cr : ball c r ∈ 𝓝 x := isOpen_ball.mem_nhds hxc
    filter_upwards [hy_tend hmem_cr] with n hn
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hn)
  have hev_δ_ρ : ∀ᶠ n in atTop, δ_seq n < ρ :=
    (tendsto_nhds_of_tendsto_nhdsWithin hδ_tend) (gt_mem_nhds hρ)
  have hev_s : ∀ᶠ n in atTop, (1 + η) * ‖y n - x‖ < s := by
    have hyn : Tendsto (fun n ↦ ‖y n - x‖) atTop (𝓝 0) := by
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp hy_tend
    have hmul : Tendsto (fun n ↦ (1 + η) * ‖y n - x‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hyn
    exact hmul (gt_mem_nhds hs_pos)
  have hev_empty : ∀ᶠ n in atTop, T ∩ closedBall (y n) (δ_seq n) = ∅ := by
    filter_upwards [hev_y_cr, hev_δ_ρ, hev_s] with n hyn_2r hδ_ρ hns
    rw [eq_empty_iff_forall_notMem]
    intro z ⟨hzT, hzB⟩
    have hz_yn : ‖z - y n‖ ≤ η * ‖y n - x‖ := by
      simpa [δ_seq, dist_eq_norm] using mem_closedBall.mp hzB
    have hz_x : ‖z - x‖ ≤ (1 + η) * ‖y n - x‖ := by
      calc ‖z - x‖ = ‖(z - y n) + (y n - x)‖ := by congr 1; abel
        _ ≤ ‖z - y n‖ + ‖y n - x‖ := norm_add_le _ _
        _ ≤ η * ‖y n - x‖ + ‖y n - x‖ := by linarith
        _ = (1 + η) * ‖y n - x‖ := by ring
    have hz_ball_s : z ∈ ball x s := by
      rw [mem_ball, dist_eq_norm]
      exact hz_x.trans_lt hns
    have h1 : ‖f (y n) - f z‖ ≤ M * η * ‖y n - x‖ := by
      have hdist_z_yn : dist z (y n) < ρ := by
        calc dist z (y n) ≤ δ_seq n := mem_closedBall.mp hzB
          _ < ρ := hδ_ρ
      have hlip_z := hzT.1.2 (y n) hyn_2r hdist_z_yn
      calc ‖f (y n) - f z‖ ≤ M * ‖y n - z‖ := hlip_z
        _ = M * ‖z - y n‖ := by rw [norm_sub_rev]
        _ ≤ M * (η * ‖y n - x‖) := mul_le_mul_of_nonneg_left hz_yn hM
        _ = M * η * ‖y n - x‖ := by ring
    have h2 : ‖f z - f x - L (z - x)‖ ≤ (ε / 3) * ‖y n - x‖ := by
      rw [hfg hzT, hfg hxT]
      calc ‖g z - g x - L (z - x)‖ ≤ κ * ‖z - x‖ := hs_ball hz_ball_s
        _ ≤ κ * ((1 + η) * ‖y n - x‖) := mul_le_mul_of_nonneg_left hz_x hκ_pos.le
        _ = (ε / 3) * ‖y n - x‖ := by
            dsimp [κ]
            have hne : (1 + η : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    have h3 : ‖L (z - y n)‖ ≤ ‖L‖ * η * ‖y n - x‖ := by
      calc ‖L (z - y n)‖ ≤ ‖L‖ * ‖z - y n‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (η * ‖y n - x‖) := mul_le_mul_of_nonneg_left hz_yn (norm_nonneg _)
        _ = ‖L‖ * η * ‖y n - x‖ := by ring
    have hL : L (z - y n) = L (z - x) - L (y n - x) := by
      rw [show (z - y n : E) = (z - x) - (y n - x) by abel, L.map_sub]
    have hsplit : f (y n) - f x - L (y n - x) =
        (f (y n) - f z) + (f z - f x - L (z - x)) + L (z - y n) := by
      rw [hL]; abel
    have htri : ‖f (y n) - f x - L (y n - x)‖ ≤
        ‖f (y n) - f z‖ + ‖f z - f x - L (z - x)‖ + ‖L (z - y n)‖ := by
      rw [hsplit]
      calc ‖(f (y n) - f z) + (f z - f x - L (z - x)) + L (z - y n)‖
          ≤ ‖(f (y n) - f z) + (f z - f x - L (z - x))‖ + ‖L (z - y n)‖ := norm_add_le _ _
        _ ≤ (‖f (y n) - f z‖ + ‖f z - f x - L (z - x)‖) + ‖L (z - y n)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    have hcoeff : (M + ‖L‖) * η ≤ ε / 3 := by
      dsimp [η]
      have hpos_den : 0 < M + ‖L‖ + 1 := by positivity
      calc (M + ‖L‖) * (ε / (3 * (M + ‖L‖ + 1)))
          = ((M + ‖L‖) / (M + ‖L‖ + 1)) * (ε / 3) := by
            field_simp [hpos_den.ne']
        _ ≤ 1 * (ε / 3) := by
            gcongr
            exact (div_le_one hpos_den).mpr (by linarith)
        _ = ε / 3 := one_mul _
    have hbound : ε * ‖y n - x‖ ≤ (2 * ε / 3) * ‖y n - x‖ := by
      calc ε * ‖y n - x‖ ≤ ‖f (y n) - f x - L (y n - x)‖ := hy_osc n
        _ ≤ ‖f (y n) - f z‖ + ‖f z - f x - L (z - x)‖ + ‖L (z - y n)‖ := htri
        _ ≤ M * η * ‖y n - x‖ + (ε / 3) * ‖y n - x‖ + ‖L‖ * η * ‖y n - x‖ := by linarith
        _ = ((M + ‖L‖) * η + ε / 3) * ‖y n - x‖ := by ring
        _ ≤ (ε / 3 + ε / 3) * ‖y n - x‖ := by gcongr
        _ = (2 * ε / 3) * ‖y n - x‖ := by ring
    have hcontr := le_of_mul_le_mul_right hbound (hy_norm_pos n)
    linarith
  have hev_zero : ∀ᶠ n in atTop,
      μ (T ∩ closedBall (y n) (δ_seq n)) / μ (closedBall (y n) (δ_seq n)) = 0 := by
    filter_upwards [hev_empty] with n hn
    rw [hn, measure_empty, ENNReal.zero_div]
  have hlim_zero : Tendsto (fun n ↦ μ (T ∩ closedBall (y n) (δ_seq n)) /
      μ (closedBall (y n) (δ_seq n))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
  exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_dens)

private lemma ae_differentiableAt_ball_of_bounded_local_osc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} {f : E → F} (hf : ContinuousOn f Ω) {c : E} {r : ℝ}
    (hr : 0 < r) (hcΩ : closedBall c (2 * r) ⊆ Ω)
    (hosc : ∀ᵐ x ∂μ.restrict Ω,
      ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M * ‖y - x‖) :
    ∀ᵐ x ∂μ.restrict (ball c r), DifferentiableAt ℝ f x := by
  let M : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let ρ : ℕ → ℝ := fun k ↦ 1 / M k
  let η₀ : ℕ → ℝ := fun k ↦ min (ρ k / 4) (r / 2)
  let S : ℕ → Set E := fun k ↦ {x ∈ closedBall c r | ∀ y ∈ closedBall c (2 * r),
    dist x y < ρ k → ‖f y - f x‖ ≤ M k * ‖y - x‖}
  have hfin : ∀ k : ℕ, ∃ F_fin : Set E, F_fin ⊆ closedBall c r ∧ F_fin.Finite ∧
      closedBall c r ⊆ ⋃ x₀ ∈ F_fin, ball x₀ (η₀ k) := fun k ↦ by
    have hη₀ : 0 < η₀ k := lt_min (by positivity) (by positivity)
    exact (isCompact_closedBall c r).elim_finite_subcover_image (fun _ _ ↦ isOpen_ball)
      fun x hx ↦ mem_biUnion hx (mem_ball_self hη₀)
  choose F_fin hF_sub hF_fin hF_cov using hfin
  have hosc_ball : ∀ᵐ x ∂μ.restrict (ball c r),
      ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M₀ * ‖y - x‖ :=
    ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith)).trans hcΩ)) le_rfl) hosc
  let bad_osc : Set E := ball c r ∩
    {x : E | ¬ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M₀ * ‖y - x‖}
  have hbad_osc_null : μ bad_osc = 0 := by
    have h_ae := (ae_restrict_iff' isOpen_ball.measurableSet).mp hosc_ball
    exact measure_mono_null (by intro x ⟨hx1, hx2⟩ hmem; exact hx2 (hmem hx1))
      (ae_iff.mp h_ae)
  let pieceNull (k : ℕ) (x₀ : E) : Set E :=
    (S k ∩ ball x₀ (η₀ k) ∩ ball c r) ∩ {x : E | ¬ DifferentiableAt ℝ f x}
  have hpiece_null : ∀ k : ℕ, ∀ x₀ ∈ F_fin k, μ (pieceNull k x₀) = 0 := by
    intro k x₀ hx₀
    have hae := ae_differentiableAt_of_stepanovPiece μ hf hr (by positivity : 0 ≤ M k)
      (by positivity : 0 < ρ k) hcΩ (hF_sub k hx₀)
    have hmeas : MeasurableSet (S k ∩ ball x₀ (η₀ k) ∩ ball c r) :=
      ((isClosed_stepanovPiece hf c hr hcΩ).measurableSet.inter
        isOpen_ball.measurableSet).inter isOpen_ball.measurableSet
    have h_ae := (ae_restrict_iff' hmeas).mp hae
    exact measure_mono_null (by intro x ⟨hx1, hx2⟩ hmem; exact hx2 (hmem hx1))
      (ae_iff.mp h_ae)
  have hbad_sub : ball c r ∩ {x : E | ¬ DifferentiableAt ℝ f x} ⊆
      bad_osc ∪ ⋃ k : ℕ, ⋃ x₀ ∈ F_fin k, pieceNull k x₀ := by
    intro x ⟨hx_ball, hx_ndiff⟩
    by_cases hox : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M₀ * ‖y - x‖
    · right
      obtain ⟨M₀, _, δ, hδ, hlip⟩ := hox
      obtain ⟨k, hk⟩ := exists_nat_gt (max M₀ (1 / δ))
      have hk_M : M₀ ≤ M k := by
        have h1 : M₀ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
        dsimp [M]; linarith
      have hk_ρ : ρ k ≤ δ := by
        have h1 : 1 / δ < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
        have h2 : 1 / δ < M k := by dsimp [M]; linarith
        dsimp [ρ]
        rw [div_le_iff₀ (by positivity : 0 < M k)]
        rw [div_lt_iff₀ hδ] at h2
        linarith
      have hxS : x ∈ S k := by
        refine ⟨ball_subset_closedBall hx_ball, fun y _ hdist ↦ ?_⟩
        have hy_ball : y ∈ ball x δ := mem_ball.mpr (by rw [dist_comm]; exact hdist.trans_le hk_ρ)
        calc ‖f y - f x‖ ≤ M₀ * ‖y - x‖ := hlip y hy_ball
          _ ≤ M k * ‖y - x‖ := mul_le_mul_of_nonneg_right hk_M (norm_nonneg _)
      obtain ⟨x₀, hx₀, hx_x₀⟩ := mem_iUnion₂.mp (hF_cov k (ball_subset_closedBall hx_ball))
      exact mem_iUnion.mpr ⟨k, mem_biUnion hx₀ ⟨⟨⟨hxS, hx_x₀⟩, hx_ball⟩, hx_ndiff⟩⟩
    · exact Or.inl ⟨hx_ball, hox⟩
  have hnull_union : μ (bad_osc ∪ ⋃ k : ℕ, ⋃ x₀ ∈ F_fin k, pieceNull k x₀) = 0 := by
    refine measure_union_null hbad_osc_null (measure_iUnion_null fun k ↦ ?_)
    exact (measure_biUnion_null_iff (hF_fin k).countable).mpr (hpiece_null k)
  have hfinal : μ (ball c r ∩ {x : E | ¬ DifferentiableAt ℝ f x}) = 0 :=
    measure_mono_null hbad_sub hnull_union
  have hfinal' : μ {x : E | ¬ (x ∈ ball c r → DifferentiableAt ℝ f x)} = 0 :=
    measure_mono_null (by intro x hx; push Not at hx; exact hx) hfinal
  exact (ae_restrict_iff' isOpen_ball.measurableSet).mpr (ae_iff.mpr hfinal')

/-- **Stepanov's differentiability theorem** for an arbitrary additive Haar measure `μ` on a
finite-dimensional real normed space `E`: if `f : E → F` is continuous on an open set `Ω` and
satisfies `‖f y - f x‖ ≤ M * ‖y - x‖` on a ball around `μ`-almost every `x ∈ Ω`, then `f` is
Fréchet differentiable `μ`-almost everywhere on `Ω`. -/
theorem ae_differentiableAt_of_bounded_local_osc_of_isAddHaarMeasure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : ContinuousOn f Ω)
    (hosc : ∀ᵐ x ∂μ.restrict Ω,
      ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M * ‖y - x‖) :
    ∀ᵐ x ∂μ.restrict Ω, DifferentiableAt ℝ f x := by
  obtain ⟨T, hT_count, hT_prop, hcov⟩ := exists_countable_ball_cover_of_isOpen hΩ
  have hball : ∀ p ∈ T, μ (ball p.1 p.2 ∩ {x : E | ¬ DifferentiableAt ℝ f x}) = 0 := by
    intro p hp
    have hae := ae_differentiableAt_ball_of_bounded_local_osc μ hf (hT_prop p hp).1
      (hT_prop p hp).2 hosc
    have h_ae := (ae_restrict_iff' isOpen_ball.measurableSet).mp hae
    exact measure_mono_null (by intro x ⟨hx1, hx2⟩ hmem; exact hx2 (hmem hx1))
      (ae_iff.mp h_ae)
  have hnull : μ (Ω ∩ {x : E | ¬ DifferentiableAt ℝ f x}) = 0 := by
    rw [hcov, iUnion₂_inter]
    exact (measure_biUnion_null_iff hT_count).mpr hball
  have hnull' : μ {x : E | ¬ (x ∈ Ω → DifferentiableAt ℝ f x)} = 0 :=
    measure_mono_null (by intro x hx; push Not at hx; exact hx) hnull
  exact (ae_restrict_iff' hΩ.measurableSet).mpr (ae_iff.mpr hnull')

/-- **Stepanov's differentiability theorem**: if `f : E → F` between finite-dimensional real normed
spaces (where `E` carries a Haar volume measure) is continuous on an open set `Ω` and satisfies
`‖f y - f x‖ ≤ M * ‖y - x‖` on a ball around almost every `x ∈ Ω`, then `f` is Fréchet
differentiable almost everywhere on `Ω`. -/
theorem ae_differentiableAt_of_bounded_local_osc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : ContinuousOn f Ω)
    (hosc : ∀ᵐ x ∂volume.restrict Ω,
      ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖f y - f x‖ ≤ M * ‖y - x‖) :
    ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ f x :=
  ae_differentiableAt_of_bounded_local_osc_of_isAddHaarMeasure volume hΩ hf hosc

end Stepanov

end PaperLib.MeasureTheory

namespace PaperLib.Complex

open _root_.Complex Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section PlanarSquareOscillation

private lemma dist_le_diam_frontier_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ≤ Metric.diam (frontier K) := by
  by_cases hxy : x = y
  · rw [hxy, dist_self]
    exact Metric.diam_nonneg
  let v : ℂ := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let L : ℝ → ℂ := fun t ↦ x + (t : ℂ) * v
  have hL_cont : Continuous L :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  let S : Set ℝ := {t : ℝ | L t ∈ K}
  have hS_closed : IsClosed S := hK.isClosed.preimage hL_cont
  have h0 : (0 : ℝ) ∈ S := by simp [S, L, hx]
  have h1 : (1 : ℝ) ∈ S := by simp [S, L, v, hy]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hS_abs : ∀ t ∈ S, |t| * ‖v‖ ≤ R + ‖x‖ := fun t ht ↦ by
    have hLt : ‖L t‖ ≤ R := by simpa using hR ht
    calc |t| * ‖v‖
        = ‖(t : ℂ) * v‖ := by rw [norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs]
      _ = ‖L t - x‖ := by simp [L]
      _ ≤ ‖L t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + ‖x‖ := by linarith
  have hS_bddAbove : BddAbove S := by
    refine ⟨(R + ‖x‖) / ‖v‖, fun t ht ↦ (le_div_iff₀ hv_pos).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hv_pos.le).trans (hS_abs t ht)
  have hS_bddBelow : BddBelow S := by
    refine ⟨-((R + ‖x‖) / ‖v‖), fun t ht ↦ ?_⟩
    have hle : -t ≤ (R + ‖x‖) / ‖v‖ := (le_div_iff₀ hv_pos).mpr
      ((mul_le_mul_of_nonneg_right (neg_le_abs t) hv_pos.le).trans (hS_abs t ht))
    linarith
  let tMax : ℝ := sSup S
  let tMin : ℝ := sInf S
  have htMax_mem : tMax ∈ S := hS_closed.csSup_mem ⟨1, h1⟩ hS_bddAbove
  have htMin_mem : tMin ∈ S := hS_closed.csInf_mem ⟨0, h0⟩ hS_bddBelow
  have h1_le : (1 : ℝ) ≤ tMax := le_csSup hS_bddAbove h1
  have hle_0 : tMin ≤ 0 := csInf_le hS_bddBelow h0
  have htMax_fr : L tMax ∈ frontier K := by
    refine ⟨subset_closure htMax_mem, fun hint ↦ ?_⟩
    have hnhds : L ⁻¹' interior K ∈ 𝓝 tMax :=
      hL_cont.continuousAt (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_ball : tMax + ε / 2 ∈ Metric.ball tMax ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hmem_S : tMax + ε / 2 ∈ S :=
      show L (tMax + ε / 2) ∈ K from interior_subset (hball hmem_ball)
    linarith [le_csSup hS_bddAbove hmem_S]
  have htMin_fr : L tMin ∈ frontier K := by
    refine ⟨subset_closure htMin_mem, fun hint ↦ ?_⟩
    have hnhds : L ⁻¹' interior K ∈ 𝓝 tMin :=
      hL_cont.continuousAt (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_ball : tMin - ε / 2 ∈ Metric.ball tMin ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hmem_S : tMin - ε / 2 ∈ S :=
      show L (tMin - ε / 2) ∈ K from interior_subset (hball hmem_ball)
    linarith [csInf_le hS_bddBelow hmem_S]
  have hfr_bdd : Bornology.IsBounded (frontier K) :=
    hK.isBounded.subset (frontier_subset_closure.trans hK.isClosed.closure_eq.subset)
  have hdist_eq : dist (L tMax) (L tMin) = (tMax - tMin) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : L tMax - L tMin = ((tMax - tMin : ℝ) : ℂ) * v := by
      simp only [L, _root_.Complex.ofReal_sub]; ring
    rw [hsub, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_sub_rev]
  have hle_dist : dist x y ≤ dist (L tMax) (L tMin) := by
    rw [hdist_eq]
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact hle_dist.trans (Metric.dist_le_diam_of_mem hfr_bdd htMax_fr htMin_fr)

private lemma frontier_image_closedComplexRect_subset {Ω : Set ℂ} {f : ℂ → ℂ}
    {a₁ b₁ a₂ b₂ : ℝ} (hQΩ : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω)
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) :
    frontier (f '' closedComplexRect a₁ b₁ a₂ b₂) ⊆
      f '' (closedComplexRect a₁ b₁ a₂ b₂ \
        {z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ z.im ∈ Ioo a₂ b₂}) := by
  let Q : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  let Q₀ : Set ℂ := {z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ z.im ∈ Ioo a₂ b₂}
  have hQ_cpt : IsCompact Q := isCompact_closedComplexRect a₁ b₁ a₂ b₂
  have hfQ_cpt : IsCompact (f '' Q) := hQ_cpt.image_of_continuousOn (hf.mono hQΩ)
  have hfint_open : IsOpen (f '' interior Q) :=
    isOpen_interior.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hf.mono (interior_subset.trans hQΩ)) (hinj.mono (interior_subset.trans hQΩ)) rfl
  have hfint_sub : f '' interior Q ⊆ interior (f '' Q) :=
    interior_maximal (image_mono interior_subset) hfint_open
  have hQ₀_open : IsOpen Q₀ :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hQ₀_sub_Q : Q₀ ⊆ Q := fun z hz ↦
    mem_closedComplexRect_iff.mpr ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hQ₀_sub_int : Q₀ ⊆ interior Q := interior_maximal hQ₀_sub_Q hQ₀_open
  intro w hw
  rw [frontier, hfQ_cpt.isClosed.closure_eq] at hw
  obtain ⟨⟨z, hzQ, rfl⟩, hz_not_int⟩ := hw
  have hz_not_intQ : z ∉ interior Q := fun h ↦ hz_not_int (hfint_sub (mem_image_of_mem f h))
  exact ⟨z, ⟨hzQ, fun hzQ₀ ↦ hz_not_intQ (hQ₀_sub_int hzQ₀)⟩, rfl⟩

private lemma measurePreserving_sub_Icc (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t) (volume.restrict (Icc a b))
      (volume.restrict (Icc (c - b) (c - a))) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ c - t) volume volume := by
    convert (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
      using 1
    ext t; simp [sub_eq_add_neg]
  have hpre : (fun t : ℝ ↦ c - t) ⁻¹' Icc (c - b) (c - a) = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact hmp.restrict_preimage measurableSet_Icc

private lemma measurePreserving_add_Icc (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c + t) (volume.restrict (Icc a b))
      (volume.restrict (Icc (c + a) (c + b))) := by
  have hpre : (fun t : ℝ ↦ c + t) ⁻¹' Icc (c + a) (c + b) = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact (measurePreserving_add_left volume c).restrict_preimage measurableSet_Icc

private lemma setIntegral_sub_Icc (c a b : ℝ) (F : ℝ → ℝ) :
    ∫ t in Icc a b, F (c - t) ∂volume = ∫ y in Icc (c - b) (c - a), F y ∂volume :=
  (measurePreserving_sub_Icc c a b).integral_comp
    (Homeomorph.subLeft c).measurableEmbedding F

private lemma setIntegral_add_Icc (c a b : ℝ) (F : ℝ → ℝ) :
    ∫ t in Icc a b, F (c + t) ∂volume = ∫ y in Icc (c + a) (c + b), F y ∂volume :=
  (measurePreserving_add_Icc c a b).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding F

private lemma integrableOn_comp_sub_Icc {c a b : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (c - b) (c - a)) volume) :
    IntegrableOn (fun t : ℝ ↦ F (c - t)) (Icc a b) volume :=
  ((measurePreserving_sub_Icc c a b).integrable_comp_emb
    (Homeomorph.subLeft c).measurableEmbedding).mpr hF

private lemma integrableOn_comp_add_Icc {c a b : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (c + a) (c + b)) volume) :
    IntegrableOn (fun t : ℝ ↦ F (c + t)) (Icc a b) volume :=
  ((measurePreserving_add_Icc c a b).integrable_comp_emb
    (Homeomorph.addLeft c).measurableEmbedding).mpr hF

private lemma ae_comp_sub_Icc {c a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Icc (c - b) (c - a)), P y) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (c - t) :=
  (measurePreserving_sub_Icc c a b).quasiMeasurePreserving.ae hP

private lemma ae_comp_add_Icc {c a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Icc (c + a) (c + b)), P y) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (c + t) :=
  (measurePreserving_add_Icc c a b).quasiMeasurePreserving.ae hP

private lemma norm_sub_le_setIntegral_horiz_of_deriv_eq {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    {a b y x₁ x₂ : ℝ} (hab : a ≤ b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hderiv : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b),
      deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x = D ((x : ℂ) + (y : ℂ) * I) 1)
    (hint : IntegrableOn (fun x : ℝ ↦ ‖D ((x : ℂ) + (y : ℂ) * I)‖) (Icc a b) volume) :
    ‖f ((x₂ : ℂ) + (y : ℂ) * I) - f ((x₁ : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ x in Icc a b, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume := by
  let γ : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (y : ℂ) * I)
  have hsub : uIcc x₁ x₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hx₁ hx₂
  have hftc := (hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hderiv_le : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b),
      ‖deriv γ x‖ ≤ ‖D ((x : ℂ) + (y : ℂ) * I)‖ := by
    filter_upwards [hderiv] with x hdx
    rw [show deriv γ x = D ((x : ℂ) + (y : ℂ) * I) 1 from hdx]
    simpa using (D ((x : ℂ) + (y : ℂ) * I)).le_opNorm (1 : ℂ)
  have hnorm_le : ‖γ x₂ - γ x₁‖ ≤ ∫ x in uIoc x₁ x₂, ‖deriv γ x‖ ∂volume := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have huIoc_sub : uIoc x₁ x₂ ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc hx₁ hx₂)
  have hderiv_int : IntegrableOn (fun x ↦ ‖deriv γ x‖) (Icc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional).norm
  calc ‖γ x₂ - γ x₁‖
      ≤ ∫ x in uIoc x₁ x₂, ‖deriv γ x‖ ∂volume := hnorm_le
    _ ≤ ∫ x in Icc a b, ‖deriv γ x‖ ∂volume :=
        setIntegral_mono_set hderiv_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          huIoc_sub.eventuallySubset
    _ ≤ ∫ x in Icc a b, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume :=
        integral_mono_ae hderiv_int hint hderiv_le

private lemma norm_sub_le_setIntegral_vert_of_deriv_eq {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    {a b x y₁ y₂ : ℝ} (hab : a ≤ b) (hy₁ : y₁ ∈ Icc a b) (hy₂ : y₂ ∈ Icc a b)
    (hac : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hderiv : ∀ᵐ y : ℝ ∂volume.restrict (Icc a b),
      deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y = D ((x : ℂ) + (y : ℂ) * I) I)
    (hint : IntegrableOn (fun y : ℝ ↦ ‖D ((x : ℂ) + (y : ℂ) * I)‖) (Icc a b) volume) :
    ‖f ((x : ℂ) + (y₂ : ℂ) * I) - f ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤
      ∫ y in Icc a b, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume := by
  let γ : ℝ → ℂ := fun y ↦ f ((x : ℂ) + (y : ℂ) * I)
  have hsub : uIcc y₁ y₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hy₁ hy₂
  have hftc := (hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hderiv_le : ∀ᵐ y : ℝ ∂volume.restrict (Icc a b),
      ‖deriv γ y‖ ≤ ‖D ((x : ℂ) + (y : ℂ) * I)‖ := by
    filter_upwards [hderiv] with y hdy
    rw [show deriv γ y = D ((x : ℂ) + (y : ℂ) * I) I from hdy]
    simpa using (D ((x : ℂ) + (y : ℂ) * I)).le_opNorm I
  have hnorm_le : ‖γ y₂ - γ y₁‖ ≤ ∫ y in uIoc y₁ y₂, ‖deriv γ y‖ ∂volume := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have huIoc_sub : uIoc y₁ y₂ ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc hy₁ hy₂)
  have hderiv_int : IntegrableOn (fun y ↦ ‖deriv γ y‖) (Icc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional).norm
  calc ‖γ y₂ - γ y₁‖
      ≤ ∫ y in uIoc y₁ y₂, ‖deriv γ y‖ ∂volume := hnorm_le
    _ ≤ ∫ y in Icc a b, ‖deriv γ y‖ ∂volume :=
        setIntegral_mono_set hderiv_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          huIoc_sub.eventuallySubset
    _ ≤ ∫ y in Icc a b, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume :=
        integral_mono_ae hderiv_int hint hderiv_le

private lemma diam_frontier_image_closedSquare_le {Ω : Set ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (z₀ : ℂ) {r t : ℝ} (ht_mem : t ∈ Icc r (2 * r))
    (hQt_sub : closedComplexRect (z₀.re - t) (z₀.re + t) (z₀.im - t) (z₀.im + t) ⊆ Ω)
    (hac_bot : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) (z₀.re - 2 * r) (z₀.re + 2 * r))
    (hac_top : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) (z₀.re - 2 * r) (z₀.re + 2 * r))
    (hac_left : AbsolutelyContinuousOnInterval
      (fun y : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) (z₀.im - 2 * r) (z₀.im + 2 * r))
    (hac_right : AbsolutelyContinuousOnInterval
      (fun y : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) (z₀.im - 2 * r) (z₀.im + 2 * r))
    (hderiv_bot : ∀ᵐ x : ℝ ∂volume.restrict (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)),
      deriv (fun s : ℝ ↦ f ((s : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) x =
        D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I) 1)
    (hderiv_top : ∀ᵐ x : ℝ ∂volume.restrict (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)),
      deriv (fun s : ℝ ↦ f ((s : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) x =
        D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) 1)
    (hderiv_left : ∀ᵐ y : ℝ ∂volume.restrict (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)),
      deriv (fun s : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (s : ℂ) * I)) y =
        D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I) I)
    (hderiv_right : ∀ᵐ y : ℝ ∂volume.restrict (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)),
      deriv (fun s : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (s : ℂ) * I)) y =
        D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I) I)
    (hint_bot : IntegrableOn
      (fun x : ℝ ↦ ‖D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖)
      (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)) volume)
    (hint_top : IntegrableOn
      (fun x : ℝ ↦ ‖D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖)
      (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)) volume)
    (hint_left : IntegrableOn
      (fun y : ℝ ↦ ‖D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)) volume)
    (hint_right : IntegrableOn
      (fun y : ℝ ↦ ‖D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)) volume) :
    Metric.diam (frontier (f ''
        closedComplexRect (z₀.re - t) (z₀.re + t) (z₀.im - t) (z₀.im + t))) ≤
      2 * ((∫ x in Icc (z₀.re - 2 * r) (z₀.re + 2 * r),
              ‖D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume) +
           (∫ x in Icc (z₀.re - 2 * r) (z₀.re + 2 * r),
              ‖D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume) +
           (∫ y in Icc (z₀.im - 2 * r) (z₀.im + 2 * r),
              ‖D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume) +
           (∫ y in Icc (z₀.im - 2 * r) (z₀.im + 2 * r),
              ‖D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume)) := by
  let a₁ := z₀.re - 2 * r
  let b₁ := z₀.re + 2 * r
  let a₂ := z₀.im - 2 * r
  let b₂ := z₀.im + 2 * r
  have hr_nn : 0 ≤ r := by linarith [ht_mem.1, ht_mem.2]
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  let Lbot : ℝ := ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume
  let Ltop : ℝ := ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume
  let Lleft : ℝ := ∫ y in Icc a₂ b₂, ‖D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  let Lright : ℝ := ∫ y in Icc a₂ b₂, ‖D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  have hLbot_nn : 0 ≤ Lbot := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLtop_nn : 0 ≤ Ltop := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLleft_nn : 0 ≤ Lleft := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLright_nn : 0 ≤ Lright := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  let c₀₀ : ℂ := ((z₀.re - t : ℝ) : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I
  let c₁₀ : ℂ := ((z₀.re + t : ℝ) : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I
  let c₀₁ : ℂ := ((z₀.re - t : ℝ) : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I
  have hxt_lo : z₀.re - t ∈ Icc a₁ b₁ :=
    ⟨by dsimp [a₁]; linarith [ht_mem.2], by dsimp [b₁]; linarith [ht_mem.1, hr_nn]⟩
  have hxt_hi : z₀.re + t ∈ Icc a₁ b₁ :=
    ⟨by dsimp [a₁]; linarith [ht_mem.1, hr_nn], by dsimp [b₁]; linarith [ht_mem.2]⟩
  have hyt_lo : z₀.im - t ∈ Icc a₂ b₂ :=
    ⟨by dsimp [a₂]; linarith [ht_mem.2], by dsimp [b₂]; linarith [ht_mem.1, hr_nn]⟩
  have hyt_hi : z₀.im + t ∈ Icc a₂ b₂ :=
    ⟨by dsimp [a₂]; linarith [ht_mem.1, hr_nn], by dsimp [b₂]; linarith [ht_mem.2]⟩
  have hdist_corner : ∀ p ∈ closedComplexRect (z₀.re - t) (z₀.re + t) (z₀.im - t) (z₀.im + t) \
      {z : ℂ | z.re ∈ Ioo (z₀.re - t) (z₀.re + t) ∧ z.im ∈ Ioo (z₀.im - t) (z₀.im + t)},
      ‖f p - f c₀₀‖ ≤ Lbot + Ltop + Lleft + Lright := by
    intro p ⟨hp_sq, hp_not⟩
    rw [mem_closedComplexRect_iff] at hp_sq
    have hp_re : p.re ∈ Icc a₁ b₁ := by
      have := hp_sq.1; simp only [mem_Icc] at this ⊢
      exact ⟨by dsimp [a₁]; linarith [ht_mem.2], by dsimp [b₁]; linarith [ht_mem.2]⟩
    have hp_im : p.im ∈ Icc a₂ b₂ := by
      have := hp_sq.2; simp only [mem_Icc] at this ⊢
      exact ⟨by dsimp [a₂]; linarith [ht_mem.2], by dsimp [b₂]; linarith [ht_mem.2]⟩
    have hcases : p.im = z₀.im - t ∨ p.im = z₀.im + t ∨
        p.re = z₀.re - t ∨ p.re = z₀.re + t := by
      have h1 := hp_sq.1.1; have h2 := hp_sq.1.2; have h3 := hp_sq.2.1; have h4 := hp_sq.2.2
      by_contra hne
      push Not at hne
      exact hp_not ⟨⟨lt_of_le_of_ne h1 hne.2.2.1.symm, lt_of_le_of_ne h2 hne.2.2.2⟩,
        ⟨lt_of_le_of_ne h3 hne.1.symm, lt_of_le_of_ne h4 hne.2.1⟩⟩
    rcases hcases with hbot | htop | hleft | hright
    · have hp_eq : p = (p.re : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I := by
        rw [← hbot, _root_.Complex.re_add_im]
      rw [hp_eq]
      have hle := norm_sub_le_setIntegral_horiz_of_deriv_eq ha₁b₁ hxt_lo hp_re
        hac_bot hderiv_bot hint_bot
      linarith
    · have hp_eq : p = (p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I := by
        rw [← htop, _root_.Complex.re_add_im]
      rw [hp_eq]
      have h1 := norm_sub_le_setIntegral_horiz_of_deriv_eq ha₁b₁ hxt_lo hp_re
        hac_top hderiv_top hint_top
      have h2 := norm_sub_le_setIntegral_vert_of_deriv_eq ha₂b₂ hyt_lo hyt_hi
        hac_left hderiv_left hint_left
      have htri : ‖f ((p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) - f c₀₀‖ ≤
          ‖f ((p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) - f c₀₁‖ + ‖f c₀₁ - f c₀₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    · have hp_eq : p = ((z₀.re - t : ℝ) : ℂ) + (p.im : ℂ) * I := by
        rw [← hleft, _root_.Complex.re_add_im]
      rw [hp_eq]
      have hle := norm_sub_le_setIntegral_vert_of_deriv_eq ha₂b₂ hyt_lo hp_im
        hac_left hderiv_left hint_left
      linarith
    · have hp_eq : p = ((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I := by
        rw [← hright, _root_.Complex.re_add_im]
      rw [hp_eq]
      have h1 := norm_sub_le_setIntegral_vert_of_deriv_eq ha₂b₂ hyt_lo hp_im
        hac_right hderiv_right hint_right
      have h2 := norm_sub_le_setIntegral_horiz_of_deriv_eq ha₁b₁ hxt_lo hxt_hi
        hac_bot hderiv_bot hint_bot
      have htri : ‖f (((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I) - f c₀₀‖ ≤
          ‖f (((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I) - f c₁₀‖ + ‖f c₁₀ - f c₀₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨p, hp, rfl⟩ := frontier_image_closedComplexRect_subset hQt_sub hf hinj hw₁
  obtain ⟨q, hq, rfl⟩ := frontier_image_closedComplexRect_subset hQt_sub hf hinj hw₂
  rw [dist_eq_norm]
  have htri : ‖f p - f q‖ ≤ ‖f p - f c₀₀‖ + ‖f q - f c₀₀‖ := by
    calc ‖f p - f q‖ = ‖(f p - f c₀₀) - (f q - f c₀₀)‖ := by congr 1; ring
      _ ≤ ‖f p - f c₀₀‖ + ‖f q - f c₀₀‖ := norm_sub_le _ _
  linarith [hdist_corner p hp, hdist_corner q hq]

private lemma exists_good_le_avg_Icc_r_two_r {r I : ℝ} (hr : 0 < r) {E : ℝ → ℝ}
    {Good : ℝ → Prop} (hE_int : IntegrableOn E (Icc r (2 * r)) volume)
    (hE_le : ∫ t in Icc r (2 * r), E t ∂volume ≤ 4 * I)
    (hgood_ae : ∀ᵐ t : ℝ ∂volume.restrict (Icc r (2 * r)), Good t) :
    ∃ t, Good t ∧ E t ≤ (4 / r) * I := by
  by_contra hnone
  push Not at hnone
  have hgt_ae : ∀ᵐ t : ℝ ∂volume.restrict (Icc r (2 * r)), (4 / r) * I < E t := by
    filter_upwards [hgood_ae] with t ht
    exact hnone t ht
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (4 / r) * I) (Icc r (2 * r)) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hpos_int : 0 < ∫ t in Icc r (2 * r), (E t - (4 / r) * I) ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t ↦ E t - (4 / r) * I) ∩ Icc r (2 * r) =ᵐ[volume]
          Icc r (2 * r) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (sdiff_eq_empty.mpr inter_subset_right ▸ subset_rfl)
          measure_empty, ?_⟩
        have hnull : volume {t : ℝ | t ∈ Icc r (2 * r) ∧ ¬ (4 / r) * I < E t} = 0 := by
          rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hgt_ae
          simpa [not_imp, and_assoc] using hgt_ae
        refine measure_mono_null (fun t ht ↦ ?_) hnull
        exact ⟨ht.1, fun hlt ↦ ht.2 ⟨sub_ne_zero.mpr hlt.ne', ht.1⟩⟩
      rw [measure_congr hsupp, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · filter_upwards [hgt_ae] with t ht using sub_nonneg.mpr ht.le
    · exact hE_int.sub hconst_int
  rw [integral_sub hE_int hconst_int, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hpos_int
  have hconst : (2 * r - r) * ((4 / r) * I) = 4 * I := by field_simp [hr.ne']; ring
  linarith

/-- **Planar square oscillation bound**: if `f : ℂ → ℂ` is continuous, injective, and
`Complex.IsACLOn Ω f`, with slice derivatives matching a locally integrable differential field
`D : ℂ → ℂ →L[ℝ] ℂ`, then for every closed concentric double square
`closedComplexRect (z₀.re - 2*r) (z₀.re + 2*r) (z₀.im - 2*r) (z₀.im + 2*r) ⊆ Ω` (`r > 0`) and
every `w ∈ closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r)`,
`‖f w - f z₀‖ ≤ (8 / r) * ∫ z in Q₂, ‖D z‖ ∂volume`. -/
theorem norm_sub_le_of_mem_closedComplexRect_of_injOn {Ω : Set ℂ} {f : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (hacl : IsACLOn Ω f)
    (hD_loc : LocallyIntegrableOn (fun z ↦ ‖D z‖) Ω volume)
    (hDx : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x = D ((x : ℂ) + (y : ℂ) * I) 1)
    (hDy : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y = D ((x : ℂ) + (y : ℂ) * I) I)
    {z₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (h2r : closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r)
      (z₀.im - 2 * r) (z₀.im + 2 * r) ⊆ Ω)
    (hw : w ∈ closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r)) :
    ‖f w - f z₀‖ ≤ (8 / r) * ∫ z in closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r)
      (z₀.im - 2 * r) (z₀.im + 2 * r), ‖D z‖ ∂volume := by
  let a₁ := z₀.re - 2 * r
  let b₁ := z₀.re + 2 * r
  let a₂ := z₀.im - 2 * r
  let b₂ := z₀.im + 2 * r
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  let Q₂ := closedComplexRect a₁ b₁ a₂ b₂
  have hQ₂_eq : Q₂ = Icc a₁ b₁ ×ℂ Icc a₂ b₂ := by
    ext z; simp [Q₂, mem_closedComplexRect_iff, _root_.Complex.mem_reProdIm]
  have hD_int : IntegrableOn (fun z ↦ ‖D z‖) Q₂ volume :=
    hD_loc.integrableOn_compact_subset h2r (isCompact_closedComplexRect _ _ _ _)
  have hmp := _root_.Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := Icc a₁ b₁) (t := Icc a₂ b₂) measurableSet_Icc measurableSet_Icc
  have hD_prod : Integrable (fun p : ℝ × ℝ ↦ ‖D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have h1 : Integrable ((fun p : ℝ × ℝ ↦ ‖D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) ∘
        _root_.Complex.measurableEquivRealProd) (volume.restrict (Icc a₁ b₁ ×ℂ Icc a₂ b₂)) := by
      have heq : ((fun p : ℝ × ℝ ↦ ‖D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) ∘
          _root_.Complex.measurableEquivRealProd) = fun z ↦ ‖D z‖ := by
        ext z; simp [_root_.Complex.re_add_im]
      rw [heq, ← hQ₂_eq]
      exact hD_int
    exact (hmp.integrable_comp_emb
      _root_.Complex.measurableEquivRealProd.measurableEmbedding).mp h1
  let Lbot : ℝ → ℝ :=
    fun t ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume
  let Ltop : ℝ → ℝ :=
    fun t ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume
  let Lleft : ℝ → ℝ :=
    fun t ↦ ∫ y in Icc a₂ b₂, ‖D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  let Lright : ℝ → ℝ :=
    fun t ↦ ∫ y in Icc a₂ b₂, ‖D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  let I_Q : ℝ := ∫ z in Q₂, ‖D z‖ ∂volume
  have hI_Q_eq_symm : I_Q = ∫ y in Icc a₂ b₂,
      (∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume) ∂volume := by
    have h1 := hmp.integral_comp _root_.Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ‖D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
    rw [_root_.MeasureTheory.integral_prod_symm _ hD_prod] at h1
    rw [← h1]
    dsimp [I_Q]
    rw [hQ₂_eq]
    congr 1; ext z; simp [_root_.Complex.re_add_im]
  have hI_Q_eq_prod : I_Q = ∫ x in Icc a₁ b₁,
      (∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume) ∂volume := by
    have h1 := hmp.integral_comp _root_.Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ‖D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
    rw [_root_.MeasureTheory.integral_prod _ hD_prod] at h1
    rw [← h1]
    dsimp [I_Q]
    rw [hQ₂_eq]
    congr 1; ext z; simp [_root_.Complex.re_add_im]
  have hLy_int : IntegrableOn
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (Icc a₂ b₂) volume := hD_prod.integral_prod_right
  have hLx_int : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (Icc a₁ b₁) volume := hD_prod.integral_prod_left
  have hsub_bot : Icc (z₀.im - 2 * r) (z₀.im - r) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc le_rfl (by dsimp [b₂]; linarith)
  have hsub_top : Icc (z₀.im + r) (z₀.im + 2 * r) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc (by dsimp [a₂]; linarith) le_rfl
  have hsub_left : Icc (z₀.re - 2 * r) (z₀.re - r) ⊆ Icc a₁ b₁ :=
    Icc_subset_Icc le_rfl (by dsimp [b₁]; linarith)
  have hsub_right : Icc (z₀.re + r) (z₀.re + 2 * r) ⊆ Icc a₁ b₁ :=
    Icc_subset_Icc (by dsimp [a₁]; linarith) le_rfl
  have hLbot_le : ∫ t in Icc r (2 * r), Lbot t ∂volume ≤ I_Q := by
    rw [setIntegral_sub_Icc z₀.im r (2 * r)
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume), hI_Q_eq_symm]
    exact setIntegral_mono_set hLy_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      hsub_bot.eventuallySubset
  have hLtop_le : ∫ t in Icc r (2 * r), Ltop t ∂volume ≤ I_Q := by
    rw [setIntegral_add_Icc z₀.im r (2 * r)
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume), hI_Q_eq_symm]
    exact setIntegral_mono_set hLy_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      hsub_top.eventuallySubset
  have hLleft_le : ∫ t in Icc r (2 * r), Lleft t ∂volume ≤ I_Q := by
    rw [setIntegral_sub_Icc z₀.re r (2 * r)
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume), hI_Q_eq_prod]
    exact setIntegral_mono_set hLx_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      hsub_left.eventuallySubset
  have hLright_le : ∫ t in Icc r (2 * r), Lright t ∂volume ≤ I_Q := by
    rw [setIntegral_add_Icc z₀.re r (2 * r)
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume), hI_Q_eq_prod]
    exact setIntegral_mono_set hLx_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      hsub_right.eventuallySubset
  have hLbot_int : IntegrableOn Lbot (Icc r (2 * r)) volume :=
    integrableOn_comp_sub_Icc
      (F := fun y : ℝ ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (hLy_int.mono_set hsub_bot)
  have hLtop_int : IntegrableOn Ltop (Icc r (2 * r)) volume :=
    integrableOn_comp_add_Icc
      (F := fun y : ℝ ↦ ∫ x in Icc a₁ b₁, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (hLy_int.mono_set hsub_top)
  have hLleft_int : IntegrableOn Lleft (Icc r (2 * r)) volume :=
    integrableOn_comp_sub_Icc
      (F := fun x : ℝ ↦ ∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (hLx_int.mono_set hsub_left)
  have hLright_int : IntegrableOn Lright (Icc r (2 * r)) volume :=
    integrableOn_comp_add_Icc
      (F := fun x : ℝ ↦ ∫ y in Icc a₂ b₂, ‖D ((x : ℂ) + (y : ℂ) * I)‖ ∂volume)
      (hLx_int.mono_set hsub_right)
  obtain ⟨hacl_h, hacl_v⟩ := (isACLOn_iff.mp hacl) a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ h2r
  have hDx_rect := hDx a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ h2r
  have hDy_rect := hDy a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ h2r
  have hD_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      IntegrableOn (fun x : ℝ ↦ ‖D ((x : ℂ) + (y : ℂ) * I)‖) (Icc a₁ b₁) volume :=
    hD_prod.prod_left_ae
  have hD_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      IntegrableOn (fun y : ℝ ↦ ‖D ((x : ℂ) + (y : ℂ) * I)‖) (Icc a₂ b₂) volume :=
    hD_prod.prod_right_ae
  let Good : ℝ → Prop := fun t ↦
    t ∈ Icc r (2 * r) ∧
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) a₁ b₁ ∧
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) a₁ b₁ ∧
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) a₂ b₂ ∧
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) a₂ b₂ ∧
    (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      deriv (fun s : ℝ ↦ f ((s : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) x =
        D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I) 1) ∧
    (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      deriv (fun s : ℝ ↦ f ((s : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) x =
        D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) 1) ∧
    (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      deriv (fun s : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (s : ℂ) * I)) y =
        D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I) I) ∧
    (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      deriv (fun s : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (s : ℂ) * I)) y =
        D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I) I) ∧
    IntegrableOn (fun x : ℝ ↦ ‖D ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖) (Icc a₁ b₁) volume ∧
    IntegrableOn (fun x : ℝ ↦ ‖D ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖) (Icc a₁ b₁) volume ∧
    IntegrableOn (fun y : ℝ ↦ ‖D (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖) (Icc a₂ b₂) volume ∧
    IntegrableOn (fun y : ℝ ↦ ‖D (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖) (Icc a₂ b₂) volume
  have hgood_ae : ∀ᵐ t : ℝ ∂volume.restrict (Icc r (2 * r)), Good t := by
    have hmem : ∀ᵐ t : ℝ ∂volume.restrict (Icc r (2 * r)), t ∈ Icc r (2 * r) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem,
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hacl_h),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hacl_h),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hacl_v),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hacl_v),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hDx_rect),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hDx_rect),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hDy_rect),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hDy_rect),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hD_y),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hD_y),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hD_x),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hD_x)] with
        t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  let Lsum : ℝ → ℝ := fun t ↦ Lbot t + Ltop t + Lleft t + Lright t
  have hLsum_int : IntegrableOn Lsum (Icc r (2 * r)) volume :=
    ((hLbot_int.add hLtop_int).add hLleft_int).add hLright_int
  have hLsum_integral_le : ∫ t in Icc r (2 * r), Lsum t ∂volume ≤ 4 * I_Q := by
    have h12 : IntegrableOn (fun t ↦ Lbot t + Ltop t) (Icc r (2 * r)) volume :=
      hLbot_int.add hLtop_int
    have h123 : IntegrableOn (fun t ↦ Lbot t + Ltop t + Lleft t) (Icc r (2 * r)) volume :=
      h12.add hLleft_int
    have heq : ∫ t in Icc r (2 * r), Lsum t ∂volume =
        (∫ t in Icc r (2 * r), Lbot t ∂volume) + (∫ t in Icc r (2 * r), Ltop t ∂volume) +
        (∫ t in Icc r (2 * r), Lleft t ∂volume) + (∫ t in Icc r (2 * r), Lright t ∂volume) := by
      dsimp only [Lsum]
      rw [integral_add h123 hLright_int, integral_add h12 hLleft_int,
        integral_add hLbot_int hLtop_int]
    linarith
  obtain ⟨t, ⟨ht_mem, hac_bot, hac_top, hac_left, hac_right,
    hd_bot, hd_top, hd_left, hd_right, hint_bot, hint_top, hint_left, hint_right⟩, hLsum_le⟩ :=
    exists_good_le_avg_Icc_r_two_r hr hLsum_int hLsum_integral_le hgood_ae
  let Qt := closedComplexRect (z₀.re - t) (z₀.re + t) (z₀.im - t) (z₀.im + t)
  have hQt_sub : Qt ⊆ Ω := fun z hz ↦ by
    rw [mem_closedComplexRect_iff] at hz
    exact h2r (mem_closedComplexRect_iff.mpr
      ⟨⟨by linarith [hz.1.1, ht_mem.2], by linarith [hz.1.2, ht_mem.2]⟩,
       ⟨by linarith [hz.2.1, ht_mem.2], by linarith [hz.2.2, ht_mem.2]⟩⟩)
  have hw_Qt : w ∈ Qt := by
    rw [mem_closedComplexRect_iff] at hw ⊢
    exact ⟨⟨by linarith [hw.1.1, ht_mem.1], by linarith [hw.1.2, ht_mem.1]⟩,
           ⟨by linarith [hw.2.1, ht_mem.1], by linarith [hw.2.2, ht_mem.1]⟩⟩
  have hz₀_Qt : z₀ ∈ Qt := by
    rw [mem_closedComplexRect_iff]
    exact ⟨⟨by linarith [ht_mem.1], by linarith [ht_mem.1]⟩,
           ⟨by linarith [ht_mem.1], by linarith [ht_mem.1]⟩⟩
  have hfQt_cpt : IsCompact (f '' Qt) :=
    (isCompact_closedComplexRect _ _ _ _).image_of_continuousOn (hf.mono hQt_sub)
  have hdiam := diam_frontier_image_closedSquare_le hf hinj z₀ ht_mem hQt_sub
    hac_bot hac_top hac_left hac_right hd_bot hd_top hd_left hd_right
    hint_bot hint_top hint_left hint_right
  have hdist : ‖f w - f z₀‖ ≤ Metric.diam (frontier (f '' Qt)) := by
    rw [← dist_eq_norm]
    exact dist_le_diam_frontier_of_isCompact hfQt_cpt
      (mem_image_of_mem f hw_Qt) (mem_image_of_mem f hz₀_Qt)
  calc ‖f w - f z₀‖
      ≤ Metric.diam (frontier (f '' Qt)) := hdist
    _ ≤ 2 * Lsum t := hdiam
    _ ≤ 2 * ((4 / r) * I_Q) := by gcongr
    _ = (8 / r) * I_Q := by ring

/-- **Planar ball oscillation bound**: under the hypotheses of
`PaperLib.Complex.norm_sub_le_of_mem_closedComplexRect_of_injOn`, for `r > 0` with
`closedBall z₀ (4 * r) ⊆ Ω` and `w ∈ ball z₀ r`,
`‖f w - f z₀‖ ≤ (128 * Real.pi) * r * ⨍ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume`. -/
theorem norm_sub_le_average_of_closedBall_of_injOn {Ω : Set ℂ} {f : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (hacl : IsACLOn Ω f)
    (hD_loc : LocallyIntegrableOn (fun z ↦ ‖D z‖) Ω volume)
    (hDx : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x = D ((x : ℂ) + (y : ℂ) * I) 1)
    (hDy : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y = D ((x : ℂ) + (y : ℂ) * I) I)
    {z₀ w : ℂ} {r : ℝ} (hr : 0 < r) (h4r : closedBall z₀ (4 * r) ⊆ Ω) (hw : w ∈ ball z₀ r) :
    ‖f w - f z₀‖ ≤ (128 * Real.pi) * r * ⨍ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume := by
  let Q₂ := closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r) (z₀.im - 2 * r) (z₀.im + 2 * r)
  have hQ₂_sub : Q₂ ⊆ closedBall z₀ (4 * r) := by
    intro z hz
    rw [mem_closedComplexRect_iff] at hz
    have hre : |(z - z₀).re| ≤ 2 * r := by
      rw [sub_re, abs_le]; exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have him : |(z - z₀).im| ≤ 2 * r := by
      rw [sub_im, abs_le]; exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z - z₀‖ = ‖((z - z₀).re : ℂ) + ((z - z₀).im : ℂ) * I‖ := by
          rw [_root_.Complex.re_add_im]
      _ ≤ ‖((z - z₀).re : ℂ)‖ + ‖((z - z₀).im : ℂ) * I‖ := norm_add_le _ _
      _ = |(z - z₀).re| + |(z - z₀).im| := by
          rw [_root_.Complex.norm_real, norm_mul, _root_.Complex.norm_real,
            _root_.Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 4 * r := by linarith
  have hw_rect : w ∈ closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r) := by
    have hnorm : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    have hre : |(w - z₀).re| < r := (_root_.Complex.abs_re_le_norm _).trans_lt hnorm
    have him : |(w - z₀).im| < r := (_root_.Complex.abs_im_le_norm _).trans_lt hnorm
    rw [sub_re, abs_lt] at hre
    rw [sub_im, abs_lt] at him
    exact mem_closedComplexRect_iff.mpr
      ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
  have hsq := norm_sub_le_of_mem_closedComplexRect_of_injOn hf hinj hacl hD_loc hDx hDy hr
    (hQ₂_sub.trans h4r) hw_rect
  have hB_int : IntegrableOn (fun z ↦ ‖D z‖) (closedBall z₀ (4 * r)) volume :=
    hD_loc.integrableOn_compact_subset h4r (isCompact_closedBall _ _)
  have hint_le : ∫ z in Q₂, ‖D z‖ ∂volume ≤ ∫ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume :=
    setIntegral_mono_set hB_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hQ₂_sub.eventuallySubset
  have hvol_real : volume.real (closedBall z₀ (4 * r)) = 16 * Real.pi * r ^ 2 := by
    rw [Measure.real, _root_.Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have havg_eq : ∫ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume =
      (16 * Real.pi * r ^ 2) * ⨍ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume := by
    rw [← hvol_real, ← smul_eq_mul]
    exact (measure_smul_setAverage (fun z ↦ ‖D z‖)
      (isCompact_closedBall z₀ (4 * r)).measure_lt_top.ne).symm
  calc ‖f w - f z₀‖
      ≤ (8 / r) * ∫ z in Q₂, ‖D z‖ ∂volume := hsq
    _ ≤ (8 / r) * ∫ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume := by gcongr
    _ = (8 / r) * ((16 * Real.pi * r ^ 2) * ⨍ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume) := by
        rw [havg_eq]
    _ = (128 * Real.pi) * r * ⨍ z in closedBall z₀ (4 * r), ‖D z‖ ∂volume := by
        field_simp [hr.ne']; ring

end PlanarSquareOscillation

section GehringLehto

/-- **Gehring–Lehto theorem**: if `f : ℂ → ℂ` is continuous, injective, and `Complex.IsACLOn Ω f`
on an open set `Ω ⊆ ℂ`, and its horizontal and vertical slice derivatives agree a.e. on rectangles
with a locally integrable continuous linear differential `D : ℂ → ℂ →L[ℝ] ℂ`, then `f` is
`ℝ`-differentiable almost everywhere on `Ω`. -/
theorem ae_differentiableAt_of_isACLOn_injOn {Ω : Set ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (hacl : IsACLOn Ω f)
    (hD_loc : LocallyIntegrableOn (fun z ↦ ‖D z‖) Ω volume)
    (hDx : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x = D ((x : ℂ) + (y : ℂ) * I) 1)
    (hDy : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ → closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y = D ((x : ℂ) + (y : ℂ) * I) I) :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z := by
  obtain ⟨T, hT_count, hT_prop, hcov⟩ :=
    PaperLib.MeasureTheory.exists_countable_ball_cover_of_isOpen hΩ
  have hosc_ball : ∀ p ∈ T,
      ∀ᵐ z₀ ∂volume.restrict (ball p.1 p.2),
        ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ w ∈ ball z₀ δ, ‖f w - f z₀‖ ≤ M * ‖w - z₀‖ := by
    intro p hp
    rcases p with ⟨c, r⟩
    obtain ⟨hr, hcΩ⟩ := hT_prop (c, r) hp
    let g_c : ℂ → ℝ := (closedBall c (2 * r)).indicator (fun z ↦ ‖D z‖)
    have hg_int : Integrable g_c volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact hD_loc.integrableOn_compact_subset hcΩ (isCompact_closedBall _ _)
    have hleb := ae_restrict_of_ae (s := ball c r) (μ := volume)
      (IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg_int.locallyIntegrable 0)
    have hmem_ae : ∀ᵐ z₀ ∂volume.restrict (ball c r), z₀ ∈ ball c r :=
      ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [hleb, hmem_ae] with z₀ hz₀_leb hz₀_mem
    obtain ⟨s₀, hs₀, hs₀_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀_mem
    let δ₀ : ℝ := s₀ / 9
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_sub : closedBall z₀ (8 * δ₀) ⊆ ball c r :=
      (closedBall_subset_ball (by dsimp only [δ₀]; linarith)).trans hs₀_sub
    have htend : Tendsto (fun s : ℝ ↦ ⨍ y in closedBall z₀ s, ‖g_c y - g_c z₀‖ ∂volume)
        (𝓝[>] 0) (𝓝 0) :=
      hz₀_leb (fun _ ↦ z₀) id tendsto_id
        (Eventually.of_forall fun _ ↦ mem_closedBall_self (by simp))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (htend (Metric.ball_mem_nhds 0 one_pos))
    have hδ₁_pos' : 0 < δ₁ := hδ₁_pos
    let δ : ℝ := min δ₀ (δ₁ / 9)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    refine ⟨2 * (128 * Real.pi) * (‖D z₀‖ + 1), by positivity, δ, hδ_pos, fun w hw ↦ ?_⟩
    by_cases hwz : w = z₀
    · simp [hwz]
    let rw : ℝ := 2 * ‖w - z₀‖
    have hrw_pos : 0 < rw := mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwz))
    have hw_ball_rw : w ∈ ball z₀ rw := by
      rw [mem_ball, dist_eq_norm]
      dsimp [rw]; linarith
    have hw_lt_δ : ‖w - z₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
    have h4rw_le_δ₀ : 4 * rw ≤ 8 * δ₀ := by
      have h1 : δ ≤ δ₀ := min_le_left _ _
      dsimp [rw]; linarith
    have h4rw_sub_ball : closedBall z₀ (4 * rw) ⊆ ball c r :=
      (closedBall_subset_closedBall h4rw_le_δ₀).trans hδ₀_sub
    have h4rw_sub_2r : closedBall z₀ (4 * rw) ⊆ closedBall c (2 * r) :=
      h4rw_sub_ball.trans
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    have h4rw_sub_Ω : closedBall z₀ (4 * rw) ⊆ Ω := h4rw_sub_2r.trans hcΩ
    have h4rw_mem_Ioc : 4 * rw ∈ Ioc 0 δ₁ := by
      have h1 : δ ≤ δ₁ / 9 := min_le_right _ _
      refine ⟨by positivity, ?_⟩
      dsimp [rw]; linarith
    have havg_lt : ⨍ y in closedBall z₀ (4 * rw), ‖g_c y - g_c z₀‖ ∂volume < 1 := by
      have hmem_ball :
          ⨍ y in closedBall z₀ (4 * rw), ‖g_c y - g_c z₀‖ ∂volume ∈ Metric.ball 0 1 :=
        hδ₁ h4rw_mem_Ioc
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _)] at hmem_ball
      exact hmem_ball
    have hz₀_2r : z₀ ∈ closedBall c (2 * r) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz₀_mem)
    have hgc_z₀ : g_c z₀ = ‖D z₀‖ := indicator_of_mem hz₀_2r _
    have hvol_ne0 : volume (closedBall z₀ (4 * rw)) ≠ 0 :=
      (Measure.measure_pos_of_nonempty_interior volume
        ⟨z₀, interior_maximal ball_subset_closedBall isOpen_ball
          (mem_ball_self (by positivity))⟩).ne'
    have hvol_ne_top : volume (closedBall z₀ (4 * rw)) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hD_int_ball : IntegrableOn (fun y ↦ ‖D y‖) (closedBall z₀ (4 * rw)) volume :=
      hD_loc.integrableOn_compact_subset h4rw_sub_Ω (isCompact_closedBall _ _)
    have hconst_int : IntegrableOn (fun _ : ℂ ↦ ‖D z₀‖) (closedBall z₀ (4 * rw)) volume :=
      integrableOn_const (hs := hvol_ne_top)
    have hdiff_int : IntegrableOn (fun y ↦ ‖g_c y - g_c z₀‖) (closedBall z₀ (4 * rw)) volume := by
      refine IntegrableOn.congr_fun (hD_int_ball.sub hconst_int).norm ?_ measurableSet_closedBall
      intro y hy
      dsimp only [g_c]
      rw [indicator_of_mem (h4rw_sub_2r hy), indicator_of_mem hz₀_2r]
      rfl
    have hle_pt : ∀ y ∈ closedBall z₀ (4 * rw),
        ‖D y‖ ≤ ‖g_c y - g_c z₀‖ + ‖D z₀‖ := fun y hy ↦ by
      rw [hgc_z₀]
      dsimp only [g_c]
      rw [indicator_of_mem (h4rw_sub_2r hy)]
      have htri : ‖D y‖ - ‖D z₀‖ ≤ ‖‖D y‖ - ‖D z₀‖‖ := le_abs_self _
      linarith
    have havg_D : ⨍ y in closedBall z₀ (4 * rw), ‖D y‖ ∂volume ≤ ‖D z₀‖ + 1 := by
      have hmono : ⨍ y in closedBall z₀ (4 * rw), ‖D y‖ ∂volume ≤
          ⨍ y in closedBall z₀ (4 * rw), (‖g_c y - g_c z₀‖ + ‖D z₀‖) ∂volume := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hD_int_ball
          (hdiff_int.add hconst_int) measurableSet_closedBall hle_pt)
          (inv_nonneg.mpr ENNReal.toReal_nonneg)
      have hadd : ⨍ y in closedBall z₀ (4 * rw), (‖g_c y - g_c z₀‖ + ‖D z₀‖) ∂volume =
          (⨍ y in closedBall z₀ (4 * rw), ‖g_c y - g_c z₀‖ ∂volume) +
            ⨍ _ in closedBall z₀ (4 * rw), ‖D z₀‖ ∂volume := by
        rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          ← mul_add, integral_add hdiff_int hconst_int]
      have hconst_avg : ⨍ _ in closedBall z₀ (4 * rw), ‖D z₀‖ ∂volume = ‖D z₀‖ :=
        setAverage_const hvol_ne0 hvol_ne_top _
      linarith
    have hosc_w := norm_sub_le_average_of_closedBall_of_injOn hf hinj hacl hD_loc hDx hDy
      hrw_pos h4rw_sub_Ω hw_ball_rw
    calc ‖f w - f z₀‖
        ≤ (128 * Real.pi) * rw * ⨍ y in closedBall z₀ (4 * rw), ‖D y‖ ∂volume := hosc_w
      _ ≤ (128 * Real.pi) * rw * (‖D z₀‖ + 1) := by gcongr
      _ = 2 * (128 * Real.pi) * (‖D z₀‖ + 1) * ‖w - z₀‖ := by dsimp [rw]; ring
  have hosc_all : ∀ᵐ z₀ ∂volume.restrict Ω,
      ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ w ∈ ball z₀ δ, ‖f w - f z₀‖ ≤ M * ‖w - z₀‖ := by
    have hball_null : ∀ p ∈ T, volume (ball p.1 p.2 ∩
        {z₀ : ℂ | ¬ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ w ∈ ball z₀ δ, ‖f w - f z₀‖ ≤ M * ‖w - z₀‖}) = 0 := by
      intro p hp
      have h_ae := (ae_restrict_iff' isOpen_ball.measurableSet).mp (hosc_ball p hp)
      exact measure_mono_null (by intro z ⟨hz1, hz2⟩ hmem; exact hz2 (hmem hz1))
        (ae_iff.mp h_ae)
    have hnull : volume (Ω ∩
        {z₀ : ℂ | ¬ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ w ∈ ball z₀ δ, ‖f w - f z₀‖ ≤ M * ‖w - z₀‖}) = 0 := by
      rw [hcov, iUnion₂_inter]
      exact (measure_biUnion_null_iff hT_count).mpr hball_null
    have hnull' : volume {z₀ : ℂ | ¬ (z₀ ∈ Ω → ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ w ∈ ball z₀ δ, ‖f w - f z₀‖ ≤ M * ‖w - z₀‖)} = 0 := by
      refine measure_mono_null ?_ hnull
      intro z hz
      by_contra hnot
      exact hz fun hzΩ ↦ by_contra fun hneg ↦ hnot ⟨hzΩ, hneg⟩
    exact (ae_restrict_iff' hΩ.measurableSet).mpr (ae_iff.mpr hnull')
  exact PaperLib.MeasureTheory.ae_differentiableAt_of_bounded_local_osc hΩ hf hosc_all

/-- Positive witness for `PaperLib.Complex.ae_differentiableAt_of_isACLOn_injOn`: the identity map
on `ℂ` satisfies every hypothesis of the Gehring–Lehto theorem and is hence `ℝ`-differentiable
almost everywhere on `ℂ`. -/
theorem ae_differentiableAt_id_via_gehringLehto :
    ∀ᵐ z : ℂ ∂volume.restrict Set.univ, DifferentiableAt ℝ (fun w : ℂ ↦ w) z := by
  refine ae_differentiableAt_of_isACLOn_injOn isOpen_univ continuousOn_id
    (fun _ _ _ _ h ↦ h) (isACLOn_of_contDiffOn contDiffOn_id)
    (D := fun _ ↦ ContinuousLinearMap.id ℝ ℂ) ?_ ?_ ?_
  · simp only [ContinuousLinearMap.norm_id]
    exact locallyIntegrableOn_const 1
  · intro a₁ b₁ a₂ b₂ _ _ _
    refine ae_of_all _ fun y ↦ ae_of_all _ fun x ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    simp [hd.deriv]
  · intro a₁ b₁ a₂ b₂ _ _ _
    refine ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using
        ((_root_.Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    simp [hd.deriv]

/-- Negative witness separating almost-everywhere differentiability from the Gehring–Lehto
hypotheses: the discontinuous real-axis step function `z ↦ if z.re ≤ 0 then 0 else 1` is
`ℝ`-differentiable almost everywhere on `ℂ` yet fails `ContinuousOn`, `InjOn`, and `IsACLOn`
on `Set.univ`. -/
theorem not_continuousOn_and_not_injOn_and_not_isACLOn_step :
    (∀ᵐ z : ℂ ∂volume.restrict Set.univ,
      DifferentiableAt ℝ (fun w : ℂ ↦ if w.re ≤ 0 then (0 : ℂ) else 1) z) ∧
    ¬ ContinuousOn (fun w : ℂ ↦ if w.re ≤ 0 then (0 : ℂ) else 1) Set.univ ∧
    ¬ Set.InjOn (fun w : ℂ ↦ if w.re ≤ 0 then (0 : ℂ) else 1) Set.univ ∧
    ¬ IsACLOn Set.univ (fun w : ℂ ↦ if w.re ≤ 0 then (0 : ℂ) else 1) := by
  let step : ℂ → ℂ := fun w ↦ if w.re ≤ 0 then 0 else 1
  refine ⟨?_, ?_, ?_, not_isACLOn_univ_step⟩
  · have hzero : volume {z : ℂ | z.re = 0} = 0 := volume_setOf_re_eq 0
    have hae : ∀ᵐ z : ℂ ∂volume, z.re ≠ 0 := by
      rw [ae_iff]
      simpa using hzero
    rw [Measure.restrict_univ]
    filter_upwards [hae] with z hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hev : step =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt continuous_re continuous_const
        filter_upwards [hopen.mem_nhds hneg] with w hw
        simp [step, hw.le]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev
    · have hev : step =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
        have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
        filter_upwards [hopen.mem_nhds hpos] with w hw
        simp [step, hw.not_ge]
      exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq hev
  · intro hcont
    let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp [u]; positivity
    have hlim : Tendsto (fun n : ℕ ↦ (u n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using
        _root_.Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    have hstep_lim : Tendsto (fun n : ℕ ↦ step (u n : ℂ)) atTop (𝓝 (step 0)) :=
      ((hcont 0 trivial).continuousAt Filter.univ_mem).tendsto.comp hlim
    have hconst : (fun n : ℕ ↦ step (u n : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext n
      dsimp only [step]
      split_ifs with hle
      · exfalso
        simp only [_root_.Complex.ofReal_re] at hle
        linarith [hu_pos n]
      · rfl
    rw [hconst] at hstep_lim
    have h01 : (1 : ℂ) = step 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) hstep_lim
    simp [step] at h01
  · intro hinj
    have heq : step 0 = step (-1) := by simp [step]
    have h01 : (0 : ℂ) = -1 := hinj trivial trivial heq
    norm_num at h01

end GehringLehto

end PaperLib.Complex
