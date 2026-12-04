module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.SliceEnergyBound
public import PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceLimit

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quantitative $L^\infty$ Vorticity Bound on Zero-Component Cylinders

Passes $r \to 0^+$ and $K \to \infty$ in `sliceEnergyBound_of_zero_comp` via `ZeroSliceLimit`,
and executes a Moser $L^q$ iteration ($q_k = 2 (7/6)^k$) to prove an a.e. $L^\infty(Q_{11/16})$
bound on `vorticityComp H`.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Real RealInnerProductSpace Topology

private lemma rpow_five_div_six_le_vortGInf {p : ℝ} (hp : 7 / 5 ≤ p) (y : ℝ) :
    (y ^ 2 + 1) ^ (5 / 6 * p) ≤
      (4 : ℝ) ^ (5 / 3 : ℝ) * (|vortGInf p y| ^ (10 / 3 : ℝ) + 1) := by
  have hp_nn : 0 ≤ p := by linarith
  have h0 := rpow_le_vortGInf_sq_clean hp y
  have h1 : ((y ^ 2 + 1) ^ (p / 2)) ^ (5 / 3 : ℝ) ≤
      (2 * (vortGInf p y) ^ 2 + 2) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h0 (by norm_num)
  have h2 : (2 * (vortGInf p y) ^ 2 + 2) ^ (5 / 3 : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) *
        ((2 * (vortGInf p y) ^ 2) ^ (5 / 3 : ℝ) + 2 ^ (5 / 3 : ℝ)) :=
    add_rpow_five_div_three_le (mul_nonneg zero_le_two (sq_nonneg _)) zero_le_two
  have hpow_lhs : ((y ^ 2 + 1) ^ (p / 2)) ^ (5 / 3 : ℝ) = (y ^ 2 + 1) ^ (5 / 6 * p) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ y ^ 2 + 1)]; congr 1; ring
  have hpow_rhs : (2 * (vortGInf p y) ^ 2) ^ (5 / 3 : ℝ) =
      (2 : ℝ) ^ (5 / 3 : ℝ) * |vortGInf p y| ^ (10 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← sq_abs (vortGInf p y),
      ← Real.rpow_natCast |vortGInf p y| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2; norm_num
  have h4 :
      (2 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) = (4 : ℝ) ^ (5 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hpow_lhs] at h1
  rw [hpow_rhs] at h2
  calc (y ^ 2 + 1) ^ (5 / 6 * p)
      ≤ (2 : ℝ) ^ (5 / 3 : ℝ) *
          ((2 : ℝ) ^ (5 / 3 : ℝ) * |vortGInf p y| ^ (10 / 3 : ℝ) +
          (2 : ℝ) ^ (5 / 3 : ℝ)) := h1.trans h2
    _ = (4 : ℝ) ^ (5 / 3 : ℝ) * (|vortGInf p y| ^ (10 / 3 : ℝ) + 1) := by
        rw [mul_add, ← mul_assoc, h4]; ring

private lemma zeroSlice_vorticity_Ginf_bound {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    (hv_2 : MemLp v 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hω_2 : MemLp (vorticityComp H) 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    {C_e R' R p : ℝ} (hCe_pos : 0 < C_e)
    (hse_all : ∀ {R' R r p M : ℝ}, 1 / 2 ≤ R' → R' < R → R < 3 / 4 →
      ∀ (hr : 0 < r), r < 3 / 4 - R → 7 / 5 ≤ p → 0 < M →
      ∀ (Cψ : ℝ), (0 ≤ Cψ ∧ ∀ y : ℝ, |vortPsi p M y| ≤ Cψ) →
      let vort := vorticityComp H
      let vort_r := sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort
      let Q_R := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
      let B := (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p M (vort_r z)) +
          (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z)) +
          Cψ * ∫ z in Q_R,
            |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
                (fun y ↦ vort (y, z.2)) z.1 +
              spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
                (fun y ↦ vort (y, z.2)) z.1|
      (∀ᵐ t₂ ∂volume.restrict (Ioo (-R' ^ 2) 0),
        ∫ x in euclidBall 0 R,
          (radCut R' R x) ^ 2 * vortPhi p M (vort_r (x, t₂)) ≤ B) ∧
      (∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) 0,
        (radCut R' R z.1) ^ 2 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤ B))
    (hR' : 1 / 2 ≤ R') (hRR' : R' < R) (hR₃ : R < 3 / 4) (hp : 7 / 5 ≤ p)
    (h1_int : IntegrableOn
      (fun z ↦ |(1 : ℝ)| * (vorticityComp H z ^ 2 + 1) ^ (p / 2))
      (euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0) volume)
    (hv_int : IntegrableOn
      (fun z ↦ |‖v z‖| * (vorticityComp H z ^ 2 + 1) ^ (p / 2))
      (euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0) volume) :
    let vort := vorticityComp H
    let Q_R := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
    let Q_R' := euclidBall 0 R' ×ˢ Ioo (-R' ^ 2) 0
    let B_star : ℝ := (C_e / (R - R') ^ 2) * (∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2)) +
      (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2))
    IntegrableOn (fun z ↦ |vortGInf p (vort z)| ^ (10 / 3 : ℝ)) Q_R' volume ∧
      ∫ z in Q_R', |vortGInf p (vort z)| ^ (10 / 3 : ℝ) ≤
        2 * ballH1L6Const * (4 * p ^ 2 * (B_star + volume.real (euclidBall 0 (3 / 4)))) ^
          (5 / 3 : ℝ) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  let V₃ : ℝ := volume.real B₃
  have hV₃_nn : 0 ≤ V₃ := measureReal_nonneg
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  let vort := vorticityComp H
  have hω_1 : IntegrableOn vort Q₃ volume := hω_2.integrable one_le_two
  have hB₃_fin : volume B₃ < ⊤ := by
    simp only [B₃, euclidBall_def, measure_ball_lt_top]
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hω_sl : MemLp (fun s ↦ ∫ y in B₃, |vort (y, s)|) 2 (volume.restrict I₃) :=
    memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hω_2)
  have hv2_swap : (fun p : ℝ × Vec3 ↦ v (p.2, p.1) 2) =ᵐ[
      (volume.restrict I₃).prod (volume.restrict B₃)] 0 := by
    have h2 : (fun z : Spacetime3 ↦ v z 2) =ᵐ[
        (volume.restrict B₃).prod (volume.restrict I₃)] 0 := by
      rwa [← hprod₃]
    exact (Measure.measurePreserving_swap (μ := volume.restrict I₃)
      (ν := volume.restrict B₃)).quasiMeasurePreserving.ae h2
  have hv2_sl : ∀ᵐ t ∂volume.restrict I₃,
      (fun x ↦ v (x, t) 2) =ᵐ[volume.restrict B₃] 0 :=
    Measure.ae_ae_of_ae_prod hv2_swap
  have hball_pos : 0 < ballH1L6Const := ballH1L6Const_pos
  have hR_pos : 0 < R := by linarith
  have hIsub : Ioo (-R ^ 2) 0 ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  let Q_R : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
  let Q_R' : Set Spacetime3 := euclidBall 0 R' ×ˢ Ioo (-R' ^ 2) 0
  have hQ_R_m : MeasurableSet Q_R := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  have hQR_sub : Q_R ⊆ Q₃ := by
    rw [hQ₃_eq]
    refine Set.prod_mono
      (by dsimp only [B₃]; rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hR₃.le)
      hIsub
  have hQR'_sub_R : Q_R' ⊆ Q_R :=
    Set.prod_mono (by rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hRR'.le)
      (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
  have hQR'_sub_3 : Q_R' ⊆ Q₃ := hQR'_sub_R.trans hQR_sub
  have hQR_fin : volume Q_R < ⊤ := (measure_mono hQR_sub).trans_lt hQ₃_fin
  have : IsFiniteMeasure (volume.restrict Q_R) := ⟨by simp [hQR_fin]⟩
  have hQR'_fin : volume Q_R' < ⊤ := (measure_mono hQR'_sub_3).trans_lt hQ₃_fin
  have : IsFiniteMeasure (volume.restrict Q_R') := ⟨by simp [hQR'_fin]⟩
  have hω_m_QR : AEStronglyMeasurable vort (volume.restrict Q_R) :=
    hω_2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
  have hm_ω : MemLp vort 2 (volume.restrict Q_R) :=
    hω_2.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
  have hv_m_QR : AEStronglyMeasurable v (volume.restrict Q_R) :=
    hv_m.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
  have h1_hold :
      IntegrableOn (fun z ↦ |(1 : ℝ)| * (vort z ^ 2 + 1) ^ (p / 2)) Q_R volume := h1_int
  have hv_hold :
      IntegrableOn (fun z ↦ |‖v z‖| * (vort z ^ 2 + 1) ^ (p / 2)) Q_R volume := hv_int
  let B_star : ℝ := (C_e / (R - R') ^ 2) * (∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2)) +
      (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2))
  have hdiff_pos : 0 < R - R' := sub_pos.mpr hRR'
  have hBstar_nn : 0 ≤ B_star := by
    have h1 : 0 ≤ ∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2) :=
      setIntegral_nonneg hQ_R_m fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) :=
      setIntegral_nonneg hQ_R_m fun _ _ ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) _)
    positivity
  have hsq_lim := tendsto_setIntegral_sq_sliceConv_sub hR_pos hR₃ hω_2
  have hg_int : ∀ r : ℝ, 0 < r → IntegrableOn
      (fun z ↦ |(if hr : 0 < r then
        sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort z else 0) - vort z| ^ 2)
      Q_R volume := by
    intro r hr
    have hsc := memLp_sliceConv_on_prod (R := R) hIsub hr hω_1 hω_sl
    refine (hsc.sub hm_ω).integrable_sq.congr (Eventually.of_forall fun _ ↦ ?_)
    simp [hr]
  obtain ⟨rseq, hr_mem, hr_lim0, hr_L2, hr_ae⟩ :=
    exists_subseq_tendsto_ae_of_tendsto_setIntegral_sq hQ_R_m (sub_pos.mpr hR₃) hg_int hsq_lim
  have hcomm_lim := tendsto_setIntegral_prod_abs_sum_spatialComm_zero hR_pos hR₃ hv_m hH_meas
    (hslice.and hv2_sl |>.mono fun t ⟨⟨h1, _, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩)
    hH_int hω_2
  have hfixed_K : ∀ K : ℝ, 0 < K →
      IntegrableOn (fun z ↦ |vortG p K (vort z)| ^ (10 / 3 : ℝ)) Q_R' volume ∧
        ∫ z in Q_R', |vortG p K (vort z)| ^ (10 / 3 : ℝ) ≤
          2 * ballH1L6Const * (4 * p ^ 2 * (B_star + V₃)) ^ (5 / 3 : ℝ) := by
    intro K hK
    have h2K : 0 < 2 * K := by positivity
    obtain ⟨Cψ, hCψ_nn, hψ_bd⟩ := vortPsi_bdd hp h2K
    have hΦ_lip : ∀ y₁ y₂ : ℝ,
      |vortPhi p (2 * K) y₁ - vortPhi p (2 * K) y₂| ≤ Cψ * |y₁ - y₂| :=
      fun y₁ y₂ ↦ by
        have hnorm : ∀ x ∈ univ, ‖vortPsi p (2 * K) x‖ ≤ Cψ := fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact hψ_bd x
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ ↦ (hasDerivAt_vortPhi p (2 * K) x).hasDerivWithinAt) hnorm convex_univ
          (mem_univ y₂) (mem_univ y₁)
    let vort_r := fun n ↦ sliceConv (euclidBall 0 (3 / 4)) (spatialBump (hr_mem n).1) vort
    have hsc_n (n : ℕ) : MemLp (vort_r n) 2 (volume.restrict Q_R) :=
      memLp_sliceConv_on_prod (R := R) hIsub (hr_mem n).1 hω_1 hω_sl
    have hm_diff (n : ℕ) : MemLp (fun z ↦ vort_r n z - vort z) 2 (volume.restrict Q_R) :=
      (hsc_n n).sub hm_ω
    have hm_diff_abs_2 (n : ℕ) :
        MemLp (fun z ↦ |vort_r n z - vort z|) 2 (volume.restrict Q_R) := by
      simpa only [Real.norm_eq_abs] using (hm_diff n).norm
    have hm_diff_abs_ofReal (n : ℕ) :
        MemLp (fun z ↦ |vort_r n z - vort z|) (ENNReal.ofReal 2) (volume.restrict Q_R) := by
      simpa only [ENNReal.ofReal_ofNat] using hm_diff_abs_2 n
    have hΦ_memLp_of : ∀ {f : Spacetime3 → ℝ}, MemLp f 2 (volume.restrict Q_R) →
        MemLp (fun z ↦ vortPhi p (2 * K) (f z)) 2 (volume.restrict Q_R) := by
      intro f hf
      refine (hf.norm.const_mul Cψ).mono'
        ((contDiff_vortPhi p (2 * K)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      have hbd := hΦ_lip (f z) 0
      have h0 : vortPhi p (2 * K) 0 = 0 := by simp [vortPhi_def]
      rw [h0, sub_zero, sub_zero] at hbd
      rwa [Real.norm_eq_abs, Real.norm_eq_abs]
    let B_seq : ℕ → ℝ := fun n ↦
      (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p (2 * K) (vort_r n z)) +
        (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort_r n z)) +
        Cψ * ∫ z in Q_R,
          |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1|
    have hB_nn (n : ℕ) : 0 ≤ B_seq n := by
      have ha : 0 ≤ ∫ z in Q_R, vortPhi p (2 * K) (vort_r n z) :=
        setIntegral_nonneg hQ_R_m fun _ _ ↦ vortPhi_nonneg hp (2 * K) _
      have hb : 0 ≤ ∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort_r n z) :=
        setIntegral_nonneg hQ_R_m fun _ _ ↦
          mul_nonneg (norm_nonneg _) (vortPhi_nonneg hp (2 * K) _)
      have hc : 0 ≤ ∫ z in Q_R,
          |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1| :=
        setIntegral_nonneg hQ_R_m fun _ _ ↦ abs_nonneg _
      positivity
    have hL2_seq : Tendsto (fun n ↦ ∫ z in Q_R, |vort_r n z - vort z| ^ 2) atTop (𝓝 0) := by
      refine hr_L2.congr fun n ↦ setIntegral_congr_fun hQ_R_m fun z _ ↦ ?_
      simp [vort_r, (hr_mem n).1]
    have hL2_norm_sub (n : ℕ) :
        ∫ z in Q_R, |vort_r n z - vort z| ≤
          (volume.real Q_R) ^ (1 / 2 : ℝ) *
            (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ) := by
      have hm1 :
          MemLp (fun _ : Spacetime3 ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict Q_R) :=
        memLp_const 1
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
        (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
          Real.HolderConjugate (2 : ℝ) (2 : ℝ))
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hm1 (hm_diff_abs_ofReal n)
      simpa only [one_mul, Real.rpow_two, one_pow, setIntegral_const, smul_eq_mul, mul_one,
        abs_abs, one_div] using hhold
    have hv_L2_QR : MemLp (fun z ↦ ‖v z‖) 2 (volume.restrict Q_R) :=
      (hv_2.mono_measure (Measure.restrict_mono hQR_sub le_rfl)).norm
    have hv_L2_QR' : MemLp (fun z ↦ ‖v z‖) (ENNReal.ofReal 2) (volume.restrict Q_R) := by
      simpa only [ENNReal.ofReal_ofNat] using hv_L2_QR
    have hT1_lim : Tendsto (fun n ↦ ∫ z in Q_R, vortPhi p (2 * K) (vort_r n z)) atTop
        (𝓝 (∫ z in Q_R, vortPhi p (2 * K) (vort z))) := by
      have hΦ_int_n (n : ℕ) :
          IntegrableOn (fun z ↦ vortPhi p (2 * K) (vort_r n z)) Q_R volume :=
        (hΦ_memLp_of (hsc_n n)).integrable one_le_two
      have hΦ_int_lim : IntegrableOn (fun z ↦ vortPhi p (2 * K) (vort z)) Q_R volume :=
        (hΦ_memLp_of hm_ω).integrable one_le_two
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_est (n : ℕ) :
          ‖(∫ z in Q_R, vortPhi p (2 * K) (vort_r n z)) -
              (∫ z in Q_R, vortPhi p (2 * K) (vort z))‖ ≤
            Cψ * ((volume.real Q_R) ^ (1 / 2 : ℝ) *
              (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ)) := by
        have hdiff_int : IntegrableOn (fun z ↦ Cψ * |vort_r n z - vort z|) Q_R volume :=
          ((hm_diff_abs_2 n).integrable one_le_two).const_mul Cψ
        have hsub_int : IntegrableOn
            (fun z ↦ |vortPhi p (2 * K) (vort_r n z) - vortPhi p (2 * K) (vort z)|)
            Q_R volume :=
          ((hΦ_int_n n).sub hΦ_int_lim).abs
        calc ‖(∫ z in Q_R, vortPhi p (2 * K) (vort_r n z)) -
              (∫ z in Q_R, vortPhi p (2 * K) (vort z))‖
            = |∫ z in Q_R, vortPhi p (2 * K) (vort_r n z) - vortPhi p (2 * K) (vort z)| := by
              rw [Real.norm_eq_abs, integral_sub (hΦ_int_n n) hΦ_int_lim]
          _ ≤ ∫ z in Q_R, |vortPhi p (2 * K) (vort_r n z) - vortPhi p (2 * K) (vort z)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z in Q_R, Cψ * |vort_r n z - vort z| :=
              setIntegral_mono_on hsub_int hdiff_int hQ_R_m fun z _ ↦ hΦ_lip _ _
          _ = Cψ * ∫ z in Q_R, |vort_r n z - vort z| := integral_const_mul _ _
          _ ≤ Cψ * ((volume.real Q_R) ^ (1 / 2 : ℝ) *
                (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hL2_norm_sub n) hCψ_nn
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall h_est) ?_
      rw [show (0 : ℝ) =
          Cψ * ((volume.real Q_R) ^ (1 / 2 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ)) by simp]
      exact (((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hL2_seq).const_mul _).const_mul _
    have hT2_lim :
        Tendsto (fun n ↦ ∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort_r n z)) atTop
        (𝓝 (∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort z))) := by
      have hvΦ_n (n : ℕ) :
          IntegrableOn (fun z ↦ ‖v z‖ * vortPhi p (2 * K) (vort_r n z)) Q_R volume :=
        hv_L2_QR.integrable_mul (hΦ_memLp_of (hsc_n n))
      have hvΦ_lim :
          IntegrableOn (fun z ↦ ‖v z‖ * vortPhi p (2 * K) (vort z)) Q_R volume :=
        hv_L2_QR.integrable_mul (hΦ_memLp_of hm_ω)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_est (n : ℕ) :
          ‖(∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort_r n z)) -
              (∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort z))‖ ≤
            Cψ * ((∫ z in Q_R, ‖v z‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ)) := by
        have hcs : ∫ z in Q_R, ‖v z‖ * |vort_r n z - vort z| ≤
            (∫ z in Q_R, ‖v z‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ) := by
          have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
            (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
              Real.HolderConjugate (2 : ℝ) (2 : ℝ))
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hv_L2_QR' (hm_diff_abs_ofReal n)
          simpa only [Real.rpow_two, abs_abs, one_div] using hhold
        have hrhs_int :
            IntegrableOn (fun z ↦ Cψ * (‖v z‖ * |vort_r n z - vort z|)) Q_R volume :=
          (hv_L2_QR.integrable_mul (hm_diff_abs_2 n)).const_mul Cψ
        have hlhs_int : IntegrableOn
            (fun z ↦ ‖v z‖ * |vortPhi p (2 * K) (vort_r n z) - vortPhi p (2 * K) (vort z)|)
            Q_R volume := by
          refine ((hvΦ_n n).sub hvΦ_lim).abs.congr (Eventually.of_forall fun z ↦ ?_)
          dsimp only [Pi.sub_apply]
          rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc ‖(∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort_r n z)) -
              (∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort z))‖
            = |∫ z in Q_R, ‖v z‖ * (vortPhi p (2 * K) (vort_r n z) -
                vortPhi p (2 * K) (vort z))| := by
              rw [Real.norm_eq_abs, ← integral_sub (hvΦ_n n) hvΦ_lim]
              congr 1; exact setIntegral_congr_fun hQ_R_m fun z _ ↦ by ring
          _ ≤ ∫ z in Q_R, ‖v z‖ * |vortPhi p (2 * K) (vort_r n z) -
                vortPhi p (2 * K) (vort z)| := by
              refine abs_integral_le_integral_abs.trans_eq
                (setIntegral_congr_fun hQ_R_m fun z _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
          _ ≤ ∫ z in Q_R, Cψ * (‖v z‖ * |vort_r n z - vort z|) := by
              refine setIntegral_mono_on hlhs_int hrhs_int hQ_R_m fun z _ ↦ ?_
              have :=
                mul_le_mul_of_nonneg_left (hΦ_lip (vort_r n z) (vort z)) (norm_nonneg (v z))
              linarith
          _ = Cψ * ∫ z in Q_R, ‖v z‖ * |vort_r n z - vort z| := integral_const_mul _ _
          _ ≤ Cψ * ((∫ z in Q_R, ‖v z‖ ^ 2) ^ (1 / 2 : ℝ) *
                (∫ z in Q_R, |vort_r n z - vort z| ^ 2) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcs hCψ_nn
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall h_est) ?_
      rw [show (0 : ℝ) =
          Cψ * ((∫ z in Q_R, ‖v z‖ ^ 2) ^ (1 / 2 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ)) by simp]
      exact (((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hL2_seq).const_mul _).const_mul _
    have hT3_lim : Tendsto (fun n ↦ ∫ z in Q_R,
        |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1|)
        atTop (𝓝 0) := by
      have hr_within : Tendsto rseq atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hr_lim0, Eventually.of_forall fun n ↦ (hr_mem n).1⟩
      have hbig : Tendsto (fun n ↦ ∫ z in euclidBall 0 R ×ˢ I₃,
          |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1|)
          atTop (𝓝 0) := by
        refine (hcomm_lim.comp hr_within).congr fun n ↦ ?_
        dsimp only [I₃, vort, Function.comp_apply]
        simp only [(hr_mem n).1, ↓reduceDIte]
      refine squeeze_zero (fun n ↦ setIntegral_nonneg hQ_R_m fun _ _ ↦ abs_nonneg _)
        (fun n ↦ ?_) hbig
      have hQR_R3 : Q_R ⊆ euclidBall 0 R ×ˢ I₃ :=
        Set.prod_mono Subset.rfl hIsub
      have hint_R3 : IntegrableOn (fun z ↦
          |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1|)
          (euclidBall 0 R ×ˢ I₃) volume := by
        obtain ⟨_, h_sl, hH_sl⟩ := slice_prod_memLp hH_meas hH_int hω_2
        have hprod_R3 : (volume : Measure Spacetime3).restrict (euclidBall 0 R ×ˢ I₃) =
            (volume.restrict (euclidBall 0 R)).prod (volume.restrict I₃) := by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]
        have hm := aestronglyMeasurable_sum_spatialComm hR₃ (hr_mem n).1 (hr_mem n).2 hv_m hω_2
          (hslice.mono fun _ ht ↦ ht.1) h_sl
        let C₀ : ℝ := volume.real (ball (0 : Vec3) 1) * spatialKerGradBound
        let bound : ℝ → ℝ := fun t ↦
          C₀ * ((∫ x in B₃, velGradNormSq (H (x, t))) + ∫ x in B₃, ‖vort (x, t)‖ ^ 2)
        have hG_prod : Integrable (fun z ↦ velGradNormSq (H z))
            ((volume.restrict B₃).prod (volume.restrict I₃)) := by
          rwa [IntegrableOn, hprod₃] at hH_int
        have hω_prod_sq : Integrable (fun z ↦ ‖vort z‖ ^ 2)
            ((volume.restrict B₃).prod (volume.restrict I₃)) :=
          hprod₃ ▸ hω_2.norm.integrable_sq
        have hbound_int : Integrable bound (volume.restrict I₃) :=
          (hG_prod.integral_prod_right.add hω_prod_sq.integral_prod_right).const_mul C₀
        have hslice_all : ∀ᵐ t ∂volume.restrict I₃,
            Integrable (fun x ↦
              |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, t) 0)
                  (fun y ↦ vort (y, t)) x +
                spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, t) 1)
                  (fun y ↦ vort (y, t)) x|)
              (volume.restrict (euclidBall 0 R)) ∧
            (∫ x in euclidBall 0 R,
              |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, t) 0)
                  (fun y ↦ vort (y, t)) x +
                spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, t) 1)
                  (fun y ↦ vort (y, t)) x|) ≤
              bound t := by
          filter_upwards [hslice, h_sl, hH_sl] with t ⟨hv_t, _, hw_t, _⟩ hω_t hH_t
          exact setIntegral_abs_sum_spatialComm_slice_le hR_pos hR₃ (hr_mem n).1 (hr_mem n).2
            hw_t hv_t hH_t hω_t
        rw [IntegrableOn, hprod_R3, integrable_prod_iff' hm]
        have hm_norm : AEStronglyMeasurable (fun t ↦ ∫ x in euclidBall 0 R,
            ‖|spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, t) 0)
                  (fun y ↦ vort (y, t)) x +
                spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, t) 1)
                  (fun y ↦ vort (y, t)) x|‖)
            (volume.restrict I₃) :=
          hm.prod_swap.integral_prod_right'.congr (Eventually.of_forall fun _ ↦
            integral_congr_ae (Eventually.of_forall fun _ ↦
              (Real.norm_of_nonneg (abs_nonneg _)).symm))
        refine ⟨hslice_all.mono fun _ h ↦ h.1, hbound_int.mono' hm_norm
          (hslice_all.mono fun t ⟨_, ht⟩ ↦ ?_)⟩
        have hnn : 0 ≤ ∫ x in euclidBall 0 R,
            |spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 0 (fun y ↦ v (y, t) 0)
                (fun y ↦ vort (y, t)) x +
              spatialComm (euclidBall 0 (3 / 4)) (hr_mem n).1 1 (fun y ↦ v (y, t) 1)
                (fun y ↦ vort (y, t)) x| :=
          integral_nonneg fun _ ↦ abs_nonneg _
        simpa only [vort, Real.norm_of_nonneg (abs_nonneg _),
          Real.norm_of_nonneg hnn] using ht
      exact setIntegral_mono_set hint_R3 (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hQR_R3)
    let B_inf : ℝ :=
      (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p (2 * K) (vort z)) +
        (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort z))
    have hB_lim : Tendsto B_seq atTop (𝓝 B_inf) := by
      have h3 := ((hT1_lim.const_mul (C_e / (R - R') ^ 2)).add
        (hT2_lim.const_mul (C_e / (R - R')))).add (hT3_lim.const_mul Cψ)
      simpa only [B_seq, B_inf, mul_zero, add_zero] using h3
    have hB_inf_le : B_inf ≤ B_star := by
      have h1 : ∫ z in Q_R, vortPhi p (2 * K) (vort z) ≤
          ∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2) :=
        setIntegral_mono_on (by
          have hm_ω : MemLp vort 2 (volume.restrict Q_R) :=
            hω_2.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
          refine ((hm_ω.norm.const_mul Cψ).mono'
            ((contDiff_vortPhi p (2 * K)).continuous.comp_aestronglyMeasurable hω_m_QR)
            (Eventually.of_forall fun z ↦ ?_)).integrable one_le_two
          have hbd := hΦ_lip (vort z) 0
          have h0 : vortPhi p (2 * K) 0 = 0 := by simp [vortPhi_def]
          rw [h0, sub_zero, sub_zero] at hbd
          rwa [Real.norm_eq_abs, Real.norm_eq_abs])
          (by
            have heq : (fun z ↦ (vort z ^ 2 + 1) ^ (p / 2)) =
                fun z ↦ |(1 : ℝ)| * (vort z ^ 2 + 1) ^ (p / 2) := funext fun _ ↦ by norm_num
            rw [heq]; exact h1_hold)
          hQ_R_m fun z _ ↦ vortPhi_le_rpow_add_one hp (2 * K) (vort z)
      have h2 : ∫ z in Q_R, ‖v z‖ * vortPhi p (2 * K) (vort z) ≤
          ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) :=
        setIntegral_mono_on (by
          have hm_ω : MemLp vort 2 (volume.restrict Q_R) :=
            hω_2.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
          exact hv_L2_QR.integrable_mul ((hm_ω.norm.const_mul Cψ).mono'
            ((contDiff_vortPhi p (2 * K)).continuous.comp_aestronglyMeasurable hω_m_QR)
            (Eventually.of_forall fun z ↦ by
              have hbd := hΦ_lip (vort z) 0
              have h0 : vortPhi p (2 * K) 0 = 0 := by simp [vortPhi_def]
              rw [h0, sub_zero, sub_zero] at hbd
              rwa [Real.norm_eq_abs, Real.norm_eq_abs])))
          (by
            have heq : (fun z ↦ ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2)) =
                fun z ↦ |‖v z‖| * (vort z ^ 2 + 1) ^ (p / 2) :=
              funext fun z ↦ by rw [abs_of_nonneg (norm_nonneg _)]
            rw [heq]; exact hv_hold)
          hQ_R_m fun z _ ↦ mul_le_mul_of_nonneg_left
            (vortPhi_le_rpow_add_one hp (2 * K) (vort z)) (norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hfixed_eps : ∀ δ : ℝ, 0 < δ →
        IntegrableOn (fun z ↦ |vortG p K (vort z)| ^ (10 / 3 : ℝ)) Q_R' volume ∧
          ∫ z in Q_R', |vortG p K (vort z)| ^ (10 / 3 : ℝ) ≤
            2 * ballH1L6Const * (4 * p ^ 2 * (B_star + δ + V₃)) ^ (5 / 3 : ℝ) := by
      intro δ hδ
      have hev : ∀ᶠ n in atTop, B_seq n ≤ B_star + δ :=
        ((tendsto_order.1 hB_lim).2 (B_star + δ) (by linarith)).mono fun _ h ↦ h.le
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      let g_n : ℕ → Spacetime3 → ℝ := fun n z ↦
        |vortG p K (vort_r (n + N) z)| ^ (10 / 3 : ℝ)
      have h_each (n : ℕ) : IntegrableOn (g_n n) Q_R' volume ∧
          ∫ z in Q_R', g_n n z ≤
            2 * ballH1L6Const * (4 * p ^ 2 * (B_star + δ + V₃)) ^ (5 / 3 : ℝ) := by
        obtain ⟨ht_bd, hgrad_bd⟩ := hse_all hR' hRR' hR₃ (hr_mem (n + N)).1 (hr_mem (n + N)).2
          hp h2K Cψ ⟨hCψ_nn, hψ_bd⟩
        obtain ⟨hi, hbd⟩ := zeroSlice_vorticity_fixed_r_K hsw hslice hH_meas hH_int hmom hv2
          hR' hRR' hR₃ (hr_mem (n + N)).1 (hr_mem (n + N)).2 hp hK (hB_nn (n + N))
          ht_bd hgrad_bd
        refine ⟨hi, hbd.trans ?_⟩
        gcongr
        · have := hB_nn (n + N); positivity
        · exact hN (n + N) (Nat.le_add_left N n)
      have hlim_QR' : ∀ᵐ z ∂volume.restrict Q_R', Tendsto (fun n ↦ g_n n z) atTop
          (𝓝 (|vortG p K (vort z)| ^ (10 / 3 : ℝ))) := by
        refine (ae_restrict_of_ae_restrict_of_subset hQR'_sub_R hr_ae).mono fun z hz ↦ ?_
        have h1 : Tendsto (fun n ↦ vort_r (n + N) z) atTop (𝓝 (vort z)) := by
          have hsub := hz.comp (tendsto_add_atTop_nat N)
          refine hsub.congr fun n ↦ ?_
          dsimp only [Function.comp_apply, vort_r]
          simp [(hr_mem (n + N)).1]
        exact ((Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ 10 / 3)).continuousAt.tendsto.comp
          ((contDiff_vortG p K).continuous.continuousAt.tendsto.comp h1).abs)
      have hf_m : AEStronglyMeasurable (fun z ↦ |vortG p K (vort z)| ^ (10 / 3 : ℝ))
          (volume.restrict Q_R') :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
          (continuous_abs.comp_aestronglyMeasurable
            ((contDiff_vortG p K).continuous.comp_aestronglyMeasurable
              (hω_m_QR.mono_measure (Measure.restrict_mono hQR'_sub_R le_rfl))))
      refine integrable_and_integral_le_of_tendsto_ae_of_nonneg ?_
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun n ↦ (h_each n).1) hf_m (fun n ↦ (h_each n).2) hlim_QR'
      exact mul_nonneg (mul_nonneg zero_le_two hball_pos.le)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg p))
          (add_nonneg (add_nonneg hBstar_nn hδ.le) hV₃_nn)) _)
    refine ⟨(hfixed_eps 1 zero_lt_one).1, ?_⟩
    have hlim_rhs : Tendsto (fun m : ℕ ↦
        2 * ballH1L6Const * (4 * p ^ 2 * (B_star + 1 / ((m : ℝ) + 1) + V₃)) ^ (5 / 3 : ℝ))
        atTop (𝓝 (2 * ballH1L6Const * (4 * p ^ 2 * (B_star + V₃)) ^ (5 / 3 : ℝ))) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun m : ℕ ↦ 4 * p ^ 2 * (B_star + 1 / ((m : ℝ) + 1) + V₃))
          atTop (𝓝 (4 * p ^ 2 * (B_star + V₃))) := by
        simpa only [add_zero] using ((h0.const_add B_star).add_const V₃).const_mul (4 * p ^ 2)
      exact ((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 5 / 3)).continuousAt.tendsto.comp
        h1).const_mul (2 * ballH1L6Const)
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun m ↦
      (hfixed_eps (1 / ((m : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos m))).2)
  have hGinf_bd :
      IntegrableOn (fun z ↦ |vortGInf p (vort z)| ^ (10 / 3 : ℝ)) Q_R' volume ∧
        ∫ z in Q_R', |vortGInf p (vort z)| ^ (10 / 3 : ℝ) ≤
          2 * ballH1L6Const * (4 * p ^ 2 * (B_star + V₃)) ^ (5 / 3 : ℝ) := by
    have hlim_ae : ∀ᵐ z ∂volume.restrict Q_R',
        Tendsto (fun m : ℕ ↦ |vortG p ((m : ℝ) + 1) (vort z)| ^ (10 / 3 : ℝ)) atTop
          (𝓝 (|vortGInf p (vort z)| ^ (10 / 3 : ℝ))) :=
      Eventually.of_forall fun z ↦
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).continuousAt.tendsto.comp
          (tendsto_vortG_nat p (vort z)).abs
    have hf_m : AEStronglyMeasurable (fun z ↦ |vortGInf p (vort z)| ^ (10 / 3 : ℝ))
        (volume.restrict Q_R') :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m : ℕ ↦ (hfixed_K ((m : ℝ) + 1) (Nat.cast_add_one_pos m)).1.aestronglyMeasurable)
        hlim_ae
    refine integrable_and_integral_le_of_tendsto_ae_of_nonneg ?_
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun m : ℕ ↦ (hfixed_K ((m : ℝ) + 1) (Nat.cast_add_one_pos m)).1)
      hf_m (fun m : ℕ ↦ (hfixed_K ((m : ℝ) + 1) (Nat.cast_add_one_pos m)).2) hlim_ae
    exact mul_nonneg (mul_nonneg zero_le_two hball_pos.le)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg p))
        (add_nonneg hBstar_nn hV₃_nn)) _)
  exact hGinf_bd

private lemma zeroSlice_vorticity_step {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ {R' R p : ℝ},
      1 / 2 ≤ R' → R' < R → R < 3 / 4 → 7 / 5 ≤ p →
      let vort := vorticityComp H
      let Q_R := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
      let Q_R' := euclidBall 0 R' ×ˢ Ioo (-R' ^ 2) 0
      IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p)) Q_R volume →
      IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 6 * p)) Q_R' volume ∧
      (1 + ∫ z in Q_R', (vort z ^ 2 + 1) ^ (5 / 6 * p)) ≤
        C_step * (p / (R - R')) ^ (10 / 3 : ℝ) *
          (1 + ∫ z in Q_R, (vort z ^ 2 + 1) ^ (5 / 7 * p)) ^ (7 / 6 : ℝ) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨_, hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.1, by
      simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd hH_int
    (by simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw, _⟩ ↦ hw)
  let K_v : ℝ := ∫ z in Q₃, ‖v z‖ ^ (10 / 3 : ℝ)
  let V_Q : ℝ := volume.real Q₃
  let V₃ : ℝ := volume.real B₃
  have hKv_nn : 0 ≤ K_v := setIntegral_nonneg (measurableSet_parabolicCyl (0, 0) (3 / 4))
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hVQ_nn : 0 ≤ V_Q := measureReal_nonneg
  have hV₃_nn : 0 ≤ V₃ := measureReal_nonneg
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have hv_2 : MemLp v 2 (volume.restrict Q₃) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q₃) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  let vort := vorticityComp H
  have hω_2 : MemLp vort 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  obtain ⟨C_e, hCe_pos, hse_all⟩ :=
    sliceEnergyBound_of_zero_comp hsw hslice hH_meas hH_int hmom hv2
  let C_B : ℝ := C_e * (V_Q ^ (3 / 10 : ℝ) + K_v ^ (3 / 10 : ℝ)) + V₃ + 1
  have hCB_pos : 0 < C_B := by positivity
  let C_step : ℝ := 1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q +
    (4 : ℝ) ^ (5 / 3 : ℝ) * (2 * ballH1L6Const * (4 * C_B) ^ (5 / 3 : ℝ))
  have hball_pos : 0 < ballH1L6Const := ballH1L6Const_pos
  have hCstep_pos : 0 < C_step := by
    dsimp only [C_step]
    positivity
  refine ⟨C_step, hCstep_pos, fun {R' R p} hR' hRR' hR₃ hp hω_q ↦ ?_⟩
  have hIsub : Ioo (-R ^ 2) 0 ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  let Q_R : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
  let Q_R' : Set Spacetime3 := euclidBall 0 R' ×ˢ Ioo (-R' ^ 2) 0
  have hQ_R_m : MeasurableSet Q_R := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  have hQ_R'_m : MeasurableSet Q_R' := (isOpen_euclidBall 0 R').measurableSet.prod measurableSet_Ioo
  have hQR_sub : Q_R ⊆ Q₃ := by
    rw [hQ₃_eq]
    refine Set.prod_mono
      (by dsimp only [B₃]; rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hR₃.le)
      hIsub
  have hQR'_sub_R : Q_R' ⊆ Q_R :=
    Set.prod_mono (by rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hRR'.le)
      (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
  have hQR'_sub_3 : Q_R' ⊆ Q₃ := hQR'_sub_R.trans hQR_sub
  have hQR_fin : volume Q_R < ⊤ := (measure_mono hQR_sub).trans_lt hQ₃_fin
  have : IsFiniteMeasure (volume.restrict Q_R) := ⟨by simp [hQR_fin]⟩
  have hQR'_fin : volume Q_R' < ⊤ := (measure_mono hQR'_sub_3).trans_lt hQ₃_fin
  have : IsFiniteMeasure (volume.restrict Q_R') := ⟨by simp [hQR'_fin]⟩
  have hω_m_QR : AEStronglyMeasurable vort (volume.restrict Q_R) :=
    hω_2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
  have hv_m_QR : AEStronglyMeasurable v (volume.restrict Q_R) :=
    hv_m.mono_measure (Measure.restrict_mono hQR_sub le_rfl)
  have h1_hold := holder_rpow_ten_div_three_mul hQ_R_m (by linarith)
    (aestronglyMeasurable_const (b := (1 : ℝ)))
    (integrableOn_const (hs := hQR_fin.ne) (C := |(1 : ℝ)| ^ (10 / 3 : ℝ)))
    hω_m_QR hω_q
  have hv_103_QR : IntegrableOn (fun z ↦ |‖v z‖| ^ (10 / 3 : ℝ)) Q_R volume := by
    refine (hv_103.mono_set hQR_sub).congr_fun (fun z _ ↦ ?_) hQ_R_m
    simp [abs_of_nonneg (norm_nonneg (v z))]
  have hv_hold := holder_rpow_ten_div_three_mul hQ_R_m (by linarith)
    hv_m_QR.norm hv_103_QR hω_m_QR hω_q
  let I_in : ℝ := 1 + ∫ z in Q_R, (vort z ^ 2 + 1) ^ (5 / 7 * p)
  have hJ_nn : 0 ≤ ∫ z in Q_R, (vort z ^ 2 + 1) ^ (5 / 7 * p) :=
    setIntegral_nonneg hQ_R_m fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hIin_ge1 : 1 ≤ I_in := by linarith
  let B_star : ℝ := (C_e / (R - R') ^ 2) * (∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2)) +
      (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2))
  have hdiff_pos : 0 < R - R' := sub_pos.mpr hRR'
  have hdiff_le : R - R' ≤ 1 := by linarith
  have hinv_le : 1 / (R - R') ≤ 1 / (R - R') ^ 2 := by
    rw [div_le_div_iff₀ hdiff_pos (sq_pos_of_pos hdiff_pos)]
    nlinarith
  have hinv2_ge1 : 1 ≤ 1 / (R - R') ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hdiff_pos)]
    nlinarith
  have hBstar_nn : 0 ≤ B_star := by
    have h1 : 0 ≤ ∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2) :=
      setIntegral_nonneg hQ_R_m fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) :=
      setIntegral_nonneg hQ_R_m fun _ _ ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) _)
    positivity
  have hBstar_le : B_star + V₃ ≤ (C_B / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by
    have hvol_QR : ∫ z in Q_R, |(1 : ℝ)| ^ (10 / 3 : ℝ) ≤ V_Q := by
      rw [setIntegral_congr_fun hQ_R_m (fun _ _ ↦ by norm_num :
          ∀ z ∈ Q_R, |(1 : ℝ)| ^ (10 / 3 : ℝ) = (1 : ℝ)),
        setIntegral_const, smul_eq_mul, mul_one]
      exact measureReal_mono hQR_sub hQ₃_fin.ne
    have hKv_QR : ∫ z in Q_R, |‖v z‖| ^ (10 / 3 : ℝ) ≤ K_v := by
      have heq :
          ∫ z in Q_R, |‖v z‖| ^ (10 / 3 : ℝ) = ∫ z in Q_R, ‖v z‖ ^ (10 / 3 : ℝ) :=
        setIntegral_congr_fun hQ_R_m fun z _ ↦ by rw [abs_of_nonneg (norm_nonneg _)]
      rw [heq]
      exact setIntegral_mono_set hv_103 (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hQR_sub.eventuallySubset
    have hT1 : ∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2) ≤
        V_Q ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ) := by
      have heq : ∫ z in Q_R, |(1 : ℝ)| * (vort z ^ 2 + 1) ^ (p / 2) =
          ∫ z in Q_R, (vort z ^ 2 + 1) ^ (p / 2) :=
        setIntegral_congr_fun hQ_R_m fun z _ ↦ by norm_num
      rw [← heq]
      exact h1_hold.2.trans (mul_le_mul
        (Real.rpow_le_rpow (setIntegral_nonneg hQ_R_m fun _ _ ↦ by positivity)
          hvol_QR (by norm_num))
        (Real.rpow_le_rpow hJ_nn (by linarith) (by norm_num))
        (Real.rpow_nonneg hJ_nn _) (Real.rpow_nonneg hVQ_nn _))
    have hT2 : ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) ≤
        K_v ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ) := by
      have heq : ∫ z in Q_R, |‖v z‖| * (vort z ^ 2 + 1) ^ (p / 2) =
          ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) :=
        setIntegral_congr_fun hQ_R_m fun z _ ↦ by rw [abs_of_nonneg (norm_nonneg _)]
      rw [← heq]
      exact hv_hold.2.trans (mul_le_mul
        (Real.rpow_le_rpow (setIntegral_nonneg hQ_R_m fun _ _ ↦ by positivity)
          hKv_QR (by norm_num))
        (Real.rpow_le_rpow hJ_nn (by linarith) (by norm_num))
        (Real.rpow_nonneg hJ_nn _) (Real.rpow_nonneg hKv_nn _))
    have hI710 : 1 ≤ I_in ^ (7 / 10 : ℝ) := Real.one_le_rpow hIin_ge1 (by norm_num)
    have h1_inv : 1 ≤ 1 / (R - R') ^ 2 := hinv2_ge1
    calc B_star + V₃
        ≤ (C_e / (R - R') ^ 2) * (V_Q ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ)) +
            (C_e / (R - R') ^ 2) * (K_v ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ)) +
            (V₃ / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by
          have hCe_R : C_e / (R - R') ≤ C_e / (R - R') ^ 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hinv_le) hCe_pos.le
          have hT2_nn : 0 ≤ ∫ z in Q_R, ‖v z‖ * (vort z ^ 2 + 1) ^ (p / 2) :=
            setIntegral_nonneg hQ_R_m fun _ _ ↦ mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg (by positivity) _)
          have hV3_le : V₃ ≤ (V₃ / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by
            calc V₃ = V₃ * 1 * 1 := by ring
              _ ≤ V₃ * (1 / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1_inv hV₃_nn) hI710 zero_le_one
                    (by positivity)
              _ = (V₃ / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by ring
          nlinarith [mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ C_e / (R - R') ^ 2),
            mul_le_mul hCe_R hT2 hT2_nn (by positivity : 0 ≤ C_e / (R - R') ^ 2)]
      _ ≤ (C_B / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by
          have hnon : 0 ≤ 1 / (R - R') ^ 2 * I_in ^ (7 / 10 : ℝ) := by positivity
          calc (C_e / (R - R') ^ 2) * (V_Q ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ)) +
                (C_e / (R - R') ^ 2) * (K_v ^ (3 / 10 : ℝ) * I_in ^ (7 / 10 : ℝ)) +
                (V₃ / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ)
              = (C_e * (V_Q ^ (3 / 10 : ℝ) + K_v ^ (3 / 10 : ℝ)) + V₃) *
                  (1 / (R - R') ^ 2 * I_in ^ (7 / 10 : ℝ)) := by ring
            _ ≤ C_B * (1 / (R - R') ^ 2 * I_in ^ (7 / 10 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by dsimp only [C_B]; linarith) hnon
            _ = (C_B / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ) := by ring
  have hGinf_bd := zeroSlice_vorticity_Ginf_bound hsw hslice hH_meas hH_int hmom hv2
    hv_2 hω_2 hCe_pos hse_all hR' hRR' hR₃ hp h1_hold.1 hv_hold.1
  have hω_out_m : AEStronglyMeasurable (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 6 * p))
      (volume.restrict Q_R') :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      (((hω_m_QR.mono_measure (Measure.restrict_mono hQR'_sub_R le_rfl)).pow 2).add
        aestronglyMeasurable_const)
  have hrhs_int : IntegrableOn (fun z ↦ (4 : ℝ) ^ (5 / 3 : ℝ) *
      (|vortGInf p (vort z)| ^ (10 / 3 : ℝ) + 1)) Q_R' volume :=
    (hGinf_bd.1.add (integrableOn_const (hs := hQR'_fin.ne))).const_mul _
  have hω_out_int : IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 6 * p)) Q_R' volume := by
    refine hrhs_int.mono' hω_out_m (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact rpow_five_div_six_le_vortGInf hp (vort z)
  refine ⟨hω_out_int, ?_⟩
  have hp_diff_ge1 : 1 ≤ p / (R - R') := by
    rw [one_le_div hdiff_pos]
    linarith
  have hp_ratio_ge1 : 1 ≤ (p / (R - R')) ^ (10 / 3 : ℝ) :=
    Real.one_le_rpow hp_diff_ge1 (by norm_num)
  have hIin_76_ge1 : 1 ≤ I_in ^ (7 / 6 : ℝ) := Real.one_le_rpow hIin_ge1 (by norm_num)
  have hGinf_est : ∫ z in Q_R', |vortGInf p (vort z)| ^ (10 / 3 : ℝ) ≤
      (2 * ballH1L6Const * (4 * C_B) ^ (5 / 3 : ℝ)) * (p / (R - R')) ^ (10 / 3 : ℝ) *
        I_in ^ (7 / 6 : ℝ) := by
    have h4p2 : 4 * p ^ 2 * (B_star + V₃) ≤
        (4 * C_B) * (p / (R - R')) ^ 2 * I_in ^ (7 / 10 : ℝ) := by
      calc 4 * p ^ 2 * (B_star + V₃)
          ≤ 4 * p ^ 2 * ((C_B / (R - R') ^ 2) * I_in ^ (7 / 10 : ℝ)) := by
            gcongr
        _ = (4 * C_B) * (p / (R - R')) ^ 2 * I_in ^ (7 / 10 : ℝ) := by
            rw [div_pow]; ring
    have hrpow_le : (4 * p ^ 2 * (B_star + V₃)) ^ (5 / 3 : ℝ) ≤
        (4 * C_B) ^ (5 / 3 : ℝ) * (p / (R - R')) ^ (10 / 3 : ℝ) * I_in ^ (7 / 6 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) h4p2 (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (p / (R - R')) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ p / (R - R')),
        ← Real.rpow_mul (by positivity : 0 ≤ I_in)]
      norm_num
    refine hGinf_bd.2.trans ?_
    calc 2 * ballH1L6Const * (4 * p ^ 2 * (B_star + V₃)) ^ (5 / 3 : ℝ)
        ≤ 2 * ballH1L6Const * ((4 * C_B) ^ (5 / 3 : ℝ) *
            (p / (R - R')) ^ (10 / 3 : ℝ) * I_in ^ (7 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = _ := by ring
  have hvol_QR' : volume.real Q_R' ≤ V_Q := measureReal_mono hQR'_sub_3 hQ₃_fin.ne
  calc 1 + ∫ z in Q_R', (vort z ^ 2 + 1) ^ (5 / 6 * p)
      ≤ 1 + ∫ z in Q_R', (4 : ℝ) ^ (5 / 3 : ℝ) *
          (|vortGInf p (vort z)| ^ (10 / 3 : ℝ) + 1) := by
        linarith [setIntegral_mono_on hω_out_int hrhs_int hQ_R'_m
          fun z _ ↦ rpow_five_div_six_le_vortGInf hp (vort z)]
    _ = 1 + (4 : ℝ) ^ (5 / 3 : ℝ) * (∫ z in Q_R', |vortGInf p (vort z)| ^ (10 / 3 : ℝ)) +
          (4 : ℝ) ^ (5 / 3 : ℝ) * volume.real Q_R' := by
        rw [integral_const_mul, integral_add hGinf_bd.1 (integrableOn_const (hs := hQR'_fin.ne)),
          setIntegral_const, smul_eq_mul, mul_one, mul_add, add_assoc]
    _ ≤ (1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q) * (p / (R - R')) ^ (10 / 3 : ℝ) *
          I_in ^ (7 / 6 : ℝ) +
          (4 : ℝ) ^ (5 / 3 : ℝ) * (2 * ballH1L6Const * (4 * C_B) ^ (5 / 3 : ℝ)) *
            (p / (R - R')) ^ (10 / 3 : ℝ) * I_in ^ (7 / 6 : ℝ) := by
        have h1V : 1 + (4 : ℝ) ^ (5 / 3 : ℝ) * volume.real Q_R' ≤
            (1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q) * (p / (R - R')) ^ (10 / 3 : ℝ) *
              I_in ^ (7 / 6 : ℝ) := by
          calc 1 + (4 : ℝ) ^ (5 / 3 : ℝ) * volume.real Q_R'
              ≤ 1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q := by gcongr
            _ = (1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q) * 1 * 1 := by ring
            _ ≤ (1 + (4 : ℝ) ^ (5 / 3 : ℝ) * V_Q) * (p / (R - R')) ^ (10 / 3 : ℝ) *
                  I_in ^ (7 / 6 : ℝ) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hp_ratio_ge1 (by positivity))
                  hIin_76_ge1 zero_le_one (by positivity)
        have hG_term : (4 : ℝ) ^ (5 / 3 : ℝ) *
            ∫ z in Q_R', |vortGInf p (vort z)| ^ (10 / 3 : ℝ) ≤
            (4 : ℝ) ^ (5 / 3 : ℝ) * (2 * ballH1L6Const * (4 * C_B) ^ (5 / 3 : ℝ)) *
              (p / (R - R')) ^ (10 / 3 : ℝ) * I_in ^ (7 / 6 : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hGinf_est
            (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (5 / 3 : ℝ))]
        linarith
    _ = C_step * (p / (R - R')) ^ (10 / 3 : ℝ) * I_in ^ (7 / 6 : ℝ) := by
        dsimp only [C_step]; ring

/-! ### 4. Moser $L^q$ iteration and $L^\infty(Q_{11/16})$ vorticity bound -/

private lemma sum_inv_two_mul_rpow_le (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1)) =
      3 - 3 * (6 / 7 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hterm :
        (1 : ℝ) / (2 * (7 / 6 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * (6 / 7 : ℝ) ^ (k + 1) := by
      rw [one_div, mul_inv, ← inv_pow, show (7 / 6 : ℝ)⁻¹ = 6 / 7 by norm_num]; ring
    rw [hterm, pow_succ (6 / 7 : ℝ) k]
    ring

private lemma sum_nat_div_two_mul_rpow_le (k : ℕ) :
    ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1)) =
      18 - (18 + 3 * (k : ℝ)) * (6 / 7 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have hterm : (k : ℝ) / (2 * (7 / 6 : ℝ) ^ (k + 1)) =
        ((k : ℝ) / 2) * (6 / 7 : ℝ) ^ (k + 1) := by
      rw [div_eq_mul_inv, mul_inv, ← inv_pow, show (7 / 6 : ℝ)⁻¹ = 6 / 7 by norm_num]; ring
    rw [hterm, pow_succ (6 / 7 : ℝ) k]
    ring

private lemma moser_iter_bound {A : ℝ} (hA : 1 ≤ A) {I : ℕ → ℝ} (hI_ge : ∀ k, 1 ≤ I k)
    (hI_step : ∀ k, I (k + 1) ≤ A * (81 : ℝ) ^ k * I k ^ (7 / 6 : ℝ)) (k : ℕ) :
    I k ^ (1 / (2 * (7 / 6 : ℝ) ^ k)) ≤
      A ^ (∑ i ∈ Finset.range k, (1 : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1))) *
        (81 : ℝ) ^ (∑ i ∈ Finset.range k, (i : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1))) *
        I 0 ^ (1 / 2 : ℝ) := by
  let q : ℕ → ℝ := fun j ↦ 2 * (7 / 6 : ℝ) ^ j
  have hq_pos : ∀ j, 0 < q j := fun j ↦ by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hq_succ : q (k + 1) = (7 / 6 : ℝ) * q k := by
      dsimp only [q]; rw [pow_succ]; ring
    have hrec : I (k + 1) ^ (1 / q (k + 1)) ≤
        A ^ (1 / q (k + 1)) * (81 : ℝ) ^ ((k : ℝ) / q (k + 1)) * (I k ^ (1 / q k)) := by
      have h1 := Real.rpow_le_rpow (by linarith [hI_ge (k + 1)]) (hI_step k)
        (div_nonneg zero_le_one (hq_pos (k + 1)).le)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith [hI_ge k]) _),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (81 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by linarith [hI_ge k])] at h1
      have he1 : (k : ℝ) * (1 / q (k + 1)) = (k : ℝ) / q (k + 1) := by ring
      have he2 : (7 / 6 : ℝ) * (1 / q (k + 1)) = 1 / q k := by
        rw [hq_succ]; field_simp [(hq_pos k).ne']
      rwa [he1, he2] at h1
    refine hrec.trans ?_
    have hstep := mul_le_mul_of_nonneg_left ih
      (mul_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ A) (1 / q (k + 1)))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 81) ((k : ℝ) / q (k + 1))))
    refine hstep.trans_eq ?_
    rw [Real.rpow_add (by linarith : (0 : ℝ) < A), Real.rpow_add (by norm_num : (0 : ℝ) < 81)]
    dsimp only [q]
    ring

/-- **Quantitative $L^\infty(Q(0, 11/16))$ vorticity bound on zero-component cylinders.** -/
theorem ae_abs_vorticityComp_le_of_zero_comp {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0) :
    ∃ Λ : ℝ, 0 < Λ ∧
      ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (11 / 16)), |vorticityComp H z| ≤ Λ := by
  obtain ⟨C_step, hCstep_pos, hstep⟩ :=
    zeroSlice_vorticity_step hsw hslice hH_meas hH_int hmom hv2
  let vort := vorticityComp H
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  let R : ℕ → ℝ := fun k ↦ 11 / 16 + (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k
  let p : ℕ → ℝ := fun k ↦ (7 / 5 : ℝ) * (7 / 6 : ℝ) ^ k
  let q_exp : ℕ → ℝ := fun k ↦ 2 * (7 / 6 : ℝ) ^ k
  let Q_k : ℕ → Set Spacetime3 := fun k ↦ euclidBall 0 (R k) ×ˢ Ioo (-(R k) ^ 2) 0
  have hR_ge : ∀ k, 11 / 16 < R k := fun k ↦ by
    dsimp only [R]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hR_lt : ∀ k, R k < 3 / 4 := fun k ↦ by
    dsimp only [R]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hR_half : ∀ k, 1 / 2 ≤ R k := fun k ↦ by linarith [hR_ge k]
  have hR_succ : ∀ k, R (k + 1) < R k := fun k ↦ by
    dsimp only [R]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hp_ge : ∀ k, 7 / 5 ≤ p k := fun k ↦ by
    dsimp only [p]
    have : (1 : ℝ) ≤ (7 / 6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hω_2 : MemLp vort 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have hQ_sub3 : ∀ k, Q_k k ⊆ Q₃ := fun k ↦ by
    have hlt := hR_lt k
    have hge := hR_ge k
    intro z hz
    dsimp only [Q_k, Q₃] at hz ⊢
    rw [euclidBall_def] at hz
    rw [parabolicCyl_def, zero_sub]
    exact ⟨ball_subset_ball hlt.le hz.1, Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl hz.2⟩
  have h_base : IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p 0)) (Q_k 0) volume := by
    have heq : (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p 0)) = fun z ↦ vort z ^ 2 + 1 := by
      funext z; simp [p]
    rw [heq]
    have hsq1 : IntegrableOn (fun z ↦ vort z ^ 2) Q₃ volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hω_2.integrable_sq
    have hsq := hsq1.add (integrableOn_const (hs := hQ₃_fin.ne) (C := (1 : ℝ)))
    exact hsq.mono_set (hQ_sub3 0)
  have h_all : ∀ k : ℕ,
      IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (q_exp k / 2)) (Q_k k) volume := by
    intro k
    induction k with
    | zero =>
      have heq : (fun z ↦ (vort z ^ 2 + 1) ^ (q_exp 0 / 2)) =
          fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p 0) := by
        funext z; simp [q_exp, p]
      rwa [heq]
    | succ k ih =>
      have h57 : (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p k)) =
          fun z ↦ (vort z ^ 2 + 1) ^ (q_exp k / 2) := by
        funext z; dsimp only [p, q_exp]; ring_nf
      have h56 : (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 6 * p k)) =
          fun z ↦ (vort z ^ 2 + 1) ^ (q_exp (k + 1) / 2) := by
        funext z; dsimp only [p, q_exp]; rw [pow_succ]; ring_nf
      rw [← h57] at ih
      rw [← h56]
      exact (hstep (hR_half (k + 1)) (hR_succ k) (hR_lt k) (hp_ge k) ih).1
  let I : ℕ → ℝ := fun k ↦ 1 + ∫ z in Q_k k, (vort z ^ 2 + 1) ^ (q_exp k / 2)
  have hI_ge : ∀ k, 1 ≤ I k := fun k ↦ by
    have hnn : 0 ≤ ∫ z in Q_k k, (vort z ^ 2 + 1) ^ (q_exp k / 2) :=
      setIntegral_nonneg ((isOpen_euclidBall 0 (R k)).measurableSet.prod measurableSet_Ioo)
        fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    dsimp only [I]; linarith
  let A : ℝ := max (C_step * (90 : ℝ) ^ (10 / 3 : ℝ)) 1
  have hA_ge : 1 ≤ A := le_max_right _ _
  have hI_step : ∀ k, I (k + 1) ≤ A * (81 : ℝ) ^ k * I k ^ (7 / 6 : ℝ) := by
    intro k
    have ih := h_all k
    have h57 : (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 7 * p k)) =
        fun z ↦ (vort z ^ 2 + 1) ^ (q_exp k / 2) := by
      funext z; dsimp only [p, q_exp]; ring_nf
    have h56 : (fun z ↦ (vort z ^ 2 + 1) ^ (5 / 6 * p k)) =
        fun z ↦ (vort z ^ 2 + 1) ^ (q_exp (k + 1) / 2) := by
      funext z; dsimp only [p, q_exp]; rw [pow_succ]; ring_nf
    have hs := (hstep (hR_half (k + 1)) (hR_succ k) (hR_lt k) (hp_ge k) (h57 ▸ ih)).2
    rw [h56] at hs
    rw [h57] at hs
    have hdiff : R k - R (k + 1) = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := by
      dsimp only [R]; rw [pow_succ]; ring
    have hratio : p k / (R k - R (k + 1)) ≤ 90 * (7 / 3 : ℝ) ^ k := by
      rw [hdiff]
      dsimp only [p]
      have heq : (7 / 5 : ℝ) * (7 / 6 : ℝ) ^ k / ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k) =
          (448 / 5) * (7 / 3 : ℝ) ^ k := by
        calc (7 / 5 : ℝ) * (7 / 6 : ℝ) ^ k / ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k)
            = (7 / 5 * 64) * ((7 / 6 : ℝ) ^ k / (1 / 2 : ℝ) ^ k) := by ring
          _ = (448 / 5) * (7 / 3 : ℝ) ^ k := by rw [← div_pow]; norm_num
      rw [heq]
      have : (0 : ℝ) ≤ (7 / 3 : ℝ) ^ k := by positivity
      linarith
    have hratio3 : p k / (R k - R (k + 1)) ≤ 90 * (3 : ℝ) ^ k :=
      hratio.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num))
    have hpow_103 : (p k / (R k - R (k + 1))) ^ (10 / 3 : ℝ) ≤
        (90 : ℝ) ^ (10 / 3 : ℝ) * (81 : ℝ) ^ k := by
      have hpos : 0 ≤ p k / (R k - R (k + 1)) := by
        have := hR_succ k; have := hp_ge k; positivity
      refine (Real.rpow_le_rpow hpos hratio3 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((3 : ℝ) ^ k) ^ (10 / 3 : ℝ)
          = (3 : ℝ) ^ ((k : ℝ) * (10 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num)]
        _ ≤ (3 : ℝ) ^ (4 * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (81 : ℝ) ^ k := by
            rw [show (4 : ℝ) * (k : ℝ) = ((4 * k : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, pow_mul]
            norm_num
    refine hs.trans ?_
    have hCA : C_step * (90 : ℝ) ^ (10 / 3 : ℝ) ≤ A := le_max_left _ _
    have hI76 : 0 ≤ I k ^ (7 / 6 : ℝ) := Real.rpow_nonneg (by linarith [hI_ge k]) _
    calc C_step * (p k / (R k - R (k + 1))) ^ (10 / 3 : ℝ) * I k ^ (7 / 6 : ℝ)
        ≤ C_step * ((90 : ℝ) ^ (10 / 3 : ℝ) * (81 : ℝ) ^ k) * I k ^ (7 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_103 hCstep_pos.le) hI76
      _ = (C_step * (90 : ℝ) ^ (10 / 3 : ℝ)) * (81 : ℝ) ^ k * I k ^ (7 / 6 : ℝ) := by ring
      _ ≤ A * (81 : ℝ) ^ k * I k ^ (7 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCA (by positivity)) hI76
  let Λ₀ : ℝ := A ^ (3 : ℝ) * (81 : ℝ) ^ (18 : ℝ) * I 0 ^ (1 / 2 : ℝ)
  have hΛ₀_ge : 1 ≤ Λ₀ := by
    have hI0 : 1 ≤ I 0 ^ (1 / 2 : ℝ) := Real.one_le_rpow (hI_ge 0) (by norm_num)
    have hA3 : 1 ≤ A ^ (3 : ℝ) := Real.one_le_rpow hA_ge (by norm_num)
    have h81 : 1 ≤ (81 : ℝ) ^ (18 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith
  have hI_unif : ∀ k, I k ≤ Λ₀ ^ q_exp k := by
    intro k
    have hmb := moser_iter_bound hA_ge hI_ge hI_step k
    have hS1 : ∑ i ∈ Finset.range k, (1 : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1)) ≤ 3 := by
      rw [sum_inv_two_mul_rpow_le]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 7) k]
    have hS2 : ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (7 / 6 : ℝ) ^ (i + 1)) ≤ 18 := by
      rw [sum_nat_div_two_mul_rpow_le]
      have : 0 ≤ (18 + 3 * (k : ℝ)) * (6 / 7 : ℝ) ^ k := by positivity
      linarith
    have hX_le : I k ^ (1 / q_exp k) ≤ Λ₀ := hmb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA_ge hS1)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hS2) (by positivity) (by positivity))
      (by positivity))
    have hq_pos : 0 < q_exp k := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hI_ge k]) _) hX_le hq_pos.le
    rwa [← Real.rpow_mul (by linarith [hI_ge k]), one_div_mul_cancel hq_pos.ne',
      Real.rpow_one] at hpow
  let Q_end : Set Spacetime3 := parabolicCyl (0, 0) (11 / 16)
  have hQ_end_sub : ∀ k, Q_end ⊆ Q_k k := fun k z hz ↦ by
    dsimp only [Q_end] at hz
    rw [parabolicCyl_def, zero_sub] at hz
    have hR := hR_ge k
    exact ⟨ball_subset_ball hR.le hz.1, Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl hz.2⟩
  refine ⟨Λ₀ + 1, by linarith, ?_⟩
  by_contra hnot
  let E : Set Spacetime3 := {z | Λ₀ + 1 < |vort z|}
  have hE_pos : 0 < (volume.restrict Q_end) E := by
    rw [ae_iff] at hnot
    simpa only [not_le, E] using pos_iff_ne_zero.mpr hnot
  have hQ_end_fin : volume Q_end < ⊤ := volume_parabolicCyl_lt_top (0, 0) (11 / 16)
  have : IsFiniteMeasure (volume.restrict Q_end) := ⟨by simp [hQ_end_fin]⟩
  have hω_m_end : AEStronglyMeasurable vort (volume.restrict Q_end) :=
    hω_2.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      ((hQ_end_sub 0).trans (hQ_sub3 0))
      le_rfl)
  let vort' : Spacetime3 → ℝ := hω_m_end.mk vort
  have hvort_ae : vort =ᵐ[volume.restrict Q_end] vort' := hω_m_end.ae_eq_mk
  let E' : Set Spacetime3 := {z | Λ₀ + 1 < |vort' z|}
  have hE'_m : MeasurableSet E' :=
    (measurableSet_lt measurable_const measurable_id).preimage
      hω_m_end.stronglyMeasurable_mk.measurable.norm
  have hE'_eq : (volume.restrict Q_end) E' = (volume.restrict Q_end) E := by
    refine measure_congr (hvort_ae.mono fun z hz ↦ ?_)
    simp [E, E', hz]
  have hE'_pos : 0 < (volume.restrict Q_end) E' := hE'_eq ▸ hE_pos
  let m' : ℝ := (volume.restrict Q_end).real E'
  have hm'_pos : 0 < m' := by
    dsimp only [m', Measure.real]
    exact ENNReal.toReal_pos hE'_pos.ne' (measure_ne_top (volume.restrict Q_end) E')
  have hcheb : ∀ k : ℕ, m' * (Λ₀ + 1) ^ q_exp k ≤ Λ₀ ^ q_exp k := by
    intro k
    have h_int_k : IntegrableOn (fun z ↦ (vort z ^ 2 + 1) ^ (q_exp k / 2)) Q_end volume :=
      (h_all k).mono_set (hQ_end_sub k)
    have h_int_k' : Integrable (fun z ↦ (vort' z ^ 2 + 1) ^ (q_exp k / 2))
        (volume.restrict Q_end) :=
      h_int_k.congr_fun_ae (hvort_ae.mono fun z hz ↦ by simp [hz])
    have h_lower :
        m' * (Λ₀ + 1) ^ q_exp k ≤
          ∫ z in E', (vort' z ^ 2 + 1) ^ (q_exp k / 2) ∂(volume.restrict Q_end) := by
      have hc_int : Integrable (fun _ : Spacetime3 ↦ (Λ₀ + 1) ^ q_exp k)
          ((volume.restrict Q_end).restrict E') :=
        integrableOn_const (hs := (measure_ne_top (volume.restrict Q_end) E'))
      have hmono := setIntegral_mono_on hc_int h_int_k'.integrableOn hE'_m fun z hz ↦ ?_
      · rwa [setIntegral_const, smul_eq_mul] at hmono
      · have hz' : Λ₀ + 1 < |vort' z| := hz
        have hsq : (Λ₀ + 1) ^ 2 ≤ vort' z ^ 2 + 1 := by
          have := pow_le_pow_left₀ (by linarith) hz'.le 2
          rw [sq_abs] at this
          linarith
        have hq2 : 0 ≤ q_exp k / 2 := by positivity
        have hrp := Real.rpow_le_rpow (sq_nonneg _) hsq hq2
        rwa [← Real.rpow_natCast (Λ₀ + 1) 2, ← Real.rpow_mul (by linarith),
          show ((2 : ℕ) : ℝ) * (q_exp k / 2) = q_exp k by
            simp only [Nat.cast_ofNat]; ring] at hrp
    have h_sub_Q :
        ∫ z in E', (vort' z ^ 2 + 1) ^ (q_exp k / 2) ∂(volume.restrict Q_end) ≤
          ∫ z in Q_end, (vort z ^ 2 + 1) ^ (q_exp k / 2) := by
      calc ∫ z in E', (vort' z ^ 2 + 1) ^ (q_exp k / 2) ∂(volume.restrict Q_end)
          ≤ ∫ z, (vort' z ^ 2 + 1) ^ (q_exp k / 2) ∂(volume.restrict Q_end) :=
            setIntegral_le_integral h_int_k' (Eventually.of_forall fun _ ↦ by positivity)
        _ = ∫ z in Q_end, (vort z ^ 2 + 1) ^ (q_exp k / 2) :=
            integral_congr_ae (hvort_ae.symm.mono fun z hz ↦ by simp [hz])
    have h_le_Ik : ∫ z in Q_end, (vort z ^ 2 + 1) ^ (q_exp k / 2) ≤ I k := by
      have h1 : ∫ z in Q_end, (vort z ^ 2 + 1) ^ (q_exp k / 2) ≤
          ∫ z in Q_k k, (vort z ^ 2 + 1) ^ (q_exp k / 2) :=
        setIntegral_mono_set (h_all k) (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (hQ_end_sub k))
      dsimp only [I]; linarith
    exact h_lower.trans (h_sub_Q.trans (h_le_Ik.trans (hI_unif k)))
  let r : ℝ := ((Λ₀ + 1) / Λ₀) ^ (1 / 3 : ℝ)
  have hr_gt1 : 1 < r := by
    have hbase : 1 < (Λ₀ + 1) / Λ₀ := (one_lt_div (by linarith)).mpr (by linarith)
    exact Real.one_lt_rpow hbase (by norm_num)
  have hbound : ∀ k : ℕ, r ^ k ≤ 1 / m' := by
    intro k
    have h1 := hcheb k
    have hΛ_pos : 0 < Λ₀ ^ q_exp k := Real.rpow_pos_of_pos (by linarith) _
    have hdiv : ((Λ₀ + 1) / Λ₀) ^ q_exp k ≤ 1 / m' := by
      rw [Real.div_rpow (by linarith) (by linarith), div_le_div_iff₀ hΛ_pos hm'_pos]
      nlinarith
    have hbern : (k : ℝ) / 3 ≤ q_exp k := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 6) k
      rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at hb
      dsimp only [q_exp]
      linarith
    have hrk : r ^ k ≤ ((Λ₀ + 1) / Λ₀) ^ q_exp k := by
      have heq : r ^ k = ((Λ₀ + 1) / Λ₀) ^ ((k : ℝ) / 3) := by
        dsimp only [r]
        rw [← Real.rpow_natCast (((Λ₀ + 1) / Λ₀) ^ (1 / 3 : ℝ)) k,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le
        ((one_le_div (by linarith)).mpr (by linarith)) hbern
    exact hrk.trans hdiv
  have hlim : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt1
  obtain ⟨k, hk⟩ := (tendsto_atTop.1 hlim (1 / m' + 1)).exists
  linarith [hbound k]

@[simp] lemma sliceConv_zero {r : ℝ} (hr : 0 < r) (z : Spacetime3) :
    sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) 0 z = 0 := by
  rw [sliceConv_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet]; simp

end IncompressibleNavierStokes

end
