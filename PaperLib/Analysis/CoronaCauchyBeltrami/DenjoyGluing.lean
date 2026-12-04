module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoySymmetry

import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyGreen
import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyHysteresis
import PaperLib.Analysis.CoronaCauchyBeltrami.DiskCorona
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Hysteresis Gluing, Koszul Carleson Data, and 2-Rectangle Green Pairing on Real Denjoy Domains

This module implements the Garnett–Jones gluing and Green-pairing theorem for real-symmetric
corona tuples on real Denjoy domains $\mathbb{C} \setminus E$ ($E \subseteq \mathbb{R}$ compact,
$\mathrm{vol}(\partial E) = 0$):

- Publicly re-exports `PaperLib.Analysis.CoronaCauchyBeltrami.DenjoySymmetry`
  (`IsRealSymmetricOn`, `denjoy_realSymmetric_reduction`, `exists_low_density_bezout`,
  `exists_uhp_boundary_values`, `ae_bezout_uhp_boundary`, harmonic measure limits).
- Proves `Complex.Denjoy.denjoy_glued_koszul_green`: given a real-symmetric $\delta$-corona
  $N$-tuple $F$ on $\mathbb{C} \setminus E$, constructs the $H^\infty(\mathbb{C}_+)$ boundary
  values $g_b$ and the skew-symmetric Carleson Koszul data $b_{j,k}$ supported where
  $\varepsilon_1 \le \omega(z, E) \le \varepsilon_0$, together with the 2-rectangle Green pairing
  identity against every $H \in H^\infty(\mathbb{C} \setminus E)$ with $O(|z|^{-2})$ decay and
  $L^2(\mathbb{R})$ boundary values $H_\pm$ agreeing a.e. on $E^c$.
-/

open Set Metric Filter MeasureTheory Topology
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal Real

namespace Complex.Denjoy

/-! ### Private Wirtinger and Restriction Helpers -/

private lemma harmonicMeasureUHP_eq_explicit (E : Set ℝ) (z : ℂ) :
    harmonicMeasureUHP E z =
      ∫ t in E, (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) := by
  rw [harmonicMeasureUHP_def]
  exact integral_congr_ae (.of_forall fun t ↦ poissonKernelUHP_def z t)

private lemma isBoundedHolomorphicOn_mono {U V : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn U f) (hVU : V ⊆ U) : IsBoundedHolomorphicOn V f :=
  ⟨hf.1.mono hVU, let ⟨M, hM, hMb⟩ := hf.2; ⟨M, hM, fun z hz ↦ hMb z (hVU hz)⟩⟩

private lemma wirtinger_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I = 0 := by
  have hfd : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv f z)).restrictScalars ℝ) z :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  ring

private lemma wirtinger_mul_holomorphic {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℂ v z) :
    Complex.I * fderiv ℝ (fun w ↦ u w * v w) z 1 -
        fderiv ℝ (fun w ↦ u w * v w) z Complex.I =
      (Complex.I * fderiv ℝ u z 1 - fderiv ℝ u z Complex.I) * v z := by
  have hmul : HasFDerivAt (fun w ↦ u w * v w)
      (u z • fderiv ℝ v z + v z • fderiv ℝ u z) z :=
    hu.hasFDerivAt.mul (hv.restrictScalars ℝ).hasFDerivAt
  rw [hmul.fderiv]
  have hv0 := wirtinger_of_differentiableAt_complex hv
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination u z * hv0

private lemma wirtinger_ofReal_comp {η : ℂ → ℝ} {z : ℂ} (hη : DifferentiableAt ℝ η z) :
    Complex.I * fderiv ℝ (fun w ↦ (η w : ℂ)) z 1 -
        fderiv ℝ (fun w ↦ (η w : ℂ)) z Complex.I =
      (2 * Complex.I) *
        ((1 / 2 : ℂ) * ((fderiv ℝ η z 1 : ℂ) + Complex.I * (fderiv ℝ η z Complex.I : ℂ))) := by
  have hcomp : HasFDerivAt (fun w ↦ (η w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ η z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hη.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  ring_nf; rw [Complex.I_sq]; ring

private lemma wirtinger_conj_refl {u : ℂ → ℂ} {w : ℂ}
    (hu : DifferentiableAt ℝ u (starRingEnd ℂ w)) :
    DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (u (starRingEnd ℂ z))) w ∧
      Complex.I * fderiv ℝ (fun z ↦ starRingEnd ℂ (u (starRingEnd ℂ z))) w 1 -
          fderiv ℝ (fun z ↦ starRingEnd ℂ (u (starRingEnd ℂ z))) w Complex.I =
        -starRingEnd ℂ (Complex.I * fderiv ℝ u (starRingEnd ℂ w) 1 -
          fderiv ℝ u (starRingEnd ℂ w) Complex.I) := by
  have hcomp : HasFDerivAt (fun z ↦ starRingEnd ℂ (u (starRingEnd ℂ z)))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((fderiv ℝ u (starRingEnd ℂ w)).comp Complex.conjCLE.toContinuousLinearMap)) w :=
    Complex.conjCLE.hasFDerivAt.comp w (hu.hasFDerivAt.comp w Complex.conjCLE.hasFDerivAt)
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, map_neg, map_sub, map_mul]
  ring

/-! ### Main Gluing, Koszul Carleson Data, and 2-Rectangle Green Pairing Theorem -/

public section

/-- Glued Bézout data, skew-symmetric Carleson Koszul data $b_{j,k}$ supported in the hysteresis
band $\{\varepsilon_1 \le \omega(\cdot, E) \le \varepsilon_0\}$, and the 2-rectangle Green pairing
identity on real Denjoy domains $\mathbb{C} \setminus E$ ($E \subseteq \mathbb{R}$ compact,
$\mathrm{vol}(\partial E) = 0$). -/
theorem denjoy_glued_koszul_green {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε₁ C_disk C_Carl : ℝ), 0 < ε₁ ∧ ε₁ < 1 / 2 ∧ 0 < C_disk ∧ 0 < C_Carl ∧
      ∀ (E : Set ℝ), IsCompact E → volume (frontier E) = 0 →
        ∀ (F : Fin N → ℂ → ℂ),
          IsCoronaTupleOn (Complex.ofReal '' E)ᶜ δ F →
          (∀ j, IsRealSymmetricOn (Complex.ofReal '' E)ᶜ (F j)) →
          ∃ (g_b : Fin N → ℝ → ℂ) (b : Fin N → Fin N → ℂ → ℂ),
            (∀ j, StronglyMeasurable (g_b j)) ∧
            (∀ j x, ‖g_b j x‖ ≤ C_disk) ∧
            (∀ F_b : Fin N → ℝ → ℂ,
              (∀ j, ∀ A : ℝ, 0 < A → MemLp (F_b j) 2 (volume.restrict (Set.Icc (-A) A))) →
              (∀ j, ∀ A : ℝ, 0 < A →
                Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A,
                  ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
              ∀ᵐ x ∂volume, ∑ j : Fin N, F_b j x * g_b j x = 1) ∧
            (∀ j k z, b k j z = -b j k z) ∧
            (∀ j k, IntegrableOn (fun z : ℂ ↦ ‖b j k z‖) {z : ℂ | 0 < z.im} volume ∧
              AEStronglyMeasurable (b j k) volume ∧
              IsFiniteMeasure
                ((volume.restrict {z : ℂ | 0 < z.im}).withDensity
                  (fun z ↦ ENNReal.ofReal ‖b j k z‖)) ∧
              IsCarlesonMeasureUHP
                ((volume.restrict {z : ℂ | 0 < z.im}).withDensity
                  (fun z ↦ ENNReal.ofReal ‖b j k z‖)) C_Carl ∧
              ∀ᵐ w ∂((volume.restrict {z : ℂ | 0 < z.im}).withDensity
                  (fun z ↦ ENNReal.ofReal ‖b j k z‖)),
                0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) ∧
            ∀ (j : Fin N) (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
              IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
              (∃ C_H R_H : ℝ, ∀ z : ℂ, R_H ≤ ‖z‖ → ‖H z‖ ≤ C_H / ‖z‖ ^ 2) →
              MemLp H_plus 2 volume →
              MemLp H_minus 2 volume →
              H_plus =ᵐ[volume.restrict Eᶜ] H_minus →
              Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ ^ 2)
                (𝓝[>] (0 : ℝ)) (𝓝 0) →
              Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ ^ 2)
                (𝓝[>] (0 : ℝ)) (𝓝 0) →
              ∫ x in E, (g_b j x * H_plus x - starRingEnd ℂ (g_b j x) * H_minus x) =
                ∑ k : Fin N,
                  ((2 * Complex.I) *
                      (∫ z in {w : ℂ | 0 < w.im}, b j k z * F k z * H z) +
                   (2 * Complex.I) *
                      (∫ z in {w : ℂ | 0 < w.im},
                        starRingEnd ℂ (b j k z) * F k (starRingEnd ℂ z) *
                          H (starRingEnd ℂ z))) := by
  set ε₀ : ℝ := min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_lt : ε₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, C_η, hCη_pos, hhyst⟩ :=
    exists_hysteresis_cutoff hε₀_pos hε₀_lt
  obtain ⟨C₀, _, hUHP_corona⟩ := Complex.carleson_corona_upperHalfPlane_zfc hN hδ
  set C_disk : ℝ := max C₀ 1
  have hCdisk_pos : 0 < C_disk := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_Carl : ℝ := (4 * C_disk / δ ^ 2) * C_η
  have hCCarl_pos : 0 < C_Carl := by positivity
  refine ⟨ε₁, C_disk, C_Carl, hε₁_pos, hε₁_lt.trans hε₀_lt, hCdisk_pos, hCCarl_pos, ?_⟩
  intro E hE hfr F hF hF_sym
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  set UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hUHP_open : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im
  have hUHP_sub : UHP ⊆ Ω := fun z (hz : 0 < z.im) ⟨x, _, hxz⟩ ↦ by
    have := congrArg Complex.im hxz; simp at this; linarith
  have hLHP_sub : {z : ℂ | z.im < 0} ⊆ Ω := fun z (hz : z.im < 0) ⟨x, _, hxz⟩ ↦ by
    have := congrArg Complex.im hxz; simp at this; linarith
  rcases hF with ⟨_, _, hF_hol, hF_le, hF_low⟩
  have hF_orig : IsCoronaTupleOn Ω δ F := ⟨hN, hδ, hF_hol, hF_le, hF_low⟩
  have hF_uhp : IsCoronaTupleOn UpperHalfPlane.upperHalfPlaneSet δ F :=
    ⟨hN, hδ, fun j ↦ isBoundedHolomorphicOn_mono (hF_hol j) hUHP_sub,
      fun j z hz ↦ hF_le j z (hUHP_sub hz), fun z hz ↦ hF_low z (hUHP_sub hz)⟩
  obtain ⟨-, g_plus, hg_hol, hg_le0, hg_bez⟩ := hUHP_corona F hF_uhp
  have hg_le : ∀ j, ∀ z : ℂ, 0 < z.im → ‖g_plus j z‖ ≤ C_disk := fun j z hz ↦
    (hg_le0 j z hz).trans (le_max_left _ _)
  choose g_b hgb_sm hgb_le _ hgb_L2 using fun j ↦
    exists_uhp_boundary_values hCdisk_pos.le (hg_hol j) (hg_le j)
  obtain ⟨U₀, h0, hU₀_open, _, _, hU₀_mem, hh0_diff, hh0_sym, _, hh0_le2, hh0_bez⟩ :=
    exists_low_density_bezout hN hδ hE hF_orig hF_sym
  obtain ⟨η, hη_smooth, hη_rng, hη_one_raw, hη_zero_raw, ⟨R_η, _, hη_far⟩,
    hη_int, hη_carl⟩ := hhyst E hE
  have hη_one : ∀ z : ℂ, 0 < z.im → ε₀ ≤ harmonicMeasureUHP E z → η z = 1 := fun z hz hω ↦
    hη_one_raw z hz (by rwa [← harmonicMeasureUHP_eq_explicit])
  have hη_zero : ∀ z : ℂ, 0 < z.im → harmonicMeasureUHP E z ≤ ε₁ → η z = 0 := fun z hz hω ↦
    hη_zero_raw z hz (by rwa [← harmonicMeasureUHP_eq_explicit])
  have hω_cont : ContinuousOn (harmonicMeasureUHP E) UHP := continuousOn_harmonicMeasureUHP hE
  have hV_hi_open : IsOpen {z : ℂ | 0 < z.im ∧ ε₀ < harmonicMeasureUHP E z} :=
    hω_cont.isOpen_inter_preimage hUHP_open isOpen_Ioi
  have hV_lo_open : IsOpen {z : ℂ | 0 < z.im ∧ harmonicMeasureUHP E z < ε₁} :=
    hω_cont.isOpen_inter_preimage hUHP_open isOpen_Iio
  have hη_fderiv_zero_hi : ∀ z : ℂ, 0 < z.im → ε₀ < harmonicMeasureUHP E z →
      fderiv ℝ η z = 0 := fun z hz hω ↦ by
    have hev : η =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hV_hi_open.mem_nhds ⟨hz, hω⟩) fun w hw ↦ hη_one w hw.1 hw.2.le
    rw [hev.fderiv_eq]; exact fderiv_const_apply 1
  have hη_fderiv_zero_lo : ∀ z : ℂ, 0 < z.im → harmonicMeasureUHP E z < ε₁ →
      fderiv ℝ η z = 0 := fun z hz hω ↦ by
    have hev : η =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hV_lo_open.mem_nhds ⟨hz, hω⟩) fun w hw ↦ hη_zero w hw.1 hw.2.le
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  let dbarη : ℂ → ℂ := fun z ↦
    (1 / 2 : ℂ) * ((fderiv ℝ η z 1 : ℂ) + Complex.I * (fderiv ℝ η z Complex.I : ℂ))
  have hdbarη_le : ∀ z : ℂ, ‖dbarη z‖ ≤ ‖fderiv ℝ η z‖ := fun z ↦ by
    simp only [dbarη, norm_mul, norm_div, norm_one, norm_ofNat]
    have h1 : ‖(fderiv ℝ η z 1 : ℂ)‖ ≤ ‖fderiv ℝ η z‖ := by
      rw [Complex.norm_real]; simpa only [norm_one, mul_one] using (fderiv ℝ η z).le_opNorm (1 : ℂ)
    have h2 : ‖Complex.I * (fderiv ℝ η z Complex.I : ℂ)‖ ≤ ‖fderiv ℝ η z‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      simpa only [Complex.norm_I, mul_one] using (fderiv ℝ η z).le_opNorm Complex.I
    linarith [norm_add_le (fderiv ℝ η z 1 : ℂ) (Complex.I * (fderiv ℝ η z Complex.I : ℂ))]
  let b : Fin N → Fin N → ℂ → ℂ := fun j k z ↦
    if 0 < z.im then dbarη z * (g_plus j z * h0 k z - g_plus k z * h0 j z) else 0
  have hb_skew : ∀ j k z, b k j z = -b j k z := fun j k z ↦ by dsimp only [b]; split_ifs <;> ring
  have hb_zero_hi : ∀ j k z, 0 < z.im → ε₀ < harmonicMeasureUHP E z → b j k z = 0 :=
    fun j k z hz hω ↦ by
      simp only [b, hz, ↓reduceIte, dbarη, hη_fderiv_zero_hi z hz hω, zero_apply,
        Complex.ofReal_zero, mul_zero, add_zero, zero_mul]
  have hb_zero_lo : ∀ j k z, 0 < z.im → harmonicMeasureUHP E z < ε₁ → b j k z = 0 :=
    fun j k z hz hω ↦ by
      simp only [b, hz, ↓reduceIte, dbarη, hη_fderiv_zero_lo z hz hω, zero_apply,
        Complex.ofReal_zero, mul_zero, add_zero, zero_mul]
  have hb_le_fderiv : ∀ j k z, 0 < z.im →
      ‖b j k z‖ ≤ (4 * C_disk / δ ^ 2) * ‖fderiv ℝ η z‖ := fun j k z hz ↦ by
    by_cases hω : harmonicMeasureUHP E z ≤ ε₀
    · have hh_j := hh0_le2 j z (hUHP_sub hz) (Or.inr (Or.inl ⟨hz, hω⟩))
      have hh_k := hh0_le2 k z (hUHP_sub hz) (Or.inr (Or.inl ⟨hz, hω⟩))
      have hfac : ‖g_plus j z * h0 k z - g_plus k z * h0 j z‖ ≤ 4 * C_disk / δ ^ 2 := by
        have h1 : ‖g_plus j z * h0 k z‖ ≤ 2 * C_disk / δ ^ 2 := by
          rw [norm_mul]
          exact (mul_le_mul (hg_le j z hz) hh_k (norm_nonneg _) hCdisk_pos.le).trans_eq (by ring)
        have h2 : ‖g_plus k z * h0 j z‖ ≤ 2 * C_disk / δ ^ 2 := by
          rw [norm_mul]
          exact (mul_le_mul (hg_le k z hz) hh_j (norm_nonneg _) hCdisk_pos.le).trans_eq (by ring)
        have htri := norm_sub_le (g_plus j z * h0 k z) (g_plus k z * h0 j z)
        have hsum : 2 * C_disk / δ ^ 2 + 2 * C_disk / δ ^ 2 = 4 * C_disk / δ ^ 2 := by ring
        linarith
      simp only [b, hz, ↓reduceIte, norm_mul]
      calc ‖dbarη z‖ * ‖g_plus j z * h0 k z - g_plus k z * h0 j z‖
          ≤ ‖fderiv ℝ η z‖ * (4 * C_disk / δ ^ 2) :=
            mul_le_mul (hdbarη_le z) hfac (norm_nonneg _) (norm_nonneg _)
        _ = (4 * C_disk / δ ^ 2) * ‖fderiv ℝ η z‖ := mul_comm _ _
    · rw [hb_zero_hi j k z hz (not_le.mp hω), norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  have hb_cont : ∀ j k, ContinuousOn (b j k) UHP := fun j k z (hz : 0 < z.im) ↦ by
    by_cases hω : harmonicMeasureUHP E z ≤ ε₀
    · have hzU₀ : z ∈ U₀ ∩ UHP := ⟨hU₀_mem z (hUHP_sub hz) (Or.inr (Or.inl ⟨hz, hω⟩)), hz⟩
      have hopen_loc : IsOpen (U₀ ∩ UHP) := hU₀_open.inter hUHP_open
      have hfd_cont : ContinuousOn (fderiv ℝ η) UHP :=
        hη_smooth.continuousOn_fderiv_of_isOpen hUHP_open (by simp)
      have hdbar_cont : ContinuousOn dbarη UHP :=
        continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd_cont)).add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd_cont))))
      have hprod_cont : ContinuousOn
          (fun w ↦ dbarη w * (g_plus j w * h0 k w - g_plus k w * h0 j w)) (U₀ ∩ UHP) :=
        (hdbar_cont.mono inter_subset_right).mul
          ((((hg_hol j).differentiableOn.continuousOn.mono inter_subset_right).mul
            ((hh0_diff k).continuousOn.mono inter_subset_left)).sub
            (((hg_hol k).differentiableOn.continuousOn.mono inter_subset_right).mul
              ((hh0_diff j).continuousOn.mono inter_subset_left)))
      have hca : ContinuousAt (b j k) z :=
        (hprod_cont.continuousAt (hopen_loc.mem_nhds hzU₀)).congr
          (Filter.eventually_of_mem (hopen_loc.mem_nhds hzU₀) fun w hw ↦ by
            have hw2 : 0 < w.im := hw.2
            simp only [b, hw2, ↓reduceIte])
      exact hca.continuousWithinAt
    · have hca : ContinuousAt (b j k) z := continuousAt_const.congr
        (Filter.eventually_of_mem (hV_hi_open.mem_nhds ⟨hz, not_le.mp hω⟩) fun w hw ↦
          (hb_zero_hi j k w hw.1 hw.2).symm)
      exact hca.continuousWithinAt
  have hb_aem : ∀ j k, AEStronglyMeasurable (b j k) volume := fun j k ↦ by
    have heq : b j k = UHP.indicator (b j k) := funext fun z ↦ by
      by_cases hz : 0 < z.im
      · exact (Set.indicator_of_mem hz _).symm
      · rw [Set.indicator_of_notMem hz]; simp only [b, hz, ↓reduceIte]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hUHP_open.measurableSet).mpr
      ((hb_cont j k).aestronglyMeasurable hUHP_open.measurableSet)
  have hb_int : ∀ j k, IntegrableOn (fun z : ℂ ↦ ‖b j k z‖) UHP volume := fun j k ↦
    (hη_int.const_mul (4 * C_disk / δ ^ 2)).mono' (hb_aem j k).norm.restrict
      ((ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun z hz ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb_le_fderiv j k z hz))
  refine ⟨g_b, b, hgb_sm, hgb_le, ?_, hb_skew, ?_, ?_⟩
  · -- Clause 1: Boundary Bézout identity
    intro F_b hFb_loc hFb_lim
    refine ae_bezout_uhp_boundary
      (fun j ↦ isBoundedHolomorphicOn_mono (hF_hol j) hUHP_sub) hg_hol hg_bez
      hFb_loc (fun j A hA ↦ ?_) hFb_lim hgb_L2
    have hfin : volume (Set.Icc (-A) A) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-A) A)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact MemLp.of_bound (hgb_sm j).aestronglyMeasurable.restrict C_disk
      (.of_forall fun x ↦ hgb_le j x)
  · -- Clause 2: Integrability, finiteness, Carleson bound, and hysteresis support of b_{j,k}
    intro j k
    set μ := (volume.restrict UHP).withDensity (fun z : ℂ ↦ ENNReal.ofReal ‖b j k z‖)
    have hfin_μ : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have h1 := (hb_int j k).2; rw [HasFiniteIntegral] at h1
      convert h1 using 1
      exact lintegral_congr fun z ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
    have hcarl_μ : IsCarlesonMeasureUHP μ C_Carl := by
      refine (isCarlesonMeasureUHP_def μ C_Carl).mpr ⟨hCCarl_pos.le, ?_, ?_⟩
      · have hmeas_le : MeasurableSet {z : ℂ | z.im ≤ 0} :=
          measurableSet_le Complex.continuous_im.measurable measurable_const
        rw [withDensity_apply _ hmeas_le, Measure.restrict_restrict hmeas_le]
        have hdisj : {z : ℂ | z.im ≤ 0} ∩ UHP = ∅ := by ext z; simp [UHP]
        rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]
      · intro a b' hab'
        have htent_meas : MeasurableSet (carlesonTent a b') := by
          rw [carlesonTent_def]
          exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
            ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter
              ((measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
                (measurableSet_le Complex.continuous_im.measurable measurable_const)))
        have htent_sub : carlesonTent a b' ⊆ UHP := fun z hz ↦ (mem_carlesonTent.mp hz).2.2.1
        rw [withDensity_apply _ htent_meas, Measure.restrict_restrict htent_meas,
          inter_eq_left.mpr htent_sub, ← ofReal_integral_eq_lintegral_ofReal
            ((hb_int j k).mono_set htent_sub) (.of_forall fun _ ↦ norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ z in carlesonTent a b', ‖b j k z‖
            ≤ ∫ z in carlesonTent a b', (4 * C_disk / δ ^ 2) * ‖fderiv ℝ η z‖ :=
              setIntegral_mono_on ((hb_int j k).mono_set htent_sub)
                ((hη_int.mono_set htent_sub).const_mul _) htent_meas fun z hz ↦
                  hb_le_fderiv j k z (htent_sub hz)
          _ = (4 * C_disk / δ ^ 2) * ∫ z in carlesonTent a b', ‖fderiv ℝ η z‖ :=
              integral_const_mul _ _
          _ ≤ (4 * C_disk / δ ^ 2) * (C_η * (b' - a)) := by
              rw [carlesonTent_def]
              exact mul_le_mul_of_nonneg_left (hη_carl a b' hab') (by positivity)
          _ = C_Carl * (b' - a) := by dsimp only [C_Carl]; ring
    refine ⟨hb_int j k, hb_aem j k, hfin_μ, hcarl_μ, ?_⟩
    rw [ae_iff]
    set Sbad : Set ℂ := {w : ℂ | ¬(0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w)}
    have hSbad_meas : MeasurableSet Sbad := by
      have hSbad_eq : Sbad = {w : ℂ | w.im ≤ 0} ∪
          {w : ℂ | 0 < w.im ∧ harmonicMeasureUHP E w < ε₁} := by
        ext w
        simp only [Sbad, Set.mem_ofPred_eq, mem_union, not_and_or, not_lt, not_le]
        by_cases h1 : 0 < w.im
        · simp [h1, not_le.mpr h1]
        · simp [h1, le_of_not_gt h1]
      rw [hSbad_eq]
      exact (measurableSet_le Complex.continuous_im.measurable measurable_const).union
        hV_lo_open.measurableSet
    rw [withDensity_apply _ hSbad_meas, Measure.restrict_restrict hSbad_meas]
    refine setLIntegral_eq_zero (hSbad_meas.inter hUHP_open.measurableSet) fun w hw ↦ ?_
    have hlo : harmonicMeasureUHP E w < ε₁ := by by_contra hge; exact hw.1 ⟨hw.2, not_lt.mp hge⟩
    simp [hb_zero_lo j k w hw.2 hlo]
  · -- Clause 3: 2-rectangle Green pairing via denjoy_two_rect_green_limit
    intro j H H_plus H_minus hH_bh hH_dec hHp_mem2 hHm_mem2 hH_ae_Ec hHp_L2 hHm_L2
    obtain ⟨M_H, _, hH_bdd_Ω⟩ := hH_bh.exists_norm_le
    let Ψp : ℂ → ℂ := fun z ↦ (1 - (η z : ℂ)) * h0 j z + (η z : ℂ) * g_plus j z
    let Ψ : ℂ → ℂ := fun z ↦
      if 0 < z.im then Ψp z else if z.im < 0 then starRingEnd ℂ (Ψp (starRingEnd ℂ z)) else 0
    set M_Ψ : ℝ := 2 / δ ^ 2 + C_disk
    have hMΨ_pos : 0 < M_Ψ := by positivity
    have hΨp_le : ∀ z : ℂ, 0 < z.im → ‖Ψp z‖ ≤ M_Ψ := fun z hz ↦ by
      by_cases hω : harmonicMeasureUHP E z ≤ ε₀
      · have h01 := hη_rng z hz
        have h1 : ‖(1 - (η z : ℂ)) * h0 j z‖ ≤ 2 / δ ^ 2 := by
          rw [norm_mul, show (1 : ℂ) - (η z : ℂ) = ((1 - η z : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [h01.2])]
          exact (mul_le_mul (by linarith [h01.1])
            (hh0_le2 j z (hUHP_sub hz) (Or.inr (Or.inl ⟨hz, hω⟩)))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : ‖(η z : ℂ) * g_plus j z‖ ≤ C_disk := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1]
          exact (mul_le_mul h01.2 (hg_le j z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      · have h1 := hη_one z hz (not_le.mp hω).le
        have hΨeq : Ψp z = g_plus j z := by simp [Ψp, h1]
        rw [hΨeq]
        exact (hg_le j z hz).trans (by dsimp [M_Ψ]; linarith [show 0 < 2 / δ ^ 2 by positivity])
    have hΨ_le : ∀ z : ℂ, ‖Ψ z‖ ≤ M_Ψ := fun z ↦ by
      dsimp only [Ψ]; split_ifs with h1 h2
      · exact hΨp_le z h1
      · rw [RCLike.norm_conj]; exact hΨp_le (starRingEnd ℂ z) (by simp [h2])
      · rw [norm_zero]; exact hMΨ_pos.le
    have hΨ_conj_m : ∀ (x y : ℝ), 0 < y →
        Ψ ((x : ℂ) - (y : ℂ) * Complex.I) =
          starRingEnd ℂ (Ψ ((x : ℂ) + (y : ℂ) * Complex.I)) := fun x y hy ↦ by
      have him_m : ((x : ℂ) - (y : ℂ) * Complex.I).im < 0 := by simp [hy]
      have him_p : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
      have hcm : starRingEnd ℂ ((x : ℂ) - (y : ℂ) * Complex.I) =
          (x : ℂ) + (y : ℂ) * Complex.I := by simp [sub_eq_add_neg]
      simp only [Ψ, not_lt.mpr him_m.le, ↓reduceIte, him_m, hcm, him_p]
    have hΨ_uhp : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ Ψ z ∧
        Complex.I * fderiv ℝ Ψ z 1 - fderiv ℝ Ψ z Complex.I =
          (2 * Complex.I) * ∑ k : Fin N, b j k z * F k z := fun z hz ↦ by
      have hΨ_eq_nhds : Ψ =ᶠ[𝓝 z] Ψp :=
        Filter.eventually_of_mem (hUHP_open.mem_nhds hz) fun w (hw : 0 < w.im) ↦ by
          simp only [Ψ, hw, ↓reduceIte]
      by_cases hω : harmonicMeasureUHP E z ≤ ε₀
      · have hzU₀ : z ∈ U₀ := hU₀_mem z (hUHP_sub hz) (Or.inr (Or.inl ⟨hz, hω⟩))
        have hη_da : DifferentiableAt ℝ η z :=
          (hη_smooth.differentiableOn (by simp) z hz).differentiableAt (hUHP_open.mem_nhds hz)
        have hh0_dc : DifferentiableAt ℂ (h0 j) z :=
          (hh0_diff j z hzU₀).differentiableAt (hU₀_open.mem_nhds hzU₀)
        have hgp_dc : DifferentiableAt ℂ (g_plus j) z :=
          ((hg_hol j).differentiableOn z hz).differentiableAt (hUHP_open.mem_nhds hz)
        have hΨp_eq : Ψp = fun w ↦ h0 j w + (η w : ℂ) * (g_plus j w - h0 j w) :=
          funext fun w ↦ by dsimp only [Ψp]; ring
        have hηC_da : DifferentiableAt ℝ (fun w ↦ (η w : ℂ)) z :=
          Complex.ofRealCLM.differentiableAt.comp z hη_da
        have hprod_da : DifferentiableAt ℝ (fun w ↦ (η w : ℂ) * (g_plus j w - h0 j w)) z :=
          hηC_da.mul ((hgp_dc.sub hh0_dc).restrictScalars ℝ)
        have hΨp_da : DifferentiableAt ℝ Ψp z := by
          rw [hΨp_eq]
          exact (hh0_dc.restrictScalars ℝ).add hprod_da
        refine ⟨hΨp_da.congr_of_eventuallyEq hΨ_eq_nhds, ?_⟩
        rw [hΨ_eq_nhds.fderiv_eq, hΨp_eq, fderiv_fun_add (hh0_dc.restrictScalars ℝ) hprod_da]
        simp only [add_apply]
        have h1 := wirtinger_of_differentiableAt_complex hh0_dc
        have h2 := wirtinger_mul_holomorphic (v := fun w ↦ g_plus j w - h0 j w)
          hηC_da (hgp_dc.sub hh0_dc)
        have h3 := wirtinger_ofReal_comp hη_da
        have hkosz : ∑ k : Fin N, b j k z * F k z = dbarη z * (g_plus j z - h0 j z) := by
          simp only [b, hz, ↓reduceIte]
          have hsum_eq : ∑ k : Fin N,
              dbarη z * (g_plus j z * h0 k z - g_plus k z * h0 j z) * F k z =
              dbarη z * (g_plus j z * (∑ k : Fin N, F k z * h0 k z) -
                h0 j z * (∑ k : Fin N, F k z * g_plus k z)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsum_eq, hh0_bez z hzU₀, hg_bez z hz, mul_one, mul_one]
        rw [hkosz]
        have hcalc : Complex.I * (fderiv ℝ (h0 j) z 1 +
              fderiv ℝ (fun w ↦ (η w : ℂ) * (g_plus j w - h0 j w)) z 1) -
            (fderiv ℝ (h0 j) z Complex.I +
              fderiv ℝ (fun w ↦ (η w : ℂ) * (g_plus j w - h0 j w)) z Complex.I) =
            (Complex.I * fderiv ℝ (h0 j) z 1 - fderiv ℝ (h0 j) z Complex.I) +
            (Complex.I * fderiv ℝ (fun w ↦ (η w : ℂ) * (g_plus j w - h0 j w)) z 1 -
              fderiv ℝ (fun w ↦ (η w : ℂ) * (g_plus j w - h0 j w)) z Complex.I) := by ring
        rw [hcalc, h1, zero_add, h2, h3]; dsimp only [dbarη]; ring
      · have hgt : ε₀ < harmonicMeasureUHP E z := not_le.mp hω
        have hΨ_gp : Ψ =ᶠ[𝓝 z] g_plus j :=
          Filter.eventually_of_mem (hV_hi_open.mem_nhds ⟨hz, hgt⟩) fun w hw ↦ by
            have hw1 : 0 < w.im := hw.1
            simp only [Ψ, hw1, ↓reduceIte, Ψp, hη_one w hw1 hw.2.le, Complex.ofReal_one]; ring
        have hgp_dc : DifferentiableAt ℂ (g_plus j) z :=
          ((hg_hol j).differentiableOn z hz).differentiableAt (hUHP_open.mem_nhds hz)
        refine ⟨(hgp_dc.restrictScalars ℝ).congr_of_eventuallyEq hΨ_gp, ?_⟩
        rw [hΨ_gp.fderiv_eq, wirtinger_of_differentiableAt_complex hgp_dc,
          Finset.sum_eq_zero fun k _ ↦ by rw [hb_zero_hi j k z hz hgt, zero_mul], mul_zero]
    have hΨ_lhp : ∀ w : ℂ, w.im < 0 → DifferentiableAt ℝ Ψ w ∧
        Complex.I * fderiv ℝ Ψ w 1 - fderiv ℝ Ψ w Complex.I =
          (2 * Complex.I) * ∑ k : Fin N,
            starRingEnd ℂ (b j k (starRingEnd ℂ w)) * F k w := fun w hw ↦ by
      set z : ℂ := starRingEnd ℂ w
      have hzim : 0 < z.im := by simp [z, hw]
      have hLHP_open : IsOpen {u : ℂ | u.im < 0} :=
        isOpen_lt Complex.continuous_im continuous_const
      have hΨ_eq_refl : Ψ =ᶠ[𝓝 w] fun u ↦ starRingEnd ℂ (Ψ (starRingEnd ℂ u)) :=
        Filter.eventually_of_mem (hLHP_open.mem_nhds hw) fun u (hu : u.im < 0) ↦ by
          have hcu : 0 < (starRingEnd ℂ u).im := by simp [hu]
          simp only [Ψ, not_lt.mpr hu.le, ↓reduceIte, hu, hcu]
      obtain ⟨hdiff_z, hdbar_z⟩ := hΨ_uhp z hzim
      obtain ⟨hdiff_r, hdbar_r⟩ := wirtinger_conj_refl hdiff_z
      refine ⟨hdiff_r.congr_of_eventuallyEq hΨ_eq_refl, ?_⟩
      rw [hΨ_eq_refl.fderiv_eq, hdbar_r, hdbar_z, map_mul, map_mul, map_ofNat, Complex.conj_I,
        map_sum]
      have hsum_eq : ∑ k : Fin N, starRingEnd ℂ (b j k z * F k z) =
          ∑ k : Fin N, starRingEnd ℂ (b j k z) * F k w :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [map_mul, ← (isRealSymmetricOn_def.mp (hF_sym k)) z (hUHP_sub hzim)]; simp [z]
      rw [hsum_eq]; ring
    let Φp : ℂ → ℂ := fun z ↦ (2 * Complex.I) * ∑ k : Fin N, b j k z * F k z * H z
    let Φm : ℂ → ℂ := fun z ↦ (2 * Complex.I) * ∑ k : Fin N,
      starRingEnd ℂ (b j k z) * F k (starRingEnd ℂ z) * H (starRingEnd ℂ z)
    have hΦp_term_int : ∀ k : Fin N,
        IntegrableOn (fun z : ℂ ↦ b j k z * F k z * H z) UHP volume := fun k ↦ by
      refine ((hb_int j k).const_mul M_H).mono' ?_ ?_
      · exact ((hb_aem j k).restrict.mul
          (((hF_hol k).differentiableOn.continuousOn.mono hUHP_sub).aestronglyMeasurable
            hUHP_open.measurableSet)).mul
          ((hH_bh.differentiableOn.continuousOn.mono hUHP_sub).aestronglyMeasurable
            hUHP_open.measurableSet)
      · refine (ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun z hz ↦ ?_)
        rw [norm_mul, norm_mul]
        have h1 : ‖b j k z‖ * ‖F k z‖ ≤ ‖b j k z‖ :=
          (mul_le_mul_of_nonneg_left (hF_le k z (hUHP_sub hz)) (norm_nonneg _)).trans_eq (mul_one _)
        exact (mul_le_mul h1 (hH_bdd_Ω z (hUHP_sub hz)) (norm_nonneg _) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
    have hΦm_term_int : ∀ k : Fin N, IntegrableOn
        (fun z : ℂ ↦ starRingEnd ℂ (b j k z) * F k (starRingEnd ℂ z) * H (starRingEnd ℂ z))
        UHP volume := fun k ↦ by
      refine ((hb_int j k).const_mul M_H).mono' ?_ ?_
      · have hF_conj : ContinuousOn (fun z : ℂ ↦ F k (starRingEnd ℂ z)) UHP :=
          (hF_hol k).differentiableOn.continuousOn.comp Complex.continuous_conj.continuousOn
            fun z (hz : 0 < z.im) ↦ hLHP_sub (by simp [hz])
        have hH_conj : ContinuousOn (fun z : ℂ ↦ H (starRingEnd ℂ z)) UHP :=
          hH_bh.differentiableOn.continuousOn.comp Complex.continuous_conj.continuousOn
            fun z (hz : 0 < z.im) ↦ hLHP_sub (by simp [hz])
        exact ((Complex.continuous_conj.comp_aestronglyMeasurable (hb_aem j k)).restrict.mul
          (hF_conj.aestronglyMeasurable hUHP_open.measurableSet)).mul
          (hH_conj.aestronglyMeasurable hUHP_open.measurableSet)
      · refine (ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun z hz ↦ ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have hzim : 0 < z.im := hz
        have hzc : starRingEnd ℂ z ∈ Ω := hLHP_sub (by simp [hzim])
        have h1 : ‖b j k z‖ * ‖F k (starRingEnd ℂ z)‖ ≤ ‖b j k z‖ :=
          (mul_le_mul_of_nonneg_left (hF_le k _ hzc) (norm_nonneg _)).trans_eq (mul_one _)
        exact (mul_le_mul h1 (hH_bdd_Ω _ hzc) (norm_nonneg _) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
    have hΦp_int : IntegrableOn Φp UHP volume :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hΦp_term_int k).const_mul (2 * Complex.I)
    have hΦm_int : IntegrableOn Φm UHP volume :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hΦm_term_int k).const_mul (2 * Complex.I)
    obtain ⟨R_E, hRE_sub⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max R_η (max R_E 1) + 1
    have hR1 : 1 ≤ R := by linarith [le_max_right R_E 1, le_max_right R_η (max R_E 1)]
    have hR_η : R_η ≤ R := by linarith [le_max_left R_η (max R_E 1)]
    have hE_sub : E ⊆ Set.Icc (-R) R := fun x hx ↦ by
      have h1 : |x| ≤ R_E := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRE_sub hx
      have h2 : R_E ≤ R := by linarith [le_max_left R_E 1, le_max_right R_η (max R_E 1)]
      exact abs_le.mp (h1.trans h2)
    let h0r : ℝ → ℂ := (Set.Icc (-R) R \ E).indicator (fun x : ℝ ↦ h0 j (x : ℂ))
    have hh0r_sm : StronglyMeasurable h0r := by
      have hcont_Ec : ContinuousOn (fun x : ℝ ↦ h0 j (x : ℂ)) Eᶜ :=
        (hh0_diff j).continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
          hU₀_mem (x : ℂ) (fun ⟨t, ht, htx⟩ ↦ hx (Complex.ofReal_injective htx ▸ ht))
            (Or.inl (by simp))
      have hmeas_Ec : Measurable (Eᶜ.indicator (fun x : ℝ ↦ h0 j (x : ℂ))) := by
        refine measurable_of_isOpen fun U hU ↦ ?_
        by_cases h0U : (0 : ℂ) ∈ U
        · have hpre : Eᶜ.indicator (fun x : ℝ ↦ h0 j (x : ℂ)) ⁻¹' U =
              (Eᶜ ∩ (fun x : ℝ ↦ h0 j (x : ℂ)) ⁻¹' U) ∪ E := by
            ext x; by_cases hxE : x ∈ E <;> simp [hxE, h0U]
          rw [hpre]
          exact (hcont_Ec.isOpen_inter_preimage hE.isClosed.isOpen_compl hU).measurableSet.union
            hE.measurableSet
        · have hpre : Eᶜ.indicator (fun x : ℝ ↦ h0 j (x : ℂ)) ⁻¹' U =
              Eᶜ ∩ (fun x : ℝ ↦ h0 j (x : ℂ)) ⁻¹' U := by
            ext x; by_cases hxE : x ∈ E <;> simp [hxE, h0U]
          rw [hpre]
          exact (hcont_Ec.isOpen_inter_preimage hE.isClosed.isOpen_compl hU).measurableSet
      have heq_ind : h0r = (Set.Icc (-R) R).indicator (Eᶜ.indicator (fun x : ℝ ↦ h0 j (x : ℂ))) :=
        funext fun x ↦ by
          by_cases hxK : x ∈ Set.Icc (-R) R <;> by_cases hxE : x ∈ E <;> simp [h0r, hxK, hxE]
      rw [heq_ind]
      exact hmeas_Ec.stronglyMeasurable.indicator measurableSet_Icc
    have hmain_eq : ∫ x in E, (g_b j x * H_plus x - starRingEnd ℂ (g_b j x) * H_minus x) =
        ∫ z in UHP, (Φp z + Φm z) := by
      refine denjoy_two_rect_green_limit (C_h0 := 2 / δ ^ 2) hE hfr hMΨ_pos hE_sub hΨ_le hΨ_conj_m
        (fun w hw ↦ ?_) (fun w hw ↦ ?_) hΦp_int hΦm_int hH_bh hH_dec hHp_mem2 hHm_mem2 hH_ae_Ec
        hHp_L2 hHm_L2 (hg_hol j) (hg_le j) (hgb_sm j) (hgb_le j) (hgb_L2 j R (by linarith))
        ?_ hh0r_sm ?_ ?_ ?_ ?_
      · obtain ⟨h1, h2⟩ := hΨ_uhp w hw
        exact ⟨h1, by rw [h2]; simp only [Φp, mul_assoc, Finset.sum_mul]⟩
      · obtain ⟨h1, h2⟩ := hΨ_lhp w hw
        exact ⟨h1, by rw [h2]; simp only [Φm, starRingEnd_self_apply, mul_assoc, Finset.sum_mul]⟩
      · intro x hx
        have hev := (tendsto_harmonicMeasureUHP_of_mem_interior hE hx).eventually
          (Ioi_mem_nhds (by linarith : ε₀ < 1))
        filter_upwards [self_mem_nhdsWithin, hev] with y (hy : 0 < y) hω
        have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
        simp only [Ψ, him, ↓reduceIte, Ψp, hη_one _ him hω.le, Complex.ofReal_one]; ring
      · intro x hx
        rw [show h0r x = h0 j (x : ℂ) from Set.indicator_of_mem hx _]
        exact hh0_le2 j (x : ℂ) (fun ⟨t, ht, htx⟩ ↦ hx.2 (Complex.ofReal_injective htx ▸ ht))
          (Or.inl (by simp))
      · intro x hx
        rw [show h0r x = h0 j (x : ℂ) from Set.indicator_of_mem hx _]
        have hxΩ : (x : ℂ) ∈ Ω := fun ⟨t, ht, htx⟩ ↦ hx.2 (Complex.ofReal_injective htx ▸ ht)
        simpa using (isRealSymmetricOn_def.mp (hh0_sym j)) (x : ℂ)
          (hU₀_mem (x : ℂ) hxΩ (Or.inl (by simp)))
      · intro x hx
        rw [show h0r x = h0 j (x : ℂ) from Set.indicator_of_mem hx _]
        have hev := (tendsto_harmonicMeasureUHP_of_mem_compl hE hx.2).eventually
          (Iio_mem_nhds hε₁_pos)
        have hxΩ : (x : ℂ) ∈ Ω := fun ⟨t, ht, htx⟩ ↦ hx.2 (Complex.ofReal_injective htx ▸ ht)
        have hxU₀ : (x : ℂ) ∈ U₀ := hU₀_mem (x : ℂ) hxΩ (Or.inl (by simp))
        have harg_p : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
            (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          simpa using (tendsto_const_nhds (x := (x : ℂ))).add
            (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).mul_const Complex.I)
        refine (((hh0_diff j).continuousOn.continuousAt
          (hU₀_open.mem_nhds hxU₀)).tendsto.comp harg_p).congr' ?_
        filter_upwards [self_mem_nhdsWithin, hev] with y (hy : 0 < y) hω
        have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
        simp only [Function.comp_apply, Ψ, him, ↓reduceIte, Ψp, hη_zero _ him hω.le,
          Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
      · intro x hx
        have hxgt : R < |x| := by by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
        have hxEc : x ∈ Eᶜ := fun hxE ↦ hx (hE_sub hxE)
        have hxΩ : (x : ℂ) ∈ Ω := fun ⟨t, ht, htx⟩ ↦ hxEc (Complex.ofReal_injective htx ▸ ht)
        have hxU₀ : (x : ℂ) ∈ U₀ := hU₀_mem (x : ℂ) hxΩ (Or.inl (by simp))
        have harg_p : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
            (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          simpa using (tendsto_const_nhds (x := (x : ℂ))).add
            (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).mul_const Complex.I)
        refine ⟨h0 j (x : ℂ), by
          simpa using ((isRealSymmetricOn_def.mp (hh0_sym j)) (x : ℂ) hxU₀).symm, ?_⟩
        refine (((hh0_diff j).continuousOn.continuousAt
          (hU₀_open.mem_nhds hxU₀)).tendsto.comp harg_p).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
        have hnorm : R_η ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
          have h1 : |x| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
            simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
          linarith
        simp only [Function.comp_apply, Ψ, him, ↓reduceIte, Ψp, hη_far _ him hnorm,
          Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [hmain_eq, integral_add hΦp_int hΦm_int]
    simp only [Φp, Φm, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hΦp_term_int k,
      integral_finsetSum Finset.univ fun k _ ↦ hΦm_term_int k,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

end

end Complex.Denjoy
