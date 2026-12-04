module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesWeak
public import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local Morrey Inequality, Lusin (N)-Property, and Exact 2D Change of Variables

This module builds on `SemmesWeak` and `TauCeti.W1p.exists_dist_preciseRepresentative_le` to prove:

1. **Local Morrey inequality for complex-valued maps**: applying interior Morrey to `re ∘ u` and
   `im ∘ u` gives `‖u x - u y‖ ≤ C_M ‖Du‖_{L^q(B(x, 2|x-y|))} |x - y|^{1 - 2/q}` for `q > 2`.
2. **Lusin's (N)-property and exact 2D Jacobian change of variables**: combining quasisymmetry
   doubling, Vitali covering, and local Morrey proves `volume N = 0 → volume (ρ '' N) = 0`,
   upgrading the area inequality to exact `∫⁻ z, J_ρ(z) * g(ρ z) = ∫⁻ w, g w` and Bochner
   `∫ z, J_ρ(z) • φ(ρ z) = ∫ w, φ w`.
3. **Combined Gehring–Morrey square/ball bounds** for `ρ` near `ℝ`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Complex

open PaperLib.Complex

private lemma continuousOn_ae_eq_eq {Ω : Set ℂ} (hΩ : IsOpen Ω) {f g : ℂ → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hae : f =ᵐ[volume.restrict Ω] g) :
    ∀ x ∈ Ω, f x = g x := by
  intro x hx
  by_contra hne
  have hopen : IsOpen {z ∈ Ω | f z ≠ g z} := by
    have hcont : ContinuousOn (fun z ↦ f z - g z) Ω := hf.sub hg
    have hpre := hcont.isOpen_inter_preimage hΩ isOpen_compl_singleton (t := ({0} : Set ℝ)ᶜ)
    convert hpre using 1
    ext z
    simp [sub_eq_zero]
  have hpos : 0 < volume {z ∈ Ω | f z ≠ g z} :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume {z ∈ Ω | f z ≠ g z} = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet] at hae
    have hsub : {z ∈ Ω | f z ≠ g z} ⊆ {z : ℂ | ¬ (z ∈ Ω → f z = g z)} := by
      intro z ⟨hzΩ, hzne⟩ h
      exact hzne (h hzΩ)
    exact measure_mono_null hsub hae
  exact hpos.ne' hzero


/-! ### 3. Local Morrey Inequality for Complex-Valued Maps -/

section LocalMorreyEstimate

/-- **Local Morrey inequality for complex-valued functions**: for any `q > 2`, there exists
`C_M > 0` such that for any continuous `u : ℂ → ℂ` with `fderiv ℝ u` as weak Fréchet derivative
on `ℂ` and locally `L^q`-integrable `‖fderiv ℝ u‖`,
`‖u x - u y‖ ≤ C_M * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) *`
`‖x - y‖ ^ (1 - 2 / q)`. -/
theorem exists_local_morrey_complex {q : ℝ} (hq : 2 < q) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ {u : ℂ → ℂ}, Continuous u →
      TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) →
      (∀ (c : ℂ) (R : ℝ), IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) (ball c R) volume) →
      ∀ (x y : ℂ),
        ‖u x - u y‖ ≤
          C_M * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) *
            ‖x - y‖ ^ (1 - 2 / q) := by
  have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq1⟩
  have hdim_lt : (Module.finrank ℝ ℂ : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  obtain ⟨C, hC_pos, hMorrey⟩ :=
    TauCeti.W1p.exists_dist_preciseRepresentative_le (E := ℂ) (mu := volume)
      (p := ENNReal.ofReal q) hdim_lt
  have hexp : (((1 : ℝ≥0∞) - (Module.finrank ℝ ℂ : ℝ≥0∞) / ENNReal.ofReal q).toNNReal : ℝ) =
      1 - 2 / q := by
    have hdiv_le : (Module.finrank ℝ ℂ : ℝ≥0∞) / ENNReal.ofReal q ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.mpr hq_pos).ne')
        (.inl ENNReal.ofReal_ne_top), one_mul]
      exact hdim_lt.le
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_div, Complex.finrank_real_complex, Nat.cast_ofNat,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq_pos.le]
  refine ⟨2 * C, by positivity, fun {u} hu_cont hu_wk hu_int x y ↦ ?_⟩
  let Ω : Opens ℂ := ⟨ball x (2 * dist x y + 1), isOpen_ball⟩
  have hclosed_sub : closedBall x (2 * dist x y) ⊆ (Ω : Set ℂ) :=
    closedBall_subset_ball (by linarith)
  have hxΩ : x ∈ (Ω : Set ℂ) := mem_ball_self (by positivity)
  have hyΩ : y ∈ (Ω : Set ℂ) := by
    change y ∈ ball x (2 * dist x y + 1)
    rw [mem_ball, dist_comm]
    linarith [dist_nonneg (x := x) (y := y)]
  have hcomp_bound : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
      dist (L (u x)) (L (u y)) ≤
        C * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) *
          ‖x - y‖ ^ (1 - 2 / q) := by
    intro L hL1
    have hwk_L : TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ L (u z))
        (fun z ↦ L.comp (fderiv ℝ u z)) :=
      (hu_wk.clm_comp L).mono (Set.subset_univ _)
    have hP0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hPt : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have hmem_u : MemLp (fun z ↦ L (u z)) (ENNReal.ofReal q) (volume.restrict Ω) := by
      have hmeas_u : AEStronglyMeasurable (fun z ↦ L (u z)) (volume.restrict Ω) :=
        (L.continuous.comp hu_cont).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmeas_u hP0 hPt, ENNReal.toReal_ofReal hq_pos.le]
      have hcont_pow : Continuous (fun z ↦ ‖L (u z)‖ ^ q) :=
        (L.continuous.comp hu_cont).norm.rpow_const fun _ ↦ Or.inr hq_pos.le
      exact (hcont_pow.continuousOn.integrableOn_compact
        (isCompact_closedBall x (2 * dist x y + 1))).mono_set ball_subset_closedBall
    have hmem_D : MemLp (fun z ↦ L.comp (fderiv ℝ u z)) (ENNReal.ofReal q) (volume.restrict Ω) := by
      have hcomp_meas : Measurable (fun z ↦ L.comp (fderiv ℝ u z)) :=
        (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).continuous.measurable.comp (measurable_fderiv ℝ u)
      have hmeas : AEStronglyMeasurable (fun z ↦ L.comp (fderiv ℝ u z)) (volume.restrict Ω) :=
        hcomp_meas.aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmeas hP0 hPt, ENNReal.toReal_ofReal hq_pos.le]
      refine (hu_int x (2 * dist x y + 1)).mono'
        (hcomp_meas.norm.pow_const q).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hle : ‖L.comp (fderiv ℝ u z)‖ ≤ ‖fderiv ℝ u z‖ :=
        (ContinuousLinearMap.opNorm_comp_le L _).trans
          ((mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans_eq (one_mul _))
      exact Real.rpow_le_rpow (norm_nonneg _) hle hq_pos.le
    obtain ⟨U, hU_val, hU_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_u hmem_D hwk_L
    have hprec_eq : ∀ z ∈ (Ω : Set ℂ),
        TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value U) z = L (u z) := by
      refine continuousOn_ae_eq_eq Ω.isOpen
        (TauCeti.W1p.continuousOn_preciseRepresentative hdim_lt U)
        (L.continuous.comp hu_cont).continuousOn ?_
      exact (TauCeti.W1p.ae_eq_preciseRepresentative U).symm.trans hU_val
    have hbd := hMorrey U hclosed_sub
    rw [hprec_eq x hxΩ, hprec_eq y hyΩ, hexp, dist_eq_norm (a := x) (b := y)] at hbd
    refine hbd.trans ?_
    gcongr
    have hB_sub : ball x (2 * dist x y) ⊆ (Ω : Set ℂ) :=
      ball_subset_closedBall.trans hclosed_sub
    have hgrad_le : eLpNorm (TauCeti.W1p.gradient U) (ENNReal.ofReal q)
        (volume.restrict (ball x (2 * dist x y))) ≤
        eLpNorm (fun z ↦ ‖fderiv ℝ u z‖) (ENNReal.ofReal q)
          (volume.restrict (ball x (2 * dist x y))) := by
      refine eLpNorm_mono_ae
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient U)).mono_measure
          (Measure.restrict_mono hB_sub le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_sub hU_grad] with z hz
      rw [hz, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
      exact (ContinuousLinearMap.opNorm_comp_le L _).trans
        ((mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans_eq (one_mul _))
    have hmeas_fd : AEStronglyMeasurable (fun z ↦ ‖fderiv ℝ u z‖)
        (volume.restrict (ball x (2 * dist x y))) :=
      (measurable_fderiv ℝ u).norm.aestronglyMeasurable
    have hRHS_eq : (eLpNorm (fun z ↦ ‖fderiv ℝ u z‖) (ENNReal.ofReal q)
        (volume.restrict (ball x (2 * dist x y)))).toReal =
        (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hmeas_fd,
        ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.toReal_rpow]
      congr 1
      have heq_int : ∫⁻ z in ball x (2 * dist x y), ‖‖fderiv ℝ u z‖‖ₑ ^ q ∂volume =
          ∫⁻ z in ball x (2 * dist x y), ENNReal.ofReal (‖fderiv ℝ u z‖ ^ q) ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        rw [Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
          hq_pos.le]
      rw [heq_int, ← ofReal_integral_eq_lintegral_ofReal (hu_int x (2 * dist x y))
        (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hRHS_fin : eLpNorm (fun z ↦ ‖fderiv ℝ u z‖) (ENNReal.ofReal q)
        (volume.restrict (ball x (2 * dist x y))) ≠ ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hmeas_fd,
        ENNReal.toReal_ofReal hq_pos.le]
      have heq_int : ∫⁻ z in ball x (2 * dist x y), ‖‖fderiv ℝ u z‖‖ₑ ^ q ∂volume =
          ∫⁻ z in ball x (2 * dist x y), ENNReal.ofReal (‖fderiv ℝ u z‖ ^ q) ∂volume :=
        lintegral_congr fun z ↦ by
          rw [Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            hq_pos.le]
      rw [heq_int, ← ofReal_integral_eq_lintegral_ofReal (hu_int x (2 * dist x y))
        (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    rw [← hRHS_eq, ← dist_eq_norm (a := x) (b := y)]
    exact ENNReal.toReal_mono hRHS_fin hgrad_le
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hre := hcomp_bound Complex.reCLM hre_norm
  have him := hcomp_bound Complex.imCLM him_norm
  have hnorm_le : ‖u x - u y‖ ≤ |(u x).re - (u y).re| + |(u x).im - (u y).im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (u x - u y)
    simpa [sub_re, sub_im] using h
  have hre' : |(u x).re - (u y).re| ≤
      C * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) * ‖x - y‖ ^ (1 - 2 / q) := by
    simpa [Real.dist_eq] using hre
  have him' : |(u x).im - (u y).im| ≤
      C * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ u z‖ ^ q) ^ (1 / q) * ‖x - y‖ ^ (1 - 2 / q) := by
    simpa [Real.dist_eq] using him
  linarith

end LocalMorreyEstimate

/-! ### 4. Quasisymmetry Doubling, Lusin's (N)-Property, and Exact 2D Change of Variables -/

section QuasisymmetryDoublingAndLusinN

/-- Iterated quasisymmetry doubling: if `ρ` satisfies the `H`-quasisymmetry condition, then
`‖a - b‖ ≤ 2 ^ n * ‖a - c‖` implies `‖ρ a - ρ b‖ ≤ (H + 1) ^ n * H * ‖ρ a - ρ c‖`. -/
theorem quasisymmetric_pow_two_mul {ρ : ℂ → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖) :
    ∀ (n : ℕ) (a b c : ℂ), ‖a - b‖ ≤ 2 ^ n * ‖a - c‖ →
      ‖ρ a - ρ b‖ ≤ (H + 1) ^ n * H * ‖ρ a - ρ c‖
  | 0, a, b, c, hab => by
    simpa using hqs a b c (by simpa using hab)
  | n + 1, a, b, c, hab => by
    set m : ℂ := (a + b) / 2
    have ham : a - m = (a - b) / 2 := by simp only [m]; ring
    have hmb : m - b = (a - b) / 2 := by simp only [m]; ring
    have hma_norm : ‖m - b‖ ≤ ‖m - a‖ := by
      rw [norm_sub_rev m a, ham, hmb]
    have h_mb : ‖ρ m - ρ b‖ ≤ H * ‖ρ a - ρ m‖ := by
      simpa [norm_sub_rev (ρ m) (ρ a)] using hqs m b a hma_norm
    have htri : ‖ρ a - ρ b‖ ≤ (H + 1) * ‖ρ a - ρ m‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (ρ a) (ρ m) (ρ b)
      linarith
    have ham_le : ‖a - m‖ ≤ 2 ^ n * ‖a - c‖ := by
      rw [ham, norm_div, Complex.norm_ofNat]
      rw [pow_succ'] at hab
      linarith
    have hih := quasisymmetric_pow_two_mul hH hqs n a m c ham_le
    calc ‖ρ a - ρ b‖
        ≤ (H + 1) * ‖ρ a - ρ m‖ := htri
      _ ≤ (H + 1) * ((H + 1) ^ n * H * ‖ρ a - ρ c‖) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
      _ = (H + 1) ^ (n + 1) * H * ‖ρ a - ρ c‖ := by rw [pow_succ']; ring

/-- **Lusin's (N)-property** for compact Beltrami solutions satisfying Gehring reverse Hölder:
`ρ` maps every planar Lebesgue null set to a planar Lebesgue null set. -/
theorem lusin_N_of_isCompactBeltramiSolution {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) {N : Set ℂ} (hN : volume N = 0) :
    volume (ρ '' N) = 0 := by
  have hp : 1 < p := hG.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2p_gt : 2 < 2 * p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  obtain ⟨H, hH1, hqs⟩ :=
    exists_weakQuasisymmetric_of_qc hρ.isQuasiconformalHomeomorphOn
  have hH_nn : 0 ≤ H := zero_le_one.trans hH1
  obtain ⟨C_M, hCM_pos, hMorrey⟩ := exists_local_morrey_complex h2p_gt
  have hwk := hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn
  have hD_int : ∀ (c : ℂ) (R : ℝ),
      IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) (ball c R) volume := by
    intro c R
    by_cases hR : 0 < R
    · have hsub : ball c R ⊆ axisSquare c (2 * R) := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_axisSquare_iff]
        exact ⟨(Complex.abs_re_le_norm (z - c)).trans (by linarith),
          (Complex.abs_im_le_norm (z - c)).trans (by linarith)⟩
      have hw := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
        c (2 * R)
      have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
      have hmeas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) :=
        (measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.pow_const (2 * p)
      refine (IntegrableOn.mono_set (hw.const_mul ((1 + k) ^ (2 * p))) hsub).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hfd : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv ρ z‖ := by
        have h1 := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
        have h2 : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
          rw [hbel, norm_mul]; exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        linarith
      rw [← Real.mul_rpow (by linarith [hk.nonneg]) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hfd h2p_pos.le
    · rw [ball_eq_empty.mpr (not_lt.mp hR)]
      exact integrableOn_empty
  suffices hball_null : ∀ R : ℕ, volume (ρ '' (N ∩ ball 0 (R : ℝ))) = 0 by
    have hcov : N = ⋃ R : ℕ, N ∩ ball 0 (R : ℝ) := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
      exact ⟨fun hz ↦ let ⟨R, hR⟩ := exists_nat_gt ‖z‖; ⟨R, hz, hR⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    rw [hcov, Set.image_iUnion]
    exact measure_iUnion_null hball_null
  intro R
  set A : Set ℂ := N ∩ ball 0 (R : ℝ)
  have hA_null : volume A = 0 := measure_mono_null inter_subset_left hN
  set I_tot : ℝ := ∫ z in ball (0 : ℂ) ((R : ℝ) + 1), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)
  have hI_tot_nn : 0 ≤ I_tot :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set C_ball : ℝ := Real.pi * ((H + 1) ^ 5 * H * C_M) ^ 2 * Real.pi ^ (-(1 - 1 / p))
  have hC_ball_nn : 0 ≤ C_ball := by positivity
  refine le_antisymm ?_ bot_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε_pos : 0 < ε.toReal ∨ ε = ∞ := by
    rcases eq_or_ne ε ∞ with rfl | hne
    · exact Or.inr rfl
    · exact Or.inl (ENNReal.toReal_pos hε.ne' hne)
  rcases hε_pos with hεr | rfl
  swap
  · exact le_top
  set q_exp : ℝ := p / (p - 1)
  have hq_exp_gt : 1 < q_exp := by
    rw [one_lt_div (by linarith : (0 : ℝ) < p - 1)]; linarith
  have hpq_conj : p.HolderConjugate q_exp := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    simp only [q_exp]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hq_inv : 1 / q_exp = 1 - 1 / p := by
    simp only [q_exp]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]
  set δ : ℝ := (ε.toReal / (2 * (C_ball * (I_tot + 1) ^ (1 / p) + 1))) ^ q_exp
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨U₀, hAU₀, hU₀_open, hU₀_lt⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
    (by rw [hA_null]; exact ENNReal.ofReal_pos.mpr hδ_pos)
  set U : Set ℂ := U₀ ∩ ball 0 ((R : ℝ) + 1)
  have hU_open : IsOpen U := hU₀_open.inter isOpen_ball
  have hAU : A ⊆ U := fun z hz ↦ ⟨hAU₀ hz,
    ball_subset_ball (by linarith : (R : ℝ) ≤ (R : ℝ) + 1) hz.2⟩
  have hU_lt : volume U < ENNReal.ofReal δ :=
    (measure_mono inter_subset_left).trans_lt hU₀_lt
  have hrad : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball z r ⊆ U := fun z hz ↦ by
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp hU_open z hz
    exact ⟨min r₀ 1, lt_min hr₀ zero_lt_one, min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans hsub⟩
  classical
  let rad : ℂ → ℝ := fun z ↦ if hz : z ∈ U then (hrad z hz).choose else 0
  have hrad_spec : ∀ z ∈ U, 0 < rad z ∧ rad z ≤ 1 ∧ ball z (rad z) ⊆ U := fun z hz ↦ by
    simp only [rad, hz, ↓reduceDIte]
    exact (hrad z hz).choose_spec
  obtain ⟨u, huU, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball U id rad 1
      (fun z hz ↦ (hrad_spec z hz).2.1) 4 (by norm_num)
  have hu_count : u.Countable := by
    refine hu_disj.countable_of_isOpen (fun z _ ↦ isOpen_ball) (fun z hz ↦ ?_)
    exact ⟨z, mem_ball_self (hrad_spec z (huU hz)).1⟩
  have hU_sub_cov : U ⊆ ⋃ z ∈ u, ball z (4 * rad z) := by
    intro w hw
    obtain ⟨z, hzu, hsub⟩ := hu_cov w hw
    exact mem_biUnion hzu (hsub (mem_ball_self (hrad_spec w hw).1))
  have hball_img_le : ∀ z ∈ u,
      volume (ρ '' ball z (4 * rad z)) ≤
        ENNReal.ofReal C_ball *
          (∫⁻ w in ball z (rad z), ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p))) ^ (1 / p) *
          (volume (ball z (rad z))) ^ (1 / q_exp) := by
    intro z hzu
    set r := rad z
    have hr : 0 < r := (hrad_spec z (huU hzu)).1
    set Iz : ℝ := ∫ w in ball z r, ‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p)
    have hIz_nn : 0 ≤ Iz :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    set Mz : ℝ := (H + 1) ^ 5 * H * C_M * Iz ^ (1 / (2 * p)) * r ^ (1 - 1 / p)
    have hMz_nn : 0 ≤ Mz := by positivity
    have hsub_img : ρ '' ball z (4 * r) ⊆ closedBall (ρ z) Mz := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_cases hwz : w = z
      · simp [hwz, hMz_nn]
      · set v : ℂ := z + ((r / 8 : ℝ) : ℂ) * ((w - z) / (‖w - z‖ : ℂ))
        have hwz_pos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
        have hvz_norm : ‖z - v‖ = r / 8 := by
          have h1 : z - v = -(((r / 8 : ℝ) : ℂ) * ((w - z) / (‖w - z‖ : ℂ))) := by
            simp only [v]; ring
          rw [h1, norm_neg, norm_mul, norm_div, Complex.norm_of_nonneg (by positivity),
            Complex.norm_of_nonneg hwz_pos.le, div_self hwz_pos.ne', mul_one]
        have hw_le : ‖z - w‖ ≤ 2 ^ 5 * ‖z - v‖ := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
          rw [hvz_norm]
          linarith
        have hqs_step := quasisymmetric_pow_two_mul hH_nn hqs 5 z w v hw_le
        have hmor := hMorrey ρ.continuous hwk hD_int z v
        have hball_sub : ball z (2 * dist z v) ⊆ ball z r := by
          rw [dist_eq_norm, hvz_norm]
          exact ball_subset_ball (by linarith)
        have hI_le : ∫ t in ball z (2 * dist z v), ‖fderiv ℝ (ρ : ℂ → ℂ) t‖ ^ (2 * p) ≤ Iz :=
          setIntegral_mono_set (hD_int z r)
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hball_sub.eventuallySubset
        have hI_rpow : (∫ t in ball z (2 * dist z v), ‖fderiv ℝ (ρ : ℂ → ℂ) t‖ ^ (2 * p)) ^
            (1 / (2 * p)) ≤ Iz ^ (1 / (2 * p)) :=
          Real.rpow_le_rpow
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hI_le (by positivity)
        have hexp_eq : (1 : ℝ) - 2 / (2 * p) = 1 - 1 / p := by field_simp [hp_pos.ne']
        have hzv_rpow : ‖z - v‖ ^ (1 - 1 / p) ≤ r ^ (1 - 1 / p) := by
          rw [hvz_norm]
          exact Real.rpow_le_rpow (by positivity) (by linarith)
            (by rw [sub_nonneg, div_le_one hp_pos]; exact hp.le)
        rw [hexp_eq] at hmor
        have hmor' : ‖ρ z - ρ v‖ ≤ C_M * Iz ^ (1 / (2 * p)) * r ^ (1 - 1 / p) :=
          hmor.trans (mul_le_mul (mul_le_mul_of_nonneg_left hI_rpow hCM_pos.le)
            hzv_rpow (by positivity) (by positivity))
        calc ‖ρ z - ρ w‖
            ≤ (H + 1) ^ 5 * H * ‖ρ z - ρ v‖ := hqs_step
          _ ≤ (H + 1) ^ 5 * H * (C_M * Iz ^ (1 / (2 * p)) * r ^ (1 - 1 / p)) :=
              mul_le_mul_of_nonneg_left hmor' (by positivity)
          _ = Mz := by simp only [Mz]; ring
    have hvol_Mz : volume (closedBall (ρ z) Mz) = ENNReal.ofReal (Real.pi * Mz ^ 2) := by
      rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow hMz_nn, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi, mul_comm]
    have hvol_ball : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow hr.le, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi, mul_comm]
    have hlint_Iz : ∫⁻ w in ball z r, ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p)) =
        ENNReal.ofReal Iz :=
      (ofReal_integral_eq_lintegral_ofReal (hD_int z r)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
    calc volume (ρ '' ball z (4 * r))
        ≤ volume (closedBall (ρ z) Mz) := measure_mono hsub_img
      _ = ENNReal.ofReal (Real.pi * Mz ^ 2) := hvol_Mz
      _ = ENNReal.ofReal C_ball * (ENNReal.ofReal Iz) ^ (1 / p) *
            (ENNReal.ofReal (Real.pi * r ^ 2)) ^ (1 / q_exp) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hIz_nn (by positivity : (0 : ℝ) ≤ 1 / p),
            ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * r ^ 2)
              (by positivity : (0 : ℝ) ≤ 1 / q_exp),
            ← ENNReal.ofReal_mul hC_ball_nn,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hq_inv, Real.mul_rpow Real.pi_pos.le (sq_nonneg r),
            ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat]
          have hIz_sq : (Iz ^ (1 / (2 * p))) ^ 2 = Iz ^ (1 / p) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hIz_nn, Nat.cast_ofNat]
            congr 1; field_simp [hp_pos.ne']
          have hr_sq : (r ^ (1 - 1 / p)) ^ 2 = r ^ (2 * (1 - 1 / p)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat]; ring_nf
          have hpi_cancel : Real.pi ^ (-(1 - 1 / p)) * Real.pi ^ (1 - 1 / p) = 1 := by
            rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
          calc Real.pi * Mz ^ 2
              = Real.pi * ((H + 1) ^ 5 * H * C_M) ^ 2 *
                  (Iz ^ (1 / (2 * p))) ^ 2 * (r ^ (1 - 1 / p)) ^ 2 := by simp only [Mz]; ring
            _ = Real.pi * ((H + 1) ^ 5 * H * C_M) ^ 2 *
                  Iz ^ (1 / p) * r ^ (2 * (1 - 1 / p)) := by rw [hIz_sq, hr_sq]
            _ = Real.pi * ((H + 1) ^ 5 * H * C_M) ^ 2 *
                  (Real.pi ^ (-(1 - 1 / p)) * Real.pi ^ (1 - 1 / p)) *
                  Iz ^ (1 / p) * r ^ (2 * (1 - 1 / p)) := by rw [hpi_cancel, mul_one]
            _ = C_ball * Iz ^ (1 / p) * (Real.pi ^ (1 - 1 / p) * r ^ (2 * (1 - 1 / p))) := by
                simp only [C_ball]; ring
      _ = ENNReal.ofReal C_ball *
            (∫⁻ w in ball z r, ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p))) ^ (1 / p) *
            (volume (ball z r)) ^ (1 / q_exp) := by rw [hlint_Iz, hvol_ball]
  have : Countable u := hu_count.to_subtype
  set f_idx : u → ℝ≥0∞ := fun z ↦
    (∫⁻ w in ball (z : ℂ) (rad z), ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p))) ^ (1 / p)
  set g_idx : u → ℝ≥0∞ := fun z ↦ (volume (ball (z : ℂ) (rad z))) ^ (1 / q_exp)
  have hsum_f : (∑' z : u, f_idx z ^ p) ^ (1 / p) ≤ (ENNReal.ofReal I_tot) ^ (1 / p) := by
    gcongr
    have hterm : ∀ z : u, f_idx z ^ p =
        ∫⁻ w in ball (z : ℂ) (rad z), ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) w‖ ^ (2 * p)) := by
      intro z
      simp only [f_idx, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    simp_rw [hterm]
    have hdisj_sub : Pairwise (Function.onFun Disjoint fun z : u ↦ ball (z : ℂ) (rad z)) :=
      fun z₁ z₂ hne ↦ hu_disj z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)
    rw [← lintegral_iUnion (fun z : u ↦ isOpen_ball.measurableSet) hdisj_sub]
    have hsub_B : (⋃ z : u, ball (z : ℂ) (rad z)) ⊆ ball (0 : ℂ) ((R : ℝ) + 1) :=
      iUnion_subset fun z ↦ (hrad_spec z (huU z.2)).2.2.trans inter_subset_right
    exact (lintegral_mono_set hsub_B).trans_eq
      (ofReal_integral_eq_lintegral_ofReal (hD_int 0 ((R : ℝ) + 1))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hsum_g : (∑' z : u, g_idx z ^ q_exp) ^ (1 / q_exp) ≤ (ENNReal.ofReal δ) ^ (1 / q_exp) := by
    gcongr
    have hterm : ∀ z : u, g_idx z ^ q_exp = volume (ball (z : ℂ) (rad z)) := by
      intro z
      simp only [g_idx, ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : q_exp ≠ 0),
        ENNReal.rpow_one]
    simp_rw [hterm]
    have hdisj_sub : Pairwise (Function.onFun Disjoint fun z : u ↦ ball (z : ℂ) (rad z)) :=
      fun z₁ z₂ hne ↦ hu_disj z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)
    rw [← measure_iUnion hdisj_sub (fun _ ↦ isOpen_ball.measurableSet)]
    exact (measure_mono (iUnion_subset fun (z : u) ↦ (hrad_spec z.1 (huU z.2)).2.2)).trans hU_lt.le
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq_conj
    (f := f_idx) (g := g_idx) (Measurable.aemeasurable (measurable_of_countable _))
    (Measurable.aemeasurable (measurable_of_countable _))
  simp only [lintegral_count] at hHolder
  calc volume (ρ '' A)
      ≤ volume (ρ '' U) := measure_mono (image_mono hAU)
    _ ≤ volume (⋃ z ∈ u, ρ '' ball z (4 * rad z)) := by
        rw [← Set.image_iUnion₂]
        exact measure_mono (image_mono hU_sub_cov)
    _ ≤ ∑' z : u, volume (ρ '' ball (z : ℂ) (4 * rad z)) := by
        rw [biUnion_eq_iUnion]
        exact measure_iUnion_le _
    _ ≤ ∑' z : u, ENNReal.ofReal C_ball * (f_idx z * g_idx z) := by
        refine tsum_le_tsum fun z ↦ ?_
        simpa only [mul_assoc] using hball_img_le z z.2
    _ = ENNReal.ofReal C_ball * ∑' z : u, f_idx z * g_idx z := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C_ball *
          ((∑' z : u, f_idx z ^ p) ^ (1 / p) * (∑' z : u, g_idx z ^ q_exp) ^ (1 / q_exp)) :=
        mul_le_mul_of_nonneg_left hHolder zero_le
    _ ≤ ENNReal.ofReal C_ball *
          ((ENNReal.ofReal I_tot) ^ (1 / p) * (ENNReal.ofReal δ) ^ (1 / q_exp)) := by
        gcongr
    _ ≤ ENNReal.ofReal (ε.toReal / 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hI_tot_nn (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hδ_pos.le (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_ball_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hδ_pow : δ ^ (1 / q_exp) =
            ε.toReal / (2 * (C_ball * (I_tot + 1) ^ (1 / p) + 1)) := by
          simp only [δ]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : q_exp ≠ 0),
            Real.rpow_one]
        rw [hδ_pow]
        have hI_le1 : I_tot ^ (1 / p) ≤ (I_tot + 1) ^ (1 / p) :=
          Real.rpow_le_rpow hI_tot_nn (by linarith) (by positivity)
        have hden : 0 < C_ball * (I_tot + 1) ^ (1 / p) + 1 := by positivity
        have hnum : C_ball * I_tot ^ (1 / p) ≤ C_ball * (I_tot + 1) ^ (1 / p) + 1 := by
          nlinarith
        calc C_ball * (I_tot ^ (1 / p) *
                (ε.toReal / (2 * (C_ball * (I_tot + 1) ^ (1 / p) + 1))))
            = (C_ball * I_tot ^ (1 / p)) / (C_ball * (I_tot + 1) ^ (1 / p) + 1) *
                (ε.toReal / 2) := by field_simp [hden.ne']
          _ ≤ 1 * (ε.toReal / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one hden).mpr hnum) (by positivity)
          _ = ε.toReal / 2 := one_mul _
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ε := ENNReal.ofReal_toReal (by rintro rfl; exact hεr.ne' (by simp))

/-- **Exact 2D Lebesgue change of variables** for a compact Beltrami solution satisfying Gehring
reverse Hölder: `∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) = ∫⁻ w, g w`. -/
theorem lintegral_complexJacobian_mul_comp_eq {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume = ∫⁻ w, g w ∂volume := by
  obtain ⟨s₀, hs₀_meas, hs₀_compl, hs₀_prop⟩ :=
    exists_fullMeasure_diff_pos_set_of_qc hρ.isQuasiconformalHomeomorphOn
  have hae_s₀ : (Set.univ : Set ℂ) =ᵐ[volume] s₀ := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun z hz ↦ hz.2) hs₀_compl, by simp⟩
  have himg_compl : (ρ '' s₀)ᶜ = ρ '' s₀ᶜ := by
    ext w
    constructor
    · intro hw
      refine ⟨ρ.symm w, fun hmem ↦ hw ⟨ρ.symm w, hmem, ρ.apply_symm_apply w⟩,
        ρ.apply_symm_apply w⟩
    · rintro ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
      exact hz (ρ.injective heq ▸ hz')
  have hnull_img : volume (ρ '' s₀)ᶜ = 0 := by
    rw [himg_compl]
    exact lusin_N_of_isCompactBeltramiSolution hρ hG hs₀_compl
  have hae_img : (Set.univ : Set ℂ) =ᵐ[volume] ρ '' s₀ := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun w hw ↦ hw.2) hnull_img, by simp⟩
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀_meas
    (fun z hz ↦ (hs₀_prop z hz).1.hasFDerivAt.hasFDerivWithinAt) ρ.injective.injOn g
  calc ∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume
      = ∫⁻ z in Set.univ, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume := by
        rw [Measure.restrict_univ]
    _ = ∫⁻ z in s₀, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume :=
        setLIntegral_congr hae_s₀
    _ = ∫⁻ z in s₀, ENNReal.ofReal |(fderiv ℝ (ρ : ℂ → ℂ) z).det| * g (ρ z) ∂volume := by
        refine setLIntegral_congr_fun hs₀_meas fun z hz ↦ ?_
        rw [semmes_det_fderiv_eq_cJac, abs_of_pos (hs₀_prop z hz).2]
    _ = ∫⁻ w in ρ '' s₀, g w ∂volume := hchg.symm
    _ = ∫⁻ w in Set.univ, g w ∂volume := setLIntegral_congr hae_img.symm
    _ = ∫⁻ w, g w ∂volume := by rw [Measure.restrict_univ]

/-- **Exact 2D Bochner change of variables** for a compact Beltrami solution satisfying Gehring
reverse Hölder: `∫ z, complexJacobian ρ z • φ (ρ z) = ∫ w, φ w`. -/
theorem integral_complexJacobian_smul_comp_eq {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) (φ : ℂ → ℂ) :
    ∫ z, complexJacobian ρ z • φ (ρ z) ∂volume = ∫ w, φ w ∂volume := by
  obtain ⟨s₀, hs₀_meas, hs₀_compl, hs₀_prop⟩ :=
    exists_fullMeasure_diff_pos_set_of_qc hρ.isQuasiconformalHomeomorphOn
  have hae_s₀ : (Set.univ : Set ℂ) =ᵐ[volume] s₀ := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun z hz ↦ hz.2) hs₀_compl, by simp⟩
  have himg_compl : (ρ '' s₀)ᶜ = ρ '' s₀ᶜ := by
    ext w
    constructor
    · intro hw
      refine ⟨ρ.symm w, fun hmem ↦ hw ⟨ρ.symm w, hmem, ρ.apply_symm_apply w⟩,
        ρ.apply_symm_apply w⟩
    · rintro ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
      exact hz (ρ.injective heq ▸ hz')
  have hnull_img : volume (ρ '' s₀)ᶜ = 0 := by
    rw [himg_compl]
    exact lusin_N_of_isCompactBeltramiSolution hρ hG hs₀_compl
  have hae_img : (Set.univ : Set ℂ) =ᵐ[volume] ρ '' s₀ := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun w hw ↦ hw.2) hnull_img, by simp⟩
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hs₀_meas
    (fun z hz ↦ (hs₀_prop z hz).1.hasFDerivAt.hasFDerivWithinAt) ρ.injective.injOn φ
  calc ∫ z, complexJacobian ρ z • φ (ρ z) ∂volume
      = ∫ z in Set.univ, complexJacobian ρ z • φ (ρ z) ∂volume := by rw [Measure.restrict_univ]
    _ = ∫ z in s₀, complexJacobian ρ z • φ (ρ z) ∂volume := setIntegral_congr_set hae_s₀
    _ = ∫ z in s₀, |(fderiv ℝ (ρ : ℂ → ℂ) z).det| • φ (ρ z) ∂volume := by
        refine setIntegral_congr_fun hs₀_meas fun z hz ↦ ?_
        rw [semmes_det_fderiv_eq_cJac, abs_of_pos (hs₀_prop z hz).2]
    _ = ∫ w in ρ '' s₀, φ w ∂volume := hchg.symm
    _ = ∫ w in Set.univ, φ w ∂volume := setIntegral_congr_set hae_img.symm
    _ = ∫ w, φ w ∂volume := by rw [Measure.restrict_univ]

end QuasisymmetryDoublingAndLusinN

/-! ### 5. Combined Gehring–Morrey Bounds Near the Real Axis -/

section CombinedGehringMorreyBound

/-- Combined Gehring + real-axis area bound on `‖fderiv ℝ ρ‖` over any axis-parallel square:
`(∫_{Q(z₀, ℓ)} ‖Dρ‖^{2p})^{1/(2p)} ≤ C * ℓ^{1/p - 1} * (ℓ + |z₀.im|)`. -/
theorem rpow_integral_fderiv_axisSquare_le {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) (z₀ : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
      (1 + k) * (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * Real.sqrt Real.pi * (L * H) *
        ℓ ^ (1 / p - 1) * (ℓ + |z₀.im|) := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hp_pos : 0 < p := zero_lt_one.trans hG.1
  have h2p_pos : 0 < 2 * p := by linarith
  have harea : ∫ z in axisSquare z₀ ℓ, complexJacobian ρ z ≤ volume.real (ρ '' axisSquare z₀ ℓ) :=
    setIntegral_complexJacobian_le_volume_real_image hρ.isQuasiconformalHomeomorphOn
      (measurableSet_axisSquare z₀ ℓ)
      ((isCompact_axisSquare z₀ ℓ).image ρ.continuous).measure_lt_top.ne
  have hgehr :=
    rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder hρ hG hℓ harea
  have hvol := volume_real_image_axisSquare_le hH hL hqs hlip z₀ hℓ.le
  have hvol_sqrt : (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt Real.pi * (L * H) * (ℓ + |z₀.im|) := by
    have hnn : 0 ≤ L * H * (ℓ + |z₀.im|) := by positivity
    calc (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ)
        ≤ (Real.pi * (L * H * (ℓ + |z₀.im|)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow measureReal_nonneg hvol (by positivity)
      _ = Real.pi ^ (1 / 2 : ℝ) * ((L * H * (ℓ + |z₀.im|)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow Real.pi_pos.le (sq_nonneg _)
      _ = Real.sqrt Real.pi * (L * H) * (ℓ + |z₀.im|) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hnn]
          ring
  have hfd_le : (∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
      (1 + k) * (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^
        (1 / (2 * p)) := by
    have hw_int :=
      integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG z₀ ℓ
    have hfd_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p))
        (axisSquare z₀ ℓ) volume := by
      have hmeas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) :=
        (measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.pow_const (2 * p)
      refine (hw_int.const_mul ((1 + k) ^ (2 * p))).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h1 : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv ρ z‖ := by
        have ha := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
        have hb : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
          rw [hbel, norm_mul]; exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        linarith
      rw [← Real.mul_rpow (by linarith [hk.nonneg]) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 h2p_pos.le
    have hint_mono : ∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p) ≤
        (1 + k) ^ (2 * p) * ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hfd_int (hw_int.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
      have h1 : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv ρ z‖ := by
        have ha := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
        have hb : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
          rw [hbel, norm_mul]; exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        linarith
      rw [← Real.mul_rpow (by linarith [hk.nonneg]) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 h2p_pos.le
    have hnn1 : 0 ≤ ∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p) :=
      setIntegral_nonneg (measurableSet_axisSquare z₀ ℓ) fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have hnn2 : 0 ≤ ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) :=
      setIntegral_nonneg (measurableSet_axisSquare z₀ ℓ) fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p))
        ≤ ((1 + k) ^ (2 * p) *
            ∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) :=
          Real.rpow_le_rpow hnn1 hint_mono (by positivity)
      _ = ((1 + k) ^ (2 * p)) ^ (1 / (2 * p)) *
            (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) :=
          Real.mul_rpow (Real.rpow_nonneg (by linarith [hk.nonneg]) _) hnn2
      _ = (1 + k) *
            (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^ (1 / (2 * p)) := by
          rw [← Real.rpow_mul (by linarith [hk.nonneg]), mul_one_div_cancel h2p_pos.ne',
            Real.rpow_one]
  have hfac_nn : 0 ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) := by
    have h1 : 0 ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [hk.nonneg, hk.lt_one]) _
    have h2 : 0 ≤ C_G ^ (1 / 2 : ℝ) := Real.rpow_nonneg hG.2.1.le _
    have h3 : 0 ≤ ℓ ^ (1 / p - 1) := Real.rpow_nonneg hℓ.le _
    positivity
  calc (∫ z in axisSquare z₀ ℓ, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p))
      ≤ (1 + k) * (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^
          (1 / (2 * p)) := hfd_le
    _ ≤ (1 + k) * ((1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
          (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgehr (by linarith [hk.nonneg])
    _ ≤ (1 + k) * ((1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
          (Real.sqrt Real.pi * (L * H) * (ℓ + |z₀.im|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol_sqrt hfac_nn)
          (by linarith [hk.nonneg])
    _ = (1 + k) * (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * Real.sqrt Real.pi *
          (L * H) * ℓ ^ (1 / p - 1) * (ℓ + |z₀.im|) := by ring

/-- Scale-invariant `(1 - 1/p)`-Hölder bound for `ρ` on any closed ball `closedBall z₀ r`,
explicit in `r` and `|z₀.im|`. -/
theorem exists_holder_beltrami_closedBall {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (z₀ : ℂ) {r : ℝ}, 0 < r →
      ∀ x ∈ closedBall z₀ r, ∀ y ∈ closedBall z₀ r,
        ‖ρ x - ρ y‖ ≤ C_H * r ^ (1 / p - 1) * (r + |z₀.im|) * ‖x - y‖ ^ (1 - 1 / p) := by
  have hp : 1 < p := hG.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2p_gt : 2 < 2 * p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  obtain ⟨C_M, hCM_pos, hMorrey⟩ := exists_local_morrey_complex h2p_gt
  have hwk := hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hD_int : ∀ (c : ℂ) (R : ℝ),
      IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) (ball c R) volume := by
    intro c R
    by_cases hR : 0 < R
    · have hsub : ball c R ⊆ axisSquare c (2 * R) := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_axisSquare_iff]
        exact ⟨(Complex.abs_re_le_norm (z - c)).trans (by linarith),
          (Complex.abs_im_le_norm (z - c)).trans (by linarith)⟩
      have hw := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
        c (2 * R)
      have hmeas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) :=
        (measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.pow_const (2 * p)
      refine (IntegrableOn.mono_set (hw.const_mul ((1 + k) ^ (2 * p))) hsub).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h1 : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv ρ z‖ := by
        have ha := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
        have hb : ‖planarWirtingerDerivBar ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ := by
          rw [hbel, norm_mul]; exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        linarith
      rw [← Real.mul_rpow (by linarith [hk.nonneg]) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 h2p_pos.le
    · rw [ball_eq_empty.mpr (not_lt.mp hR)]
      exact integrableOn_empty
  set C₀ : ℝ := (1 + k) * (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) *
    Real.sqrt Real.pi * (L * H)
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 : 0 ≤ 1 + k := by linarith [hk.nonneg]
    have h2 : 0 ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [hk.nonneg, hk.lt_one]) _
    have h3 : 0 ≤ C_G ^ (1 / 2 : ℝ) := Real.rpow_nonneg hG.2.1.le _
    positivity
  set C_H : ℝ := C_M * (C₀ + 1) * (10 : ℝ) ^ (1 / p)
  have hCH_pos : 0 < C_H := by positivity
  refine ⟨C_H, hCH_pos, fun z₀ {r} hr x hx y hy ↦ ?_⟩
  have hsub_sq : ball x (2 * dist x y) ⊆ axisSquare z₀ (10 * r) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have hxy : dist x y ≤ 2 * r := by
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := norm_sub_le_norm_sub_add_norm_sub x z₀ y
        _ = ‖x - z₀‖ + ‖y - z₀‖ := by rw [norm_sub_rev z₀ y]
        _ ≤ r + r := add_le_add hx hy
        _ = 2 * r := by ring
    have hwz : ‖w - z₀‖ ≤ 5 * r := by
      calc ‖w - z₀‖ ≤ ‖w - x‖ + ‖x - z₀‖ := norm_sub_le_norm_sub_add_norm_sub w x z₀
        _ ≤ 2 * dist x y + r := add_le_add hw.le hx
        _ ≤ 5 * r := by linarith
    rw [mem_axisSquare_iff]
    exact ⟨(Complex.abs_re_le_norm (w - z₀)).trans (by linarith),
      (Complex.abs_im_le_norm (w - z₀)).trans (by linarith)⟩
  have hQ_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p))
      (axisSquare z₀ (10 * r)) volume := by
    have hsub_b : axisSquare z₀ (10 * r) ⊆ ball z₀ (10 * r) := by
      intro w hw
      rw [mem_axisSquare_iff, sub_re, sub_im] at hw
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖w - z₀‖ ^ 2 ≤ 50 * r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
        have h1 : (w.re - z₀.re) * (w.re - z₀.re) ≤ (5 * r) ^ 2 := by
          rw [← sq, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (w.re - z₀.re)]) (by linarith [hw.1])
        have h2 : (w.im - z₀.im) * (w.im - z₀.im) ≤ (5 * r) ^ 2 := by
          rw [← sq, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (w.im - z₀.im)]) (by linarith [hw.2])
        linarith
      nlinarith [norm_nonneg (w - z₀), sq_pos_of_pos hr]
    exact (hD_int z₀ (10 * r)).mono_set hsub_b
  have hmor := hMorrey ρ.continuous hwk hD_int x y
  have hexp_eq : (1 : ℝ) - 2 / (2 * p) = 1 - 1 / p := by field_simp [hp_pos.ne']
  rw [hexp_eq] at hmor
  have hint_le : (∫ z in ball x (2 * dist x y), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^
      (1 / (2 * p)) ≤
      (∫ z in axisSquare z₀ (10 * r), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) :=
    Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (setIntegral_mono_set hQ_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsub_sq.eventuallySubset)
      (by positivity)
  have hgm := rpow_integral_fderiv_axisSquare_le hρ hG hH hL hqs hlip z₀
    (by positivity : 0 < 10 * r)
  have hC0_nn : 0 ≤ C₀ := by
    have : 0 ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [hk.nonneg, hk.lt_one]) _
    have : 0 ≤ C_G ^ (1 / 2 : ℝ) := Real.rpow_nonneg hG.2.1.le _
    have : 0 ≤ 1 + k := by linarith [hk.nonneg]
    positivity
  have h10_pow : (10 * r) ^ (1 / p - 1) * (10 * r + |z₀.im|) ≤
      10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    have h10_split : (10 : ℝ) ^ (1 / p - 1) * 10 = 10 ^ (1 / p) := by
      have : (10 : ℝ) ^ (1 / p - 1) * (10 : ℝ) ^ (1 : ℝ) = 10 ^ (1 / p - 1 + 1) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 10) _ _).symm
      simpa using this
    have hsum : 10 * r + |z₀.im| ≤ 10 * (r + |z₀.im|) := by linarith [abs_nonneg z₀.im]
    calc (10 : ℝ) ^ (1 / p - 1) * r ^ (1 / p - 1) * (10 * r + |z₀.im|)
        ≤ (10 : ℝ) ^ (1 / p - 1) * r ^ (1 / p - 1) * (10 * (r + |z₀.im|)) := by gcongr
      _ = ((10 : ℝ) ^ (1 / p - 1) * 10) * r ^ (1 / p - 1) * (r + |z₀.im|) := by ring
      _ = 10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|) := by rw [h10_split]
  have hgm' : (∫ z in axisSquare z₀ (10 * r), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
      (C₀ + 1) * 10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|) := by
    calc (∫ z in axisSquare z₀ (10 * r), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p))
        ≤ C₀ * (10 * r) ^ (1 / p - 1) * (10 * r + |z₀.im|) := hgm
      _ = C₀ * ((10 * r) ^ (1 / p - 1) * (10 * r + |z₀.im|)) := by ring
      _ ≤ C₀ * (10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|)) :=
          mul_le_mul_of_nonneg_left h10_pow hC0_nn
      _ ≤ (C₀ + 1) * (10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|)) := by
          gcongr; linarith
      _ = (C₀ + 1) * 10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|) := by ring
  calc ‖ρ x - ρ y‖
      ≤ C_M * (∫ z in ball x (2 * dist x y), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) *
          ‖x - y‖ ^ (1 - 1 / p) := hmor
    _ ≤ C_M * ((C₀ + 1) * 10 ^ (1 / p) * r ^ (1 / p - 1) * (r + |z₀.im|)) *
          ‖x - y‖ ^ (1 - 1 / p) := by
        gcongr
        exact hint_le.trans hgm'
    _ = C_H * r ^ (1 / p - 1) * (r + |z₀.im|) * ‖x - y‖ ^ (1 - 1 / p) := by
        simp only [C_H]; ring

end CombinedGehringMorreyBound

end Complex
