module

public import PaperLib.Probability.ParabolicSPDE.StochCutEta
public import PaperLib.Probability.ParabolicSPDE.BesselDuality

/-!
# Deterministic Time-Averaging Bessel-Dualized Kernel Bounds

This module proves `L¹`/`L^∞` Hölder interpolation and uniform/difference bounds for the
Bessel-dualized target and cutoff heat test kernels used in the deterministic drift and
divergence-drift limits of weak parabolic SPDE solutions.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

section DetTimeKernel

variable {d : ℕ}

private lemma besselDualityKernel_conv_bounds_of_lt_two {s M_g : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : Integrable g volume)
    (hM_g : ∀ x : EuclideanSpace ℝ (Fin d), |g x| ≤ M_g) :
    Integrable (besselDualityKernel s ⋆ g) volume ∧
    (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(besselDualityKernel s ⋆ g) y‖ₑ ∂volume ≤
      ENNReal.ofReal ((∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z|) *
        ∫ z : EuclideanSpace ℝ (Fin d), |g z|)) ∧
    (∀ y : EuclideanSpace ℝ (Fin d),
      |(besselDualityKernel s ⋆ g) y| ≤
        M_g * ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z|) := by
  have hR := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d)) hs0 hs2
  have hM_nn : 0 ≤ M_g := (abs_nonneg (g 0)).trans (hM_g 0)
  have hη_int : Integrable (besselDualityKernel s ⋆ g) volume :=
    integrable_convolution_real hR hg_int
  have hR_abs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      |besselDualityKernel s z|) volume := by
    simpa [Real.norm_eq_abs] using hR.norm
  have hg_abs : Integrable (fun z : EuclideanSpace ℝ (Fin d) => |g z|) volume := by
    simpa [Real.norm_eq_abs] using hg_int.norm
  have hprod_m : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖besselDualityKernel s p.2‖ₑ * ‖g (p.1 - p.2)‖ₑ) (volume.prod volume) :=
    (hR.aestronglyMeasurable.comp_snd.eNorm).mul
      ((hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant
          (volume : Measure (EuclideanSpace ℝ (Fin d))) volume)).eNorm)
  have hL1 : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(besselDualityKernel s ⋆ g) y‖ₑ ∂volume ≤
      ENNReal.ofReal ((∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z|) *
        ∫ z : EuclideanSpace ℝ (Fin d), |g z|) := by
    calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(besselDualityKernel s ⋆ g) y‖ₑ ∂volume
        ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ z : EuclideanSpace ℝ (Fin d),
            ‖besselDualityKernel s z‖ₑ * ‖g (y - z)‖ₑ ∂volume ∂volume := by
          refine lintegral_mono fun y => ?_
          rw [convolution_def]
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul]
      _ = ∫⁻ z : EuclideanSpace ℝ (Fin d), ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ‖besselDualityKernel s z‖ₑ * ‖g (y - z)‖ₑ ∂volume ∂volume :=
          lintegral_lintegral_swap hprod_m
      _ = (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖besselDualityKernel s z‖ₑ ∂volume) *
            (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ∂volume) := by
          have hin (z : EuclideanSpace ℝ (Fin d)) :
              (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖besselDualityKernel s z‖ₑ * ‖g (y - z)‖ₑ ∂volume) =
                ‖besselDualityKernel s z‖ₑ * ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ∂volume := by
            rw [lintegral_const_mul' _ _ eNorm_ne_top,
              lintegral_sub_right_eq_self (fun y => ‖g y‖ₑ) z]
          simp_rw [hin]
          exact lintegral_mul_const' _ _ hg_int.hasFiniteIntegral.ne
      _ = ENNReal.ofReal ((∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z|) *
            ∫ z : EuclideanSpace ℝ (Fin d), |g z|) := by
          rw [ENNReal.ofReal_mul (integral_nonneg fun _ => abs_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hR_abs (.of_forall fun _ => abs_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hg_abs (.of_forall fun _ => abs_nonneg _)]
          congr 1 <;> exact lintegral_congr fun z => Real.eNorm_eq_ofReal_abs _
  have hbdd (y : EuclideanSpace ℝ (Fin d)) :
      |(besselDualityKernel s ⋆ g) y| ≤
        M_g * ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z| := by
    rw [convolution_def]
    calc |∫ z : EuclideanSpace ℝ (Fin d),
            ContinuousLinearMap.lsmul ℝ ℝ (besselDualityKernel s z) (g (y - z))|
        ≤ ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z * g (y - z)| := by
          simpa only [Real.norm_eq_abs, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
            norm_integral_le_integral_norm
              (fun z : EuclideanSpace ℝ (Fin d) => besselDualityKernel s z * g (y - z))
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin d), M_g * |besselDualityKernel s z| := by
          refine integral_mono ?_ (hR_abs.const_mul M_g) fun z => ?_
          · refine (hR_abs.const_mul M_g).mono' ?_ (.of_forall fun z => ?_)
            · exact continuous_abs.comp_aestronglyMeasurable
                (hR.aestronglyMeasurable.mul
                  (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                    (Measure.measurePreserving_sub_left
                      (volume : Measure (EuclideanSpace ℝ (Fin d))) y).quasiMeasurePreserving))
            · rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm M_g]
              exact mul_le_mul_of_nonneg_left (hM_g _) (abs_nonneg _)
          · rw [abs_mul, mul_comm M_g]
            exact mul_le_mul_of_nonneg_left (hM_g _) (abs_nonneg _)
      _ = M_g * ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel s z| := integral_const_mul _ _
  exact ⟨hη_int, hL1, hbdd⟩


/-- Hölder `L^p`/`L^q` pairing bound estimating `∫⁻ ‖f y * g y‖ₑ` from the `L^p` norm of `f` and
`L¹`/`L^∞` bounds on `g` for `2 ≤ p`. -/
theorem lintegral_enorm_mul_le_of_l1_linf {p K₁ K₂ : ℝ} (hp : 2 ≤ p)
    (_hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hL1 : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ∂volume ≤ ENNReal.ofReal K₁)
    (hLinf : ∀ y : EuclideanSpace ℝ (Fin d), |g y| ≤ K₂) :
    let q : ℝ := p / (p - 1)
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y * g y‖ₑ ∂volume ≤
      (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y‖ₑ ^ p ∂volume) ^ (1 / p) *
        (ENNReal.ofReal K₂ ^ (q - 1) * ENNReal.ofReal K₁) ^ (1 / q) := by
  intro q
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [hp_ne, hp1_ne]; ring
  have hq1 : 1 < q := hpq.symm.lt
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hgq : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal K₂ ^ (q - 1) * ENNReal.ofReal K₁ := by
    calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ^ q ∂volume
        ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal K₂ ^ (q - 1) * ‖g y‖ₑ ∂volume := by
          refine lintegral_mono fun y => ?_
          by_cases hy : ‖g y‖ₑ = 0
          · rw [hy, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
          · have hsplit : ‖g y‖ₑ ^ q = ‖g y‖ₑ ^ (q - 1) * ‖g y‖ₑ := by
              conv_lhs => rw [show q = (q - 1) + 1 by ring]
              rw [ENNReal.rpow_add _ _ hy eNorm_ne_top, ENNReal.rpow_one]
            rw [hsplit]
            have hle : ‖g y‖ₑ ≤ ENNReal.ofReal K₂ := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hLinf y)
            gcongr
      _ = ENNReal.ofReal K₂ ^ (q - 1) * ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ∂volume :=
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq_sub.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal K₂ ^ (q - 1) * ENNReal.ofReal K₁ := by gcongr
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y * g y‖ₑ ∂volume
      = ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y‖ₑ * ‖g y‖ₑ ∂volume :=
        lintegral_congr fun y => eNorm_mul _ _
    _ ≤ (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y‖ₑ ^ p ∂volume) ^ (1 / p) *
          (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ^ q ∂volume) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.eNorm hg.eNorm
    _ ≤ (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y‖ₑ ^ p ∂volume) ^ (1 / p) *
          (ENNReal.ofReal K₂ ^ (q - 1) * ENNReal.ofReal K₁) ^ (1 / q) := by
        have hq0 : 0 ≤ 1 / q := by positivity
        gcongr


private lemma heatConv_linear_comb_eq {u : ℝ} (hu : 0 < u) {a : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (heatKernel u ⋆ fun w => a * ψ w - Δ ψ w) z =
      a * (heatKernel u ⋆ ψ) z - (heatKernel u ⋆ Δ ψ) z := by
  have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  obtain ⟨M₁, hM₁⟩ := hψ1.continuous.bounded_above_of_compact_support hcψ.laplacian
  have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      heatKernel u y * (a * ψ (z - y))) volume :=
    (hK.norm.const_mul (|a| * |M₀|)).mono'
      (hK.aestronglyMeasurable.mul
        ((continuous_const.mul hψ.continuous).comp (continuous_const.sub continuous_id)
          ).aestronglyMeasurable)
      (.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h1 : |ψ (z - y)| ≤ |M₀| :=
          (show |ψ (z - y)| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ _).trans (le_abs_self M₀)
        calc |heatKernel u y| * (|a| * |ψ (z - y)|)
            ≤ |heatKernel u y| * (|a| * |M₀|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
          _ = |a| * |M₀| * |heatKernel u y| := by ring)
  have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      heatKernel u y * Δ ψ (z - y)) volume :=
    (hK.norm.const_mul |M₁|).mono'
      (hK.aestronglyMeasurable.mul
        (hψ1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |M₁|]
        have h2 : |Δ ψ (z - y)| ≤ |M₁| :=
          (show |Δ ψ (z - y)| ≤ M₁ by simpa [Real.norm_eq_abs] using hM₁ _).trans (le_abs_self M₁)
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub : (fun y : EuclideanSpace ℝ (Fin d) => heatKernel u y * (a * ψ (z - y) - Δ ψ (z - y))) =
      fun y => heatKernel u y * (a * ψ (z - y)) - heatKernel u y * Δ ψ (z - y) :=
    funext fun y => mul_sub _ _ _
  rw [hsub, integral_sub hi1 hi2]
  congr 1
  have hmul : (fun y : EuclideanSpace ℝ (Fin d) => heatKernel u y * (a * ψ (z - y))) =
      fun y => a * (heatKernel u y * ψ (z - y)) := funext fun y => by ring
  rw [hmul, integral_const_mul]


/-- Joint measurability, uniform `L¹`/`L^∞` bounds, and time-Lipschitz estimates for the target
Bessel-dualized heat test kernel on `[ε / 2, T + 2 ε]`. -/
theorem detTargetKernel_props {T t : ℝ≥0} (htT : t ≤ T) {δ ε C_χ α_χ : ℝ}
    (hδ0 : 0 < δ) (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ) :
    let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u =>
      if δ < 1 then
        besselDualityKernel (1 + δ) ⋆ (heatKernel u ⋆ fun z => 2 * ψ z - Δ ψ z)
      else heatKernel u ⋆ fun z => ψ z - Δ ψ z
    let I_G : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-α_χ * ‖z‖ ^ 2)
    let C_R : ℝ := if δ < 1 then
      ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel (1 + δ) z| else 1
    StronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => Ψ (max ((t : ℝ) - (q.1 : ℝ)) 0 + ε) q.2) ∧
    (∀ u ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε),
      Continuous (Ψ u) ∧
      (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖Ψ u y‖ₑ ∂volume ≤
        ENNReal.ofReal (3 * C_χ * C_R * I_G)) ∧
      (∀ y : EuclideanSpace ℝ (Fin d), |Ψ u y| ≤ 3 * C_χ * C_R)) := by
  intro Ψ I_G C_R
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  have hG_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-α_χ * ‖z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hχ.2.1
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hCR_nn : 0 ≤ C_R := by
    by_cases hδlt : δ < 1
    · simp only [C_R, ite_eq_left hδlt]; exact integral_nonneg fun _ => abs_nonneg _
    · simp only [C_R, ite_eq_right hδlt]; exact zero_le_one
  have hu_mem (r : ℝ≥0) :
      max ((t : ℝ) - (r : ℝ)) 0 + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) := by
    have hmax : max ((t : ℝ) - (r : ℝ)) 0 ≤ (T : ℝ) :=
      max_le (by linarith [NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr htT]) (NNReal.coe_nonneg T)
    exact ⟨by linarith [le_max_right ((t : ℝ) - (r : ℝ)) 0], by linarith⟩
  have hheat_bd (a : ℝ) (ha : |a| ≤ 2) {u : ℝ} (hu : u ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) :
      let g := heatKernel u ⋆ fun z => a * ψ z - Δ ψ z
      Continuous g ∧ Integrable g volume ∧
      (∀ z : EuclideanSpace ℝ (Fin d), |g z| ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) ∧
      (∀ z : EuclideanSpace ℝ (Fin d), |g z| ≤ 3 * C_χ) ∧
      (∫ z : EuclideanSpace ℝ (Fin d), |g z| ≤ 3 * C_χ * I_G) := by
    intro g
    have hu0 : 0 < u := (half_pos hε).trans_le hu.1
    have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu0
    have hc : Continuous g :=
      (hcψ.mul_left.sub hcψ.laplacian).continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hK.locallyIntegrable ((continuous_const.mul hψ.continuous).sub hψ1.continuous)
    have hpt (z : EuclideanSpace ℝ (Fin d)) : |g z| ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by
      dsimp only [g]; rw [heatConv_linear_comb_eq hu0 hψ hcψ z]
      have h1 := (hχ.2.2.2 0 u hu).2.2.1 z
      have h2 := (hχ.2.2.2 0 u hu).2.2.2.1 z
      calc |a * (heatKernel u ⋆ ψ) z - (heatKernel u ⋆ Δ ψ) z|
          ≤ |a| * |(heatKernel u ⋆ ψ) z| + |(heatKernel u ⋆ Δ ψ) z| := by
            simpa only [abs_mul] using abs_sub (a * (heatKernel u ⋆ ψ) z) ((heatKernel u ⋆ Δ ψ) z)
        _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) + C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by positivity)) h2
        _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
    have hinf (z : EuclideanSpace ℝ (Fin d)) : |g z| ≤ 3 * C_χ :=
      (hpt z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    have hint : Integrable g volume :=
      (hG_int.const_mul (3 * C_χ)).mono' hc.aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using hpt z)
    have hL1 : ∫ z : EuclideanSpace ℝ (Fin d), |g z| ≤ 3 * C_χ * I_G := by
      calc ∫ z : EuclideanSpace ℝ (Fin d), |g z|
          ≤ ∫ z : EuclideanSpace ℝ (Fin d), 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            integral_mono hint.abs (hG_int.const_mul _) hpt
        _ = 3 * C_χ * I_G := integral_const_mul _ _
    exact ⟨hc, hint, hpt, hinf, hL1⟩
  have hΨ_u (u : ℝ) (hu : u ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) :
      Continuous (Ψ u) ∧
      (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖Ψ u y‖ₑ ∂volume ≤
        ENNReal.ofReal (3 * C_χ * C_R * I_G)) ∧
      (∀ y : EuclideanSpace ℝ (Fin d), |Ψ u y| ≤ 3 * C_χ * C_R) := by
    by_cases hδlt : δ < 1
    · simp only [Ψ, C_R, ite_eq_left hδlt]
      have hgb := hheat_bd 2 (by norm_num) hu
      have hR := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d))
        (by linarith : 0 < 1 + δ) (by linarith : 1 + δ < 2)
      have hconv := besselDualityKernel_conv_bounds_of_lt_two
        (by linarith : 0 < 1 + δ) (by linarith : 1 + δ < 2)
        hgb.2.1 hgb.2.2.2.1
      refine ⟨continuous_convolution_of_integrable_of_bdd_continuous hR hgb.1 _ hgb.2.2.2.1,
        hconv.2.1.trans (ENNReal.ofReal_le_ofReal ?_), fun y => (hconv.2.2 y).trans_eq (by ring)⟩
      exact (mul_le_mul_of_nonneg_left hgb.2.2.2.2 (integral_nonneg fun _ => abs_nonneg _)
        ).trans_eq (by ring)
    · simp only [Ψ, C_R, ite_eq_right hδlt, mul_one]
      have hgb := hheat_bd 1 (by norm_num) hu
      have heq_f : (fun z : EuclideanSpace ℝ (Fin d) => ψ z - Δ ψ z) =
          fun z => 1 * ψ z - Δ ψ z := funext fun z => by ring
      rw [heq_f]
      refine ⟨hgb.1, ?_, hgb.2.2.2.1⟩
      have habs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          |(heatKernel u ⋆ fun w => 1 * ψ w - Δ ψ w) z|) volume := by
        simpa [Real.norm_eq_abs] using hgb.2.1.norm
      calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(heatKernel u ⋆ fun w => 1 * ψ w - Δ ψ w) y‖ₑ ∂volume
          = ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d),
              |(heatKernel u ⋆ fun w => 1 * ψ w - Δ ψ w) z|) := by
            rw [ofReal_integral_eq_lintegral_ofReal habs (.of_forall fun _ => abs_nonneg _)]
            exact lintegral_congr fun z => Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (3 * C_χ * I_G) := ENNReal.ofReal_le_ofReal hgb.2.2.2.2
  have hΨ_lip (u₁ u₂ : ℝ) (hu₁ : u₁ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε))
      (hu₂ : u₂ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (y : EuclideanSpace ℝ (Fin d)) :
      |Ψ u₁ y - Ψ u₂ y| ≤ 3 * C_χ * C_R * |u₁ - u₂| := by
    have hu₁0 : 0 < u₁ := (half_pos hε).trans_le hu₁.1
    have hu₂0 : 0 < u₂ := (half_pos hε).trans_le hu₂.1
    have hdiff_heat (a : ℝ) (ha : |a| ≤ 2) (z : EuclideanSpace ℝ (Fin d)) :
        |(heatKernel u₁ ⋆ fun w => a * ψ w - Δ ψ w) z -
          (heatKernel u₂ ⋆ fun w => a * ψ w - Δ ψ w) z| ≤ 3 * C_χ * |u₁ - u₂| := by
      rw [heatConv_linear_comb_eq hu₁0 hψ hcψ z, heatConv_linear_comb_eq hu₂0 hψ hcψ z]
      have hrew : a * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ Δ ψ) z -
          (a * (heatKernel u₂ ⋆ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z) =
          a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z) -
            ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z) := by ring
      rw [hrew]
      have h1 := hχ.abs_heatConv_sub_le hψ hcψ (half_pos hε) hu₁ hu₂ z
      have h2 := hχ.abs_heatConv_lap_sub_le hψ hcψ (half_pos hε) hu₁ hu₂ z
      have hexp : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])
      have h1' : |(heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z| ≤ C_χ * |u₁ - u₂| :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hχ.1.le hexp) (abs_nonneg _))
      have h2' : |(heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z| ≤ C_χ * |u₁ - u₂| :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hχ.1.le hexp) (abs_nonneg _))
      calc |a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z) -
              ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)|
          ≤ |a| * |(heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z| +
              |(heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z| := by
            simpa only [abs_mul] using abs_sub (a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z))
              ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)
        _ ≤ 2 * (C_χ * |u₁ - u₂|) + C_χ * |u₁ - u₂| :=
            add_le_add (mul_le_mul ha h1' (abs_nonneg _) (by positivity)) h2'
        _ = 3 * C_χ * |u₁ - u₂| := by ring
    by_cases hδlt : δ < 1
    · simp only [Ψ, C_R, ite_eq_left hδlt]
      have hR := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d))
        (by linarith : 0 < 1 + δ) (by linarith : 1 + δ < 2)
      have hR_abs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          |besselDualityKernel (1 + δ) z|) volume := by simpa [Real.norm_eq_abs] using hR.norm
      have hg1 := hheat_bd 2 (by norm_num) hu₁
      have hg2 := hheat_bd 2 (by norm_num) hu₂
      have hi (u : ℝ) (hu : u ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) :
          Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
            besselDualityKernel (1 + δ) z * (heatKernel u ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z))
            volume :=
        (hR_abs.const_mul (3 * C_χ)).mono'
          (hR.aestronglyMeasurable.mul
            ((hheat_bd 2 (by norm_num) hu).1.comp (continuous_const.sub continuous_id)
              ).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (3 * C_χ)]
            exact mul_le_mul_of_nonneg_left
              ((hheat_bd 2 (by norm_num) hu).2.2.2.1 _) (abs_nonneg _))
      have he1 : (besselDualityKernel (1 + δ) ⋆
            (heatKernel u₁ ⋆ fun w => 2 * ψ w - Δ ψ w)) y =
          ∫ z : EuclideanSpace ℝ (Fin d), besselDualityKernel (1 + δ) z *
            (heatKernel u₁ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) := by rw [convolution_def]; rfl
      have he2 : (besselDualityKernel (1 + δ) ⋆
            (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w)) y =
          ∫ z : EuclideanSpace ℝ (Fin d), besselDualityKernel (1 + δ) z *
            (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) := by rw [convolution_def]; rfl
      rw [he1, he2, ← integral_sub (hi u₁ hu₁) (hi u₂ hu₂)]
      calc |∫ z : EuclideanSpace ℝ (Fin d),
              (besselDualityKernel (1 + δ) z * (heatKernel u₁ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) -
               besselDualityKernel (1 + δ) z *
                 (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z))|
          ≤ ∫ z : EuclideanSpace ℝ (Fin d),
              |besselDualityKernel (1 + δ) z * (heatKernel u₁ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) -
               besselDualityKernel (1 + δ) z *
                 (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z : EuclideanSpace ℝ (Fin d) =>
                besselDualityKernel (1 + δ) z * (heatKernel u₁ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) -
                besselDualityKernel (1 + δ) z * (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z))
        _ ≤ ∫ z : EuclideanSpace ℝ (Fin d),
              (3 * C_χ * |u₁ - u₂|) * |besselDualityKernel (1 + δ) z| :=
            integral_mono ((hi u₁ hu₁).sub (hi u₂ hu₂)).abs (hR_abs.const_mul _) fun z => by
              rw [← mul_sub, abs_mul, mul_comm (3 * C_χ * |u₁ - u₂|)]
              exact mul_le_mul_of_nonneg_left (hdiff_heat 2 (by norm_num) (y - z)) (abs_nonneg _)
        _ = 3 * C_χ * (∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel (1 + δ) z|) *
              |u₁ - u₂| := by rw [integral_const_mul]; ring
    · simp only [Ψ, C_R, ite_eq_right hδlt, mul_one]
      have heq_f : (fun w : EuclideanSpace ℝ (Fin d) => ψ w - Δ ψ w) =
          fun w => 1 * ψ w - Δ ψ w := funext fun w => by ring
      rw [heq_f]; exact hdiff_heat 1 (by norm_num) y
  have hΨ_sm : StronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => Ψ (max ((t : ℝ) - (q.1 : ℝ)) 0 + ε) q.2) := by
    refine stronglyMeasurable_uncurry_of_continuous
      (f := fun (r : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) =>
        Ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y)
      (fun r => (hΨ_u _ (hu_mem r)).1.stronglyMeasurable) fun y => ?_
    rw [Metric.continuous_iff]
    intro r₁ η hη
    set L : ℝ := 3 * C_χ * C_R + 1
    have hL_pos : 0 < L := by
      have : 0 ≤ 3 * C_χ * C_R := mul_nonneg (by linarith [hχ.1]) hCR_nn
      linarith
    refine ⟨η / L, div_pos hη hL_pos, fun r₂ hr₂ => ?_⟩
    rw [Real.dist_eq]
    have hlip := hΨ_lip _ _ (hu_mem r₂) (hu_mem r₁) y
    have hmax_le : |(max ((t : ℝ) - (r₂ : ℝ)) 0 + ε) - (max ((t : ℝ) - (r₁ : ℝ)) 0 + ε)| ≤
        dist r₂ r₁ := by
      rw [add_sub_add_right_eq_sub, NNReal.dist_eq]
      have h1 : |max ((t : ℝ) - (r₂ : ℝ)) 0 - max ((t : ℝ) - (r₁ : ℝ)) 0| ≤
          |((t : ℝ) - (r₂ : ℝ)) - ((t : ℝ) - (r₁ : ℝ))| := abs_max_sub_max_le_abs _ _ 0
      simpa [sub_sub_sub_cancel_left, abs_sub_comm] using h1
    calc |Ψ (max ((t : ℝ) - (r₂ : ℝ)) 0 + ε) y - Ψ (max ((t : ℝ) - (r₁ : ℝ)) 0 + ε) y|
        ≤ 3 * C_χ * C_R * dist r₂ r₁ :=
          hlip.trans (mul_le_mul_of_nonneg_left hmax_le (mul_nonneg (by linarith [hχ.1]) hCR_nn))
      _ ≤ L * dist r₂ r₁ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < L * (η / L) := mul_lt_mul_of_pos_left hr₂ hL_pos
      _ = η := mul_div_cancel₀ η hL_pos.ne'
  exact ⟨hΨ_sm, hΨ_u⟩


/-- `L¹` and `L^∞` bounds for the cutoff Bessel-dualized test kernel and its difference from the
target kernel at shifted parabolic time. -/
theorem detCutKernel_diff_bounds {T : ℝ≥0} {δ ε C_χ α_χ : ℝ}
    (hδ0 : 0 < δ) (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx : ℕ) {u₁ u₂ du : ℝ} (hu₁ : u₁ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε))
    (hu₂ : u₂ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (hdu : |u₁ - u₂| ≤ du) :
    let η : EuclideanSpace ℝ (Fin d) → ℝ :=
      if δ < 1 then besselDualityKernel (1 + δ) ⋆ cutTwoSubLap (χ r_idx) ψ u₁
      else fun y => cutPhi (χ r_idx) ψ u₁ y - Δ (cutPhi (χ r_idx) ψ u₁) y
    let Ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      if δ < 1 then besselDualityKernel (1 + δ) ⋆ (heatKernel u₂ ⋆ fun z => 2 * ψ z - Δ ψ z)
      else heatKernel u₂ ⋆ fun z => ψ z - Δ ψ z
    let I_G : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-α_χ * ‖z‖ ^ 2)
    let I_tail : ℝ := ∫ z : EuclideanSpace ℝ (Fin d),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
        (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z
    let C_R : ℝ := if δ < 1 then
      ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel (1 + δ) z| else 1
    Continuous η ∧
    (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖η y‖ₑ ∂volume ≤ ENNReal.ofReal (3 * C_χ * C_R * I_G)) ∧
    (∀ y : EuclideanSpace ℝ (Fin d), |η y| ≤ 3 * C_χ * C_R) ∧
    (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖η y - Ψ y‖ₑ ∂volume ≤
      ENNReal.ofReal (3 * C_χ * C_R * (du * I_G + I_tail))) ∧
    (∀ y : EuclideanSpace ℝ (Fin d), |η y - Ψ y| ≤ 6 * C_χ * C_R) := by
  intro η Ψ I_G I_tail C_R
  have hu₁0 : 0 < u₁ := (half_pos hε).trans_le hu₁.1
  have hu₂0 : 0 < u₂ := (half_pos hε).trans_le hu₂.1
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  have hG_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-α_χ * ‖z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hχ.2.1
  have htail_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
        (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z) volume :=
    hG_int.indicator Metric.isOpen_ball.measurableSet.compl
  have hdu_nn : 0 ≤ du := (abs_nonneg _).trans hdu
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hdiff_core (a : ℝ) (ha : |a| ≤ 2) :
      let g₁ := fun z : EuclideanSpace ℝ (Fin d) =>
        a * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z
      let g₂ := heatKernel u₂ ⋆ fun w => a * ψ w - Δ ψ w
      Continuous g₁ ∧ Integrable g₁ volume ∧
      (∀ z, |g₁ z| ≤ 3 * C_χ) ∧ (∫ z, |g₁ z| ≤ 3 * C_χ * I_G) ∧
      Integrable (fun z => g₁ z - g₂ z) volume ∧
      (∀ z, |g₁ z - g₂ z| ≤ 6 * C_χ) ∧
      (∫ z, |g₁ z - g₂ z| ≤ 3 * C_χ * (du * I_G + I_tail)) := by
    intro g₁ g₂
    have hK₂ := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu₂0
    have hφ_cd := (hχ.2.2.2 r_idx u₁ hu₁).1
    have hg₁_c : Continuous g₁ :=
      (continuous_const.mul hφ_cd.continuous).sub (hφ_cd.of_le (by simp)).continuous_laplacian
    have hg₂_c : Continuous g₂ :=
      (hcψ.mul_left.sub hcψ.laplacian).continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hK₂.locallyIntegrable ((continuous_const.mul hψ.continuous).sub hψ1.continuous)
    have hg₁_pt (z : EuclideanSpace ℝ (Fin d)) : |g₁ z| ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by
      have hpt := (hχ.2.2.2 r_idx u₁ hu₁).2.2.2.2.2.2.2 z
      have h1 : |cutPhi (χ r_idx) ψ u₁ z| ≤ C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := hpt.2.2.2.2.1
      have h2 : |Δ (cutPhi (χ r_idx) ψ u₁) z| ≤ C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := hpt.2.2.2.2.2.1
      calc |a * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z|
          ≤ |a| * |cutPhi (χ r_idx) ψ u₁ z| + |Δ (cutPhi (χ r_idx) ψ u₁) z| := by
            simpa only [abs_mul] using
              abs_sub (a * cutPhi (χ r_idx) ψ u₁ z) (Δ (cutPhi (χ r_idx) ψ u₁) z)
        _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) + C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by positivity)) h2
        _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
    have hg₁_inf (z : EuclideanSpace ℝ (Fin d)) : |g₁ z| ≤ 3 * C_χ :=
      (hg₁_pt z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    have hg₁_int : Integrable g₁ volume :=
      (hG_int.const_mul (3 * C_χ)).mono' hg₁_c.aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using hg₁_pt z)
    have hg₁_L1 : ∫ z, |g₁ z| ≤ 3 * C_χ * I_G := by
      calc ∫ z, |g₁ z| ≤ ∫ z, 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            integral_mono hg₁_int.abs (hG_int.const_mul _) hg₁_pt
        _ = 3 * C_χ * I_G := integral_const_mul _ _
    have hg₂_pt (z : EuclideanSpace ℝ (Fin d)) : |g₂ z| ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by
      dsimp only [g₂]; rw [heatConv_linear_comb_eq hu₂0 hψ hcψ z]
      have h1 := (hχ.2.2.2 0 u₂ hu₂).2.2.1 z
      have h2 := (hχ.2.2.2 0 u₂ hu₂).2.2.2.1 z
      calc |a * (heatKernel u₂ ⋆ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z|
          ≤ |a| * |(heatKernel u₂ ⋆ ψ) z| + |(heatKernel u₂ ⋆ Δ ψ) z| := by
            simpa only [abs_mul] using
              abs_sub (a * (heatKernel u₂ ⋆ ψ) z) ((heatKernel u₂ ⋆ Δ ψ) z)
        _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) + C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by positivity)) h2
        _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
    have hg₂_inf (z : EuclideanSpace ℝ (Fin d)) : |g₂ z| ≤ 3 * C_χ :=
      (hg₂_pt z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    have hg₂_int : Integrable g₂ volume :=
      (hG_int.const_mul (3 * C_χ)).mono' hg₂_c.aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using hg₂_pt z)
    have hdiff_pt (z : EuclideanSpace ℝ (Fin d)) :
        |g₁ z - g₂ z| ≤ 3 * C_χ * du * Real.exp (-α_χ * ‖z‖ ^ 2) +
          3 * C_χ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
            (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z := by
      dsimp only [g₁, g₂]; rw [heatConv_linear_comb_eq hu₂0 hψ hcψ z]
      have hφ_eq : cutPhi (χ r_idx) ψ u₁ = fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y :=
        funext fun y => cutPhi_def ..
      rw [hφ_eq]
      have hrew : a * (χ r_idx z * (heatKernel u₁ ⋆ ψ) z) -
            Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z -
            (a * (heatKernel u₂ ⋆ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z) =
          (a * (χ r_idx z * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ ψ) z) -
            (Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z - (heatKernel u₁ ⋆ Δ ψ) z)) +
          (a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z) -
            ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)) := by ring
      rw [hrew]
      have htail := hχ.2.2.2 r_idx u₁ hu₁
      have ht1 := htail.2.2.2.2.2.1 z
      have ht2 := htail.2.2.2.2.2.2.1 z
      have hpart1 : |a * (χ r_idx z * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ ψ) z) -
            (Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z - (heatKernel u₁ ⋆ Δ ψ) z)| ≤
          3 * C_χ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
            (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z := by
        by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ
        · simp only [Set.indicator_of_mem hz] at ht1 ht2 ⊢
          calc |a * (χ r_idx z * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ ψ) z) -
                  (Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z - (heatKernel u₁ ⋆ Δ ψ) z)|
              ≤ |a| * |χ r_idx z * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ ψ) z| +
                  |Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z - (heatKernel u₁ ⋆ Δ ψ) z| := by
                simpa only [abs_mul] using abs_sub
                  (a * (χ r_idx z * (heatKernel u₁ ⋆ ψ) z - (heatKernel u₁ ⋆ ψ) z))
                  (Δ (fun y => χ r_idx y * (heatKernel u₁ ⋆ ψ) y) z - (heatKernel u₁ ⋆ Δ ψ) z)
            _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) + C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
                add_le_add (mul_le_mul ha ht1 (abs_nonneg _) (by positivity)) ht2
            _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
        · simp only [Set.indicator_of_notMem hz, mul_zero] at ht1 ht2 ⊢
          rw [abs_nonpos_iff.mp ht1, abs_nonpos_iff.mp ht2]; simp
      have hpart2 : |a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z) -
            ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)| ≤
          3 * C_χ * du * Real.exp (-α_χ * ‖z‖ ^ 2) := by
        have hl1 := (hχ.abs_heatConv_sub_le hψ hcψ (half_pos hε) hu₁ hu₂ z).trans
          (mul_le_mul_of_nonneg_left hdu (mul_nonneg hχ.1.le (Real.exp_pos _).le))
        have hl2 := (hχ.abs_heatConv_lap_sub_le hψ hcψ (half_pos hε) hu₁ hu₂ z).trans
          (mul_le_mul_of_nonneg_left hdu (mul_nonneg hχ.1.le (Real.exp_pos _).le))
        calc |a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z) -
                ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)|
            ≤ |a| * |(heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z| +
                |(heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z| := by
              simpa only [abs_mul] using abs_sub
                (a * ((heatKernel u₁ ⋆ ψ) z - (heatKernel u₂ ⋆ ψ) z))
                ((heatKernel u₁ ⋆ Δ ψ) z - (heatKernel u₂ ⋆ Δ ψ) z)
          _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * du) +
                C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * du :=
              add_le_add (mul_le_mul ha hl1 (abs_nonneg _) (by positivity)) hl2
          _ = 3 * C_χ * du * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hdiff_L1 : ∫ z, |g₁ z - g₂ z| ≤ 3 * C_χ * (du * I_G + I_tail) := by
      calc ∫ z, |g₁ z - g₂ z|
          ≤ ∫ z, (3 * C_χ * du * Real.exp (-α_χ * ‖z‖ ^ 2) +
              3 * C_χ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
                (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z) :=
            integral_mono (hg₁_int.sub hg₂_int).abs
              ((hG_int.const_mul _).add (htail_int.const_mul _)) hdiff_pt
        _ = 3 * C_χ * (du * I_G + I_tail) := by
            rw [integral_add (hG_int.const_mul _) (htail_int.const_mul _),
              integral_const_mul, integral_const_mul]
            dsimp only [I_G, I_tail]; ring
    exact ⟨hg₁_c, hg₁_int, hg₁_inf, hg₁_L1, hg₁_int.sub hg₂_int,
      fun z => (abs_sub _ _).trans (by linarith [hg₁_inf z, hg₂_inf z]), hdiff_L1⟩
  by_cases hδlt : δ < 1
  · simp only [η, Ψ, C_R, ite_eq_left hδlt]
    have hR := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d))
      (by linarith : 0 < 1 + δ) (by linarith : 1 + δ < 2)
    have hR_abs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        |besselDualityKernel (1 + δ) z|) volume := by simpa [Real.norm_eq_abs] using hR.norm
    have hIR_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel (1 + δ) z| :=
      integral_nonneg fun _ => abs_nonneg _
    have hc := hdiff_core 2 (by norm_num)
    have hg1_eq : cutTwoSubLap (χ r_idx) ψ u₁ =
        fun z => 2 * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z :=
      funext fun z => cutTwoSubLap_def ..
    rw [hg1_eq]
    have hη_b := besselDualityKernel_conv_bounds_of_lt_two (by linarith : 0 < 1 + δ)
      (by linarith : 1 + δ < 2) hc.2.1 hc.2.2.1
    have hdiff_b := besselDualityKernel_conv_bounds_of_lt_two (by linarith : 0 < 1 + δ)
      (by linarith : 1 + δ < 2) hc.2.2.2.2.1 hc.2.2.2.2.2.1
    have hsub_eq (y : EuclideanSpace ℝ (Fin d)) :
        (besselDualityKernel (1 + δ) ⋆
            (fun z => 2 * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z)) y -
          (besselDualityKernel (1 + δ) ⋆ (heatKernel u₂ ⋆ fun z => 2 * ψ z - Δ ψ z)) y =
        (besselDualityKernel (1 + δ) ⋆ fun z =>
          (2 * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z) -
            (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) z) y := by
      have hi1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          besselDualityKernel (1 + δ) z *
            (2 * cutPhi (χ r_idx) ψ u₁ (y - z) - Δ (cutPhi (χ r_idx) ψ u₁) (y - z))) volume :=
        (hR_abs.const_mul (3 * C_χ)).mono'
          (hR.aestronglyMeasurable.mul
            (hc.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (3 * C_χ)]
            exact mul_le_mul_of_nonneg_left (hc.2.2.1 _) (abs_nonneg _))
      have hK₂ := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu₂0
      have hg₂_c : Continuous (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) :=
        (hcψ.mul_left.sub hcψ.laplacian).continuous_convolution_right
          (ContinuousLinearMap.lsmul ℝ ℝ) hK₂.locallyIntegrable
          ((continuous_const.mul hψ.continuous).sub hψ1.continuous)
      have hg₂_bd (z : EuclideanSpace ℝ (Fin d)) :
          |(heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) z| ≤ 3 * C_χ := by
        rw [heatConv_linear_comb_eq hu₂0 hψ hcψ z]
        have h1 := (hχ.2.2.2 0 u₂ hu₂).2.2.1 z
        have h2 := (hχ.2.2.2 0 u₂ hu₂).2.2.2.1 z
        have hexp : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])
        have htri := abs_sub (2 * (heatKernel u₂ ⋆ ψ) z) ((heatKernel u₂ ⋆ Δ ψ) z)
        rw [abs_mul, abs_two] at htri; nlinarith [hχ.1]
      have hi2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          besselDualityKernel (1 + δ) z *
            (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z)) volume :=
        (hR_abs.const_mul (3 * C_χ)).mono'
          (hR.aestronglyMeasurable.mul
            (hg₂_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (3 * C_χ)]
            exact mul_le_mul_of_nonneg_left (hg₂_bd _) (abs_nonneg _))
      have he1 : (besselDualityKernel (1 + δ) ⋆
            (fun z => 2 * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z)) y =
          ∫ z, besselDualityKernel (1 + δ) z *
            (2 * cutPhi (χ r_idx) ψ u₁ (y - z) - Δ (cutPhi (χ r_idx) ψ u₁) (y - z)) := by
        rw [convolution_def]; rfl
      have he2 : (besselDualityKernel (1 + δ) ⋆ (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w)) y =
          ∫ z, besselDualityKernel (1 + δ) z *
            (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) := by rw [convolution_def]; rfl
      have he3 : (besselDualityKernel (1 + δ) ⋆ fun z =>
            (2 * cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z) -
              (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) z) y =
          ∫ z, besselDualityKernel (1 + δ) z *
            ((2 * cutPhi (χ r_idx) ψ u₁ (y - z) - Δ (cutPhi (χ r_idx) ψ u₁) (y - z)) -
              (heatKernel u₂ ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z)) := by rw [convolution_def]; rfl
      rw [he1, he2, he3, ← integral_sub hi1 hi2]
      exact integral_congr_ae (.of_forall fun z => by ring)
    refine ⟨continuous_convolution_of_integrable_of_bdd_continuous hR hc.1 _ hc.2.2.1,
      hη_b.2.1.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hc.2.2.2.1 hIR_nn).trans_eq (by ring))),
      fun y => (hη_b.2.2 y).trans_eq (by ring), ?_, ?_⟩
    · simp_rw [hsub_eq]
      exact hdiff_b.2.1.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hc.2.2.2.2.2.2 hIR_nn).trans_eq (by ring)))
    · intro y; rw [hsub_eq y]; exact (hdiff_b.2.2 y).trans_eq (by ring)
  · simp only [η, Ψ, C_R, ite_eq_right hδlt, mul_one]
    have hc := hdiff_core 1 (by norm_num)
    simp only [one_mul] at hc
    refine ⟨hc.1, ?_, hc.2.2.1, ?_, hc.2.2.2.2.2.1⟩
    · have habs : Integrable (fun z =>
          |cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z|) volume := by
        simpa [Real.norm_eq_abs] using hc.2.1.norm
      calc ∫⁻ y, ‖cutPhi (χ r_idx) ψ u₁ y - Δ (cutPhi (χ r_idx) ψ u₁) y‖ₑ ∂volume
          = ENNReal.ofReal (∫ z, |cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z|) := by
            rw [ofReal_integral_eq_lintegral_ofReal habs (.of_forall fun _ => abs_nonneg _)]
            exact lintegral_congr fun z => Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (3 * C_χ * I_G) := ENNReal.ofReal_le_ofReal hc.2.2.2.1
    · have habs : Integrable (fun z =>
          |(cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z) -
            (heatKernel u₂ ⋆ fun w => ψ w - Δ ψ w) z|) volume := by
        simpa [Real.norm_eq_abs] using hc.2.2.2.2.1.norm
      calc ∫⁻ y, ‖(cutPhi (χ r_idx) ψ u₁ y - Δ (cutPhi (χ r_idx) ψ u₁) y) -
              (heatKernel u₂ ⋆ fun w => ψ w - Δ ψ w) y‖ₑ ∂volume
          = ENNReal.ofReal (∫ z,
              |(cutPhi (χ r_idx) ψ u₁ z - Δ (cutPhi (χ r_idx) ψ u₁) z) -
                (heatKernel u₂ ⋆ fun w => ψ w - Δ ψ w) z|) := by
            rw [ofReal_integral_eq_lintegral_ofReal habs (.of_forall fun _ => abs_nonneg _)]
            exact lintegral_congr fun z => Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (3 * C_χ * (du * I_G + I_tail)) :=
            ENNReal.ofReal_le_ofReal hc.2.2.2.2.2.2


end DetTimeKernel

end ProbabilityTheory
