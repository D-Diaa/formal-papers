module

public import PaperLib.Analysis.FractionalSobolev.RestrictedDirichlet

import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Bi-Lipschitz Pullback Isomorphisms on `RealFracSobolev` and `supportedInClosureSubmodule`

For a finite-dimensional real inner product space `E`, fractional order `0 < s < 1`, and a
Lipschitz / bi-Lipschitz map `T : E → E` with constant Jacobian pushforward
`Measure.map T volume = ENNReal.ofReal J • volume`, this module constructs the continuous linear
pullback `u ↦ u ∘ T` on `RealFracSobolev E s`, proves its exact `L²` norm scaling, establishes
continuous linear equivalences on `RealFracSobolev E s` and between restricted form domains
`supportedInClosureSubmodule E s Ω₂ ≃L[ℝ] supportedInClosureSubmodule E s Ω₁`, and constructs
the `L²`-isometric normalized complexified pullback `pullbackLipschitzComplexScaled` on
`ComplexRestrictedFracSpace`.

## Main declarations

* `TauCeti.RealFracSobolev.pullbackLipschitz`,
  `TauCeti.RealFracSobolev.pullbackLipschitz_toLp_ae`,
  `TauCeti.RealFracSobolev.norm_sq_pullbackLipschitz_toLp`,
  `TauCeti.RealFracSobolev.pullbackLipschitz_mem_supportedInClosureSubmodule`
* `TauCeti.RealFracSobolev.compBiLipschitzEquiv`,
  `TauCeti.RealFracSobolev.compBiLipschitzRestrictedEquiv`
* `TauCeti.RealFracSobolev.pullbackLipschitzComplexScaled`,
  `TauCeti.RealFracSobolev.norm_restrictedFracToL2CLM_pullbackLipschitzComplexScaled`,
  `TauCeti.RealFracSobolev.restrictedFracForm_pullbackLipschitzComplexScaled_self_re`
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter _root_.MeasureTheory Metric Set TopologicalSpace

/-! ### Part 4: Bi-Lipschitz Pullback Isomorphisms on `RealFracSobolev` and `H̃^s(Ω)` -/

section BiLipschitzPullbacks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gagliardoLIntegral_eq_prod_lintegral [Nontrivial E] (s : ℝ)
    (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s v =
      ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ‖v p.1 - v p.2‖ₑ ^ 2 ∂(volume.prod volume) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hmeas_v : AEMeasurable v volume := (Lp.aestronglyMeasurable v).aemeasurable
  have hmeas_prod : AEMeasurable
      (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmeas_v.comp_fst.sub hmeas_v.comp_snd).eNorm).pow_const 2)
  have hmeas_shear : AEMeasurable
      (Function.uncurry fun h x : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    (measurable_fst.eNorm.pow_const (-α)).aemeasurable.mul
      ((((hmeas_v.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_swap _ _)).sub
        hmeas_v.comp_snd).eNorm).pow_const 2)
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  calc gagliardoLIntegral s v
      = ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 := by
          rw [gagliardoLIntegral_def]
          refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
          dsimp only; rw [← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
    _ = ∫⁻ x : E, ∫⁻ h : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 :=
          lintegral_lintegral_swap hmeas_shear
    _ = ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (-α) * ‖v x - v y‖ₑ ^ 2 := by
          refine lintegral_congr fun x ↦ ?_
          rw [← lintegral_sub_right_eq_self (μ := (volume : Measure E))
            (fun h : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2) x]
          refine lintegral_congr fun y ↦ ?_
          rw [add_sub_cancel,
            show ‖y - x‖ₑ = ‖x - y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev],
            show ‖v y - v x‖ₑ = ‖v x - v y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]]
    _ = ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2 ∂(volume.prod volume) :=
          (lintegral_prod _ hmeas_prod).symm

private theorem quasiMeasurePreserving_of_map_smul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    {c : ℝ≥0∞} (_hc : c ≠ ∞) (hmap : Measure.map f μ = c • ν) :
    QuasiMeasurePreserving f μ ν :=
  ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
    have := congrArg (fun m : Measure β ↦ m s) hmap
    simp only [Measure.map_apply hf hs, smul_apply, smul_eq_mul, hνs, mul_zero] at this
    rwa [Measure.map_apply hf hs]⟩

private theorem memLp_two_comp_jacobian {T : E → E} (hT_meas : Measurable T) (J : ℝ)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (f : Lp ℝ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ f (T x)) 2 volume := by
  have hsmul : MemLp f 2 (ENNReal.ofReal J • (volume : Measure E)) :=
    (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  rw [← hT_map] at hsmul
  exact hsmul.comp_of_map hT_meas.aemeasurable

private theorem norm_sq_toLp_comp_jacobian {T : E → E} (hT_meas : Measurable T) {J : ℝ}
    (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖(memLp_two_comp_jacobian hT_meas J hT_map f).toLp _‖ ^ 2 = J * ‖f‖ ^ 2 := by
  set hmem := memLp_two_comp_jacobian hT_meas J hT_map f
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : (∫ x : E, ⟪hmem.toLp _ x, hmem.toLp _ x⟫_ℝ) = ∫ x : E, (f (T x)) ^ 2 := by
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; simp [sq]
  have h2 : (∫ y : E, ⟪f y, f y⟫_ℝ) = ∫ y : E, (f y) ^ 2 :=
    integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
  rw [h1, h2]
  have hf_meas : AEStronglyMeasurable (fun y : E ↦ (f y) ^ 2)
      (Measure.map T (volume : Measure E)) := by
    rw [hT_map]
    exact ((Lp.aestronglyMeasurable f).pow 2).mono_ac
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  rw [← integral_map hT_meas.aemeasurable hf_meas, hT_map, integral_smul_measure,
    ENNReal.toReal_ofReal hJ_nn, smul_eq_mul]

private theorem ennreal_le_of_mul_le_mul_left' {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

/-- Key Gagliardo pullback estimate: if `LipschitzWith L T` (`‖T x - T y‖ ≤ L * ‖x - y‖`), then
`‖x - y‖^{-α} ≤ L^α ‖T x - T y‖^{-α}` (`α = dim E + 2s ≥ 0`) whenever `T x ≠ T y` (and when
`T x = T y`, `f(T x) - f(T y) = 0` so the Gagliardo integrand vanishes automatically without even
needing injectivity!). -/
private theorem gagliardoLIntegral_comp_lipschitz_le [Nontrivial E] {s : ℝ}
    {T : E → E} {L : ℝ≥0} (hT_lip : LipschitzWith L T) (hL_pos : 0 < (L : ℝ))
    {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (f : Lp ℝ 2 (volume : Measure E))
    (hα_nn : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s) :
    gagliardoLIntegral s
      ((memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map f).toLp _) ≤
      ENNReal.ofReal (J ^ 2 * (L : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        gagliardoLIntegral s f := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hT_meas : Measurable T := hT_lip.continuous.measurable
  set hmem := memLp_two_comp_jacobian hT_meas J hT_map f
  set g := hmem.toLp _
  have hg_ae : g =ᵐ[volume] fun x : E ↦ f (T x) := hmem.coeFn_toLp
  have hg_prod : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume),
      g p.1 = f (T p.1) ∧ g p.2 = f (T p.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hg_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hg_ae)
  have hdiag_null : ((volume : Measure E).prod volume) {p : E × E | p.1 = p.2} = 0 := by
    have hmeas_diag : MeasurableSet {p : E × E | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hmeas_diag]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_diag) |>.mpr
      (.of_forall fun x ↦ ?_)
    change (volume : Measure E) (Prod.mk x ⁻¹' {p : E × E | p.1 = p.2}) = 0
    have hpre : Prod.mk x ⁻¹' {p : E × E | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre, measure_singleton]
  have hne_ae : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]; simpa only [not_not] using hdiag_null
  have hpt : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume),
      ‖p.1 - p.2‖ₑ ^ (-α) * ‖g p.1 - g p.2‖ₑ ^ 2 ≤
        ENNReal.ofReal ((L : ℝ) ^ α) *
          (‖T p.1 - T p.2‖ₑ ^ (-α) * ‖f (T p.1) - f (T p.2)‖ₑ ^ 2) := by
    filter_upwards [hg_prod, hne_ae] with p ⟨hp1, hp2⟩ hne
    rw [hp1, hp2]
    by_cases hTeq : T p.1 = T p.2
    · simp [hTeq]
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hd1 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hd2 : 0 < ‖T p.1 - T p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hTeq)
      have hlip : ‖T p.1 - T p.2‖ ≤ (L : ℝ) * ‖p.1 - p.2‖ := by
        have := hT_lip.dist_le_mul p.1 p.2
        rwa [dist_eq_norm, dist_eq_norm] at this
      have hrpow : ‖T p.1 - T p.2‖ ^ α ≤ (L : ℝ) ^ α * ‖p.1 - p.2‖ ^ α :=
        (Real.rpow_le_rpow hd2.le hlip hα_nn).trans_eq (Real.mul_rpow hL_pos.le hd1.le)
      have hinv_le : ‖p.1 - p.2‖ ^ (-α) ≤ (L : ℝ) ^ α * ‖T p.1 - T p.2‖ ^ (-α) := by
        rw [Real.rpow_neg hd1.le, Real.rpow_neg hd2.le, inv_le_iff_one_le_mul₀
          (Real.rpow_pos_of_pos hd1 α)]
        calc (1 : ℝ) = (‖T p.1 - T p.2‖ ^ α)⁻¹ * ‖T p.1 - T p.2‖ ^ α :=
              (inv_mul_cancel₀ (Real.rpow_pos_of_pos hd2 α).ne').symm
          _ ≤ (‖T p.1 - T p.2‖ ^ α)⁻¹ * ((L : ℝ) ^ α * ‖p.1 - p.2‖ ^ α) :=
              mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr (Real.rpow_pos_of_pos hd2 α).le)
          _ = (L : ℝ) ^ α * (‖T p.1 - T p.2‖ ^ α)⁻¹ * ‖p.1 - p.2‖ ^ α := by ring
      have he1 : ‖p.1 - p.2‖ₑ ^ (-α) = ENNReal.ofReal (‖p.1 - p.2‖ ^ (-α)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd1]
      have he2 : ‖T p.1 - T p.2‖ₑ ^ (-α) = ENNReal.ofReal (‖T p.1 - T p.2‖ ^ (-α)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd2]
      rw [he1, he2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le α)]
      exact ENNReal.ofReal_le_ofReal hinv_le
  let F_ker : E × E → ℝ≥0∞ :=
    fun q ↦ ‖q.1 - q.2‖ₑ ^ (-α) * ‖f q.1 - f q.2‖ₑ ^ 2
  have hmap_prod : Measure.map (Prod.map T T) ((volume : Measure E).prod volume) =
      ENNReal.ofReal (J ^ 2) • ((volume : Measure E).prod volume) := by
    have : SFinite (ENNReal.ofReal J • (volume : Measure E)) := inferInstance
    rw [← Measure.map_prod_map _ _ hT_meas hT_meas, hT_map,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hJ_nn, ← sq]
  have hF_aemeas : AEMeasurable F_ker
      (Measure.map (Prod.map T T) ((volume : Measure E).prod volume)) := by
    rw [hmap_prod]
    have hmeas_f : AEMeasurable f volume := (Lp.aestronglyMeasurable f).aemeasurable
    exact (((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmeas_f.comp_fst.sub hmeas_f.comp_snd).eNorm).pow_const 2)).mono_ac
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  calc gagliardoLIntegral s g
      = ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) * ‖g p.1 - g p.2‖ₑ ^ 2 ∂(volume.prod volume) :=
          gagliardoLIntegral_eq_prod_lintegral s g
    _ ≤ ∫⁻ p : E × E, ENNReal.ofReal ((L : ℝ) ^ α) * F_ker (Prod.map T T p)
          ∂(volume.prod volume) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((L : ℝ) ^ α) *
          ∫⁻ p : E × E, F_ker (Prod.map T T p) ∂(volume.prod volume) :=
          lintegral_const_mul'' _ (hF_aemeas.comp_measurable (hT_meas.prodMap hT_meas))
    _ = ENNReal.ofReal ((L : ℝ) ^ α) *
          ∫⁻ q : E × E, F_ker q ∂(Measure.map (Prod.map T T) (volume.prod volume)) := by
          rw [lintegral_map' hF_aemeas (hT_meas.prodMap hT_meas).aemeasurable]
    _ = ENNReal.ofReal (J ^ 2 * (L : ℝ) ^ α) * gagliardoLIntegral s f := by
          rw [hmap_prod, lintegral_smul_measure, smul_eq_mul,
            ← gagliardoLIntegral_eq_prod_lintegral s f, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le α), mul_comm ((L : ℝ) ^ α)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem lipschitzWith_max_one {T : E → E} {L : ℝ≥0} (h : LipschitzWith L T) :
    LipschitzWith (max L 1) T :=
  h.weaken (le_max_left L 1)

private theorem memSobolev_comp_biLipschitz {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {T : E → E} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp
          ((memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).toLp _))) := by
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set g := (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).toLp _
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp g)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ; simp [Subsingleton.elim ξ 0, Real.zero_rpow hs₀.ne']
    rw [hzero]; exact MemLp.zero
  · let L' : ℝ≥0 := max L 1
    have hL'_pos : 0 < (L' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    have hT_lip' : LipschitzWith L' T := lipschitzWith_max_one hT_lip
    have hα_nn : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
    have hgag := gagliardoLIntegral_comp_lipschitz_le hT_lip' hL'_pos hJ_nn hT_map
      u.toLp hα_nn
    have hg_eq :
        (memLp_two_comp_jacobian hT_lip'.continuous.measurable J hT_map u.toLp).toLp _ = g := rfl
    rw [hg_eq, gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ g,
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u,
      ← mul_assoc, mul_comm _ (gagliardoConst E s), mul_assoc] at hgag
    have hle_four := ennreal_le_of_mul_le_mul_left' (gagliardoConst_pos (E := E) s).ne'
      (gagliardoConst_ne_top hs₀ hs₁) hgag
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle_four.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne

/-- Continuous real-linear pullback `u ↦ u ∘ T` on `RealFracSobolev E s` (`0 < s < 1`) along a
Lipschitz map `T : E → E` with constant Jacobian pushforward
`Measure.map T volume = ENNReal.ofReal J • volume`. -/
def pullbackLipschitz {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {T : E → E} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E)) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s := by
  let L' : ℝ≥0 := max L 1
  have hL'_pos : 0 < (L' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hT_lip' : LipschitzWith L' T := lipschitzWith_max_one hT_lip
  let C_sq : ℝ := J ^ 2 * (L' : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 2 * s) + J + 1
  let toFun : RealFracSobolev E s → RealFracSobolev E s := fun u ↦
    ⟨(memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).toLp _,
      memSobolev_comp_biLipschitz hs₀ hs₁ hT_lip hJ_nn hT_map u⟩
  refine LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ toLp_injective <| Lp.ext <| by
        have hqmp := quasiMeasurePreserving_of_map_smul hT_lip.continuous.measurable
          ENNReal.ofReal_ne_top hT_map
        change (toFun (u + v)).toLp =ᵐ[volume] (toFun u + toFun v).toLp
        rw [toLp_add]
        filter_upwards [
          (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map (u + v).toLp).coeFn_toLp,
          Lp.coeFn_add (toFun u).toLp (toFun v).toLp,
          (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).coeFn_toLp,
          (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map v.toLp).coeFn_toLp,
          QuasiMeasurePreserving.ae hqmp (Lp.coeFn_add u.toLp v.toLp)]
          with x h1 h2 h3 h4 h5
        rw [h2, Pi.add_apply, h1, h3, h4, toLp_add, h5, Pi.add_apply]
      map_smul' := fun c u ↦ toLp_injective <| Lp.ext <| by
        have hqmp := quasiMeasurePreserving_of_map_smul hT_lip.continuous.measurable
          ENNReal.ofReal_ne_top hT_map
        rw [RingHom.id_apply]
        change (toFun (c • u)).toLp =ᵐ[volume] (c • toFun u).toLp
        rw [toLp_smul]
        filter_upwards [
          (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map (c • u).toLp).coeFn_toLp,
          Lp.coeFn_smul c (toFun u).toLp,
          (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).coeFn_toLp,
          QuasiMeasurePreserving.ae hqmp (Lp.coeFn_smul c u.toLp)]
          with x h1 h2 h3 h4
        rw [h2, Pi.smul_apply, h1, h3, toLp_smul, h4, Pi.smul_apply] }
    (Real.sqrt C_sq)
    (fun u ↦ by
      set v : RealFracSobolev E s := toFun u
      change ‖v‖ ≤ Real.sqrt C_sq * ‖u‖
      have hv_toLp : ‖v.toLp‖ ^ 2 = J * ‖u.toLp‖ ^ 2 :=
        norm_sq_toLp_comp_jacobian hT_lip.continuous.measurable hJ_nn hT_map u.toLp
      have hv_semi : v.fracSeminormSq ≤
          (J ^ 2 * (L' : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * u.fracSeminormSq := by
        rcases subsingleton_or_nontrivial E with hsub | hnt
        · have hzero : ∀ w : RealFracSobolev E s, w.fracSeminormSq = 0 := fun w ↦ by
            rw [fracSeminormSq_eq_integral hs₀.le]
            refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
            simp [Subsingleton.elim ξ 0, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
          rw [hzero, hzero, mul_zero]
        · have hα_nn : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
          have hgag := gagliardoLIntegral_comp_lipschitz_le hT_lip' hL'_pos hJ_nn hT_map
            u.toLp hα_nn
          have hv_eq :
              (memLp_two_comp_jacobian hT_lip'.continuous.measurable J hT_map u.toLp).toLp _ =
                v.toLp := rfl
          rw [hv_eq, gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ v,
            gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u,
            ← mul_assoc, mul_comm _ (gagliardoConst E s), mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)] at hgag
          exact (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg (by positivity) u.fracSeminormSq_nonneg)).mp <|
            ennreal_le_of_mul_le_mul_left' (gagliardoConst_pos (E := E) s).ne'
              (gagliardoConst_ne_top hs₀ hs₁) hgag
      have hC_nn : 0 ≤ C_sq := by dsimp [C_sq]; positivity
      refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hC_nn, v.norm_sq_eq, u.norm_sq_eq, hv_toLp]
      have h1 : 0 ≤ J ^ 2 * (L' : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by positivity
      dsimp [C_sq]
      nlinarith [u.fracSeminormSq_nonneg, sq_nonneg ‖u.toLp‖])

/-- Almost-everywhere evaluation of `(pullbackLipschitz ... u).toLp`. -/
theorem pullbackLipschitz_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {T : E → E} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (u : RealFracSobolev E s) :
    (pullbackLipschitz hs₀ hs₁ hT_lip hJ_nn hT_map u).toLp =ᵐ[volume] fun x : E ↦ u.toLp (T x) :=
  (memLp_two_comp_jacobian hT_lip.continuous.measurable J hT_map u.toLp).coeFn_toLp

/-- Exact `L²` norm scaling of `pullbackLipschitz`:
`‖(pullbackLipschitz ... u).toLp‖ ^ 2 = J * ‖u.toLp‖ ^ 2`. -/
@[simp]
theorem norm_sq_pullbackLipschitz_toLp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {T : E → E} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    (u : RealFracSobolev E s) :
    ‖(pullbackLipschitz hs₀ hs₁ hT_lip hJ_nn hT_map u).toLp‖ ^ 2 = J * ‖u.toLp‖ ^ 2 :=
  norm_sq_toLp_comp_jacobian hT_lip.continuous.measurable hJ_nn hT_map u.toLp

/-- Support preservation under `pullbackLipschitz`: if `T ⁻¹' closure Ω₂ ⊆ closure Ω₁`, then
`u ∈ supportedInClosureSubmodule E s Ω₂` implies
`pullbackLipschitz ... u ∈ supportedInClosureSubmodule E s Ω₁`. -/
theorem pullbackLipschitz_mem_supportedInClosureSubmodule {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {T : E → E} {L : ℝ≥0} (hT_lip : LipschitzWith L T) {J : ℝ} (hJ_nn : 0 ≤ J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    {Ω₁ Ω₂ : Set E} (hT_pre : T ⁻¹' closure Ω₂ ⊆ closure Ω₁)
    {u : RealFracSobolev E s} (hu : u ∈ supportedInClosureSubmodule E s Ω₂) :
    pullbackLipschitz hs₀ hs₁ hT_lip hJ_nn hT_map u ∈ supportedInClosureSubmodule E s Ω₁ := by
  have hqmp := quasiMeasurePreserving_of_map_smul hT_lip.continuous.measurable
    ENNReal.ofReal_ne_top hT_map
  rw [mem_supportedInClosureSubmodule_iff]
  have hsupp_ae : ∀ᵐ x ∂volume, T x ∉ closure Ω₂ → u.toLp (T x) = 0 :=
    QuasiMeasurePreserving.ae hqmp (mem_supportedInClosureSubmodule_iff.mp hu)
  filter_upwards [pullbackLipschitz_toLp_ae hs₀ hs₁ hT_lip hJ_nn hT_map u, hsupp_ae]
    with x hx hsupp hx_not
  rw [hx]; exact hsupp fun hTx ↦ hx_not (hT_pre hTx)

/-- **Bi-Lipschitz continuous linear equivalence on `RealFracSobolev E s`**: a bi-Lipschitz
bijection `T : E ≃ E` with constant Jacobian pushforwards on `T` and `T.symm` induces a continuous
real-linear isomorphism `RealFracSobolev E s ≃L[ℝ] RealFracSobolev E s`. -/
def compBiLipschitzEquiv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (T : E ≃ E)
    {L₁ L₂ : ℝ≥0} (hT_lip : LipschitzWith L₁ T) (hTsym_lip : LipschitzWith L₂ T.symm)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (hT_map : Measure.map T volume = ENNReal.ofReal J₁ • (volume : Measure E))
    (hTsym_map : Measure.map T.symm volume = ENNReal.ofReal J₂ • (volume : Measure E)) :
    RealFracSobolev E s ≃L[ℝ] RealFracSobolev E s :=
  ContinuousLinearEquiv.equivOfInverse
    (pullbackLipschitz hs₀ hs₁ hT_lip hJ₁ hT_map)
    (pullbackLipschitz hs₀ hs₁ hTsym_lip hJ₂ hTsym_map)
    (fun u ↦ toLp_injective <| Lp.ext <| by
      have hqmp := quasiMeasurePreserving_of_map_smul hTsym_lip.continuous.measurable
        ENNReal.ofReal_ne_top hTsym_map
      have h2_ae : ∀ᵐ x ∂volume,
          (pullbackLipschitz hs₀ hs₁ hT_lip hJ₁ hT_map u).toLp (T.symm x) =
            u.toLp (T (T.symm x)) :=
        QuasiMeasurePreserving.ae hqmp (pullbackLipschitz_toLp_ae hs₀ hs₁ hT_lip hJ₁ hT_map u)
      filter_upwards [pullbackLipschitz_toLp_ae hs₀ hs₁ hTsym_lip hJ₂ hTsym_map
        (pullbackLipschitz hs₀ hs₁ hT_lip hJ₁ hT_map u), h2_ae] with x h1 h2
      rw [h1, h2, T.apply_symm_apply])
    (fun u ↦ toLp_injective <| Lp.ext <| by
      have hqmp := quasiMeasurePreserving_of_map_smul hT_lip.continuous.measurable
        ENNReal.ofReal_ne_top hT_map
      have h2_ae : ∀ᵐ x ∂volume,
          (pullbackLipschitz hs₀ hs₁ hTsym_lip hJ₂ hTsym_map u).toLp (T x) =
            u.toLp (T.symm (T x)) :=
        QuasiMeasurePreserving.ae hqmp (pullbackLipschitz_toLp_ae hs₀ hs₁ hTsym_lip hJ₂ hTsym_map u)
      filter_upwards [pullbackLipschitz_toLp_ae hs₀ hs₁ hT_lip hJ₁ hT_map
        (pullbackLipschitz hs₀ hs₁ hTsym_lip hJ₂ hTsym_map u), h2_ae] with x h1 h2
      rw [h1, h2, T.symm_apply_apply])

/-- **Bi-Lipschitz continuous linear equivalence between restricted form domains
`supportedInClosureSubmodule E s Ω₂ ≃L[ℝ] supportedInClosureSubmodule E s Ω₁`** (Lemma 1 of
Bakharev--Matveenko, `lem-Hs-iso`). -/
def compBiLipschitzRestrictedEquiv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (T : E ≃ₜ E)
    {L₁ L₂ : ℝ≥0} (hT_lip : LipschitzWith L₁ T) (hTsym_lip : LipschitzWith L₂ T.symm)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (hT_map : Measure.map T volume = ENNReal.ofReal J₁ • (volume : Measure E))
    (hTsym_map : Measure.map T.symm volume = ENNReal.ofReal J₂ • (volume : Measure E))
    {Ω₁ Ω₂ : Set E} (hT_pre : T ⁻¹' Ω₂ = Ω₁) :
    supportedInClosureSubmodule E s Ω₂ ≃L[ℝ] supportedInClosureSubmodule E s Ω₁ := by
  have hcl₁ : T ⁻¹' closure Ω₂ ⊆ closure Ω₁ := by
    have heq := T.preimage_closure Ω₂; rw [heq, hT_pre]
  have hcl₂ : T.symm ⁻¹' closure Ω₁ ⊆ closure Ω₂ := by
    have heq := T.symm.preimage_closure Ω₁; rw [heq, ← hT_pre, preimage_preimage]; simp
  let F₁ : supportedInClosureSubmodule E s Ω₂ →L[ℝ] supportedInClosureSubmodule E s Ω₁ :=
    ((pullbackLipschitz hs₀ hs₁ hT_lip hJ₁ hT_map).comp
      (supportedInClosureSubmodule E s Ω₂).subtypeL).codRestrict
      (supportedInClosureSubmodule E s Ω₁) fun u ↦
        pullbackLipschitz_mem_supportedInClosureSubmodule hs₀ hs₁ hT_lip hJ₁ hT_map hcl₁ u.2
  let F₂ : supportedInClosureSubmodule E s Ω₁ →L[ℝ] supportedInClosureSubmodule E s Ω₂ :=
    ((pullbackLipschitz hs₀ hs₁ hTsym_lip hJ₂ hTsym_map).comp
      (supportedInClosureSubmodule E s Ω₁).subtypeL).codRestrict
      (supportedInClosureSubmodule E s Ω₂) fun u ↦
        pullbackLipschitz_mem_supportedInClosureSubmodule hs₀ hs₁ hTsym_lip hJ₂ hTsym_map hcl₂ u.2
  exact ContinuousLinearEquiv.equivOfInverse F₁ F₂
    (fun u ↦ Subtype.ext <|
      (compBiLipschitzEquiv hs₀ hs₁ T.toEquiv hT_lip hTsym_lip hJ₁ hJ₂ hT_map hTsym_map).left_inv
        u.1)
    (fun u ↦ Subtype.ext <|
      (compBiLipschitzEquiv hs₀ hs₁ T.toEquiv hT_lip hTsym_lip hJ₁ hJ₂ hT_map hTsym_map).right_inv
        u.1)

/-- Normalized complexified pullback `u ↦ J⁻¹/² (u ∘ T)` from `ComplexRestrictedFracSpace E s Ω₂`
to `ComplexRestrictedFracSpace E s Ω₁` (`0 < J`). -/
def pullbackLipschitzComplexScaled {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {T : E → E} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {J : ℝ} (hJ_pos : 0 < J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    {Ω₁ Ω₂ : Set E} (hT_pre : T ⁻¹' closure Ω₂ ⊆ closure Ω₁) :
    ComplexRestrictedFracSpace E s Ω₂ →L[ℂ] ComplexRestrictedFracSpace E s Ω₁ :=
  (((Real.sqrt J)⁻¹ •
    (((pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map).comp
      (supportedInClosureSubmodule E s Ω₂).subtypeL).codRestrict
      (supportedInClosureSubmodule E s Ω₁) fun u ↦
        pullbackLipschitz_mem_supportedInClosureSubmodule hs₀ hs₁ hT_lip hJ_pos.le hT_map
          hT_pre u.2)).complexifyL2)

/-- Exact `L²` norm isometry of `pullbackLipschitzComplexScaled` when `IsOpen Ω₁`, `IsOpen Ω₂`, and
both boundaries have measure zero. -/
theorem norm_restrictedFracToL2CLM_pullbackLipschitzComplexScaled {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {T : E → E} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {J : ℝ} (hJ_pos : 0 < J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    {Ω₁ Ω₂ : Set E} (hΩ₁ : IsOpen Ω₁) (hfr₁ : volume (frontier Ω₁) = 0)
    (hΩ₂ : IsOpen Ω₂) (hfr₂ : volume (frontier Ω₂) = 0)
    (hT_pre : T ⁻¹' closure Ω₂ ⊆ closure Ω₁)
    (z : ComplexRestrictedFracSpace E s Ω₂) :
    ‖restrictedFracToL2CLM E s Ω₁
      (pullbackLipschitzComplexScaled hs₀ hs₁ hT_lip hJ_pos hT_map hT_pre z)‖ =
      ‖restrictedFracToL2CLM E s Ω₂ z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_restrictedFracToL2CLM hΩ₁ hfr₁, norm_sq_restrictedFracToL2CLM hΩ₂ hfr₂]
  unfold pullbackLipschitzComplexScaled
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    smul_apply, Submodule.coe_smul_of_tower, toLp_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg J)), mul_pow, inv_pow,
    Real.sq_sqrt hJ_pos.le]
  have hre : ‖(pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.re.1).toLp‖ ^ 2 =
      J * ‖z.ofLp.re.1.toLp‖ ^ 2 :=
    norm_sq_pullbackLipschitz_toLp hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.re.1
  have him : ‖(pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.im.1).toLp‖ ^ 2 =
      J * ‖z.ofLp.im.1.toLp‖ ^ 2 :=
    norm_sq_pullbackLipschitz_toLp hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.im.1
  change J⁻¹ * ‖(pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.re.1).toLp‖ ^ 2 +
      J⁻¹ * ‖(pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.im.1).toLp‖ ^ 2 = _
  rw [hre, him, inv_mul_cancel_left₀ hJ_pos.ne', inv_mul_cancel_left₀ hJ_pos.ne']

/-- Quadratic form evaluation on `pullbackLipschitzComplexScaled`. -/
theorem restrictedFracForm_pullbackLipschitzComplexScaled_self_re {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {T : E → E} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {J : ℝ} (hJ_pos : 0 < J)
    (hT_map : Measure.map T volume = ENNReal.ofReal J • (volume : Measure E))
    {Ω₁ Ω₂ : Set E} (hT_pre : T ⁻¹' closure Ω₂ ⊆ closure Ω₁)
    (z : ComplexRestrictedFracSpace E s Ω₂) :
    (restrictedFracForm E s Ω₁
      (pullbackLipschitzComplexScaled hs₀ hs₁ hT_lip hJ_pos hT_map hT_pre z)
      (pullbackLipschitzComplexScaled hs₀ hs₁ hT_lip hJ_pos hT_map hT_pre z)).re =
      J⁻¹ *
        ((pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.re.1).fracSeminormSq +
          (pullbackLipschitz hs₀ hs₁ hT_lip hJ_pos.le hT_map z.ofLp.im.1).fracSeminormSq) := by
  rw [restrictedFracForm_self_re]
  unfold pullbackLipschitzComplexScaled
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    smul_apply, Submodule.coe_smul_of_tower, fracSeminormSq_smul, inv_pow,
    Real.sq_sqrt hJ_pos.le, mul_add]
  rfl

end BiLipschitzPullbacks

end TauCeti.RealFracSobolev
