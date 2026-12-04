module

public import PaperLib.Analysis.Sobolev.AngularBesselNorm

/-!
# Weighted Fourier `L²` Spaces and Canonical Equivalence with `H^{s}(E, F)`

This module develops weighted Fourier `L²` spaces `WeightedFourierSpace E F w` with respect to the
weighted Fourier measure `w(ξ)² dξ`, their conjugate-symmetric real subspaces
`RealWeightedFourierSpace`, bounded inclusions `inclusionCLM` and pointwise multipliers
`multiplierCLM` between weighted spaces, the angular Bessel weight `angBesselWeight`, and the
canonical continuous linear equivalence `besselToWeightedCLE` between `H^{s}(E, F)` and
`WeightedFourierSpace E F (angBesselWeight s)`.

## Main declarations

* `BeppoLevi.fourierWeightMeasure`, `BeppoLevi.WeightedFourierSpace`,
  `BeppoLevi.norm_weightedFourier_sq_eq_integral`,
  `BeppoLevi.inner_weightedFourier_eq_integral`: weighted Fourier measures `w(ξ)² dξ`, weighted
  `L²` spaces, and explicit Bochner integral formulas for the norm and inner product.
* `BeppoLevi.RealWeightedFourierSpace`, `BeppoLevi.isClosed_realWeightedFourierSpace`,
  `BeppoLevi.completeSpace_realWeightedFourierSpace`, `BeppoLevi.inner_realWeighted_eq_complex`:
  closed conjugate-symmetric real subspace, completeness, and agreement of the real and complex
  inner products for even weights.
* `BeppoLevi.inclusionCLM`, `BeppoLevi.multiplierCLM`: bounded linear inclusions and pointwise
  multipliers between weighted Fourier `L²` spaces.
* `BeppoLevi.angBesselWeight`, `BeppoLevi.besselToWeightedCLE`: the angular Bessel weight
  `(1 + (2π‖ξ‖)^2)^{s/2}` and the canonical equivalence from `H^{s}(E, F)` preserving
  `angSobolevNorm`, `angSobolevInner`, and `IsRealValued`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology ContinuousLinearMap
open scoped BesselPotentialSpace

namespace BeppoLevi

section WeightedFourier

/-- Weighted Fourier measure `w(ξ)² dξ` on `E`. -/
@[expose] def fourierWeightMeasure (E : Type*) [MeasureSpace E] (w : E → ℝ) : Measure E :=
  (volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w ξ ^ 2))

/-- Definitional unfolding of `BeppoLevi.fourierWeightMeasure`. -/
theorem fourierWeightMeasure_def (E : Type*) [MeasureSpace E] (w : E → ℝ) :
    fourierWeightMeasure E w =
      (volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)) := rfl

private lemma fourierWeightMeasure_ac_volume {E : Type*} [MeasureSpace E] (w : E → ℝ) :
    fourierWeightMeasure E w ≪ volume := by
  rw [fourierWeightMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The weighted Fourier measure of the zero weight is `0`. -/
@[simp] theorem fourierWeightMeasure_zero (E : Type*) [MeasureSpace E] :
    fourierWeightMeasure E (0 : E → ℝ) = 0 := by
  simp [fourierWeightMeasure_def]

/-- The weighted Fourier measure of the unit constant weight is `volume`. -/
@[simp] theorem fourierWeightMeasure_const_one (E : Type*) [MeasureSpace E] :
    fourierWeightMeasure E (fun _ : E ↦ (1 : ℝ)) = volume := by
  simp [fourierWeightMeasure_def]

/-- Weighted Fourier `L²` space `L²(E, w(ξ)² dξ; F)`. -/
abbrev WeightedFourierSpace (E F : Type*) [MeasureSpace E] [NormedAddCommGroup F]
    (w : E → ℝ) : Type _ :=
  Lp F 2 (fourierWeightMeasure E w)

/-- Lebesgue integral representation of `eLpNorm f 2 (fourierWeightMeasure E w)`. -/
theorem eLpNorm_weighted_eq_lintegral {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {w : E → ℝ} (hw : AEMeasurable w volume) {f : E → F}
    (hf : AEStronglyMeasurable f (fourierWeightMeasure E w)) :
    eLpNorm f 2 (fourierWeightMeasure E w) =
      (∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, one_div, fourierWeightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
      (hw.pow_const 2).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Scaling identity absorbing a nonnegative constant `C` into the squared weight density. -/
theorem eLpNorm_scale_weighted {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    {w : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (f : E → F) :
    ENNReal.ofReal C * (∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
        (1 / 2 : ℝ) =
      (∫⁻ ξ : E, ENNReal.ofReal (C ^ 2 * w ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
        (1 / 2 : ℝ) := by
  have hfun : (fun ξ : E ↦ ENNReal.ofReal (C ^ 2 * w ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ)) =
      fun ξ : E ↦ ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal (w ξ ^ 2) * ‖f ξ‖ₑ ^ (2 : ℝ)) := by
    ext ξ; rw [ENNReal.ofReal_mul (sq_nonneg C), mul_assoc]
  rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_pow hC,
    ← ENNReal.rpow_natCast (ENNReal.ofReal C) 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Squared norm identity `‖u‖² = ∫ ξ, w(ξ)² ‖u(ξ)‖² dξ` on `WeightedFourierSpace E F w`. -/
theorem norm_weightedFourier_sq_eq_integral {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {w : E → ℝ} (hw : AEMeasurable w volume)
    (u : WeightedFourierSpace E F w) :
    ‖u‖ ^ 2 = ∫ ξ : E, w ξ ^ 2 * ‖u ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  have hre : ∫ ξ : E, RCLike.re (inner ℂ (u ξ) (u ξ)) ∂fourierWeightMeasure E w =
      ∫ ξ : E, ‖u ξ‖ ^ 2 ∂fourierWeightMeasure E w :=
    integral_congr_ae (.of_forall fun ξ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (u ξ)).symm)
  rw [hre]
  change ∫ ξ : E, ‖(u : E → F) ξ‖ ^ 2
      ∂((volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w ξ ^ 2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (hw.pow_const 2).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- Complex inner product formula `⟪u, v⟫ = ∫ ξ, w(ξ)² ⟪u(ξ), v(ξ)⟫ dξ` on
`WeightedFourierSpace E F w`. -/
theorem inner_weightedFourier_eq_integral {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {w : E → ℝ} (hw : AEMeasurable w volume)
    (u v : WeightedFourierSpace E F w) :
    inner ℂ u v = ∫ ξ : E, ((w ξ ^ 2 : ℝ) : ℂ) * inner ℂ (u ξ) (v ξ) := by
  rw [L2.inner_def]
  change ∫ ξ : E, inner ℂ ((u : E → F) ξ) ((v : E → F) ξ)
      ∂((volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w ξ ^ 2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hw.pow_const 2).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

/-- Negation invariance of `volume`-a.e. equality. -/
theorem ae_comp_neg_vol {E α : Type*} [MeasureSpace E] [Neg E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] {f g : E → α} (h : f =ᵐ[volume] g) :
    (fun ξ : E ↦ f (-ξ)) =ᵐ[volume] (fun ξ : E ↦ g (-ξ)) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp h

private lemma ae_neg_vol {E : Type*} [MeasureSpace E] [Neg E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] {P : E → Prop}
    (h : ∀ᵐ ξ ∂(volume : Measure E), P ξ) : ∀ᵐ ξ ∂(volume : Measure E), P (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae h

/-- Transfer of `fourierWeightMeasure E w`-a.e. properties to `volume`-a.e. properties on the
nonvanishing locus `{ξ | w ξ ≠ 0}`. -/
theorem ae_of_ae_fourierWeightMeasure {E : Type*} [MeasureSpace E] {w : E → ℝ}
    (hw : AEMeasurable w volume) {P : E → Prop}
    (hP : ∀ᵐ ξ ∂fourierWeightMeasure E w, P ξ) :
    ∀ᵐ ξ ∂volume, w ξ ≠ 0 → P ξ := by
  rw [fourierWeightMeasure_def, ae_withDensity_iff' (hw.pow_const 2).ennreal_ofReal] at hP
  filter_upwards [hP] with ξ hξ hw0
  exact hξ (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hw0)).ne'

/-- Absolute continuity of `volume` with respect to `fourierWeightMeasure E w` when `w ≠ 0`
almost everywhere. -/
theorem volume_ac_fourierWeightMeasure_of_ae_ne_zero {E : Type*} [MeasureSpace E]
    {w : E → ℝ} (hw : AEMeasurable w volume) (hne : ∀ᵐ ξ ∂volume, w ξ ≠ 0) :
    (volume : Measure E) ≪ fourierWeightMeasure E w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_w ↦ ?_
  rw [fourierWeightMeasure_def,
    withDensity_apply_eq_zero' (hw.pow_const 2).ennreal_ofReal] at hs_w
  have hsub : s =ᵐ[volume] ({x | ENNReal.ofReal (w x ^ 2) ≠ 0} ∩ s) := by
    filter_upwards [hne] with ξ hξ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      sq_pos_iff]
    exact ⟨fun h ↦ ⟨hξ, h⟩, fun h ↦ h.2⟩
  rwa [measure_congr hsub]

/-- Real-valued Fourier-conjugate-symmetric subspace of `WeightedFourierSpace E ℂ w`. -/
@[expose] def RealWeightedFourierSpace (E : Type*) [MeasureSpace E] [Neg E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] (w : E → ℝ) (hw : AEMeasurable w volume) :
    Submodule ℝ (WeightedFourierSpace E ℂ w) where
  carrier := { u | ∀ᵐ ξ ∂(volume : Measure E), w ξ ≠ 0 → w (-ξ) ≠ 0 → star (u ξ) = u (-ξ) }
  zero_mem' := by
    have hz : (0 : WeightedFourierSpace E ℂ w) =ᵐ[fourierWeightMeasure E w] (fun _ ↦ (0 : ℂ)) :=
      Lp.coeFn_zero ℂ 2 _
    have hz₁ := ae_of_ae_fourierWeightMeasure hw hz
    have hz₂ := ae_neg_vol hz₁
    filter_upwards [hz₁, hz₂] with ξ h₁ h₂ hw₁ hw₂
    rw [h₁ hw₁, h₂ hw₂, star_zero]
  add_mem' {u v} hu hv := by
    have ha : (u + v : WeightedFourierSpace E ℂ w) =ᵐ[fourierWeightMeasure E w]
        fun ξ ↦ u ξ + v ξ := Lp.coeFn_add u v
    have ha₁ := ae_of_ae_fourierWeightMeasure hw ha
    have ha₂ := ae_neg_vol ha₁
    filter_upwards [hu, hv, ha₁, ha₂] with ξ h₁ h₂ h₃ h₄ hw₁ hw₂
    rw [h₃ hw₁, h₄ hw₂, star_add, h₁ hw₁ hw₂, h₂ hw₁ hw₂]
  smul_mem' c {u} hu := by
    have hs : ((c : ℝ) • u : WeightedFourierSpace E ℂ w) =ᵐ[fourierWeightMeasure E w]
        fun ξ ↦ (c : ℂ) * u ξ := Lp.coeFn_smul (c : ℂ) u
    have hs₁ := ae_of_ae_fourierWeightMeasure hw hs
    have hs₂ := ae_neg_vol hs₁
    filter_upwards [hu, hs₁, hs₂] with ξ h₁ h₂ h₃ hw₁ hw₂
    rw [h₂ hw₁, h₃ hw₂, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      h₁ hw₁ hw₂, mul_comm]

/-- Membership characterization for `BeppoLevi.RealWeightedFourierSpace`. -/
theorem mem_realWeightedFourierSpace_iff {E : Type*} [MeasureSpace E] [Neg E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] {w : E → ℝ} (hw : AEMeasurable w volume)
    (u : WeightedFourierSpace E ℂ w) :
    u ∈ RealWeightedFourierSpace E w hw ↔
      ∀ᵐ ξ ∂(volume : Measure E), w ξ ≠ 0 → w (-ξ) ≠ 0 → star (u ξ) = u (-ξ) := Iff.rfl

/-- `RealWeightedFourierSpace E w hw` is closed in `WeightedFourierSpace E ℂ w`. -/
theorem isClosed_realWeightedFourierSpace {E : Type*} [MeasureSpace E] [Neg E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] {w : E → ℝ} (hw : AEMeasurable w volume) :
    IsClosed (RealWeightedFourierSpace E w hw : Set (WeightedFourierSpace E ℂ w)) := by
  refine IsSeqClosed.isClosed fun u v hu hv ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have h1 : ∀ᵐ ξ ∂volume, w ξ ≠ 0 → Tendsto (fun n ↦ u (φ n) ξ) atTop (𝓝 (v ξ)) :=
    ae_of_ae_fourierWeightMeasure hw hφ
  have h2 : ∀ᵐ ξ ∂volume, w (-ξ) ≠ 0 → Tendsto (fun n ↦ u (φ n) (-ξ)) atTop (𝓝 (v (-ξ))) :=
    ae_neg_vol h1
  have h3 : ∀ᵐ ξ ∂volume, ∀ n, w ξ ≠ 0 → w (-ξ) ≠ 0 →
      star (u (φ n) ξ) = u (φ n) (-ξ) :=
    ae_all_iff.2 fun n ↦ (mem_realWeightedFourierSpace_iff hw _).1 (hu (φ n))
  rw [SetLike.mem_coe, mem_realWeightedFourierSpace_iff]
  filter_upwards [h1, h2, h3] with ξ hξ₁ hξ₂ hξ₃ hw₁ hw₂
  have hstar : Tendsto (fun n ↦ star (u (φ n) ξ)) atTop (𝓝 (star (v ξ))) :=
    continuous_star.continuousAt.tendsto.comp (hξ₁ hw₁)
  have heq : (fun n ↦ star (u (φ n) ξ)) = fun n ↦ u (φ n) (-ξ) :=
    funext fun n ↦ hξ₃ n hw₁ hw₂
  rw [heq] at hstar
  exact tendsto_nhds_unique hstar (hξ₂ hw₂)

/-- Completeness of `RealWeightedFourierSpace E w hw` as a closed subspace. -/
theorem completeSpace_realWeightedFourierSpace {E : Type*} [MeasureSpace E] [Neg E]
    [MeasurableNeg E] [(volume : Measure E).IsNegInvariant] {w : E → ℝ}
    (hw : AEMeasurable w volume) :
    CompleteSpace (RealWeightedFourierSpace E w hw) :=
  (isClosed_realWeightedFourierSpace hw).completeSpace_coe

/-- For an even weight `w`, the real inner product on `RealWeightedFourierSpace E w hw` agrees
with the complex inner product on `WeightedFourierSpace E ℂ w`. -/
theorem inner_realWeighted_eq_complex {E : Type*} [MeasureSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] [(volume : Measure E).IsNegInvariant] {w : E → ℝ} (hw : AEMeasurable w volume)
    (heven : ∀ ξ : E, w (-ξ) = w ξ) (u v : RealWeightedFourierSpace E w hw) :
    ((inner ℝ u v : ℝ) : ℂ) =
      inner ℂ (u : WeightedFourierSpace E ℂ w) (v : WeightedFourierSpace E ℂ w) := by
  have h_re : inner ℝ u v =
      RCLike.re (inner ℂ (u : WeightedFourierSpace E ℂ w)
        (v : WeightedFourierSpace E ℂ w)) := by
    rw [Submodule.coe_inner, L2.inner_def, L2.inner_def]
    change _ = RCLike.re (∫ ξ : E, inner ℂ ((u : WeightedFourierSpace E ℂ w) ξ)
      ((v : WeightedFourierSpace E ℂ w) ξ) ∂fourierWeightMeasure E w)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [Complex.inner, mul_comm]
  have h_conj : star (inner ℂ (u : WeightedFourierSpace E ℂ w)
      (v : WeightedFourierSpace E ℂ w)) =
      inner ℂ (u : WeightedFourierSpace E ℂ w) (v : WeightedFourierSpace E ℂ w) := by
    rw [inner_weightedFourier_eq_integral hw, Complex.star_def,
      ← integral_conj, ← (Measure.measurePreserving_neg (volume : Measure E)).integral_comp'
        (f := MeasurableEquiv.neg E)
        (fun ξ : E ↦ ((w ξ ^ 2 : ℝ) : ℂ) * inner ℂ ((u : WeightedFourierSpace E ℂ w) ξ)
          ((v : WeightedFourierSpace E ℂ w) ξ))]
    refine integral_congr_ae ?_
    filter_upwards [u.2, v.2] with ξ huξ hvξ
    simp only [MeasurableEquiv.neg_apply, heven ξ, RCLike.inner_apply]
    by_cases hw0 : w ξ = 0
    · simp [hw0]
    · have hwneg : w (-ξ) ≠ 0 := by rwa [heven ξ]
      rw [← huξ hw0 hwneg, ← hvξ hw0 hwneg]
      simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal]
  have him : (inner ℂ (u : WeightedFourierSpace E ℂ w)
      (v : WeightedFourierSpace E ℂ w)).im = 0 := by
    have h := congrArg Complex.im h_conj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [h_re]
  exact Complex.ext rfl (by simp [him])

private lemma fourierWeightMeasure_ac_of_ae_le {E : Type*} [MeasureSpace E] {w₁ w₂ : E → ℝ}
    {C : ℝ} (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|) :
    fourierWeightMeasure E w₂ ≪ fourierWeightMeasure E w₁ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs₁ ↦ ?_
  rw [fourierWeightMeasure_def,
    withDensity_apply_eq_zero' (hw₁.aemeasurable.pow_const 2).ennreal_ofReal] at hs₁
  rw [fourierWeightMeasure_def,
    withDensity_apply_eq_zero' (hw₂.aemeasurable.pow_const 2).ennreal_ofReal]
  have hsub : {x | ENNReal.ofReal (w₂ x ^ 2) ≠ 0} ∩ s =ᵐ[volume]
      ({x | ENNReal.ofReal (w₂ x ^ 2) ≠ 0} ∩ {x | ENNReal.ofReal (w₁ x ^ 2) ≠ 0} ∩ s) := by
    filter_upwards [hbound] with ξ hξ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      sq_pos_iff]
    constructor
    · rintro ⟨hw₂0, hξs⟩
      refine ⟨⟨hw₂0, fun hw₁0 ↦ ?_⟩, hξs⟩
      rw [hw₁0, abs_zero, mul_zero] at hξ
      exact hw₂0 (abs_eq_zero.1 (le_antisymm hξ (abs_nonneg _)))
    · exact fun ⟨⟨hw₂0, _⟩, hξs⟩ ↦ ⟨hw₂0, hξs⟩
  rw [measure_congr hsub]
  exact measure_mono_null (Set.inter_subset_inter_left s Set.inter_subset_right) hs₁

private lemma eLpNorm_inclusion_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    eLpNorm (u : E → F) 2 (fourierWeightMeasure E w₂) ≤
      ENNReal.ofReal C * eLpNorm (u : E → F) 2 (fourierWeightMeasure E w₁) := by
  have hac := fourierWeightMeasure_ac_of_ae_le hw₁ hw₂ hbound
  rw [eLpNorm_weighted_eq_lintegral hw₂.aemeasurable ((Lp.aestronglyMeasurable u).mono_ac hac),
    eLpNorm_weighted_eq_lintegral hw₁.aemeasurable (Lp.aestronglyMeasurable u),
    eLpNorm_scale_weighted hC]
  gcongr 1
  refine lintegral_mono_ae ?_
  filter_upwards [hbound] with ξ hξ
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hsq : w₂ ξ ^ 2 ≤ (C * |w₁ ξ|) ^ 2 := by
    rw [← sq_abs (w₂ ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  simpa [mul_pow, sq_abs] using hsq

private lemma memLp_inclusionCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    MemLp (u : E → F) 2 (fourierWeightMeasure E w₂) := by
  rw [MemLp]
  exact (eLpNorm_inclusion_le hC hw₁ hw₂ hbound u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))

private lemma norm_toLp_inclusion_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    ‖(memLp_inclusionCLM hC hw₁ hw₂ hbound u).toLp u‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_toLp]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Lp.norm_def] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
      (eLpNorm_inclusion_le hC hw₁ hw₂ hbound u)

/-- Continuous inclusion between weighted Fourier `L²` spaces when `|w₂| ≤ C |w₁|` a.e. -/
def inclusionCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|) :
    WeightedFourierSpace E F w₁ →L[ℂ] WeightedFourierSpace E F w₂ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_inclusionCLM hC hw₁ hw₂ hbound u).toLp u
      map_add' u v := Lp.ext <| by
        have hac := fourierWeightMeasure_ac_of_ae_le hw₁ hw₂ hbound
        filter_upwards [(memLp_inclusionCLM hC hw₁ hw₂ hbound (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_inclusionCLM hC hw₁ hw₂ hbound u).toLp u)
            ((memLp_inclusionCLM hC hw₁ hw₂ hbound v).toLp v),
          (memLp_inclusionCLM hC hw₁ hw₂ hbound u).coeFn_toLp,
          (memLp_inclusionCLM hC hw₁ hw₂ hbound v).coeFn_toLp,
          hac.ae_eq (Lp.coeFn_add u v)] with ξ h₁ h₂ h₃ h₄ hadd
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, hadd, Pi.add_apply]
      map_smul' c u := Lp.ext <| by
        have hac := fourierWeightMeasure_ac_of_ae_le hw₁ hw₂ hbound
        filter_upwards [(memLp_inclusionCLM hC hw₁ hw₂ hbound (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_inclusionCLM hC hw₁ hw₂ hbound u).toLp u),
          (memLp_inclusionCLM hC hw₁ hw₂ hbound u).coeFn_toLp,
          hac.ae_eq (Lp.coeFn_smul c u)] with ξ h₁ h₂ h₃ hsm
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, hsm, Pi.smul_apply] }
    C (norm_toLp_inclusion_le hC hw₁ hw₂ hbound)

/-- Identification of `inclusionCLM` with `MemLp.toLp`. -/
theorem inclusionCLM_eq_toLp {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁)
    (hmem : MemLp (u : E → F) 2 (fourierWeightMeasure E w₂)) :
    inclusionCLM hC hw₁ hw₂ hbound u = hmem.toLp u := by
  exact Lp.ext ((memLp_inclusionCLM hC hw₁ hw₂ hbound u).coeFn_toLp.trans hmem.coeFn_toLp.symm)

/-- Pointwise `fourierWeightMeasure E w₂`-a.e. equality for `inclusionCLM`. -/
theorem coeFn_inclusionCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    (inclusionCLM hC hw₁ hw₂ hbound u : E → F) =ᵐ[fourierWeightMeasure E w₂] u :=
  (memLp_inclusionCLM hC hw₁ hw₂ hbound u).coeFn_toLp

/-- Operator norm bound `‖inclusionCLM‖ ≤ C`. -/
theorem norm_inclusionCLM_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|) :
    ‖inclusionCLM (F := F) hC hw₁ hw₂ hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [inclusionCLM, LinearMap.mkContinuous_apply]
  exact norm_toLp_inclusion_le hC hw₁ hw₂ hbound u

/-- Pointwise norm bound `‖inclusionCLM ... u‖ ≤ C * ‖u‖`. -/
theorem norm_inclusionCLM_apply_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hbound : ∀ᵐ ξ ∂volume, |w₂ ξ| ≤ C * |w₁ ξ|) (u : WeightedFourierSpace E F w₁) :
    ‖inclusionCLM hC hw₁ hw₂ hbound u‖ ≤ C * ‖u‖ := by
  rw [inclusionCLM, LinearMap.mkContinuous_apply]
  exact norm_toLp_inclusion_le hC hw₁ hw₂ hbound u

private lemma eLpNorm_multiplier_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    eLpNorm (fun ξ ↦ m ξ • u ξ) 2 (fourierWeightMeasure E w₂) ≤
      ENNReal.ofReal C * eLpNorm (u : E → F) 2 (fourierWeightMeasure E w₁) := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ m ξ • u ξ) (fourierWeightMeasure E w₂) :=
    (hm.mono_ac (fourierWeightMeasure_ac_volume w₂)).smul
      (Lp.stronglyMeasurable u).aestronglyMeasurable
  rw [eLpNorm_weighted_eq_lintegral hw₂.aemeasurable hmeas,
    eLpNorm_weighted_eq_lintegral hw₁.aemeasurable (Lp.aestronglyMeasurable u),
    eLpNorm_scale_weighted hC]
  gcongr 1
  refine lintegral_mono_ae ?_
  filter_upwards [hbound] with ξ hξ
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc,
    ← ofReal_norm (m ξ), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h1 : (‖m ξ‖ * |w₂ ξ|) ^ 2 ≤ (C * |w₁ ξ|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hξ 2
  simpa [mul_pow, sq_abs, mul_comm] using h1

private lemma memLp_multiplierCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    MemLp (fun ξ ↦ m ξ • u ξ) 2 (fourierWeightMeasure E w₂) := by
  rw [MemLp]
  exact (eLpNorm_multiplier_le hC hw₁ hw₂ hm hbound u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))

private lemma norm_toLp_multiplier_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    ‖(memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).toLp _‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_toLp]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Lp.norm_def] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
      (eLpNorm_multiplier_le hC hw₁ hw₂ hm hbound u)

/-- Bounded pointwise multiplier between weighted Fourier `L²` spaces under
`‖m(ξ)‖ |w₂(ξ)| ≤ C |w₁(ξ)|` a.e. -/
def multiplierCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw₁ : AEStronglyMeasurable w₁ volume)
    (hw₂ : AEStronglyMeasurable w₂ volume) (hm : AEStronglyMeasurable m volume)
    (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|) :
    WeightedFourierSpace E F w₁ →L[ℂ] WeightedFourierSpace E F w₂ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).toLp _
      map_add' u v := Lp.ext <| by
        have hadd := ae_of_ae_fourierWeightMeasure hw₁.aemeasurable (Lp.coeFn_add u v)
        have hae₂ : ∀ᵐ ξ ∂fourierWeightMeasure E w₂,
            m ξ • (u + v) ξ = m ξ • u ξ + m ξ • v ξ := by
          change ∀ᵐ ξ ∂((volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w₂ ξ ^ 2))),
            m ξ • (u + v) ξ = m ξ • u ξ + m ξ • v ξ
          rw [ae_withDensity_iff' (hw₂.aemeasurable.pow_const 2).ennreal_ofReal]
          filter_upwards [hadd, hbound] with ξ hξ hb hw₂0
          have hw₂_ne : w₂ ξ ≠ 0 := fun h0 ↦ hw₂0 (by simp [h0])
          by_cases hw₁0 : w₁ ξ = 0
          · have hm0 : m ξ = 0 := by
              rw [hw₁0, abs_zero, mul_zero] at hb
              exact norm_eq_zero.1 (le_antisymm
                (nonpos_of_mul_nonpos_left hb (abs_pos.2 hw₂_ne)) (norm_nonneg _))
            simp [hm0]
          · rw [hξ hw₁0, Pi.add_apply, smul_add]
        filter_upwards [(memLp_multiplierCLM hC hw₁ hw₂ hm hbound (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).toLp _)
            ((memLp_multiplierCLM hC hw₁ hw₂ hm hbound v).toLp _),
          (memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).coeFn_toLp,
          (memLp_multiplierCLM hC hw₁ hw₂ hm hbound v).coeFn_toLp, hae₂] with
          ξ h₁ h₂ h₃ h₄ h_eq
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, h_eq]
      map_smul' c u := Lp.ext <| by
        have hsm := ae_of_ae_fourierWeightMeasure hw₁.aemeasurable (Lp.coeFn_smul c u)
        have hae₂ : ∀ᵐ ξ ∂fourierWeightMeasure E w₂, m ξ • (c • u) ξ = c • (m ξ • u ξ) := by
          change ∀ᵐ ξ ∂((volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (w₂ ξ ^ 2))),
            m ξ • (c • u) ξ = c • (m ξ • u ξ)
          rw [ae_withDensity_iff' (hw₂.aemeasurable.pow_const 2).ennreal_ofReal]
          filter_upwards [hsm, hbound] with ξ hξ hb hw₂0
          have hw₂_ne : w₂ ξ ≠ 0 := fun h0 ↦ hw₂0 (by simp [h0])
          by_cases hw₁0 : w₁ ξ = 0
          · have hm0 : m ξ = 0 := by
              rw [hw₁0, abs_zero, mul_zero] at hb
              exact norm_eq_zero.1 (le_antisymm
                (nonpos_of_mul_nonpos_left hb (abs_pos.2 hw₂_ne)) (norm_nonneg _))
            simp [hm0]
          · rw [hξ hw₁0, Pi.smul_apply, smul_comm]
        filter_upwards [(memLp_multiplierCLM hC hw₁ hw₂ hm hbound (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).toLp _),
          (memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).coeFn_toLp, hae₂] with
          ξ h₁ h₂ h₃ h_eq
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, h_eq] }
    C (norm_toLp_multiplier_le hC hw₁ hw₂ hm hbound)

/-- Identification of `multiplierCLM` with `MemLp.toLp`. -/
theorem multiplierCLM_eq_toLp {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁)
    (hmem : MemLp (fun ξ ↦ m ξ • u ξ) 2 (fourierWeightMeasure E w₂)) :
    multiplierCLM hC hw₁ hw₂ hm hbound u = hmem.toLp _ :=
  Lp.ext ((memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).coeFn_toLp.trans hmem.coeFn_toLp.symm)

/-- Pointwise `fourierWeightMeasure E w₂`-a.e. equality for `multiplierCLM`. -/
theorem coeFn_multiplierCLM {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    (multiplierCLM hC hw₁ hw₂ hm hbound u : E → F) =ᵐ[fourierWeightMeasure E w₂]
      fun ξ ↦ m ξ • u ξ :=
  (memLp_multiplierCLM hC hw₁ hw₂ hm hbound u).coeFn_toLp

/-- Operator norm bound `‖multiplierCLM‖ ≤ C`. -/
theorem norm_multiplierCLM_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|) :
    ‖multiplierCLM (F := F) hC hw₁ hw₂ hm hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [multiplierCLM, LinearMap.mkContinuous_apply]
  exact norm_toLp_multiplier_le hC hw₁ hw₂ hm hbound u

/-- Pointwise norm bound `‖multiplierCLM ... u‖ ≤ C * ‖u‖`. -/
theorem norm_multiplierCLM_apply_le {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {w₁ w₂ : E → ℝ} {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw₁ : AEStronglyMeasurable w₁ volume) (hw₂ : AEStronglyMeasurable w₂ volume)
    (hm : AEStronglyMeasurable m volume) (hbound : ∀ᵐ ξ ∂volume, ‖m ξ‖ * |w₂ ξ| ≤ C * |w₁ ξ|)
    (u : WeightedFourierSpace E F w₁) :
    ‖multiplierCLM hC hw₁ hw₂ hm hbound u‖ ≤ C * ‖u‖ := by
  rw [multiplierCLM, LinearMap.mkContinuous_apply]
  exact norm_toLp_multiplier_le hC hw₁ hw₂ hm hbound u

end WeightedFourier

section AngWeight

variable {E : Type*} [NormedAddCommGroup E]

/-- The angular Bessel weight `(1 + (2π‖ξ‖)^2)^{s/2}`. -/
@[expose] def angBesselWeight (s : ℝ) (ξ : E) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `BeppoLevi.angBesselWeight`. -/
theorem angBesselWeight_def (s : ℝ) (ξ : E) :
    angBesselWeight s ξ = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) := rfl

/-- Strict positivity of `angBesselWeight`. -/
theorem angBesselWeight_pos (s : ℝ) (ξ : E) : 0 < angBesselWeight s ξ := by
  rw [angBesselWeight_def]; positivity

/-- Nonnegativity of `angBesselWeight`. -/
theorem angBesselWeight_nonneg (s : ℝ) (ξ : E) : 0 ≤ angBesselWeight s ξ :=
  (angBesselWeight_pos s ξ).le

/-- Evenness of `angBesselWeight` in `ξ`. -/
theorem angBesselWeight_neg (s : ℝ) (ξ : E) : angBesselWeight s (-ξ) = angBesselWeight s ξ := by
  simp [angBesselWeight_def]

/-- Continuity of `angBesselWeight s`. -/
theorem continuous_angBesselWeight (s : ℝ) : Continuous (angBesselWeight (E := E) s) := by
  change Continuous fun ξ : E ↦ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2)
  exact (by fun_prop : Continuous fun ξ : E ↦ 1 + (2 * Real.pi * ‖ξ‖) ^ 2).rpow_const fun _ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + _).ne'

/-- Squaring identity `angBesselWeight s ξ ^ 2 = (1 + (2π‖ξ‖)^2)^s`. -/
theorem angBesselWeight_sq (s : ℝ) (ξ : E) :
    angBesselWeight s ξ ^ 2 = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s := by
  rw [angBesselWeight_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Factorization `angBesselWeight s ξ = angBesselSymbol s ξ * (1 + ‖ξ‖^2)^{s/2}`. -/
theorem angBesselWeight_eq_angBesselSymbol_mul (s : ℝ) (ξ : E) :
    angBesselWeight s ξ =
      BesselPotentialSpace.angBesselSymbol s ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  rw [angBesselWeight_def, BesselPotentialSpace.angBesselSymbol_def,
    Real.div_rpow (by positivity) (by positivity), div_mul_cancel₀ _ (by positivity)]

end AngWeight

section BesselBridge

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma ae_weighted_iff_ae_angBessel (s : ℝ) {P : E → Prop} :
    (∀ᵐ ξ ∂fourierWeightMeasure E (angBesselWeight s), P ξ) ↔ ∀ᵐ ξ ∂volume, P ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.filter_mono (fourierWeightMeasure_ac_volume _).ae_le⟩
  filter_upwards [ae_of_ae_fourierWeightMeasure
    (continuous_angBesselWeight (E := E) s).aemeasurable h] with ξ hξ
  exact hξ (angBesselWeight_pos s ξ).ne'

private lemma eLpNorm_besselToWeighted_eq {s : ℝ} (u : H^{s}(E, F))
    (hmeas : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) (fourierWeightMeasure E (angBesselWeight s))) :
    eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) 2 (fourierWeightMeasure E (angBesselWeight s)) =
      eLpNorm (𝓕 (BesselPotentialSpace.angWeightCLM s u).toLp : Lp F 2 (volume : Measure E)) 2
        volume := by
  rw [eLpNorm_weighted_eq_lintegral (continuous_angBesselWeight (E := E) s).aemeasurable hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [BesselPotentialSpace.fourier_toLp_angWeightCLM s u] with ξ hξ
  rw [hξ, eNorm_smul, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (BesselPotentialSpace.angBesselSymbol_pos s ξ).le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (BesselPotentialSpace.angBesselSymbol_pos s ξ).le zero_le_two,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [Real.rpow_two, Real.rpow_two, ← mul_pow]
  congr 1
  rw [angBesselWeight_eq_angBesselSymbol_mul, mul_assoc, ← Real.rpow_add (by positivity),
    show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, mul_one]

private lemma memLp_besselToWeighted {s : ℝ} (u : H^{s}(E, F)) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) 2
      (fourierWeightMeasure E (angBesselWeight s)) := by
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ)
      (fourierWeightMeasure E (angBesselWeight s)) :=
    ((Complex.continuous_ofReal.comp ((by fun_prop :
      Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + _).ne')).aestronglyMeasurable.mono_ac
      (fourierWeightMeasure_ac_volume _)).smul
      (Lp.stronglyMeasurable (𝓕 u.toLp)).aestronglyMeasurable
  rw [MemLp, eLpNorm_besselToWeighted_eq u hmeas]
  exact Lp.eLpNorm_lt_top _

omit [CompleteSpace F] in
private lemma eLpNorm_weightedToBessel_le {s : ℝ}
    (f : WeightedFourierSpace E F (angBesselWeight s))
    (hmeas : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • f ξ)
      volume) :
    eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • f ξ) 2 volume ≤
      ENNReal.ofReal (max 1 ((2 * Real.pi) ^ (-s))) *
        eLpNorm (f : E → F) 2 (fourierWeightMeasure E (angBesselWeight s)) := by
  have hC : 0 ≤ max 1 ((2 * Real.pi) ^ (-s)) := le_max_of_le_left zero_le_one
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat, one_div,
    eLpNorm_weighted_eq_lintegral (continuous_angBesselWeight (E := E) s).aemeasurable
      (Lp.aestronglyMeasurable f),
    eLpNorm_scale_weighted hC]
  simp only [one_div]
  gcongr 1
  refine lintegral_mono fun ξ ↦ ?_
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hid : (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
      BesselPotentialSpace.angBesselSymbol (-s) ξ * angBesselWeight s ξ := by
    rw [BesselPotentialSpace.angBesselSymbol_neg_order, angBesselWeight_eq_angBesselSymbol_mul,
      ← mul_assoc, inv_mul_cancel₀ (BesselPotentialSpace.angBesselSymbol_pos s ξ).ne', one_mul]
  have hle : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ max 1 ((2 * Real.pi) ^ (-s)) * angBesselWeight s ξ := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right (BesselPotentialSpace.angBesselSymbol_le_max (-s) ξ)
      (angBesselWeight_nonneg s ξ)
  simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hle 2

omit [CompleteSpace F] in
private lemma memLp_weightedToBessel {s : ℝ} (f : WeightedFourierSpace E F (angBesselWeight s)) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • f ξ) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • f ξ)
      (volume : Measure E) :=
    (Complex.continuous_ofReal.comp ((by fun_prop :
      Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + _).ne')).aestronglyMeasurable.smul
      (Lp.stronglyMeasurable f).aestronglyMeasurable
  rw [MemLp]
  exact (eLpNorm_weightedToBessel_le f hmeas).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

private def besselToWeightedLinearMap (s : ℝ) :
    H^{s}(E, F) →ₗ[ℂ] WeightedFourierSpace E F (angBesselWeight s) where
  toFun u := (memLp_besselToWeighted u).toLp _
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_besselToWeighted (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_besselToWeighted u).toLp _) ((memLp_besselToWeighted v).toLp _),
      (memLp_besselToWeighted u).coeFn_toLp, (memLp_besselToWeighted v).coeFn_toLp,
      (fourierWeightMeasure_ac_volume _).ae_eq
        (Lp.coeFn_add (𝓕 u.toLp) (𝓕 v.toLp))] with ξ h₁ h₂ h₃ h₄ hadd
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, BesselPotentialSpace.toLp_add,
      FourierTransform.fourier_add, hadd, Pi.add_apply, smul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_besselToWeighted (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_besselToWeighted u).toLp _),
      (memLp_besselToWeighted u).coeFn_toLp,
      (fourierWeightMeasure_ac_volume _).ae_eq (Lp.coeFn_smul c (𝓕 u.toLp))] with
      ξ h₁ h₂ h₃ hsm
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, BesselPotentialSpace.toLp_smul,
      FourierTransform.fourier_smul, hsm, Pi.smul_apply, smul_comm]

private def besselToWeightedMap (s : ℝ) :
    H^{s}(E, F) →L[ℂ] WeightedFourierSpace E F (angBesselWeight s) :=
  LinearMap.mkContinuous (besselToWeightedLinearMap s) (max 1 ((2 * Real.pi) ^ s)) fun u ↦ by
    change ‖(memLp_besselToWeighted u).toLp _‖ ≤ max 1 ((2 * Real.pi) ^ s) * ‖u‖
    have hnorm : ‖(memLp_besselToWeighted u).toLp _‖ =
        BesselPotentialSpace.angSobolevNorm s u := by
      rw [Lp.norm_toLp, BesselPotentialSpace.angSobolevNorm_def,
        ← BesselPotentialSpace.norm_toLp_eq, ← Lp.norm_fourier_eq, Lp.norm_def,
        eLpNorm_besselToWeighted_eq u (memLp_besselToWeighted u).aestronglyMeasurable]
    rw [hnorm]
    exact BesselPotentialSpace.angSobolevNorm_le_max_mul_norm s u

private def weightedToBesselLinearMap (s : ℝ) :
    WeightedFourierSpace E F (angBesselWeight s) →ₗ[ℂ] Lp F 2 (volume : Measure E) where
  toFun f := (memLp_weightedToBessel f).toLp _
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_weightedToBessel (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_weightedToBessel f).toLp _) ((memLp_weightedToBessel g).toLp _),
      (memLp_weightedToBessel f).coeFn_toLp, (memLp_weightedToBessel g).coeFn_toLp,
      (ae_weighted_iff_ae_angBessel s).1 ((Lp.coeFn_add f g).mono fun _ h ↦ h)] with
      ξ h₁ h₂ h₃ h₄ hadd
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, hadd, Pi.add_apply, smul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_weightedToBessel (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weightedToBessel f).toLp _),
      (memLp_weightedToBessel f).coeFn_toLp,
      (ae_weighted_iff_ae_angBessel s).1 ((Lp.coeFn_smul c f).mono fun _ h ↦ h)] with
      ξ h₁ h₂ h₃ hsm
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, hsm, Pi.smul_apply, smul_comm]

private def weightedToBesselMap (s : ℝ) :
    WeightedFourierSpace E F (angBesselWeight s) →L[ℂ] H^{s}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
    ((Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E)) ∘L
    LinearMap.mkContinuous (weightedToBesselLinearMap s)
      (max 1 ((2 * Real.pi) ^ (-s))) fun f ↦ by
      have hC : 0 ≤ max 1 ((2 * Real.pi) ^ (-s)) := le_max_of_le_left zero_le_one
      change ‖(memLp_weightedToBessel f).toLp _‖ ≤ max 1 ((2 * Real.pi) ^ (-s)) * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_weightedToBessel_le f (memLp_weightedToBessel f).aestronglyMeasurable)

private lemma weightedToBesselMap_toLp (s : ℝ)
    (f : WeightedFourierSpace E F (angBesselWeight s)) :
    (weightedToBesselMap s f).toLp =
      (Lp.fourierTransformₗᵢ E F).symm ((memLp_weightedToBessel f).toLp _) := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  change (BesselPotentialSpace.toLpₗᵢ E F s 2)
    ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm
      ((Lp.fourierTransformₗᵢ E F).symm ((memLp_weightedToBessel f).toLp _))) = _
  exact (BesselPotentialSpace.toLpₗᵢ E F s 2).apply_symm_apply _

/-- Canonical equivalence `H^{s}(E, F) ≃L[ℂ] WeightedFourierSpace E F (angBesselWeight s)`. -/
def besselToWeightedCLE (s : ℝ) :
    H^{s}(E, F) ≃L[ℂ] WeightedFourierSpace E F (angBesselWeight s) :=
  ContinuousLinearEquiv.equivOfInverse (besselToWeightedMap s) (weightedToBesselMap s)
    (fun u ↦ by
      refine BesselPotentialSpace.injective_toLp E F s 2 ((Lp.fourierTransformₗᵢ E F).injective
        (Lp.ext ?_))
      have hF : (Lp.fourierTransformₗᵢ E F)
          (weightedToBesselMap s (besselToWeightedMap s u)).toLp =
          (memLp_weightedToBessel (besselToWeightedMap s u)).toLp _ := by
        rw [weightedToBesselMap_toLp]
        exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
      rw [hF]
      filter_upwards [(memLp_weightedToBessel (besselToWeightedMap s u)).coeFn_toLp,
        (ae_weighted_iff_ae_angBessel s).1
          ((memLp_besselToWeighted u).coeFn_toLp.mono fun _ h ↦ h)] with ξ h₁ h₂
      have hmap : (besselToWeightedMap s u : E → F) =
          ((memLp_besselToWeighted u).toLp _ : E → F) := rfl
      change _ = (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ
      rw [h₁, hmap, h₂, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])
    (fun f ↦ Lp.ext <| by
      have hw := weightedToBesselMap_toLp s f
      have hF : (𝓕 (weightedToBesselMap s f).toLp : Lp F 2 (volume : Measure E)) =
          (memLp_weightedToBessel f).toLp _ := by
        rw [hw]; exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
      filter_upwards [(memLp_besselToWeighted (weightedToBesselMap s f)).coeFn_toLp,
        (fourierWeightMeasure_ac_volume _).ae_eq
          (hF ▸ (memLp_weightedToBessel f).coeFn_toLp)] with ξ h₁ h₂
      change (besselToWeightedMap s (weightedToBesselMap s f) : E → F) ξ = f ξ
      have hmap : (besselToWeightedMap s (weightedToBesselMap s f) : E → F) =
          ((memLp_besselToWeighted (weightedToBesselMap s f)).toLp _ : E → F) := rfl
      rw [hmap, h₁, h₂, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])

/-- Identification of `besselToWeightedCLE s u` with `MemLp.toLp`. -/
theorem besselToWeightedCLE_eq_toLp (s : ℝ) (u : H^{s}(E, F))
    (hmem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) 2
      (fourierWeightMeasure E (angBesselWeight s))) :
    besselToWeightedCLE s u = hmem.toLp _ :=
  Lp.ext ((memLp_besselToWeighted u).coeFn_toLp.trans hmem.coeFn_toLp.symm)

/-- Pointwise `volume`-a.e. formula for `besselToWeightedCLE s u`. -/
theorem coeFn_besselToWeightedCLE (s : ℝ) (u : H^{s}(E, F)) :
    (besselToWeightedCLE s u : E → F) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ :=
  (ae_weighted_iff_ae_angBessel s).1 (memLp_besselToWeighted u).coeFn_toLp

/-- Isometry between `besselToWeightedCLE s u` and `angSobolevNorm s u`. -/
theorem norm_besselToWeightedCLE (s : ℝ) (u : H^{s}(E, F)) :
    ‖besselToWeightedCLE s u‖ = BesselPotentialSpace.angSobolevNorm s u := by
  change ‖(memLp_besselToWeighted u).toLp _‖ = BesselPotentialSpace.angSobolevNorm s u
  rw [Lp.norm_toLp, BesselPotentialSpace.angSobolevNorm_def, ← BesselPotentialSpace.norm_toLp_eq,
    ← Lp.norm_fourier_eq, Lp.norm_def,
    eLpNorm_besselToWeighted_eq u (memLp_besselToWeighted u).aestronglyMeasurable]

/-- Preservation of `angSobolevInner` by `besselToWeightedCLE`. -/
theorem inner_besselToWeightedCLE (s : ℝ) (u v : H^{s}(E, F)) :
    inner ℂ (besselToWeightedCLE s u) (besselToWeightedCLE s v) =
      BesselPotentialSpace.angSobolevInner s u v := by
  rw [inner_weightedFourier_eq_integral (continuous_angBesselWeight (E := E) s).aemeasurable,
    BesselPotentialSpace.angSobolevInner_def]
  have hL2 : inner ℂ (BesselPotentialSpace.angWeightCLM s u)
      (BesselPotentialSpace.angWeightCLM s v) =
      inner ℂ (𝓕 (BesselPotentialSpace.angWeightCLM s u).toLp)
        (𝓕 (BesselPotentialSpace.angWeightCLM s v).toLp) :=
    (Lp.inner_fourier_eq _ _).symm
  rw [hL2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_besselToWeightedCLE s u, coeFn_besselToWeightedCLE s v,
    BesselPotentialSpace.fourier_toLp_angWeightCLM s u,
    BesselPotentialSpace.fourier_toLp_angWeightCLM s v] with ξ hu₁ hv₁ hu₂ hv₂
  rw [hu₁, hv₁, hu₂, hv₂, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]
  have hreal : angBesselWeight s ξ * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) =
      BesselPotentialSpace.angBesselSymbol s ξ := by
    rw [angBesselWeight_eq_angBesselSymbol_mul, mul_assoc, ← Real.rpow_add (by positivity),
      show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hsq : angBesselWeight s ξ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) =
      BesselPotentialSpace.angBesselSymbol s ξ * BesselPotentialSpace.angBesselSymbol s ξ := by
    calc angBesselWeight s ξ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2))
        = (angBesselWeight s ξ * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2 := by ring
      _ = BesselPotentialSpace.angBesselSymbol s ξ ^ 2 := by rw [hreal]
      _ = _ := by ring
  have hsqC := congrArg (fun x : ℝ ↦ (x : ℂ)) hsq
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hsqC ⊢
  calc (angBesselWeight s ξ : ℂ) ^ 2 *
        ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          inner ℂ ((𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ)
            ((𝓕 v.toLp : Lp F 2 (volume : Measure E)) ξ)))
      = ((angBesselWeight s ξ : ℂ) ^ 2 *
          ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))) *
          inner ℂ ((𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ)
            ((𝓕 v.toLp : Lp F 2 (volume : Measure E)) ξ) := by ring
    _ = _ := by rw [hsqC]; ring

/-- Characterization of `besselToWeightedCLE s u ∈ RealWeightedFourierSpace` via
`u.IsRealValued`. -/
theorem besselToWeightedCLE_mem_realWeightedFourierSpace_iff (s : ℝ) (u : H^{s}(E)) :
    besselToWeightedCLE s u ∈
        RealWeightedFourierSpace E (angBesselWeight s)
          (continuous_angBesselWeight (E := E) s).aemeasurable ↔
      u.IsRealValued := by
  rw [mem_realWeightedFourierSpace_iff, BesselPotentialSpace.isRealValued_iff]
  have hcoe := coeFn_besselToWeightedCLE s u
  have hcoe_neg := ae_comp_neg_vol hcoe
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · filter_upwards [h, hcoe, hcoe_neg] with ξ hξ h₁ h₂
    have hξ' := hξ (angBesselWeight_pos s ξ).ne' (angBesselWeight_pos s (-ξ)).ne'
    rw [h₁, h₂, smul_eq_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def] at hξ'
    simp only [norm_neg] at hξ'
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (-s / 2)).ne'
    exact mul_left_cancel₀ hpos hξ'
  · filter_upwards [hu, hcoe, hcoe_neg] with ξ hξ h₁ h₂ _ _
    rw [h₁, h₂, smul_eq_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, hξ]
    simp

/-- Pointwise `volume`-a.e. Fourier formula for `(besselToWeightedCLE s).symm f`. -/
theorem fourier_toLp_besselToWeightedCLE_symm (s : ℝ)
    (f : WeightedFourierSpace E F (angBesselWeight s)) :
    (𝓕 ((besselToWeightedCLE s).symm f).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • f ξ := by
  have hsymm : (besselToWeightedCLE s).symm f = weightedToBesselMap s f := rfl
  rw [hsymm]
  have hF : (𝓕 (weightedToBesselMap s f).toLp : Lp F 2 (volume : Measure E)) =
      (memLp_weightedToBessel f).toLp _ := by
    rw [weightedToBesselMap_toLp]
    exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
  rw [hF]
  exact (memLp_weightedToBessel f).coeFn_toLp

/-- Inverse isometry `angSobolevNorm s ((besselToWeightedCLE s).symm f) = ‖f‖`. -/
theorem angSobolevNorm_besselToWeightedCLE_symm (s : ℝ)
    (f : WeightedFourierSpace E F (angBesselWeight s)) :
    BesselPotentialSpace.angSobolevNorm s ((besselToWeightedCLE s).symm f) = ‖f‖ := by
  rw [← norm_besselToWeightedCLE, ContinuousLinearEquiv.apply_symm_apply]

end BesselBridge

end BeppoLevi
