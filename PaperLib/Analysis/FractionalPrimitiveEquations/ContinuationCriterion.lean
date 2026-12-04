module

public import PaperLib.Analysis.FractionalPrimitiveEquations.HydrostaticChannel

/-!
# Beale–Kato–Majda Continuation, Couette Shear Flows, and Channel Obstructions

Global Abdo–Lin–Tan Beale–Kato–Majda continuation statement on the periodic hydrostatic channel
$\Omega = \mathbb{T} \times [0, 1]$, direct strong-continuation eliminators and BKM integral
criterion monotonicity, stationary zero-mean Couette shear-flow witnesses $(z - 1/2, 1, 0)$ for
all admissible, classical smooth, strong, and enhanced-regularity channel predicates, and sharp
boundary obstructions for constant profiles, negative BKM bounds, and degenerate horizons $T = 0$.

## Main declarations

- `AbdoLinTanBKMContinuationStatement`,
  `AbdoLinTanBKMContinuationStatement.exists_strong_continuation`: global Abdo–Lin–Tan
  Beale–Kato–Majda continuation statement on `Set.univ` and direct strong-continuation eliminator.
- `SatisfiesBKMCriterionOn.mono_bound`, `SatisfiesBKMCriterionOn.mono_time`: upper-bound and
  subinterval monotonicity of the Beale–Kato–Majda integral criterion.
- `couetteVelocity`, `couetteVorticity`: stationary zero-mean Couette horizontal shear profile
  $u_{\mathrm{sh}}(x, z) = z - 1/2$ and constant vorticity $\omega_{\mathrm{sh}}(x, z) = 1$.
- `isAdmissibleInitialData_couette`, `isSmoothChannelSolutionOn_couette`,
  `hasDominatedSmoothInitialNorms_couette`, `isStrongChannelSolutionOn_couette`,
  `satisfiesEnhancedSolutionRegularity_couette`, `satisfiesBKMCriterionOn_couette`: unconditional
  Couette shear-flow witnesses across admissible, classical smooth, strong, enhanced-regularity,
  and BKM predicates.
- `not_memVerticalZeroMeanL2_const_one`, `not_isAdmissibleInitialData_const_one`,
  `not_satisfiesBKMCriterionOn_neg_bound`, `not_hasUniformSmoothBKMBound_neg_bound`,
  `not_existsStrongBKMChannelContinuation_zero_const_one`,
  `not_fractionalPEBKMContinuationFor_zero_horizon`: constant-profile, negative-bound, and
  zero-horizon boundary obstructions.
-/

@[expose] public section

section ContinuationCriterion

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal

/-- Global Abdo–Lin–Tan Beale–Kato–Majda continuation statement on `Set.univ`: for all $\nu > 0$,
$\alpha \in [1, 2]$, $T > 0$, and admissible initial data $(u_0, \omega_0, \zeta_0)$, under the
critical $\alpha = 1$ smallness guard $\|\omega_0\|_{L^\infty(\Omega)} < \nu$, every uniform smooth
BKM bound $B_{\mathrm{BKM}} \ge 0$ on $(0, T]$ yields strong BKM channel continuation on $[0, T]$.
-/
def AbdoLinTanBKMContinuationStatement : Prop := FractionalPEBKMContinuation Set.univ

/-- Definitional equality for `AbdoLinTanBKMContinuationStatement`. -/
lemma abdoLinTanBKMContinuationStatement_def :
    AbdoLinTanBKMContinuationStatement = FractionalPEBKMContinuation Set.univ := rfl

/-- Unfolding characterization of `AbdoLinTanBKMContinuationStatement`. -/
@[simp, grind =, nolint simpNF] lemma abdoLinTanBKMContinuationStatement_iff :
    AbdoLinTanBKMContinuationStatement ↔ FractionalPEBKMContinuation Set.univ := Iff.rfl

/-- Restrict `AbdoLinTanBKMContinuationStatement` from `Set.univ` to any initial-data class
$\mathcal{D}_0$. -/
theorem AbdoLinTanBKMContinuationStatement.fractionalPEBKMContinuation
    (hBKM : AbdoLinTanBKMContinuationStatement)
    (𝒟₀ : Set ((UnitAddCircle × ℝ → ℝ) × (UnitAddCircle × ℝ → ℝ) ×
      (UnitAddCircle × ℝ → ℝ))) :
    FractionalPEBKMContinuation 𝒟₀ :=
  (abdoLinTanBKMContinuationStatement_iff.mp hBKM).mono (subset_univ 𝒟₀)

/-- Instantiate `AbdoLinTanBKMContinuationStatement` at fixed $(\nu, \alpha, T)$ and admissible
initial data $(u_0, \omega_0, \zeta_0)$. -/
theorem AbdoLinTanBKMContinuationStatement.fractionalPEBKMContinuationFor
    (hBKM : AbdoLinTanBKMContinuationStatement) {ν α T : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    (hν : 0 < ν) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hT : 0 < T)
    (hadm : IsAdmissibleInitialData α u₀ ω₀ ζ₀) :
    FractionalPEBKMContinuationFor ν α T u₀ ω₀ ζ₀ :=
  (fractionalPEBKMContinuation_iff Set.univ).mp
    (abdoLinTanBKMContinuationStatement_iff.mp hBKM) ν α T u₀ ω₀ ζ₀ hν hα1 hα2 hT (mem_univ _) hadm

/-- Direct strong-solution continuation eliminator from `AbdoLinTanBKMContinuationStatement` under
the critical $\alpha = 1$ vorticity-smallness guard $\|\omega_0\|_{L^\infty(\Omega)} < \nu$ and a
uniform smooth BKM bound $B_{\mathrm{BKM}} \ge 0$ on $(0, T]$. -/
theorem AbdoLinTanBKMContinuationStatement.exists_strong_continuation
    (hBKM : AbdoLinTanBKMContinuationStatement) {ν α T B_bkm : ℝ}
    {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ} (hν : 0 < ν) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hT : 0 < T)
    (hadm : IsAdmissibleInitialData α u₀ ω₀ ζ₀)
    (hcrit : α = 1 → lpNorm ω₀ ∞ channelMeasure < ν) (hB : 0 ≤ B_bkm)
    (hsmooth : HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀) :
    ExistsStrongBKMChannelContinuation ν α T u₀ ω₀ ζ₀ :=
  (fractionalPEBKMContinuationFor_iff ν α T u₀ ω₀ ζ₀).mp
    (hBKM.fractionalPEBKMContinuationFor hν hα1 hα2 hT hadm) (fun h1 _ ↦ hcrit h1)
    B_bkm hB hsmooth

/-- Monotonicity of `SatisfiesBKMCriterionOn` in the upper bound $B_1 \le B_2$. -/
theorem SatisfiesBKMCriterionOn.mono_bound {α T B₁ B₂ : ℝ}
    {ω : ℝ → UnitAddCircle × ℝ → ℝ} (hB : B₁ ≤ B₂)
    (h : SatisfiesBKMCriterionOn α T B₁ ω) :
    SatisfiesBKMCriterionOn α T B₂ ω := by
  rw [satisfiesBKMCriterionOn_iff] at h ⊢
  exact ⟨h.1.trans hB, h.2.1, h.2.2.1, h.2.2.2.trans hB⟩

/-- Subinterval monotonicity of `SatisfiesBKMCriterionOn` for $T_1 \le T_2$. -/
theorem SatisfiesBKMCriterionOn.mono_time {α T₁ T₂ B : ℝ}
    {ω : ℝ → UnitAddCircle × ℝ → ℝ} (hT : T₁ ≤ T₂)
    (h : SatisfiesBKMCriterionOn α T₂ B ω) :
    SatisfiesBKMCriterionOn α T₁ B ω := by
  rw [satisfiesBKMCriterionOn_iff] at h ⊢
  rcases h with ⟨hB, hdom, hint, hle⟩
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  exact ⟨hB, ae_restrict_of_ae_restrict_of_subset hsub hdom, hint.mono_set hsub,
    (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)).trans hle⟩

/-- Stationary zero-mean Couette horizontal shear velocity $u_{\mathrm{sh}}(x, z) = z - 1/2$ on
`UnitAddCircle × ℝ`. -/
noncomputable def couetteVelocity (q : UnitAddCircle × ℝ) : ℝ := q.2 - 1 / 2

/-- Pointwise evaluation formula for `couetteVelocity`. -/
@[simp, grind =] lemma couetteVelocity_apply (q : UnitAddCircle × ℝ) :
    couetteVelocity q = q.2 - 1 / 2 := rfl

/-- Functional definitional equality for `couetteVelocity`. -/
lemma couetteVelocity_def : couetteVelocity = fun q : UnitAddCircle × ℝ ↦ q.2 - 1 / 2 := rfl

/-- Stationary Couette hydrostatic vorticity $\omega_{\mathrm{sh}}(x, z) = 1$ on
`UnitAddCircle × ℝ`. -/
def couetteVorticity : UnitAddCircle × ℝ → ℝ := fun _ ↦ 1

/-- Pointwise evaluation formula for `couetteVorticity`. -/
@[simp, grind =] lemma couetteVorticity_apply (q : UnitAddCircle × ℝ) :
    couetteVorticity q = 1 := rfl

/-- Functional definitional equality for `couetteVorticity`. -/
lemma couetteVorticity_def : couetteVorticity = fun _ : UnitAddCircle × ℝ ↦ 1 := rfl

private lemma integral_zero_one_sub_half : (∫ z in (0 : ℝ)..1, z - 1 / 2) = 0 := by
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y * y / 2 - y / 2) (z - 1 / 2) z := fun z _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y * y / 2 - y / 2) ((1 * z + z * 1) / 2 - 1 / 2) z :=
      (((hasDerivAt_id z).mul (hasDerivAt_id z)).div_const 2).sub
        ((hasDerivAt_id z).div_const 2)
    rwa [show (1 * z + z * 1) / 2 - 1 / 2 = z - 1 / 2 by ring] at hd
  have hint : IntervalIntegrable (fun z : ℝ ↦ z - 1 / 2) volume 0 1 :=
    (continuous_id.sub continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

private lemma memLp_couetteVelocity (p : ℝ≥0∞) : MemLp couetteVelocity p channelMeasure := by
  refine MemLp.of_bound (continuous_snd.sub continuous_const).aestronglyMeasurable 1 ?_
  filter_upwards [ae_snd_mem_Icc_channelMeasure] with q hq
  rw [couetteVelocity_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Non-degeneracy: `couetteVelocity` does not vanish almost everywhere under `channelMeasure`. -/
theorem not_ae_eq_zero_couetteVelocity : ¬ (couetteVelocity =ᵐ[channelMeasure] 0) := by
  intro hae
  let S : Set (UnitAddCircle × ℝ) := univ ×ˢ Ioo (3 / 4 : ℝ) 1
  have hS_pos : 0 < channelMeasure S := by
    rw [channelMeasure_prod, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
      measure_univ, one_mul, verticalMeasure_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (by norm_num) le_rfl)), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hsub : S ⊆ {q : UnitAddCircle × ℝ | couetteVelocity q ≠ 0} := by
    intro q hq hq0; rw [couetteVelocity_apply] at hq0; linarith [hq.2.1]
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- `couetteVelocity` belongs to the vertical zero-mean space $\mathsf{H}$
(`MemVerticalZeroMeanL2`). -/
theorem memVerticalZeroMeanL2_couetteVelocity : MemVerticalZeroMeanL2 couetteVelocity := by
  rw [memVerticalZeroMeanL2_iff]
  refine ⟨memLp_couetteVelocity 2, fun _ ↦ ?_⟩
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [couetteVelocity_apply]
  exact integral_zero_one_sub_half

/-- `couetteVelocity` has weak vertical derivative `couetteVorticity` on $\Omega$. -/
theorem hasVerticalWeakDerivOnChannel_couetteVelocity :
    HasVerticalWeakDerivOnChannel couetteVelocity couetteVorticity := by
  rw [hasVerticalWeakDerivOnChannel_iff]
  intro _ φ hφ hsupp
  have hφ0 : φ 0 = 0 := hsupp 0 (by simp)
  have hφ1 : φ 1 = 0 := hsupp 1 (by simp)
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [couetteVelocity_apply, couetteVorticity_apply, one_mul]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (y - 1 / 2) * φ y) (1 * φ z + (z - 1 / 2) * deriv φ z) z :=
    fun z _ ↦ ((hasDerivAt_id z).sub_const (1 / 2)).mul
      ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
  have hint1 : IntervalIntegrable φ volume 0 1 := hφ.continuous.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun z ↦ (z - 1 / 2) * deriv φ z) volume 0 1 :=
    ((continuous_id.sub continuous_const).mul
      (hφ.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint1.const_mul 1).add hint2)
  simp only [one_mul, hφ1, hφ0, mul_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- Unconditional admissibility of the Couette shear-flow initial triple
$(u_{\mathrm{sh}}, \omega_{\mathrm{sh}}, 0)$ for every $\alpha > 0$. -/
theorem isAdmissibleInitialData_couette {α : ℝ} (hα : 0 < α) :
    IsAdmissibleInitialData α couetteVelocity couetteVorticity 0 := by
  rw [isAdmissibleInitialData_iff]
  exact ⟨memVerticalZeroMeanL2_couetteVelocity,
    couetteVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero (deltaMinExponent_pos hα).ne'
      (fun z ↦ z - 1 / 2),
    hasVerticalWeakDerivOnChannel_couetteVelocity,
    couetteVorticity_def ▸ memLp_const 1,
    couetteVorticity_def ▸ memHorizFracL2_const ((3 - 2 * α) / 2) 1,
    couetteVorticity_def ▸ hasVerticalWeakDerivOnChannel_const 1,
    MemLp.zero⟩

/-- Stationary Couette shear flow $(z - 1/2, 0)$ is a classical smooth channel solution on
$[0, T_1]$ for every $\alpha > 0$ and $\nu, T_1 \in \mathbb{R}$. -/
theorem isSmoothChannelSolutionOn_couette {ν α T₁ : ℝ} (hα : 0 < α) :
    IsSmoothChannelSolutionOn ν α T₁ (fun _ _ z ↦ z - 1 / 2) (fun _ _ ↦ 0) := by
  rw [isSmoothChannelSolutionOn_iff]
  refine ⟨(contDiff_snd.comp contDiff_snd).sub contDiff_const, contDiff_const,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ integral_zero_one_sub_half, fun t _ x z _ ↦ ?_⟩
  have hvel : smoothChannelVelocity (fun _ _ ζ ↦ ζ - 1 / 2) t = fun q ↦ q.2 - 1 / 2 := by
    ext q; rw [smoothChannelVelocity_apply]
  have h0 : horizFracChannel α (smoothChannelVelocity (fun _ _ ζ ↦ ζ - 1 / 2) t) = 0 := by
    rw [hvel]; exact horizFracChannel_zOnly_of_ne_zero hα.ne' (fun ζ ↦ ζ - 1 / 2)
  rw [h0]; simp [deriv_const]

/-- Stationary Couette shear flow $U_{\mathrm{sh}}(t, x, z) = z - 1/2$ satisfies
`HasDominatedSmoothInitialNorms` relative to $(u_{\mathrm{sh}}, \omega_{\mathrm{sh}}, 0)$. -/
theorem hasDominatedSmoothInitialNorms_couette :
    HasDominatedSmoothInitialNorms couetteVelocity couetteVorticity 0
      (fun _ _ z ↦ z - 1 / 2) := by
  have hv : smoothChannelVelocity (fun _ _ z ↦ z - 1 / 2) 0 = couetteVelocity := by
    ext q; rw [smoothChannelVelocity_apply, couetteVelocity_apply]
  have hω : smoothChannelVorticity (fun _ _ z ↦ z - 1 / 2) 0 = couetteVorticity := by
    ext q; simp [smoothChannelVorticity_apply, couetteVorticity_apply]
  have hζ : smoothChannelVertDerivVorticity (fun _ _ z ↦ z - 1 / 2) 0 = 0 := by
    ext q; simp [smoothChannelVertDerivVorticity_apply]
  rw [hasDominatedSmoothInitialNorms_iff, hv, hω, hζ]
  have hnn1 : 0 ≤ lpNorm couetteVelocity 2 channelMeasure := lpNorm_nonneg
  refine ⟨by linarith, fun s _ ↦ ?_, le_rfl, le_rfl, fun _ _ ↦ le_rfl, le_rfl⟩
  have hnn2 : 0 ≤ lpNorm (horizFracChannel s couetteVelocity) 2 channelMeasure := lpNorm_nonneg
  linarith

/-- Stationary Couette shear flow $(t \mapsto u_{\mathrm{sh}}, t \mapsto \omega_{\mathrm{sh}})$
is a strong channel solution on $[0, T]$ for every $\alpha > 0$ and $\nu, T \in \mathbb{R}$. -/
theorem isStrongChannelSolutionOn_couette {ν α T : ℝ} (hα : 0 < α) :
    IsStrongChannelSolutionOn ν α T couetteVelocity
      (fun _ ↦ couetteVelocity) (fun _ ↦ couetteVorticity) := by
  have hα2 : α / 2 ≠ 0 := (half_pos hα).ne'
  have hLα : horizFracChannel α couetteVelocity = 0 :=
    couetteVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hα.ne' (fun z ↦ z - 1 / 2)
  have hLα2 : horizFracChannel (α / 2) couetteVelocity = 0 :=
    couetteVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hα2 (fun z ↦ z - 1 / 2)
  have hLω : horizFracChannel (α / 2) couetteVorticity = 0 :=
    couetteVorticity_def ▸ horizFracChannel_zOnly_of_ne_zero hα2 (fun _ ↦ 1)
  have hdx : ∀ z : ℝ, circleHorizDeriv (fun x : UnitAddCircle ↦ couetteVelocity (x, z)) = 0 :=
    fun z ↦ circleHorizDeriv_const (z - 1 / 2)
  have hw : verticalVelocity couetteVelocity = 0 :=
    couetteVelocity_def ▸ verticalVelocity_zOnly (fun z ↦ z - 1 / 2)
  rw [isStrongChannelSolutionOn_iff]
  refine ⟨fun _ _ ↦ memVerticalZeroMeanL2_couetteVelocity,
    fun _ _ ↦ hasVerticalWeakDerivOnChannel_couetteVelocity,
    EventuallyEq.rfl,
    fun _ _ ↦ by simp only [sub_self, lpNorm_zero]; exact continuousOn_const,
    fun _ _ ↦ couetteVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hα2 (fun z ↦ z - 1 / 2),
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [hLα2]⟩,
    fun _ _ ↦ couetteVorticity_def ▸ memLp_const 1,
    ⟨lpNorm couetteVorticity ∞ channelMeasure, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    Eventually.of_forall fun _ ↦
      couetteVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hα.ne' (fun z ↦ z - 1 / 2),
    Eventually.of_forall fun _ ↦ couetteVorticity_def ▸ memHorizFracL2_const (α / 2) 1,
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun z ↦
      (summableCircleMultiplier_const horizDerivSymbol (z - 1 / 2)).memCircleMultiplierDomain,
    by simp [hLα],
    by simp [hLω],
    fun φ ψ χ hφ hφT _ _ _ ↦ ?_⟩
  simp only [hdx, Pi.zero_apply, mul_zero, hw, zero_mul, add_zero, hLα]
  simp only [couetteVelocity_apply]
  let I : ℝ := ∫ q, (q.2 - 1 / 2) * ψ q.1 * χ q.2 ∂channelMeasure
  have hinner : ∀ t : ℝ,
      (∫ q, -(q.2 - 1 / 2) * deriv φ t * ψ q.1 * χ q.2 ∂channelMeasure) =
        (-deriv φ t) * I := fun t ↦ by
    have hfn : (fun q : UnitAddCircle × ℝ ↦ -(q.2 - 1 / 2) * deriv φ t * ψ q.1 * χ q.2) =
        fun q ↦ (-deriv φ t) * ((q.2 - 1 / 2) * ψ q.1 * χ q.2) := by ext q; ring
    rw [hfn, integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).neg)
    ((hφ.continuous_deriv le_rfl).neg.intervalIntegrable 0 T)
  rw [hftc]; simp only [Pi.neg_apply, hφT, neg_zero, zero_sub, neg_neg]; rfl

/-- Stationary Couette shear flow $(t \mapsto u_{\mathrm{sh}}, t \mapsto \omega_{\mathrm{sh}},
t \mapsto 0)$ satisfies `SatisfiesEnhancedSolutionRegularity` on $[0, T]$ for every $\alpha > 0$. -/
theorem satisfiesEnhancedSolutionRegularity_couette {α T : ℝ} (hα : 0 < α) :
    SatisfiesEnhancedSolutionRegularity α T
      (fun _ ↦ couetteVelocity) (fun _ ↦ couetteVorticity) (fun _ ↦ 0) := by
  have hδ_pos : 0 < deltaMinExponent α := deltaMinExponent_pos hα
  have hδα_pos : 0 < deltaMinExponent α + α / 2 := add_pos hδ_pos (half_pos hα)
  have hLδ : horizFracChannel (deltaMinExponent α) couetteVelocity = 0 :=
    couetteVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hδ_pos.ne' (fun z ↦ z - 1 / 2)
  have hLδα : horizFracChannel (deltaMinExponent α + α / 2) couetteVelocity = 0 :=
    couetteVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hδα_pos.ne' (fun z ↦ z - 1 / 2)
  rw [satisfiesEnhancedSolutionRegularity_iff, hLδ, hLδα]
  exact ⟨fun _ _ ↦
      couetteVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hδ_pos.ne' (fun z ↦ z - 1 / 2),
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    Eventually.of_forall fun _ ↦
      couetteVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hδα_pos.ne' (fun z ↦ z - 1 / 2),
    by simp,
    fun _ _ ↦ couetteVorticity_def ▸ memLp_const 1,
    ⟨lpNorm couetteVorticity ∞ channelMeasure, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    fun _ _ ↦ couetteVorticity_def ▸ memHorizFracL2_const ((3 - 2 * α) / 2) 1,
    ⟨lpNorm (horizFracChannel ((3 - 2 * α) / 2) couetteVorticity) 2 channelMeasure,
      by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    Eventually.of_forall fun _ ↦ couetteVorticity_def ▸ memHorizFracL2_const ((3 - α) / 2) 1,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ couetteVorticity_def ▸ hasVerticalWeakDerivOnChannel_const 1,
    fun _ _ ↦ MemLp.zero,
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    Eventually.of_forall fun _ ↦ MemHorizFracL2.zero (α / 2),
    by simp⟩

/-- Stationary Couette vorticity satisfies `SatisfiesBKMCriterionOn` on $[0, T]$ for every
$\alpha \ne 3$ and $B \ge 0$. -/
theorem satisfiesBKMCriterionOn_couette {α T B : ℝ} (hα : α ≠ 3) (hB : 0 ≤ B) :
    SatisfiesBKMCriterionOn α T B (fun _ ↦ couetteVorticity) := by
  have hs : (3 - α) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα.symm) two_ne_zero
  have hL : horizFracChannel ((3 - α) / 2) couetteVorticity = 0 :=
    couetteVorticity_def ▸ horizFracChannel_zOnly_of_ne_zero hs (fun _ ↦ 1)
  rw [satisfiesBKMCriterionOn_iff]
  exact ⟨hB,
    Eventually.of_forall fun _ ↦ couetteVorticity_def ▸ memHorizFracL2_const ((3 - α) / 2) 1,
    by simp [hL], by simp [hL, hB]⟩

/-- Constant-profile obstruction for `MemVerticalZeroMeanL2`: the constant profile $1$ fails the
vertical zero-mean condition. -/
theorem not_memVerticalZeroMeanL2_const_one : ¬ MemVerticalZeroMeanL2 (fun _ ↦ 1) := by
  intro h; rw [memVerticalZeroMeanL2_iff] at h
  have h0 := h.2 0; simp [Measure.real] at h0

/-- Constant-profile inadmissibility: $(1, 0, 0)$ is not admissible initial data at any exponent
$\alpha \in \mathbb{R}$. -/
theorem not_isAdmissibleInitialData_const_one (α : ℝ) :
    ¬ IsAdmissibleInitialData α (fun _ ↦ 1) 0 0 := by
  intro h; rw [isAdmissibleInitialData_iff] at h
  exact not_memVerticalZeroMeanL2_const_one h.1

/-- Negative-bound obstruction for `SatisfiesBKMCriterionOn`: no vorticity history satisfies the
BKM criterion at $B_{\mathrm{BKM}} = -1$. -/
theorem not_satisfiesBKMCriterionOn_neg_bound (α T : ℝ) (ω : ℝ → UnitAddCircle × ℝ → ℝ) :
    ¬ SatisfiesBKMCriterionOn α T (-1) ω := by
  intro h; rw [satisfiesBKMCriterionOn_iff] at h; linarith [h.1]

/-- Negative-bound obstruction for `HasUniformSmoothBKMBound`: $B_{\mathrm{BKM}} = -1$ fails on
every positive horizon $T > 0$ at Couette initial data for $\alpha > 0$. -/
theorem not_hasUniformSmoothBKMBound_neg_bound (ν : ℝ) {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ¬ HasUniformSmoothBKMBound ν α T (-1) couetteVelocity couetteVorticity 0 := by
  intro h; rw [hasUniformSmoothBKMBound_iff] at h
  exact not_satisfiesBKMCriterionOn_neg_bound α T _
    (h T ⟨hT, le_rfl⟩ _ _ (isSmoothChannelSolutionOn_couette hα)
      hasDominatedSmoothInitialNorms_couette)

/-- Zero-horizon obstruction for `ExistsStrongBKMChannelContinuation` at $T = 0$ and constant
initial datum $u_0 \equiv 1$. -/
theorem not_existsStrongBKMChannelContinuation_zero_const_one (ν α : ℝ) :
    ¬ ExistsStrongBKMChannelContinuation ν α 0 (fun _ ↦ 1) 0 0 := by
  intro h; rw [existsStrongBKMChannelContinuation_iff] at h
  rcases h with ⟨u, ω, _, hstrong, _⟩
  rw [isStrongChannelSolutionOn_iff] at hstrong
  rcases hstrong with ⟨hH, _, hu0, _⟩
  have h0 : (∫ q, u 0 q ∂channelMeasure) = 0 :=
    (hH 0 (by simp)).integral_channelMeasure_eq_zero
  have h1 : (∫ q, u 0 q ∂channelMeasure) = 1 := by
    rw [integral_congr_ae hu0]; simp [Measure.real]
  linarith

/-- Zero-horizon obstruction for `FractionalPEBKMContinuationFor` at $T = 0$ and constant initial
triple $(1, 0, 0)$. -/
theorem not_fractionalPEBKMContinuationFor_zero_horizon (ν α : ℝ) :
    ¬ FractionalPEBKMContinuationFor ν α 0 (fun _ ↦ 1) 0 0 := by
  intro hcont; rw [fractionalPEBKMContinuationFor_iff] at hcont
  refine not_existsStrongBKMChannelContinuation_zero_const_one ν α
    (hcont (fun _ hν ↦ by simpa [lpNorm] using hν) 0 le_rfl ?_)
  rw [hasUniformSmoothBKMBound_iff]
  exact fun _ hT₁ _ _ _ _ ↦ (lt_irrefl (0 : ℝ) (hT₁.1.trans_le hT₁.2)).elim

end FractionalPrimitiveEquations

end ContinuationCriterion
