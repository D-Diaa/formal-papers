module

public import PaperLib.Analysis.FractionalPrimitiveEquations.ContinuationCriterion


/-!
# Abdo–Lin–Tan Beale–Kato–Majda Continuation Pillar and Poiseuille Shear Witnesses

This module pairs a (under standard Lean axioms) stationary parabolic Poiseuille shear-flow witness
family and
general-horizon channel-admissibility sharpness obstructions with the canonical Abdo–Lin–Tan
Beale–Kato–Majda continuation `megatheorem` pillar and its unconditional `@[megatheorem_corollary]`
corollaries for the two-dimensional incompressible primitive equations with horizontal fractional
dissipation $\nu \Lambda_h^\alpha u$ on the periodic hydrostatic channel
$\Omega = \mathbb{T} \times [0, 1]$:

1. **Parabolic Poiseuille shear flow and general-horizon sharpness (under standard Lean axioms)**:
   `poiseuilleVelocity`, `poiseuilleVorticity`, and `poiseuilleVertDerivVorticity` construct the
   stationary zero-mean triple $(z^2 - z + 1/6, 2z - 1, 2)$ in which all three fields are
   non-vanishing $\mu_\Omega$-almost everywhere, verifying admissibility, classical smooth
   solution, dominated initial norms, strong solution, enhanced regularity, and the BKM criterion
   unconditionally; `not_isStrongChannelSolutionOn_const_one` and
   `not_existsStrongBKMChannelContinuation_const_one` show sharpness of the vertical zero-mean
   admissibility condition for every horizon $T \ge 0$.
2. **Canonical Abdo–Lin–Tan / Tan–Ye BKM continuation megatheorem and corollaries**:
   `AbdoLinTanBKMContinuationStatement` (Abdo–Lin–Tan 2025, `arXiv:2508.12883`; Tan–Ye 2025,
   `arXiv:2511.02723`) asserts `FractionalPEBKMContinuationFor ν α T u₀ ω₀ ζ₀` for all $\nu > 0$,
   $\alpha \in [1, 2]$, $T > 0$, and admissible initial data $(u_0, \omega_0, \zeta_0)$, yielding
   global and subset-scoped continuation, direct strong continuation, critical ($\alpha = 1$) and
   horizontal-Laplacian ($\alpha = 2$) endpoint specializations, and unconditional a.e. uniqueness
   among strong solutions satisfying the BKM criterion.

## Main declarations

- `poiseuilleVelocity`, `poiseuilleVorticity`, `poiseuilleVertDerivVorticity`: stationary parabolic
  Poiseuille shear profile $(z^2 - z + 1/6, 2z - 1, 2)$ on `UnitAddCircle × ℝ`.
- `not_ae_eq_zero_poiseuilleVelocity`, `not_ae_eq_zero_poiseuilleVorticity`,
  `not_ae_eq_zero_poiseuilleVertDerivVorticity`, `memVerticalZeroMeanL2_poiseuilleVelocity`,
  `hasVerticalWeakDerivOnChannel_poiseuilleVelocity`,
  `hasVerticalWeakDerivOnChannel_poiseuilleVorticity`, `isAdmissibleInitialData_poiseuille`,
  `isSmoothChannelSolutionOn_poiseuille`, `hasDominatedSmoothInitialNorms_poiseuille`,
  `isStrongChannelSolutionOn_poiseuille`, `satisfiesEnhancedSolutionRegularity_poiseuille`,
  `satisfiesBKMCriterionOn_poiseuille`: proved under standard Lean axioms, Poiseuille shear-flow
  witnesses across all
  hydrostatic channel predicates.
- `not_isStrongChannelSolutionOn_const_one`, `not_existsStrongBKMChannelContinuation_const_one`:
  proved under standard Lean axioms, general-$T$ ($T \ge 0$) inadmissibility sharpness
  obstructions.
- `AbdoLinTanBKMContinuationStatement`: canonical `megatheorem` pillar for the Abdo–Lin–Tan
  Beale–Kato–Majda continuation theorem.
- `abdoLinTanBKMContinuationStatement`, `fractionalPEBKMContinuation_of_subset`,
  `existsStrongBKMChannelContinuation_of_uniformSmoothBKMBound`,
  `existsStrongBKMChannelContinuation_critical_one`,
  `existsStrongBKMChannelContinuation_laplacian_two`, `strongChannelSolution_ae_eq_of_bkm`:
  unconditional `@[megatheorem_corollary]` corollaries.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal

section PoiseuilleWitnessesAndSharpness

/-- Stationary zero-mean parabolic Poiseuille horizontal shear velocity
$u_{\mathrm{P}}(x, z) = z^2 - z + 1/6$ on `UnitAddCircle × ℝ`. -/
noncomputable def poiseuilleVelocity (q : UnitAddCircle × ℝ) : ℝ := q.2 ^ 2 - q.2 + 1 / 6

/-- Pointwise evaluation formula for `poiseuilleVelocity`. -/
@[simp, grind =] lemma poiseuilleVelocity_apply (q : UnitAddCircle × ℝ) :
    poiseuilleVelocity q = q.2 ^ 2 - q.2 + 1 / 6 := rfl

/-- Functional definitional equality for `poiseuilleVelocity`. -/
lemma poiseuilleVelocity_def :
    poiseuilleVelocity = fun q : UnitAddCircle × ℝ ↦ q.2 ^ 2 - q.2 + 1 / 6 := rfl

/-- Stationary parabolic Poiseuille hydrostatic vorticity $\omega_{\mathrm{P}}(x, z) = 2z - 1$ on
`UnitAddCircle × ℝ`. -/
noncomputable def poiseuilleVorticity (q : UnitAddCircle × ℝ) : ℝ := 2 * q.2 - 1

/-- Pointwise evaluation formula for `poiseuilleVorticity`. -/
@[simp, grind =] lemma poiseuilleVorticity_apply (q : UnitAddCircle × ℝ) :
    poiseuilleVorticity q = 2 * q.2 - 1 := rfl

/-- Functional definitional equality for `poiseuilleVorticity`. -/
lemma poiseuilleVorticity_def :
    poiseuilleVorticity = fun q : UnitAddCircle × ℝ ↦ 2 * q.2 - 1 := rfl

/-- Stationary parabolic Poiseuille vertical vorticity derivative $\zeta_{\mathrm{P}}(x, z) = 2$ on
`UnitAddCircle × ℝ`. -/
def poiseuilleVertDerivVorticity : UnitAddCircle × ℝ → ℝ := fun _ ↦ 2

/-- Pointwise evaluation formula for `poiseuilleVertDerivVorticity`. -/
@[simp, grind =] lemma poiseuilleVertDerivVorticity_apply (q : UnitAddCircle × ℝ) :
    poiseuilleVertDerivVorticity q = 2 := rfl

/-- Functional definitional equality for `poiseuilleVertDerivVorticity`. -/
lemma poiseuilleVertDerivVorticity_def :
    poiseuilleVertDerivVorticity = fun _ : UnitAddCircle × ℝ ↦ 2 := rfl

private lemma channelMeasure_univ_prod_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < channelMeasure ((univ : Set UnitAddCircle) ×ˢ Ioo a b) := by
  rw [channelMeasure_prod, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    measure_univ, one_mul, verticalMeasure_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma hasDerivAt_poiseuille (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 - y + 1 / 6) (2 * z - 1) z := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - y + 1 / 6)
      (((2 : ℕ) : ℝ) * z ^ (2 - 1) - 1) z :=
    ((hasDerivAt_pow 2 z).sub (hasDerivAt_id z)).add_const (1 / 6 : ℝ)
  rwa [show ((2 : ℕ) : ℝ) * z ^ (2 - 1) - 1 = 2 * z - 1 by norm_num] at hd

private lemma hasDerivAt_poiseuilleVort (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 z := by
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) (2 * 1) z :=
    ((hasDerivAt_id z).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  rwa [mul_one] at hd

private lemma integral_zero_one_poiseuille : (∫ z in (0 : ℝ)..1, z ^ 2 - z + 1 / 6) = 0 := by
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3 - y ^ 2 / 2 + y / 6) (z ^ 2 - z + 1 / 6) z :=
    fun z _ ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
          (((3 : ℕ) : ℝ) * z ^ (3 - 1) / 3 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 + 1 / 6) z :=
        (((hasDerivAt_pow 3 z).div_const 3).sub ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_id z).div_const 6)
      rwa [show ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 3 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 + 1 / 6 =
        z ^ 2 - z + 1 / 6 by norm_num] at hd
  have hint : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 - z + 1 / 6) volume 0 1 :=
    (((continuous_id.pow 2).sub continuous_id).add continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma memLp_poiseuilleVelocity (p : ℝ≥0∞) :
    MemLp poiseuilleVelocity p channelMeasure := by
  refine MemLp.of_bound
    (((continuous_snd.pow 2).sub continuous_snd).add continuous_const).aestronglyMeasurable 1 ?_
  filter_upwards [ae_snd_mem_Icc_channelMeasure] with q hq
  rw [poiseuilleVelocity_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by nlinarith [hq.1, hq.2], by nlinarith [hq.1, hq.2]⟩

private lemma memLp_poiseuilleVorticity (p : ℝ≥0∞) :
    MemLp poiseuilleVorticity p channelMeasure := by
  refine MemLp.of_bound
    ((continuous_const.mul continuous_snd).sub continuous_const).aestronglyMeasurable 1 ?_
  filter_upwards [ae_snd_mem_Icc_channelMeasure] with q hq
  rw [poiseuilleVorticity_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private lemma memHorizFracL2_poiseuilleVorticity (s : ℝ) :
    MemHorizFracL2 s poiseuilleVorticity := by
  by_cases hs : s = 0
  · subst hs
    rw [memHorizFracL2_iff]
    refine ⟨Eventually.of_forall fun z ↦
        (summableCircleMultiplier_const _ (2 * z - 1)).memCircleMultiplierDomain, ?_⟩
    have heq : horizFracChannel 0 poiseuilleVorticity = poiseuilleVorticity := by
      ext q
      rw [horizFracChannel_apply, circleFracLaplacian_apply]
      simp only [poiseuilleVorticity_apply]
      rw [circleMultiplier_eq_re_tsum_of_summable
          (summableCircleMultiplier_const _ (2 * q.2 - 1)) q.1,
        tsum_eq_single 0]
      · simp [circleFourierCoeff_const]
      · intro k hk
        simp [circleFourierCoeff_const, hk]
    rw [heq]
    exact memLp_poiseuilleVorticity 2
  · exact poiseuilleVorticity_def ▸ memHorizFracL2_zOnly_of_ne_zero hs (fun z ↦ 2 * z - 1)

/-- Non-degeneracy: `poiseuilleVelocity` does not vanish almost everywhere under
`channelMeasure`. -/
theorem not_ae_eq_zero_poiseuilleVelocity : ¬ (poiseuilleVelocity =ᵐ[channelMeasure] 0) := by
  intro hae
  have hS_pos : 0 < channelMeasure ((univ : Set UnitAddCircle) ×ˢ Ioo (5 / 6 : ℝ) 1) :=
    channelMeasure_univ_prod_Ioo_pos (by norm_num) (by norm_num) le_rfl
  have hsub : (univ : Set UnitAddCircle) ×ˢ Ioo (5 / 6 : ℝ) 1 ⊆
      {q : UnitAddCircle × ℝ | poiseuilleVelocity q ≠ 0} := by
    intro q hq hq0
    rw [poiseuilleVelocity_apply] at hq0
    nlinarith [hq.2.1]
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- Non-degeneracy: `poiseuilleVorticity` does not vanish almost everywhere under
`channelMeasure`. -/
theorem not_ae_eq_zero_poiseuilleVorticity : ¬ (poiseuilleVorticity =ᵐ[channelMeasure] 0) := by
  intro hae
  have hS_pos : 0 < channelMeasure ((univ : Set UnitAddCircle) ×ˢ Ioo (3 / 4 : ℝ) 1) :=
    channelMeasure_univ_prod_Ioo_pos (by norm_num) (by norm_num) le_rfl
  have hsub : (univ : Set UnitAddCircle) ×ˢ Ioo (3 / 4 : ℝ) 1 ⊆
      {q : UnitAddCircle × ℝ | poiseuilleVorticity q ≠ 0} := by
    intro q hq hq0
    rw [poiseuilleVorticity_apply] at hq0
    linarith [hq.2.1]
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- Non-degeneracy: `poiseuilleVertDerivVorticity` does not vanish almost everywhere under
`channelMeasure`. -/
theorem not_ae_eq_zero_poiseuilleVertDerivVorticity :
    ¬ (poiseuilleVertDerivVorticity =ᵐ[channelMeasure] 0) := by
  intro hae
  have hS_pos : 0 < channelMeasure ((univ : Set UnitAddCircle) ×ˢ Ioo (0 : ℝ) 1) :=
    channelMeasure_univ_prod_Ioo_pos le_rfl zero_lt_one le_rfl
  have hsub : (univ : Set UnitAddCircle) ×ˢ Ioo (0 : ℝ) 1 ⊆
      {q : UnitAddCircle × ℝ | poiseuilleVertDerivVorticity q ≠ 0} := by
    intro q _ hq0
    rw [poiseuilleVertDerivVorticity_apply] at hq0
    norm_num at hq0
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- `poiseuilleVelocity` belongs to the vertical zero-mean space $\mathsf{H}$
(`MemVerticalZeroMeanL2`). -/
theorem memVerticalZeroMeanL2_poiseuilleVelocity : MemVerticalZeroMeanL2 poiseuilleVelocity := by
  rw [memVerticalZeroMeanL2_iff]
  refine ⟨memLp_poiseuilleVelocity 2, fun _ ↦ ?_⟩
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [poiseuilleVelocity_apply]
  exact integral_zero_one_poiseuille

/-- `poiseuilleVelocity` has weak vertical derivative `poiseuilleVorticity` on $\Omega$. -/
theorem hasVerticalWeakDerivOnChannel_poiseuilleVelocity :
    HasVerticalWeakDerivOnChannel poiseuilleVelocity poiseuilleVorticity := by
  rw [hasVerticalWeakDerivOnChannel_iff]
  intro _ φ hφ hsupp
  have hφ0 : φ 0 = 0 := hsupp 0 (by simp)
  have hφ1 : φ 1 = 0 := hsupp 1 (by simp)
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [poiseuilleVelocity_apply, poiseuilleVorticity_apply]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (y ^ 2 - y + 1 / 6) * φ y)
        ((2 * z - 1) * φ z + (z ^ 2 - z + 1 / 6) * deriv φ z) z := fun z _ ↦
    (hasDerivAt_poiseuille z).mul ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
  have hint1 : IntervalIntegrable (fun z ↦ (2 * z - 1) * φ z) volume 0 1 :=
    (((continuous_const.mul continuous_id).sub continuous_const).mul
      hφ.continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun z ↦ (z ^ 2 - z + 1 / 6) * deriv φ z) volume 0 1 :=
    ((((continuous_id.pow 2).sub continuous_id).add continuous_const).mul
      (hφ.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  simp only [hφ1, hφ0, mul_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- `poiseuilleVorticity` has weak vertical derivative `poiseuilleVertDerivVorticity` on
$\Omega$. -/
theorem hasVerticalWeakDerivOnChannel_poiseuilleVorticity :
    HasVerticalWeakDerivOnChannel poiseuilleVorticity poiseuilleVertDerivVorticity := by
  rw [hasVerticalWeakDerivOnChannel_iff]
  intro _ φ hφ hsupp
  have hφ0 : φ 0 = 0 := hsupp 0 (by simp)
  have hφ1 : φ 1 = 0 := hsupp 1 (by simp)
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [poiseuilleVorticity_apply, poiseuilleVertDerivVorticity_apply]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (2 * y - 1) * φ y) (2 * φ z + (2 * z - 1) * deriv φ z) z :=
    fun z _ ↦ (hasDerivAt_poiseuilleVort z).mul
      ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
  have hint1 : IntervalIntegrable (fun z ↦ 2 * φ z) volume 0 1 :=
    (continuous_const.mul hφ.continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun z ↦ (2 * z - 1) * deriv φ z) volume 0 1 :=
    (((continuous_const.mul continuous_id).sub continuous_const).mul
      (hφ.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  simp only [hφ1, hφ0, mul_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- Unconditional admissibility of the parabolic Poiseuille shear-flow initial triple
$(u_{\mathrm{P}}, \omega_{\mathrm{P}}, \zeta_{\mathrm{P}})$ for every $\alpha > 0$. -/
theorem isAdmissibleInitialData_poiseuille {α : ℝ} (hα : 0 < α) :
    IsAdmissibleInitialData α poiseuilleVelocity poiseuilleVorticity
      poiseuilleVertDerivVorticity := by
  rw [isAdmissibleInitialData_iff]
  exact ⟨memVerticalZeroMeanL2_poiseuilleVelocity,
    poiseuilleVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero (deltaMinExponent_pos hα).ne'
      (fun z ↦ z ^ 2 - z + 1 / 6),
    hasVerticalWeakDerivOnChannel_poiseuilleVelocity,
    memLp_poiseuilleVorticity ∞,
    memHorizFracL2_poiseuilleVorticity ((3 - 2 * α) / 2),
    hasVerticalWeakDerivOnChannel_poiseuilleVorticity,
    poiseuilleVertDerivVorticity_def ▸ memLp_const 2⟩

/-- Stationary parabolic Poiseuille shear flow $(z^2 - z + 1/6, 0)$ is a classical smooth channel
solution on $[0, T_1]$ for every $\alpha > 0$ and $\nu, T_1 \in \mathbb{R}$. -/
theorem isSmoothChannelSolutionOn_poiseuille {ν α T₁ : ℝ} (hα : 0 < α) :
    IsSmoothChannelSolutionOn ν α T₁ (fun _ _ z ↦ z ^ 2 - z + 1 / 6) (fun _ _ ↦ 0) := by
  rw [isSmoothChannelSolutionOn_iff]
  refine ⟨(((contDiff_snd.comp contDiff_snd).pow 2).sub
      (contDiff_snd.comp contDiff_snd)).add contDiff_const,
    contDiff_const, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ integral_zero_one_poiseuille,
    fun t _ x z _ ↦ ?_⟩
  have hvel : smoothChannelVelocity (fun _ _ ζ ↦ ζ ^ 2 - ζ + 1 / 6) t =
      fun q ↦ q.2 ^ 2 - q.2 + 1 / 6 := by
    ext q
    rw [smoothChannelVelocity_apply]
  have h0 : horizFracChannel α (smoothChannelVelocity (fun _ _ ζ ↦ ζ ^ 2 - ζ + 1 / 6) t) = 0 := by
    rw [hvel]
    exact horizFracChannel_zOnly_of_ne_zero hα.ne' (fun ζ ↦ ζ ^ 2 - ζ + 1 / 6)
  rw [h0]
  simp [deriv_const]

/-- Stationary parabolic Poiseuille shear flow $U_{\mathrm{P}}(t, x, z) = z^2 - z + 1/6$ satisfies
`HasDominatedSmoothInitialNorms` relative to
$(u_{\mathrm{P}}, \omega_{\mathrm{P}}, \zeta_{\mathrm{P}})$. -/
theorem hasDominatedSmoothInitialNorms_poiseuille :
    HasDominatedSmoothInitialNorms poiseuilleVelocity poiseuilleVorticity
      poiseuilleVertDerivVorticity (fun _ _ z ↦ z ^ 2 - z + 1 / 6) := by
  have hdz : ∀ z : ℝ, deriv (fun ζ : ℝ ↦ ζ ^ 2 - ζ + 1 / 6) z = 2 * z - 1 :=
    fun z ↦ (hasDerivAt_poiseuille z).deriv
  have hv : smoothChannelVelocity (fun _ _ z ↦ z ^ 2 - z + 1 / 6) 0 = poiseuilleVelocity := by
    ext q
    rw [smoothChannelVelocity_apply, poiseuilleVelocity_apply]
  have hω : smoothChannelVorticity (fun _ _ z ↦ z ^ 2 - z + 1 / 6) 0 = poiseuilleVorticity := by
    ext q
    rw [smoothChannelVorticity_apply, poiseuilleVorticity_apply, hdz]
  have hζ : smoothChannelVertDerivVorticity (fun _ _ z ↦ z ^ 2 - z + 1 / 6) 0 =
      poiseuilleVertDerivVorticity := by
    ext q
    rw [smoothChannelVertDerivVorticity_apply, poiseuilleVertDerivVorticity_apply]
    simp_rw [hdz]
    exact (hasDerivAt_poiseuilleVort q.2).deriv
  rw [hasDominatedSmoothInitialNorms_iff, hv, hω, hζ]
  have hnn1 : 0 ≤ lpNorm poiseuilleVelocity 2 channelMeasure := lpNorm_nonneg
  refine ⟨by linarith, fun s _ ↦ ?_, le_rfl, le_rfl, fun _ _ ↦ le_rfl, le_rfl⟩
  have hnn2 : 0 ≤ lpNorm (horizFracChannel s poiseuilleVelocity) 2 channelMeasure := lpNorm_nonneg
  linarith

/-- Stationary parabolic Poiseuille shear flow $(t \mapsto u_{\mathrm{P}}, t \mapsto
\omega_{\mathrm{P}})$ is a strong channel solution on $[0, T]$ for every $\alpha > 0$ and
$\nu, T \in \mathbb{R}$. -/
theorem isStrongChannelSolutionOn_poiseuille {ν α T : ℝ} (hα : 0 < α) :
    IsStrongChannelSolutionOn ν α T poiseuilleVelocity
      (fun _ ↦ poiseuilleVelocity) (fun _ ↦ poiseuilleVorticity) := by
  have hα2 : α / 2 ≠ 0 := (half_pos hα).ne'
  have hLα : horizFracChannel α poiseuilleVelocity = 0 :=
    poiseuilleVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hα.ne' (fun z ↦ z ^ 2 - z + 1 / 6)
  have hLα2 : horizFracChannel (α / 2) poiseuilleVelocity = 0 :=
    poiseuilleVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hα2 (fun z ↦ z ^ 2 - z + 1 / 6)
  have hLω : horizFracChannel (α / 2) poiseuilleVorticity = 0 :=
    poiseuilleVorticity_def ▸ horizFracChannel_zOnly_of_ne_zero hα2 (fun z ↦ 2 * z - 1)
  have hdx : ∀ z : ℝ, circleHorizDeriv (fun x : UnitAddCircle ↦ poiseuilleVelocity (x, z)) = 0 :=
    fun z ↦ circleHorizDeriv_const (z ^ 2 - z + 1 / 6)
  have hw : verticalVelocity poiseuilleVelocity = 0 :=
    poiseuilleVelocity_def ▸ verticalVelocity_zOnly (fun z ↦ z ^ 2 - z + 1 / 6)
  rw [isStrongChannelSolutionOn_iff]
  refine ⟨fun _ _ ↦ memVerticalZeroMeanL2_poiseuilleVelocity,
    fun _ _ ↦ hasVerticalWeakDerivOnChannel_poiseuilleVelocity,
    EventuallyEq.rfl,
    fun _ _ ↦ by simp only [sub_self, lpNorm_zero]; exact continuousOn_const,
    fun _ _ ↦ poiseuilleVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hα2
      (fun z ↦ z ^ 2 - z + 1 / 6),
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [hLα2]⟩,
    fun _ _ ↦ memLp_poiseuilleVorticity ∞,
    ⟨lpNorm poiseuilleVorticity ∞ channelMeasure, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    Eventually.of_forall fun _ ↦
      poiseuilleVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hα.ne' (fun z ↦ z ^ 2 - z + 1 / 6),
    Eventually.of_forall fun _ ↦ memHorizFracL2_poiseuilleVorticity (α / 2),
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun z ↦
      (summableCircleMultiplier_const horizDerivSymbol
        (z ^ 2 - z + 1 / 6)).memCircleMultiplierDomain,
    by simp [hLα],
    by simp [hLω],
    fun φ ψ χ hφ hφT _ _ _ ↦ ?_⟩
  simp only [hdx, Pi.zero_apply, mul_zero, hw, zero_mul, add_zero, hLα]
  simp only [poiseuilleVelocity_apply]
  let I : ℝ := ∫ q, (q.2 ^ 2 - q.2 + 1 / 6) * ψ q.1 * χ q.2 ∂channelMeasure
  have hinner : ∀ t : ℝ,
      (∫ q, -(q.2 ^ 2 - q.2 + 1 / 6) * deriv φ t * ψ q.1 * χ q.2 ∂channelMeasure) =
        (-deriv φ t) * I := fun t ↦ by
    have hfn : (fun q : UnitAddCircle × ℝ ↦
          -(q.2 ^ 2 - q.2 + 1 / 6) * deriv φ t * ψ q.1 * χ q.2) =
        fun q ↦ (-deriv φ t) * ((q.2 ^ 2 - q.2 + 1 / 6) * ψ q.1 * χ q.2) := by
      ext q
      ring
    rw [hfn, integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).neg)
    ((hφ.continuous_deriv le_rfl).neg.intervalIntegrable 0 T)
  rw [hftc]
  simp only [Pi.neg_apply, hφT, neg_zero, zero_sub, neg_neg]
  rfl

/-- Stationary parabolic Poiseuille shear flow $(t \mapsto u_{\mathrm{P}}, t \mapsto
\omega_{\mathrm{P}}, t \mapsto \zeta_{\mathrm{P}})$ satisfies
`SatisfiesEnhancedSolutionRegularity` on $[0, T]$ for every $\alpha > 0$. -/
theorem satisfiesEnhancedSolutionRegularity_poiseuille {α T : ℝ} (hα : 0 < α) :
    SatisfiesEnhancedSolutionRegularity α T
      (fun _ ↦ poiseuilleVelocity) (fun _ ↦ poiseuilleVorticity)
      (fun _ ↦ poiseuilleVertDerivVorticity) := by
  have hδ_pos : 0 < deltaMinExponent α := deltaMinExponent_pos hα
  have hδα_pos : 0 < deltaMinExponent α + α / 2 := add_pos hδ_pos (half_pos hα)
  have hα2 : α / 2 ≠ 0 := (half_pos hα).ne'
  have hLδ : horizFracChannel (deltaMinExponent α) poiseuilleVelocity = 0 :=
    poiseuilleVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hδ_pos.ne'
      (fun z ↦ z ^ 2 - z + 1 / 6)
  have hLδα : horizFracChannel (deltaMinExponent α + α / 2) poiseuilleVelocity = 0 :=
    poiseuilleVelocity_def ▸ horizFracChannel_zOnly_of_ne_zero hδα_pos.ne'
      (fun z ↦ z ^ 2 - z + 1 / 6)
  have hLζ : horizFracChannel (α / 2) poiseuilleVertDerivVorticity = 0 :=
    poiseuilleVertDerivVorticity_def ▸ horizFracChannel_zOnly_of_ne_zero hα2 (fun _ ↦ 2)
  rw [satisfiesEnhancedSolutionRegularity_iff, hLδ, hLδα, hLζ]
  exact ⟨fun _ _ ↦
      poiseuilleVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hδ_pos.ne'
        (fun z ↦ z ^ 2 - z + 1 / 6),
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    Eventually.of_forall fun _ ↦
      poiseuilleVelocity_def ▸ memHorizFracL2_zOnly_of_ne_zero hδα_pos.ne'
        (fun z ↦ z ^ 2 - z + 1 / 6),
    by simp,
    fun _ _ ↦ memLp_poiseuilleVorticity ∞,
    ⟨lpNorm poiseuilleVorticity ∞ channelMeasure, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    fun _ _ ↦ memHorizFracL2_poiseuilleVorticity ((3 - 2 * α) / 2),
    ⟨lpNorm (horizFracChannel ((3 - 2 * α) / 2) poiseuilleVorticity) 2 channelMeasure,
      by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    Eventually.of_forall fun _ ↦ memHorizFracL2_poiseuilleVorticity ((3 - α) / 2),
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ hasVerticalWeakDerivOnChannel_poiseuilleVorticity,
    fun _ _ ↦ poiseuilleVertDerivVorticity_def ▸ memLp_const 2,
    ⟨lpNorm poiseuilleVertDerivVorticity 2 channelMeasure, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    Eventually.of_forall fun _ ↦ poiseuilleVertDerivVorticity_def ▸ memHorizFracL2_const (α / 2) 2,
    by simp⟩

/-- Stationary parabolic Poiseuille vorticity satisfies `SatisfiesBKMCriterionOn` on $[0, T]$ for
every $\alpha \ne 3$ and $B \ge 0$. -/
theorem satisfiesBKMCriterionOn_poiseuille {α T B : ℝ} (hα : α ≠ 3) (hB : 0 ≤ B) :
    SatisfiesBKMCriterionOn α T B (fun _ ↦ poiseuilleVorticity) := by
  have hs : (3 - α) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα.symm) two_ne_zero
  have hL : horizFracChannel ((3 - α) / 2) poiseuilleVorticity = 0 :=
    poiseuilleVorticity_def ▸ horizFracChannel_zOnly_of_ne_zero hs (fun z ↦ 2 * z - 1)
  rw [satisfiesBKMCriterionOn_iff]
  exact ⟨hB,
    Eventually.of_forall fun _ ↦ memHorizFracL2_poiseuilleVorticity ((3 - α) / 2),
    by simp [hL], by simp [hL, hB]⟩

/-- General-horizon inadmissibility sharpness for `IsStrongChannelSolutionOn`: no strong channel
solution exists on $[0, T]$ ($T \ge 0$) for the constant initial datum $u_0 \equiv 1$. -/
theorem not_isStrongChannelSolutionOn_const_one (ν α : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u ω : ℝ → UnitAddCircle × ℝ → ℝ) :
    ¬ IsStrongChannelSolutionOn ν α T (fun _ ↦ 1) u ω := by
  intro hstrong
  rw [isStrongChannelSolutionOn_iff] at hstrong
  rcases hstrong with ⟨hH, _, hu0, _⟩
  have h0 : (∫ q, u 0 q ∂channelMeasure) = 0 :=
    (hH 0 ⟨le_rfl, hT⟩).integral_channelMeasure_eq_zero
  have h1 : (∫ q, u 0 q ∂channelMeasure) = 1 := by
    rw [integral_congr_ae hu0]
    simp [Measure.real]
  linarith

/-- General-horizon inadmissibility sharpness for `ExistsStrongBKMChannelContinuation`: strong BKM
channel continuation fails on $[0, T]$ ($T \ge 0$) for the constant initial triple $(1, 0, 0)$. -/
theorem not_existsStrongBKMChannelContinuation_const_one (ν α : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ¬ ExistsStrongBKMChannelContinuation ν α T (fun _ ↦ 1) 0 0 := by
  intro h
  rw [existsStrongBKMChannelContinuation_iff] at h
  rcases h with ⟨u, ω, _, hstrong, _⟩
  exact not_isStrongChannelSolutionOn_const_one ν α hT u ω hstrong

end PoiseuilleWitnessesAndSharpness

section AbdoLinTanMegatheoremAndCorollaries

/-!
### Canonical Abdo–Lin–Tan / Tan–Ye Beale–Kato–Majda Continuation Pillar

For the two-dimensional incompressible primitive equations on the periodic hydrostatic channel
$\Omega = \mathbb{T} \times [0, 1]$ with horizontal fractional dissipation $\nu \Lambda_h^\alpha u$
($\nu > 0$, $\alpha \in [1, 2]$) and no vertical viscosity, Abdo, Lin, and Tan (2025,
*Well-posedness and ill-posedness of the primitive equations with fractional horizontal
dissipation*, preprint `arXiv:2508.12883`, Thm. 1.1 & BKM-type continuation criterion) and Tan and
Ye (2025, *Global well-posedness of the 2D primitive equations with fractional horizontal
dissipation*, preprint `arXiv:2511.02723`, Thm. 1.1, supplying the enhanced horizontal-regularity
exponent `deltaMinExponent α` $\delta_m(\alpha) = \max(\alpha / 2,
2(-\alpha^2 - \alpha + 3)/(3 - \alpha))$) establish that admissible initial data
$(u_0, \omega_0, \zeta_0)$ (satisfying the critical smallness guard
$\|\omega_0\|_{L^\infty(\Omega)} < \nu$ when $\alpha = 1$) admitting a uniform smooth
Beale–Kato–Majda bound $\int_0^{T_1} \|\Lambda_h^{(3 - \alpha)/2}\omega_U(t)\|_{L^2(\Omega)}^2\,dt
\le B_{\mathrm{BKM}}$ across all smooth channel solutions on $(0, T]$ continue to a unique strong
channel solution on $[0, T]$ enjoying full enhanced regularity.
-/

/-- Class-scoped Abdo–Lin–Tan continuation `FractionalPEBKMContinuation 𝒟₀` on any subset
$\mathcal{D}_0$ of initial triples, assuming the explicit global continuation hypothesis
`AbdoLinTanBKMContinuationStatement` (Abdo–Lin–Tan, `arXiv:2508.12883`, 2025; Tan–Ye,
`arXiv:2511.02723`, 2025). -/
theorem fractionalPEBKMContinuation_of_subset
    (hBKM : AbdoLinTanBKMContinuationStatement)
    (𝒟₀ : Set ((UnitAddCircle × ℝ → ℝ) × (UnitAddCircle × ℝ → ℝ) ×
      (UnitAddCircle × ℝ → ℝ))) :
    FractionalPEBKMContinuation 𝒟₀ :=
  hBKM.fractionalPEBKMContinuation 𝒟₀

/-- Direct strong BKM channel continuation on $[0, T]$ under `AbdoLinTanBKMContinuationStatement`
for $\nu > 0$, $\alpha \in [1, 2]$, $T > 0$, admissible initial data $(u_0, \omega_0, \zeta_0)$
satisfying $\|\omega_0\|_{L^\infty(\Omega)} < \nu$ when $\alpha = 1$, and a uniform smooth BKM
bound $B_{\mathrm{BKM}} \ge 0$ on $(0, T]$. -/
theorem existsStrongBKMChannelContinuation_of_uniformSmoothBKMBound
    (hBKM : AbdoLinTanBKMContinuationStatement)
    {ν α T B_bkm : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    (hν : 0 < ν) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hT : 0 < T)
    (hadm : IsAdmissibleInitialData α u₀ ω₀ ζ₀)
    (hcrit : α = 1 → lpNorm ω₀ ∞ channelMeasure < ν) (hB : 0 ≤ B_bkm)
    (hsmooth : HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀) :
    ExistsStrongBKMChannelContinuation ν α T u₀ ω₀ ζ₀ :=
  hBKM.exists_strong_continuation hν hα1 hα2 hT hadm hcrit hB hsmooth

/-- Critical-dissipation ($\alpha = 1$) endpoint specialization of strong BKM channel continuation
on $[0, T]$ under `AbdoLinTanBKMContinuationStatement` for $\nu > 0$, $T > 0$, and initial
vorticity smallness $\|\omega_0\|_{L^\infty(\Omega)} < \nu$. -/
theorem existsStrongBKMChannelContinuation_critical_one
    (hBKM : AbdoLinTanBKMContinuationStatement)
    {ν T B_bkm : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hadm : IsAdmissibleInitialData 1 u₀ ω₀ ζ₀)
    (hsmall : lpNorm ω₀ ∞ channelMeasure < ν) (hB : 0 ≤ B_bkm)
    (hsmooth : HasUniformSmoothBKMBound ν 1 T B_bkm u₀ ω₀ ζ₀) :
    ExistsStrongBKMChannelContinuation ν 1 T u₀ ω₀ ζ₀ :=
  existsStrongBKMChannelContinuation_of_uniformSmoothBKMBound hBKM hν le_rfl one_le_two hT hadm
    (fun _ ↦ hsmall) hB hsmooth

/-- Horizontal-Laplacian ($\alpha = 2$) endpoint specialization of strong BKM channel continuation
on $[0, T]$ under `AbdoLinTanBKMContinuationStatement` for $\nu > 0$ and $T > 0$. -/
theorem existsStrongBKMChannelContinuation_laplacian_two
    (hBKM : AbdoLinTanBKMContinuationStatement)
    {ν T B_bkm : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hadm : IsAdmissibleInitialData 2 u₀ ω₀ ζ₀) (hB : 0 ≤ B_bkm)
    (hsmooth : HasUniformSmoothBKMBound ν 2 T B_bkm u₀ ω₀ ζ₀) :
    ExistsStrongBKMChannelContinuation ν 2 T u₀ ω₀ ζ₀ :=
  existsStrongBKMChannelContinuation_of_uniformSmoothBKMBound hBKM hν one_le_two le_rfl hT hadm
    (fun h ↦ by norm_num at h) hB hsmooth

/-- `channelMeasure`-almost-everywhere uniqueness at every $t \in [0, T]$ under
`AbdoLinTanBKMContinuationStatement` for any two strong channel solutions $(u_1, \omega_1)$ and
$(u_2, \omega_2)$ sharing admissible initial data $(u_0, \omega_0, \zeta_0)$ (with
$\|\omega_0\|_{L^\infty(\Omega)} < \nu$ when $\alpha = 1$) admitting a uniform smooth BKM bound
and each satisfying the BKM criterion on $[0, T]$. -/
theorem strongChannelSolution_ae_eq_of_bkm
    (hBKM : AbdoLinTanBKMContinuationStatement)
    {ν α T B_bkm B₁ B₂ : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    {u₁ ω₁ u₂ ω₂ : ℝ → UnitAddCircle × ℝ → ℝ}
    (hν : 0 < ν) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hT : 0 < T)
    (hadm : IsAdmissibleInitialData α u₀ ω₀ ζ₀)
    (hcrit : α = 1 → lpNorm ω₀ ∞ channelMeasure < ν) (hB : 0 ≤ B_bkm)
    (hsmooth : HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀)
    (hs₁ : IsStrongChannelSolutionOn ν α T u₀ u₁ ω₁)
    (hbkm₁ : SatisfiesBKMCriterionOn α T B₁ ω₁)
    (hs₂ : IsStrongChannelSolutionOn ν α T u₀ u₂ ω₂)
    (hbkm₂ : SatisfiesBKMCriterionOn α T B₂ ω₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u₁ t =ᵐ[channelMeasure] u₂ t := by
  obtain ⟨u, _, _, _, _, _, _, huniq⟩ :=
    (existsStrongBKMChannelContinuation_iff ν α T u₀ ω₀ ζ₀).mp
      (existsStrongBKMChannelContinuation_of_uniformSmoothBKMBound hBKM hν hα1 hα2 hT hadm hcrit
        hB hsmooth)
  exact (huniq u₁ ω₁ B₁ hs₁ hbkm₁ t ht).trans (huniq u₂ ω₂ B₂ hs₂ hbkm₂ t ht).symm

end AbdoLinTanMegatheoremAndCorollaries

end FractionalPrimitiveEquations
