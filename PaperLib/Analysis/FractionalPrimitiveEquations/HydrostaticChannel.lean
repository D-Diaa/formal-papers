module

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier

/-!
# Hydrostatic Periodic Channel Spaces and Beale–Kato–Majda Predicates

Analytic function spaces, slicewise fractional Laplacian regularity, weak vertical derivatives,
classical and strong PDE formulations, and Abdo–Lin–Tan Beale–Kato–Majda continuation predicates
for the two-dimensional incompressible primitive equations with horizontal fractional dissipation
$\nu \Lambda_h^\alpha u$ on the periodic hydrostatic strip $\Omega = \mathbb{T} \times [0, 1]$
(`UnitAddCircle × ℝ` equipped with `channelMeasure`).

## Main declarations

- `verticalMeasure`, `channelMeasure`: probability measures $\mu_z$ on $[0, 1]$ and
  $\mu_\Omega = \mu_x \otimes \mu_z$ on $\mathbb{T} \times \mathbb{R}$.
- `deltaMinExponent`: minimal horizontal regularity exponent
  $\delta_m(\alpha) = \max(\alpha/2, 2(-\alpha^2 - \alpha + 3)/(3 - \alpha))$.
- `horizFracChannel`, `MemHorizFracL2`, `aestronglyMeasurable_horizFracChannel`,
  `memHorizFracL2_of_le`: slicewise horizontal fractional Laplacian $\Lambda_h^s$, joint slicewise
  fractional $L^2(\Omega)$ domain $\mathcal{D}_h^s(\Omega)$, joint measurability, and Sobolev
  inclusion.
- `verticalVelocity`, `MemVerticalZeroMeanL2`, `HasVerticalWeakDerivOnChannel`: hydrostatic
  vertical velocity recovery $\widetilde{w}[u]$, vertical zero-mean space $\mathsf{H}$, and weak
  vertical derivative $\partial_z f = g$.
- `IsAdmissibleInitialData`, `IsAdmissibleInitialData.memHorizFracL2_half`,
  `IsStrongChannelSolutionOn`, `SatisfiesEnhancedSolutionRegularity`, `SatisfiesBKMCriterionOn`:
  admissible initial data, projected strong channel solutions, enhanced regularity, and the BKM
  integral criterion.
- `smoothChannelVelocity`, `smoothChannelVorticity`, `smoothChannelVertDerivVorticity`,
  `IsSmoothChannelSolutionOn`, `HasDominatedSmoothInitialNorms`: descended smooth profiles,
  classical smooth channel solutions, and initial norm domination.
- `HasUniformSmoothBKMBound`, `ExistsStrongBKMChannelContinuation`,
  `FractionalPEBKMContinuationFor`, `FractionalPEBKMContinuation`: uniform smooth BKM bounds,
  strong BKM continuation, and fixed-datum / class-scoped Abdo–Lin–Tan continuation predicates.
-/

@[expose] public section

section HydrostaticChannel

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal

/-- Vertical unit-interval measure $\mu_z$ on $[0, 1] \subseteq \mathbb{R}$, given by Lebesgue
measure restricted to `Icc 0 1`. -/
noncomputable def verticalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional equality for `verticalMeasure`. -/
lemma verticalMeasure_def : verticalMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

/-- Evaluation of `verticalMeasure` on a measurable set $s \subseteq \mathbb{R}$. -/
@[simp, grind =] lemma verticalMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    verticalMeasure s = volume (s ∩ Icc (0 : ℝ) 1) := by
  rw [verticalMeasure_def, Measure.restrict_apply hs]

/-- Probability-measure instance on $\mathbb{R}$ equipped with `verticalMeasure`. -/
instance instIsProbabilityMeasureVertical : IsProbabilityMeasure verticalMeasure :=
  ⟨by rw [verticalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]⟩

/-- Total mass $\mu_z(\mathbb{R}) = 1$ of `verticalMeasure`. -/
@[grind =] theorem verticalMeasure_univ : verticalMeasure univ = 1 := measure_univ

/-- Unit mass $\mu_z([0, 1]) = 1$ of the vertical interval `Icc 0 1`. -/
@[grind =] theorem verticalMeasure_Icc : verticalMeasure (Icc (0 : ℝ) 1) = 1 := by
  rw [verticalMeasure_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Product channel measure $\mu_\Omega = \mu_x \otimes \mu_z$ on `UnitAddCircle × ℝ`, supported on
the periodic hydrostatic strip $\Omega = \mathbb{T} \times [0, 1]$. -/
noncomputable def channelMeasure : Measure (UnitAddCircle × ℝ) :=
  Measure.prod volume verticalMeasure

/-- Definitional equality for `channelMeasure`. -/
lemma channelMeasure_def : channelMeasure = Measure.prod volume verticalMeasure := rfl

/-- Product-set evaluation $\mu_\Omega(s \times t) = \mu_x(s)\mu_z(t)$ for `channelMeasure`. -/
@[simp, grind =] theorem channelMeasure_prod (s : Set UnitAddCircle) (t : Set ℝ) :
    channelMeasure (s ×ˢ t) = volume s * verticalMeasure t := by
  rw [channelMeasure_def, Measure.prod_prod]

/-- Total mass $\mu_\Omega(\mathbb{T} \times \mathbb{R}) = 1$ of `channelMeasure`. -/
@[grind =] theorem channelMeasure_univ : channelMeasure univ = 1 := by
  rw [← univ_prod_univ, channelMeasure_prod, AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul, measure_univ, verticalMeasure_univ, mul_one]

/-- Probability-measure instance on `UnitAddCircle × ℝ` equipped with `channelMeasure`. -/
instance instIsProbabilityMeasureChannel : IsProbabilityMeasure channelMeasure :=
  ⟨channelMeasure_univ⟩

/-- Unit mass $\mu_\Omega(\mathbb{T} \times [0, 1]) = 1$ of the periodic hydrostatic strip. -/
@[grind =] theorem channelMeasure_strip :
    channelMeasure ((univ : Set UnitAddCircle) ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [channelMeasure_prod, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,
    one_smul, measure_univ, verticalMeasure_Icc, mul_one]

/-- Almost every point $q \in \mathbb{T} \times \mathbb{R}$ under `channelMeasure` has vertical
coordinate $q_2 \in [0, 1]$. -/
theorem ae_snd_mem_Icc_channelMeasure : ∀ᵐ q ∂channelMeasure, q.2 ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff, show {q : UnitAddCircle × ℝ | q.2 ∉ Icc (0 : ℝ) 1} = univ ×ˢ (Icc (0 : ℝ) 1)ᶜ by
    ext q; simp, channelMeasure_prod, verticalMeasure_apply measurableSet_Icc.compl,
    compl_inter_self, measure_empty, mul_zero]

/-- Minimal horizontal regularity exponent
$\delta_m(\alpha) = \max(\alpha/2, 2(-\alpha^2 - \alpha + 3)/(3 - \alpha))$ governing critical
Sobolev control of initial horizontal velocity. -/
noncomputable def deltaMinExponent (α : ℝ) : ℝ :=
  max (α / 2) (2 * (-α ^ 2 - α + 3) / (3 - α))

/-- Pointwise evaluation formula for `deltaMinExponent`. -/
@[simp, grind =] lemma deltaMinExponent_apply (α : ℝ) :
    deltaMinExponent α = max (α / 2) (2 * (-α ^ 2 - α + 3) / (3 - α)) := rfl

/-- Functional definitional equality for `deltaMinExponent`. -/
lemma deltaMinExponent_def :
    deltaMinExponent = fun α : ℝ ↦ max (α / 2) (2 * (-α ^ 2 - α + 3) / (3 - α)) := rfl

/-- Strict positivity $\delta_m(\alpha) > 0$ for every $\alpha > 0$. -/
theorem deltaMinExponent_pos {α : ℝ} (hα : 0 < α) : 0 < deltaMinExponent α :=
  (half_pos hα).trans_le (le_max_left _ _)

/-- Lower-endpoint evaluation $\delta_m(1) = 1$. -/
@[grind =] theorem deltaMinExponent_one : deltaMinExponent 1 = 1 := by
  rw [deltaMinExponent_apply]; norm_num

/-- Upper-endpoint evaluation $\delta_m(2) = 1$. -/
@[grind =] theorem deltaMinExponent_two : deltaMinExponent 2 = 1 := by
  rw [deltaMinExponent_apply]; norm_num

/-- Slicewise horizontal fractional Laplacian
$(\Lambda_h^s f)(x, z) = (\Lambda_h^s(f(\cdot, z)))(x)$ acting on each horizontal level of
$f : \mathbb{T} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def horizFracChannel (s : ℝ) (f : UnitAddCircle × ℝ → ℝ) :
    UnitAddCircle × ℝ → ℝ :=
  fun q ↦ circleFracLaplacian s (fun x ↦ f (x, q.2)) q.1

/-- Pointwise evaluation formula for `horizFracChannel`. -/
@[simp, grind =] lemma horizFracChannel_apply (s : ℝ) (f : UnitAddCircle × ℝ → ℝ)
    (q : UnitAddCircle × ℝ) :
    horizFracChannel s f q = circleFracLaplacian s (fun x ↦ f (x, q.2)) q.1 := rfl

/-- Functional definitional equality for `horizFracChannel`. -/
lemma horizFracChannel_def (s : ℝ) (f : UnitAddCircle × ℝ → ℝ) :
    horizFracChannel s f = fun q ↦ circleFracLaplacian s (fun x ↦ f (x, q.2)) q.1 := rfl

/-- The slicewise horizontal fractional Laplacian of the zero channel profile vanishes. -/
@[simp, grind =] lemma horizFracChannel_zero_right (s : ℝ) : horizFracChannel s 0 = 0 := by
  ext q
  rw [horizFracChannel_apply, Pi.zero_apply,
    show (fun x : UnitAddCircle ↦ (0 : UnitAddCircle × ℝ → ℝ) (x, q.2)) = 0 from rfl,
    circleFracLaplacian_zero_right, Pi.zero_apply]

/-- Purely vertical shear profiles $q \mapsto g(q_2)$ lie in the kernel of `horizFracChannel s`
whenever $s \ne 0$. -/
theorem horizFracChannel_zOnly_of_ne_zero {s : ℝ} (hs : s ≠ 0) (g : ℝ → ℝ) :
    horizFracChannel s (fun q : UnitAddCircle × ℝ ↦ g q.2) = 0 := by
  ext q; rw [horizFracChannel_apply]
  exact congr_fun (circleFracLaplacian_const_of_ne_zero hs (g q.2)) q.1

/-- Joint slicewise fractional $L^2(\Omega)$ domain $\mathcal{D}_h^s(\Omega)$: for
`verticalMeasure`-almost every $z$, the horizontal slice $x \mapsto f(x, z)$ belongs to
$\mathcal{D}(\Lambda_h^s)$, and $\Lambda_h^s f \in L^2(\Omega, \mu_\Omega)$. -/
def MemHorizFracL2 (s : ℝ) (f : UnitAddCircle × ℝ → ℝ) : Prop :=
  (∀ᵐ z ∂verticalMeasure,
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (fun x ↦ f (x, z))) ∧
  MemLp (horizFracChannel s f) 2 channelMeasure

/-- Unfolding characterization of `MemHorizFracL2`. -/
@[simp, grind =] lemma memHorizFracL2_iff (s : ℝ) (f : UnitAddCircle × ℝ → ℝ) :
    MemHorizFracL2 s f ↔
      (∀ᵐ z ∂verticalMeasure,
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (fun x ↦ f (x, z))) ∧
      MemLp (horizFracChannel s f) 2 channelMeasure := Iff.rfl

/-- Extract almost-everywhere horizontal multiplier-domain membership from `MemHorizFracL2`. -/
lemma MemHorizFracL2.ae_memCircleMultiplierDomain {s : ℝ} {f : UnitAddCircle × ℝ → ℝ}
    (hf : MemHorizFracL2 s f) :
    ∀ᵐ z ∂verticalMeasure,
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (fun x ↦ f (x, z)) :=
  hf.1

/-- Extract joint $L^2(\Omega)$ membership of `horizFracChannel s f` from `MemHorizFracL2`. -/
lemma MemHorizFracL2.memLp_two {s : ℝ} {f : UnitAddCircle × ℝ → ℝ} (hf : MemHorizFracL2 s f) :
    MemLp (horizFracChannel s f) 2 channelMeasure := hf.2

/-- The zero channel profile belongs to `MemHorizFracL2 s` for every order $s \in \mathbb{R}$. -/
lemma MemHorizFracL2.zero (s : ℝ) : MemHorizFracL2 s 0 :=
  ⟨Eventually.of_forall fun _ ↦ (summableCircleMultiplier_const _ 0).memCircleMultiplierDomain,
    by rw [horizFracChannel_zero_right]; exact MemLp.zero⟩

/-- Every purely vertical profile $q \mapsto g(q_2)$ belongs to `MemHorizFracL2 s` at any nonzero
order $s \ne 0$. -/
theorem memHorizFracL2_zOnly_of_ne_zero {s : ℝ} (hs : s ≠ 0) (g : ℝ → ℝ) :
    MemHorizFracL2 s (fun q : UnitAddCircle × ℝ ↦ g q.2) :=
  ⟨Eventually.of_forall fun z ↦ (summableCircleMultiplier_const _ (g z)).memCircleMultiplierDomain,
    by rw [horizFracChannel_zOnly_of_ne_zero hs g]; exact MemLp.zero⟩

/-- Every constant channel profile $q \mapsto c$ belongs to `MemHorizFracL2 s` for all
$s \in \mathbb{R}$ (including order $s = 0$). -/
theorem memHorizFracL2_const (s c : ℝ) :
    MemHorizFracL2 s (fun _ : UnitAddCircle × ℝ ↦ c) := by
  by_cases hs : s = 0
  · subst hs
    refine ⟨Eventually.of_forall fun _ ↦
        (summableCircleMultiplier_const _ c).memCircleMultiplierDomain, ?_⟩
    have heq : horizFracChannel 0 (fun _ : UnitAddCircle × ℝ ↦ c) = fun _ ↦ c := by
      ext q
      rw [horizFracChannel_apply, circleFracLaplacian_apply,
        circleMultiplier_eq_re_tsum_of_summable (summableCircleMultiplier_const _ c) q.1,
        tsum_eq_single 0]
      · simp [circleFourierCoeff_const]
      · intro k hk; simp [circleFourierCoeff_const, hk]
    rw [heq]; exact memLp_const c
  · exact memHorizFracL2_zOnly_of_ne_zero hs (fun _ ↦ c)

/-- Joint `AEStronglyMeasurable` preservation of the slicewise horizontal fractional Laplacian
`horizFracChannel s` on `channelMeasure`. -/
theorem aestronglyMeasurable_horizFracChannel (s : ℝ) {f : UnitAddCircle × ℝ → ℝ}
    (hf : AEStronglyMeasurable f channelMeasure) :
    AEStronglyMeasurable (horizFracChannel s f) channelMeasure :=
  aestronglyMeasurable_circleMultiplier_prod (fun k ↦ (fracLaplacianSymbol s k : ℂ)) hf

private lemma lintegral_enorm_two_eq_ofReal_lpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (lpNorm g 2 μ ^ 2) := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) two_ne_zero hg.aestronglyMeasurable
  rw [show ((2 : NNReal) : ℝ≥0∞) = 2 from rfl, show ((2 : NNReal) : ℝ) = 2 from rfl,
    ENNReal.rpow_two] at h1
  rw [← h1, lpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]

private lemma lpNorm_circleFracLaplacian_two_sq_le {j m : ℝ} (hjm : j ≤ m)
    {f : UnitAddCircle → ℝ} (hf2 : MemLp f 2 volume)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) f) :
    lpNorm (circleFracLaplacian j f) 2 volume ^ 2 ≤
      lpNorm f 2 volume ^ 2 + lpNorm (circleFracLaplacian m f) 2 volume ^ 2 := by
  have hdomj := memCircleMultiplierDomain_fracLaplacian_of_le hjm hf2 hdom
  rw [circleFracLaplacian_def,
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm j) hdomj,
    lpNorm_two_sq_eq_tsum_circleFourierCoeff hf2, circleFracLaplacian_def,
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm m) hdom]
  have hsum_f := summable_sq_circleFourierCoeff hf2
  have hsum_j : Summable (fun k : ℤ ↦
      ‖(fracLaplacianSymbol j k : ℂ)‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2) := by
    rw [memCircleMultiplierDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdomj
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow] using hdomj
  have hsum_m : Summable (fun k : ℤ ↦
      ‖(fracLaplacianSymbol m k : ℂ)‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2) := by
    rw [memCircleMultiplierDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdom
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow] using hdom
  rw [← hsum_f.tsum_add hsum_m]
  refine hsum_j.tsum_le_tsum (fun k ↦ ?_) (hsum_f.add hsum_m)
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp only [fracLaplacianSymbol_zero_order, Complex.ofReal_one, norm_one, one_pow, one_mul,
        le_add_iff_nonneg_right]; positivity
    · simp only [fracLaplacianSymbol_zero_freq_of_ne hj0, Complex.ofReal_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
  · have hbase : 1 ≤ 2 * Real.pi * |(k : ℝ)| := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith [Real.two_le_pi]
    have hsym : ‖(fracLaplacianSymbol j k : ℂ)‖ ≤ ‖(fracLaplacianSymbol m k : ℂ)‖ := by
      rw [Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg j k),
        Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg m k)]
      exact Real.rpow_le_rpow_of_exponent_le hbase hjm
    have hsq : ‖(fracLaplacianSymbol j k : ℂ)‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2 ≤
        ‖(fracLaplacianSymbol m k : ℂ)‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsym 2) (sq_nonneg _)
    exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- Channel Sobolev inclusion $\mathcal{D}_h^m(\Omega) \cap L^2(\Omega) \subseteq
\mathcal{D}_h^j(\Omega)$ for all real orders $j \le m$. -/
theorem memHorizFracL2_of_le {j m : ℝ} (hjm : j ≤ m) {f : UnitAddCircle × ℝ → ℝ}
    (hf2 : MemLp f 2 channelMeasure) (hdom : MemHorizFracL2 m f) :
    MemHorizFracL2 j f := by
  have hf_slice_meas : ∀ᵐ z ∂verticalMeasure, AEStronglyMeasurable (fun x ↦ f (x, z)) volume := by
    have hae : ∀ᵐ z ∂verticalMeasure,
        (fun x ↦ f (x, z)) =ᵐ[volume] fun x ↦ hf2.aestronglyMeasurable.mk f (x, z) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
          hf2.aestronglyMeasurable.ae_eq_mk)
    exact hae.mono fun z hz ↦
      ((hf2.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).congr hz.symm
  have hf_enorm_ae : AEMeasurable (fun q ↦ ‖f q‖ₑ ^ (2 : ℝ)) channelMeasure :=
    hf2.aestronglyMeasurable.eNorm.pow_const 2
  have hf_int_lt : (∫⁻ z, (∫⁻ x, ‖f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) ∂verticalMeasure) < ⊤ := by
    rw [← lintegral_prod_symm _ hf_enorm_ae, ← channelMeasure_def,
      lintegral_enorm_two_eq_ofReal_lpNorm_sq hf2]
    exact ENNReal.ofReal_lt_top
  have hf_slice_lt : ∀ᵐ z ∂verticalMeasure, (∫⁻ x, ‖f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ :=
    ae_lt_top' hf_enorm_ae.lintegral_prod_left' hf_int_lt.ne
  have hf_slice_memLp : ∀ᵐ z ∂verticalMeasure, MemLp (fun x ↦ f (x, z)) 2 volume := by
    filter_upwards [hf_slice_meas, hf_slice_lt] with z hzm hzlt
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hzm,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hzlt.ne
  have hdom_j : ∀ᵐ z ∂verticalMeasure,
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) (fun x ↦ f (x, z)) := by
    filter_upwards [hf_slice_memLp, hdom.ae_memCircleMultiplierDomain] with z hzf hzm
    exact memCircleMultiplierDomain_fracLaplacian_of_le hjm hzf hzm
  refine ⟨hdom_j, ?_⟩
  have hj_meas : AEStronglyMeasurable (horizFracChannel j f) channelMeasure :=
    aestronglyMeasurable_horizFracChannel j hf2.aestronglyMeasurable
  have hj_enorm_ae : AEMeasurable (fun q ↦ ‖horizFracChannel j f q‖ₑ ^ (2 : ℝ)) channelMeasure :=
    hj_meas.eNorm.pow_const 2
  have hm_enorm_ae : AEMeasurable (fun q ↦ ‖horizFracChannel m f q‖ₑ ^ (2 : ℝ)) channelMeasure :=
    hdom.memLp_two.aestronglyMeasurable.eNorm.pow_const 2
  have hslice_le : ∀ᵐ z ∂verticalMeasure,
      (∫⁻ x, ‖horizFracChannel j f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) ≤
        (∫⁻ x, ‖f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) +
        (∫⁻ x, ‖horizFracChannel m f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) := by
    filter_upwards [hf_slice_memLp, hdom.ae_memCircleMultiplierDomain] with z hzf hzm
    have hgj : MemLp (circleFracLaplacian j (fun x ↦ f (x, z))) 2 volume :=
      memLp_circleMultiplier_two _ _
    have hgm : MemLp (circleFracLaplacian m (fun x ↦ f (x, z))) 2 volume :=
      memLp_circleMultiplier_two _ _
    rw [show (fun x ↦ ‖horizFracChannel j f (x, z)‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ‖circleFracLaplacian j (fun x' ↦ f (x', z)) x‖ₑ ^ (2 : ℝ) from rfl,
      show (fun x ↦ ‖horizFracChannel m f (x, z)‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ‖circleFracLaplacian m (fun x' ↦ f (x', z)) x‖ₑ ^ (2 : ℝ) from rfl,
      lintegral_enorm_two_eq_ofReal_lpNorm_sq hgj,
      lintegral_enorm_two_eq_ofReal_lpNorm_sq hzf,
      lintegral_enorm_two_eq_ofReal_lpNorm_sq hgm,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (lpNorm_circleFracLaplacian_two_sq_le hjm hzf hzm)
  have hj_lt : (∫⁻ q, ‖horizFracChannel j f q‖ₑ ^ (2 : ℝ) ∂channelMeasure) < ⊤ := by
    rw [channelMeasure_def, lintegral_prod_symm _ hj_enorm_ae]
    calc (∫⁻ z, (∫⁻ x, ‖horizFracChannel j f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) ∂verticalMeasure)
        ≤ ∫⁻ z, ((∫⁻ x, ‖f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) +
            (∫⁻ x, ‖horizFracChannel m f (x, z)‖ₑ ^ (2 : ℝ) ∂volume)) ∂verticalMeasure :=
          lintegral_mono_ae hslice_le
      _ = (∫⁻ z, (∫⁻ x, ‖f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) ∂verticalMeasure) +
          (∫⁻ z, (∫⁻ x, ‖horizFracChannel m f (x, z)‖ₑ ^ (2 : ℝ) ∂volume) ∂verticalMeasure) :=
          lintegral_add_left' hf_enorm_ae.lintegral_prod_left' _
      _ = (∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂channelMeasure) +
          (∫⁻ q, ‖horizFracChannel m f q‖ₑ ^ (2 : ℝ) ∂channelMeasure) := by
          rw [channelMeasure_def, lintegral_prod_symm _ hf_enorm_ae,
            lintegral_prod_symm _ hm_enorm_ae]
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨by rw [lintegral_enorm_two_eq_ofReal_lpNorm_sq hf2]; exact ENNReal.ofReal_lt_top,
           by rw [lintegral_enorm_two_eq_ofReal_lpNorm_sq hdom.memLp_two]
              exact ENNReal.ofReal_lt_top⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hj_meas,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hj_lt.ne

/-- Recovered hydrostatic vertical velocity
$\widetilde{w}[u](x, z) = -\int_0^z (\partial_x(u(\cdot, \tilde{z})))(x)\,d\tilde{z}$, where
`circleHorizDeriv` acts spectrally along each horizontal slice. -/
noncomputable def verticalVelocity (u : UnitAddCircle × ℝ → ℝ) : UnitAddCircle × ℝ → ℝ :=
  fun q ↦ -∫ z' in (0 : ℝ)..q.2, circleHorizDeriv (fun x ↦ u (x, z')) q.1

/-- Pointwise evaluation formula for `verticalVelocity`. -/
@[simp, grind =] lemma verticalVelocity_apply (u : UnitAddCircle × ℝ → ℝ)
    (q : UnitAddCircle × ℝ) :
    verticalVelocity u q = -∫ z' in (0 : ℝ)..q.2, circleHorizDeriv (fun x ↦ u (x, z')) q.1 := rfl

/-- Functional definitional equality for `verticalVelocity`. -/
lemma verticalVelocity_def (u : UnitAddCircle × ℝ → ℝ) :
    verticalVelocity u =
      fun q ↦ -∫ z' in (0 : ℝ)..q.2, circleHorizDeriv (fun x ↦ u (x, z')) q.1 := rfl

/-- The recovered hydrostatic vertical velocity of the zero profile vanishes. -/
@[simp, grind =] lemma verticalVelocity_zero : verticalVelocity 0 = 0 := by
  ext q; rw [verticalVelocity_apply, Pi.zero_apply]
  simp_rw [show ∀ z' : ℝ,
      circleHorizDeriv (fun x ↦ (0 : UnitAddCircle × ℝ → ℝ) (x, z')) q.1 = 0 from
    fun _ ↦ congr_fun circleHorizDeriv_zero q.1]; simp

/-- Purely vertical shear profiles $q \mapsto g(q_2)$ induce zero hydrostatic vertical velocity. -/
theorem verticalVelocity_zOnly (g : ℝ → ℝ) :
    verticalVelocity (fun q : UnitAddCircle × ℝ ↦ g q.2) = 0 := by
  ext q; rw [verticalVelocity_apply, Pi.zero_apply]
  simp_rw [fun z' ↦ congr_fun (circleHorizDeriv_const (g z')) q.1, Pi.zero_apply]; simp

/-- Vertical zero-mean $L^2(\Omega)$ space $\mathsf{H}$: $f \in L^2(\Omega, \mu_\Omega)$ and
$\int_0^1 f(x, z)\,d\mu_z(z) = 0$ for every $x \in \mathbb{T}$. -/
def MemVerticalZeroMeanL2 (f : UnitAddCircle × ℝ → ℝ) : Prop :=
  MemLp f 2 channelMeasure ∧ ∀ x : UnitAddCircle, (∫ z, f (x, z) ∂verticalMeasure) = 0

/-- Unfolding characterization of `MemVerticalZeroMeanL2`. -/
@[simp, grind =] lemma memVerticalZeroMeanL2_iff (f : UnitAddCircle × ℝ → ℝ) :
    MemVerticalZeroMeanL2 f ↔
      MemLp f 2 channelMeasure ∧
        ∀ x : UnitAddCircle, (∫ z, f (x, z) ∂verticalMeasure) = 0 := Iff.rfl

/-- The zero profile belongs to `MemVerticalZeroMeanL2`. -/
lemma MemVerticalZeroMeanL2.zero : MemVerticalZeroMeanL2 0 := ⟨MemLp.zero, fun _ ↦ by simp⟩

/-- Every profile in `MemVerticalZeroMeanL2` has zero total integral over `channelMeasure`. -/
theorem MemVerticalZeroMeanL2.integral_channelMeasure_eq_zero {f : UnitAddCircle × ℝ → ℝ}
    (hf : MemVerticalZeroMeanL2 f) : (∫ q, f q ∂channelMeasure) = 0 := by
  rcases hf with ⟨hf2, hmean⟩
  have hint : Integrable f (Measure.prod volume verticalMeasure) := by
    rw [← channelMeasure_def]; exact hf2.integrable one_le_two
  rw [channelMeasure_def, integral_prod f hint]; simp [hmean]

/-- Weak vertical derivative relation $\partial_z f = g$ on $\Omega$: for every $x \in \mathbb{T}$
and every $\varphi \in C^1(\mathbb{R})$ supported in $(0, 1)$,
$\int_0^1 f(x, z)\,\varphi'(z)\,d\mu_z(z) = -\int_0^1 g(x, z)\,\varphi(z)\,d\mu_z(z)$. -/
def HasVerticalWeakDerivOnChannel (f g : UnitAddCircle × ℝ → ℝ) : Prop :=
  ∀ x : UnitAddCircle, ∀ φ : ℝ → ℝ,
    ContDiff ℝ 1 φ → (∀ z, z ∉ Ioo (0 : ℝ) 1 → φ z = 0) →
    (∫ z, f (x, z) * deriv φ z ∂verticalMeasure) = -(∫ z, g (x, z) * φ z ∂verticalMeasure)

/-- Unfolding characterization of `HasVerticalWeakDerivOnChannel`. -/
@[simp, grind =] lemma hasVerticalWeakDerivOnChannel_iff (f g : UnitAddCircle × ℝ → ℝ) :
    HasVerticalWeakDerivOnChannel f g ↔
      ∀ x : UnitAddCircle, ∀ φ : ℝ → ℝ,
        ContDiff ℝ 1 φ → (∀ z, z ∉ Ioo (0 : ℝ) 1 → φ z = 0) →
        (∫ z, f (x, z) * deriv φ z ∂verticalMeasure) =
          -(∫ z, g (x, z) * φ z ∂verticalMeasure) := Iff.rfl

/-- Every constant channel profile $q \mapsto c$ has zero weak vertical derivative on $\Omega$. -/
theorem hasVerticalWeakDerivOnChannel_const (c : ℝ) :
    HasVerticalWeakDerivOnChannel (fun _ ↦ c) 0 := by
  intro _ φ hφ hsupp
  have hφ0 : φ 0 = 0 := hsupp 0 (by simp)
  have hφ1 : φ 1 = 0 := hsupp 1 (by simp)
  rw [verticalMeasure_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, neg_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).const_mul c)
    (((hφ.continuous_deriv le_rfl).const_mul c).intervalIntegrable 0 1)
  simpa [hφ0, hφ1] using hftc

/-- Admissible initial data $(u_0, \omega_0, \zeta_0)$ at dissipation exponent $\alpha \in
\mathbb{R}$: $u_0 \in \mathsf{H} \cap \mathcal{D}_h^{\delta_m(\alpha)}(\Omega)$, weak vertical
derivative $\partial_z u_0 = \omega_0 \in L^\infty(\Omega) \cap \mathcal{D}_h^{(3 -
2\alpha)/2}(\Omega)$, and weak vertical derivative $\partial_z \omega_0 = \zeta_0 \in
L^2(\Omega)$. -/
def IsAdmissibleInitialData (α : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) : Prop :=
  MemVerticalZeroMeanL2 u₀ ∧ MemHorizFracL2 (deltaMinExponent α) u₀ ∧
  HasVerticalWeakDerivOnChannel u₀ ω₀ ∧ MemLp ω₀ ∞ channelMeasure ∧
  MemHorizFracL2 ((3 - 2 * α) / 2) ω₀ ∧
  HasVerticalWeakDerivOnChannel ω₀ ζ₀ ∧ MemLp ζ₀ 2 channelMeasure

/-- Unfolding characterization of `IsAdmissibleInitialData`. -/
@[simp, grind =] lemma isAdmissibleInitialData_iff (α : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) :
    IsAdmissibleInitialData α u₀ ω₀ ζ₀ ↔
      MemVerticalZeroMeanL2 u₀ ∧ MemHorizFracL2 (deltaMinExponent α) u₀ ∧
      HasVerticalWeakDerivOnChannel u₀ ω₀ ∧ MemLp ω₀ ∞ channelMeasure ∧
      MemHorizFracL2 ((3 - 2 * α) / 2) ω₀ ∧
      HasVerticalWeakDerivOnChannel ω₀ ζ₀ ∧ MemLp ζ₀ 2 channelMeasure := Iff.rfl

/-- Every admissible initial velocity $u_0$ belongs to $\mathcal{D}_h^{\alpha / 2}(\Omega)$
unconditionally under standard Lean axioms, since $\alpha / 2 \le \delta_m(\alpha)$. -/
theorem IsAdmissibleInitialData.memHorizFracL2_half {α : ℝ} {u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ}
    (hadm : IsAdmissibleInitialData α u₀ ω₀ ζ₀) :
    MemHorizFracL2 (α / 2) u₀ :=
  memHorizFracL2_of_le (le_max_left _ _) hadm.1.1 hadm.2.1

/-- Projected strong channel solution $(u, \omega)$ on $[0, T]$ with viscosity $\nu$, dissipation
exponent $\alpha$, and initial datum $u_0$, guarding every slicewise fractional Laplacian and
horizontal derivative evaluation by its multiplier domain. -/
def IsStrongChannelSolutionOn (ν α T : ℝ) (u₀ : UnitAddCircle × ℝ → ℝ)
    (u ω : ℝ → UnitAddCircle × ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemVerticalZeroMeanL2 (u t)) ∧
  (∀ t ∈ Icc 0 T, HasVerticalWeakDerivOnChannel (u t) (ω t)) ∧
  (u 0 =ᵐ[channelMeasure] u₀) ∧
  (∀ s ∈ Icc 0 T, ContinuousOn (fun t ↦ lpNorm (u t - u s) 2 channelMeasure) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, MemHorizFracL2 (α / 2) (u t)) ∧
  BddAbove ((fun t ↦ lpNorm (horizFracChannel (α / 2) (u t)) 2 channelMeasure) '' Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, MemLp (ω t) ∞ channelMeasure) ∧
  BddAbove ((fun t ↦ lpNorm (ω t) ∞ channelMeasure) '' Icc 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 α (u t)) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 (α / 2) (ω t)) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ z ∂verticalMeasure,
    MemCircleMultiplierDomain horizDerivSymbol (fun x ↦ u t (x, z))) ∧
  IntegrableOn (fun t ↦ lpNorm (horizFracChannel α (u t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume ∧
  IntegrableOn (fun t ↦ lpNorm (horizFracChannel (α / 2) (ω t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume ∧
  ∀ (φ : ℝ → ℝ) (ψ : UnitAddCircle → ℝ) (χ : ℝ → ℝ),
    ContDiff ℝ 1 φ → φ T = 0 → ContDiff ℝ 2 (fun y : ℝ ↦ ψ (y : UnitAddCircle)) →
    ContDiff ℝ 1 χ → (∫ z, χ z ∂verticalMeasure) = 0 →
    (∫ t in (0 : ℝ)..T, (∫ q, (-u t q * deriv φ t * ψ q.1 * χ q.2 +
        (u t q * circleHorizDeriv (fun x ↦ u t (x, q.2)) q.1 +
          verticalVelocity (u t) q * ω t q +
          ν * horizFracChannel α (u t) q) * φ t * ψ q.1 * χ q.2) ∂channelMeasure)) =
      φ 0 * ∫ q, u₀ q * ψ q.1 * χ q.2 ∂channelMeasure

/-- Unfolding characterization of `IsStrongChannelSolutionOn`. -/
@[simp, grind =] lemma isStrongChannelSolutionOn_iff (ν α T : ℝ) (u₀ : UnitAddCircle × ℝ → ℝ)
    (u ω : ℝ → UnitAddCircle × ℝ → ℝ) :
    IsStrongChannelSolutionOn ν α T u₀ u ω ↔
      (∀ t ∈ Icc 0 T, MemVerticalZeroMeanL2 (u t)) ∧
      (∀ t ∈ Icc 0 T, HasVerticalWeakDerivOnChannel (u t) (ω t)) ∧
      (u 0 =ᵐ[channelMeasure] u₀) ∧
      (∀ s ∈ Icc 0 T, ContinuousOn (fun t ↦ lpNorm (u t - u s) 2 channelMeasure) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, MemHorizFracL2 (α / 2) (u t)) ∧
      BddAbove ((fun t ↦ lpNorm (horizFracChannel (α / 2) (u t)) 2 channelMeasure) '' Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, MemLp (ω t) ∞ channelMeasure) ∧
      BddAbove ((fun t ↦ lpNorm (ω t) ∞ channelMeasure) '' Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 α (u t)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 (α / 2) (ω t)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ z ∂verticalMeasure,
        MemCircleMultiplierDomain horizDerivSymbol (fun x ↦ u t (x, z))) ∧
      IntegrableOn (fun t ↦ lpNorm (horizFracChannel α (u t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume ∧
      IntegrableOn (fun t ↦ lpNorm (horizFracChannel (α / 2) (ω t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume ∧
      ∀ (φ : ℝ → ℝ) (ψ : UnitAddCircle → ℝ) (χ : ℝ → ℝ),
        ContDiff ℝ 1 φ → φ T = 0 → ContDiff ℝ 2 (fun y : ℝ ↦ ψ (y : UnitAddCircle)) →
        ContDiff ℝ 1 χ → (∫ z, χ z ∂verticalMeasure) = 0 →
        (∫ t in (0 : ℝ)..T, (∫ q, (-u t q * deriv φ t * ψ q.1 * χ q.2 +
            (u t q * circleHorizDeriv (fun x ↦ u t (x, q.2)) q.1 +
              verticalVelocity (u t) q * ω t q +
              ν * horizFracChannel α (u t) q) * φ t * ψ q.1 * χ q.2) ∂channelMeasure)) =
          φ 0 * ∫ q, u₀ q * ψ q.1 * χ q.2 ∂channelMeasure := Iff.rfl

/-- Enhanced regularity on $[0, T]$ for $(u, \omega, \zeta)$ at dissipation exponent $\alpha$:
uniform-in-time bounds in $\mathcal{D}_h^{\delta_m(\alpha)}(\Omega)$, $L^\infty(\Omega) \cap
\mathcal{D}_h^{(3 - 2\alpha)/2}(\Omega)$, and $L^2(\Omega)$ paired with square-integrable
dissipation in $\mathcal{D}_h^{\delta_m(\alpha) + \alpha/2}(\Omega)$, $\mathcal{D}_h^{(3 -
\alpha)/2}(\Omega)$, and $\mathcal{D}_h^{\alpha/2}(\Omega)$. -/
def SatisfiesEnhancedSolutionRegularity (α T : ℝ)
    (u ω ζ : ℝ → UnitAddCircle × ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemHorizFracL2 (deltaMinExponent α) (u t)) ∧
  BddAbove ((fun t ↦ lpNorm (horizFracChannel (deltaMinExponent α) (u t)) 2 channelMeasure) ''
    Icc 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
    MemHorizFracL2 (deltaMinExponent α + α / 2) (u t)) ∧
  IntegrableOn
    (fun t ↦ lpNorm (horizFracChannel (deltaMinExponent α + α / 2) (u t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume ∧
  (∀ t ∈ Icc 0 T, MemLp (ω t) ∞ channelMeasure) ∧
  BddAbove ((fun t ↦ lpNorm (ω t) ∞ channelMeasure) '' Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, MemHorizFracL2 ((3 - 2 * α) / 2) (ω t)) ∧
  BddAbove ((fun t ↦ lpNorm (horizFracChannel ((3 - 2 * α) / 2) (ω t)) 2 channelMeasure) ''
    Icc 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 ((3 - α) / 2) (ω t)) ∧
  IntegrableOn (fun t ↦ lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume ∧
  (∀ t ∈ Icc 0 T, HasVerticalWeakDerivOnChannel (ω t) (ζ t)) ∧
  (∀ t ∈ Icc 0 T, MemLp (ζ t) 2 channelMeasure) ∧
  BddAbove ((fun t ↦ lpNorm (ζ t) 2 channelMeasure) '' Icc 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 (α / 2) (ζ t)) ∧
  IntegrableOn (fun t ↦ lpNorm (horizFracChannel (α / 2) (ζ t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume

/-- Unfolding characterization of `SatisfiesEnhancedSolutionRegularity`. -/
@[simp, grind =] lemma satisfiesEnhancedSolutionRegularity_iff (α T : ℝ)
    (u ω ζ : ℝ → UnitAddCircle × ℝ → ℝ) :
    SatisfiesEnhancedSolutionRegularity α T u ω ζ ↔
      (∀ t ∈ Icc 0 T, MemHorizFracL2 (deltaMinExponent α) (u t)) ∧
      BddAbove ((fun t ↦ lpNorm (horizFracChannel (deltaMinExponent α) (u t)) 2 channelMeasure) ''
        Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        MemHorizFracL2 (deltaMinExponent α + α / 2) (u t)) ∧
      IntegrableOn
        (fun t ↦ lpNorm (horizFracChannel (deltaMinExponent α + α / 2) (u t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume ∧
      (∀ t ∈ Icc 0 T, MemLp (ω t) ∞ channelMeasure) ∧
      BddAbove ((fun t ↦ lpNorm (ω t) ∞ channelMeasure) '' Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, MemHorizFracL2 ((3 - 2 * α) / 2) (ω t)) ∧
      BddAbove ((fun t ↦ lpNorm (horizFracChannel ((3 - 2 * α) / 2) (ω t)) 2 channelMeasure) ''
        Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 ((3 - α) / 2) (ω t)) ∧
      IntegrableOn (fun t ↦ lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume ∧
      (∀ t ∈ Icc 0 T, HasVerticalWeakDerivOnChannel (ω t) (ζ t)) ∧
      (∀ t ∈ Icc 0 T, MemLp (ζ t) 2 channelMeasure) ∧
      BddAbove ((fun t ↦ lpNorm (ζ t) 2 channelMeasure) '' Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 (α / 2) (ζ t)) ∧
      IntegrableOn (fun t ↦ lpNorm (horizFracChannel (α / 2) (ζ t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume := Iff.rfl

/-- Beale–Kato–Majda integral criterion on $[0, T]$ with bound $B_{\mathrm{BKM}} \ge 0$:
almost-everywhere membership $\omega(t) \in \mathcal{D}_h^{(3 - \alpha)/2}(\Omega)$, integrability,
and $\int_{[0, T]} \|\Lambda_h^{(3 - \alpha)/2}\omega(t)\|_{L^2(\Omega)}^2\,dt \le
B_{\mathrm{BKM}}$. -/
def SatisfiesBKMCriterionOn (α T B_bkm : ℝ) (ω : ℝ → UnitAddCircle × ℝ → ℝ) : Prop :=
  0 ≤ B_bkm ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 ((3 - α) / 2) (ω t)) ∧
  IntegrableOn (fun t ↦ lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2)
    (Icc 0 T) volume ∧
  (∫ t in Icc 0 T, lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2) ≤ B_bkm

/-- Unfolding characterization of `SatisfiesBKMCriterionOn`. -/
@[simp, grind =] lemma satisfiesBKMCriterionOn_iff (α T B_bkm : ℝ)
    (ω : ℝ → UnitAddCircle × ℝ → ℝ) :
    SatisfiesBKMCriterionOn α T B_bkm ω ↔
      0 ≤ B_bkm ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemHorizFracL2 ((3 - α) / 2) (ω t)) ∧
      IntegrableOn (fun t ↦ lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2)
        (Icc 0 T) volume ∧
      (∫ t in Icc 0 T, lpNorm (horizFracChannel ((3 - α) / 2) (ω t)) 2 channelMeasure ^ 2) ≤
        B_bkm := Iff.rfl

/-- Descended channel velocity $u_U(t)(x, z) = U(t, \tilde{x}, z)$ evaluated at the canonical
representative $\tilde{x} \in [0, 1)$ of $x \in \mathbb{T}$. -/
noncomputable def smoothChannelVelocity (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) : ℝ :=
  U t (AddCircle.equivIco 1 0 q.1 : ℝ) q.2

/-- Pointwise evaluation formula for `smoothChannelVelocity`. -/
@[simp, grind =] lemma smoothChannelVelocity_apply (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) :
    smoothChannelVelocity U t q = U t (AddCircle.equivIco 1 0 q.1 : ℝ) q.2 := rfl

/-- Functional definitional equality for `smoothChannelVelocity`. -/
lemma smoothChannelVelocity_def (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    smoothChannelVelocity U t = fun q ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) q.2 := rfl

/-- The descended channel velocity of the zero space-time field vanishes. -/
@[simp, grind =] lemma smoothChannelVelocity_zero (t : ℝ) : smoothChannelVelocity 0 t = 0 := rfl

/-- Descended hydrostatic vorticity $\omega_U(t)(x, z) = \partial_z U(t, \tilde{x}, z)$ on
`UnitAddCircle × ℝ`. -/
noncomputable def smoothChannelVorticity (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) : ℝ :=
  deriv (fun z ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z) q.2

/-- Pointwise evaluation formula for `smoothChannelVorticity`. -/
@[simp, grind =] lemma smoothChannelVorticity_apply (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) :
    smoothChannelVorticity U t q =
      deriv (fun z ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z) q.2 := rfl

/-- Functional definitional equality for `smoothChannelVorticity`. -/
lemma smoothChannelVorticity_def (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    smoothChannelVorticity U t =
      fun q ↦ deriv (fun z ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z) q.2 := rfl

/-- The descended hydrostatic vorticity of the zero space-time field vanishes. -/
@[simp, grind =] lemma smoothChannelVorticity_zero (t : ℝ) : smoothChannelVorticity 0 t = 0 := by
  ext q; simp

/-- Descended vertical vorticity derivative $\zeta_U(t)(x, z) = \partial_z^2 U(t, \tilde{x}, z)$
on `UnitAddCircle × ℝ`. -/
noncomputable def smoothChannelVertDerivVorticity (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) : ℝ :=
  deriv (fun z ↦ deriv (fun z' ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z') z) q.2

/-- Pointwise evaluation formula for `smoothChannelVertDerivVorticity`. -/
@[simp, grind =] lemma smoothChannelVertDerivVorticity_apply (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q : UnitAddCircle × ℝ) :
    smoothChannelVertDerivVorticity U t q =
      deriv (fun z ↦ deriv (fun z' ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z') z) q.2 := rfl

/-- Functional definitional equality for `smoothChannelVertDerivVorticity`. -/
lemma smoothChannelVertDerivVorticity_def (U : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    smoothChannelVertDerivVorticity U t =
      fun q ↦ deriv (fun z ↦ deriv (fun z' ↦ U t (AddCircle.equivIco 1 0 q.1 : ℝ) z') z) q.2 := rfl

/-- The descended vertical vorticity derivative of the zero space-time field vanishes. -/
@[simp, grind =] lemma smoothChannelVertDerivVorticity_zero (t : ℝ) :
    smoothChannelVertDerivVorticity 0 t = 0 := by
  ext q; simp

/-- Classical smooth channel solution $(U, P)$ on $[0, T_1]$: $U \in C^\infty(\mathbb{R}^3)$ and
$z$-independent pressure $P \in C^\infty(\mathbb{R}^2)$ are $1$-periodic in $x$, satisfy zero
vertical mean on $[0, 1]$ for $t \in [0, T_1]$, and solve the hydrostatic momentum equation
pointwise on $[0, T_1] \times \mathbb{R} \times [0, 1]$. -/
def IsSmoothChannelSolutionOn (ν α T₁ : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ P p.1 p.2) ∧
  (∀ t x z : ℝ, U t (x + 1) z = U t x z) ∧
  (∀ t x : ℝ, P t (x + 1) = P t x) ∧
  (∀ t ∈ Icc 0 T₁, ∀ x : ℝ, (∫ z in (0 : ℝ)..1, U t x z) = 0) ∧
  ∀ t ∈ Icc 0 T₁, ∀ x : ℝ, ∀ z ∈ Icc (0 : ℝ) 1,
    deriv (fun τ ↦ U τ x z) t + U t x z * deriv (fun y ↦ U t y z) x -
      (∫ z' in (0 : ℝ)..z, deriv (fun y ↦ U t y z') x) * deriv (fun ζ ↦ U t x ζ) z +
      deriv (fun y ↦ P t y) x +
      ν * horizFracChannel α (smoothChannelVelocity U t) ((x : UnitAddCircle), z) = 0

/-- Unfolding characterization of `IsSmoothChannelSolutionOn`. -/
@[simp, grind =] lemma isSmoothChannelSolutionOn_iff (ν α T₁ : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) :
    IsSmoothChannelSolutionOn ν α T₁ U P ↔
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ P p.1 p.2) ∧
      (∀ t x z : ℝ, U t (x + 1) z = U t x z) ∧
      (∀ t x : ℝ, P t (x + 1) = P t x) ∧
      (∀ t ∈ Icc 0 T₁, ∀ x : ℝ, (∫ z in (0 : ℝ)..1, U t x z) = 0) ∧
      ∀ t ∈ Icc 0 T₁, ∀ x : ℝ, ∀ z ∈ Icc (0 : ℝ) 1,
        deriv (fun τ ↦ U τ x z) t + U t x z * deriv (fun y ↦ U t y z) x -
          (∫ z' in (0 : ℝ)..z, deriv (fun y ↦ U t y z') x) * deriv (fun ζ ↦ U t x ζ) z +
          deriv (fun y ↦ P t y) x +
          ν * horizFracChannel α (smoothChannelVelocity U t) ((x : UnitAddCircle), z) = 0 :=
  Iff.rfl

/-- Initial norm domination of a smooth velocity field $U(0, \cdot, \cdot)$ relative to
$(u_0, \omega_0, \zeta_0)$, guarding slicewise fractional Sobolev comparisons by
`MemHorizFracL2 s u₀` and `MemHorizFracL2 s ω₀`. -/
def HasDominatedSmoothInitialNorms (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ)
    (U : ℝ → ℝ → ℝ → ℝ) : Prop :=
  lpNorm (smoothChannelVelocity U 0) 2 channelMeasure ≤ 2 * lpNorm u₀ 2 channelMeasure ∧
  (∀ s : ℝ, MemHorizFracL2 s u₀ →
    lpNorm (horizFracChannel s (smoothChannelVelocity U 0)) 2 channelMeasure ≤
      2 * lpNorm (horizFracChannel s u₀) 2 channelMeasure) ∧
  lpNorm (smoothChannelVorticity U 0) ∞ channelMeasure ≤ lpNorm ω₀ ∞ channelMeasure ∧
  lpNorm (smoothChannelVorticity U 0) 2 channelMeasure ≤ lpNorm ω₀ 2 channelMeasure ∧
  (∀ s : ℝ, MemHorizFracL2 s ω₀ →
    lpNorm (horizFracChannel s (smoothChannelVorticity U 0)) 2 channelMeasure ≤
      lpNorm (horizFracChannel s ω₀) 2 channelMeasure) ∧
  lpNorm (smoothChannelVertDerivVorticity U 0) 2 channelMeasure ≤ lpNorm ζ₀ 2 channelMeasure

/-- Unfolding characterization of `HasDominatedSmoothInitialNorms`. -/
@[simp, grind =] lemma hasDominatedSmoothInitialNorms_iff (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ)
    (U : ℝ → ℝ → ℝ → ℝ) :
    HasDominatedSmoothInitialNorms u₀ ω₀ ζ₀ U ↔
      lpNorm (smoothChannelVelocity U 0) 2 channelMeasure ≤ 2 * lpNorm u₀ 2 channelMeasure ∧
      (∀ s : ℝ, MemHorizFracL2 s u₀ →
        lpNorm (horizFracChannel s (smoothChannelVelocity U 0)) 2 channelMeasure ≤
          2 * lpNorm (horizFracChannel s u₀) 2 channelMeasure) ∧
      lpNorm (smoothChannelVorticity U 0) ∞ channelMeasure ≤ lpNorm ω₀ ∞ channelMeasure ∧
      lpNorm (smoothChannelVorticity U 0) 2 channelMeasure ≤ lpNorm ω₀ 2 channelMeasure ∧
      (∀ s : ℝ, MemHorizFracL2 s ω₀ →
        lpNorm (horizFracChannel s (smoothChannelVorticity U 0)) 2 channelMeasure ≤
          lpNorm (horizFracChannel s ω₀) 2 channelMeasure) ∧
      lpNorm (smoothChannelVertDerivVorticity U 0) 2 channelMeasure ≤
        lpNorm ζ₀ 2 channelMeasure := Iff.rfl

/-- Uniform Beale–Kato–Majda bound $B_{\mathrm{BKM}}$ across all subhorizons $T_1 \in (0, T]$ and
classical smooth channel solutions $(U, P)$ on $[0, T_1]$ with initial norms dominated by
$(u_0, \omega_0, \zeta_0)$. -/
def HasUniformSmoothBKMBound (ν α T B_bkm : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) : Prop :=
  ∀ T₁ ∈ Ioc 0 T, ∀ (U : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ),
    IsSmoothChannelSolutionOn ν α T₁ U P → HasDominatedSmoothInitialNorms u₀ ω₀ ζ₀ U →
    SatisfiesBKMCriterionOn α T₁ B_bkm (smoothChannelVorticity U)

/-- Unfolding characterization of `HasUniformSmoothBKMBound`. -/
@[simp, grind =] lemma hasUniformSmoothBKMBound_iff (ν α T B_bkm : ℝ)
    (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) :
    HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀ ↔
      ∀ T₁ ∈ Ioc 0 T, ∀ (U : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ),
        IsSmoothChannelSolutionOn ν α T₁ U P → HasDominatedSmoothInitialNorms u₀ ω₀ ζ₀ U →
        SatisfiesBKMCriterionOn α T₁ B_bkm (smoothChannelVorticity U) := Iff.rfl

/-- Strong BKM channel continuation on $[0, T]$ for $(u_0, \omega_0, \zeta_0)$: existence of a
strong solution $(u, \omega)$ with enhanced regularity, initial traces $(\omega_0, \zeta_0)$, and
`channelMeasure`-almost-everywhere uniqueness at each $t \in [0, T]$ among strong solutions
satisfying the BKM criterion. -/
def ExistsStrongBKMChannelContinuation (ν α T : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) : Prop :=
  ∃ u ω ζ : ℝ → UnitAddCircle × ℝ → ℝ,
    IsStrongChannelSolutionOn ν α T u₀ u ω ∧ SatisfiesEnhancedSolutionRegularity α T u ω ζ ∧
    ω 0 =ᵐ[channelMeasure] ω₀ ∧ ζ 0 =ᵐ[channelMeasure] ζ₀ ∧
    ∀ (u' ω' : ℝ → UnitAddCircle × ℝ → ℝ) (B' : ℝ),
      IsStrongChannelSolutionOn ν α T u₀ u' ω' → SatisfiesBKMCriterionOn α T B' ω' →
      ∀ t ∈ Icc 0 T, u' t =ᵐ[channelMeasure] u t

/-- Unfolding characterization of `ExistsStrongBKMChannelContinuation`. -/
@[simp, grind =] lemma existsStrongBKMChannelContinuation_iff (ν α T : ℝ)
    (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) :
    ExistsStrongBKMChannelContinuation ν α T u₀ ω₀ ζ₀ ↔
      ∃ u ω ζ : ℝ → UnitAddCircle × ℝ → ℝ,
        IsStrongChannelSolutionOn ν α T u₀ u ω ∧ SatisfiesEnhancedSolutionRegularity α T u ω ζ ∧
        ω 0 =ᵐ[channelMeasure] ω₀ ∧ ζ 0 =ᵐ[channelMeasure] ζ₀ ∧
        ∀ (u' ω' : ℝ → UnitAddCircle × ℝ → ℝ) (B' : ℝ),
          IsStrongChannelSolutionOn ν α T u₀ u' ω' → SatisfiesBKMCriterionOn α T B' ω' →
          ∀ t ∈ Icc 0 T, u' t =ᵐ[channelMeasure] u t := Iff.rfl

/-- Fixed-datum Beale–Kato–Majda continuation property at $(\nu, \alpha, T)$: under the critical
$\alpha = 1$ vorticity-smallness guard $\|\omega_0\|_{L^\infty(\Omega)} < \nu$ (vacuous for
$\alpha \ne 1$), every uniform smooth BKM bound $B_{\mathrm{BKM}} \ge 0$ on $(0, T]$ yields
strong continuation on $[0, T]$. -/
def FractionalPEBKMContinuationFor (ν α T : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) : Prop :=
  (α = 1 → 0 < ν → lpNorm ω₀ ∞ channelMeasure < ν) →
  ∀ B_bkm : ℝ, 0 ≤ B_bkm → HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀ →
    ExistsStrongBKMChannelContinuation ν α T u₀ ω₀ ζ₀

/-- Unfolding characterization of `FractionalPEBKMContinuationFor`. -/
@[simp, grind =, nolint simpNF] lemma fractionalPEBKMContinuationFor_iff (ν α T : ℝ)
    (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ) :
    FractionalPEBKMContinuationFor ν α T u₀ ω₀ ζ₀ ↔
      ((α = 1 → 0 < ν → lpNorm ω₀ ∞ channelMeasure < ν) →
      ∀ B_bkm : ℝ, 0 ≤ B_bkm → HasUniformSmoothBKMBound ν α T B_bkm u₀ ω₀ ζ₀ →
        ExistsStrongBKMChannelContinuation ν α T u₀ ω₀ ζ₀) := Iff.rfl

/-- Class-scoped Abdo–Lin–Tan Beale–Kato–Majda continuation property on $\mathcal{D}_0$: for all
$\nu > 0$, $\alpha \in [1, 2]$, $T > 0$, and admissible $(u_0, \omega_0, \zeta_0) \in
\mathcal{D}_0$, `FractionalPEBKMContinuationFor` holds. -/
def FractionalPEBKMContinuation
    (𝒟₀ : Set ((UnitAddCircle × ℝ → ℝ) × (UnitAddCircle × ℝ → ℝ) ×
      (UnitAddCircle × ℝ → ℝ))) : Prop :=
  ∀ (ν α T : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ),
    0 < ν → 1 ≤ α → α ≤ 2 → 0 < T → (u₀, ω₀, ζ₀) ∈ 𝒟₀ → IsAdmissibleInitialData α u₀ ω₀ ζ₀ →
    FractionalPEBKMContinuationFor ν α T u₀ ω₀ ζ₀

/-- Unfolding characterization of `FractionalPEBKMContinuation`. -/
@[simp, grind =, nolint simpNF] lemma fractionalPEBKMContinuation_iff
    (𝒟₀ : Set ((UnitAddCircle × ℝ → ℝ) × (UnitAddCircle × ℝ → ℝ) ×
      (UnitAddCircle × ℝ → ℝ))) :
    FractionalPEBKMContinuation 𝒟₀ ↔
      ∀ (ν α T : ℝ) (u₀ ω₀ ζ₀ : UnitAddCircle × ℝ → ℝ),
        0 < ν → 1 ≤ α → α ≤ 2 → 0 < T → (u₀, ω₀, ζ₀) ∈ 𝒟₀ → IsAdmissibleInitialData α u₀ ω₀ ζ₀ →
        FractionalPEBKMContinuationFor ν α T u₀ ω₀ ζ₀ := Iff.rfl

/-- Monotonicity of `FractionalPEBKMContinuation` under restricting the initial-data class. -/
theorem FractionalPEBKMContinuation.mono
    {𝒟₁ 𝒟₂ : Set ((UnitAddCircle × ℝ → ℝ) × (UnitAddCircle × ℝ → ℝ) ×
      (UnitAddCircle × ℝ → ℝ))}
    (hsub : 𝒟₁ ⊆ 𝒟₂) (h : FractionalPEBKMContinuation 𝒟₂) :
    FractionalPEBKMContinuation 𝒟₁ :=
  fun ν α T u₀ ω₀ ζ₀ hν hα1 hα2 hT hmem hadm ↦
    h ν α T u₀ ω₀ ζ₀ hν hα1 hα2 hT (hsub hmem) hadm

end FractionalPrimitiveEquations

end HydrostaticChannel
