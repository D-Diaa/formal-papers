module

public import PaperLib.Geometry.Integral.FavardLength
public import PaperLib.Geometry.Integral.MultiscaleBallTree

/-!
# Mollified Projection Densities, Truncated Riesz Energy, and Mattila's Favard Lower Bound

Mattila's $1$-Frostman energy method for planar directional projections and universal logarithmic
and $c / n$ Favard-length lower bounds on $\delta$-neighborhoods in $\mathbb{C}$.

## Main declarations

- `mollifiedProjDensityENNReal`, `mollifiedProjDensity`: extended-real and real $\delta$-mollified
  directional projection densities on $\mathbb{C}$.
- `mem_image_lineProjCoord_thickening_of_mollifiedProjDensityENNReal_ne_zero`,
  `measurable_mollifiedProjDensityENNReal_uncurry`, `measurable_mollifiedProjDensityENNReal`,
  `measurable_mollifiedProjDensityENNReal_left`, `lintegral_mollifiedProjDensityENNReal`,
  `setLIntegral_Icc_lintegral_mollifiedProjDensityENNReal`: support containment, measurability, and
  Tonelli $L^1$ mass identities.
- `pi_mul_sq_le_favardLengthENNReal_thickening_mul_energy`,
  `lintegral_mollifiedProjDensityENNReal_sq_le`, `setLIntegral_Icc_indicator_strip_le`,
  `pi_inv_mul_setLIntegral_mollifiedProjDensityENNReal_sq_le`: Cauchy--Schwarz Favard lower bound
  and strip-incidence / truncated Riesz $1$-energy bounds.
- `mattilaFrostmanBound`, `mattilaFrostmanLogConst`, `setLIntegral_min_inv_norm_le_dyadic`,
  `setLIntegral_min_inv_norm_le_mattilaFrostmanBound`,
  `div_mattilaFrostmanBound_le_favardLengthENNReal_thickening`,
  `favardLengthENNReal_thickening_and_cthickening_ge`,
  `div_mattilaFrostmanBound_le_favardLength_thickening`,
  `favardLength_thickening_and_cthickening_ge`, `div_log_inv_le_favardLength_thickening`,
  `exists_pos_div_log_inv_le_favardLength_thickening`: dyadic-shell potential bounds and Mattila's
  $1$-Frostman Favard lower bounds.
- `MultiscaleBallTree.inv_mattilaFrostmanBound_le_favardLength_thickening`,
  `MultiscaleBallTree.favardLength_thickening_and_cthickening_ge`,
  `MultiscaleBallTree.favardLength_thickening_scaleRadius_ge`,
  `MultiscaleBallTree.favardLength_thickening_inv_pow_ge`,
  `MultiscaleBallTree.favardLength_thickening_zpow_neg_ge`,
  `MultiscaleBallTree.exists_pos_div_le_favardLength_thickening_four_pow`: Mattila Favard lower
  bounds on annular-separated multi-scale closed-ball Cantor trees.
-/

@[expose] public section

section MollifiedProjectionDensity

open MeasureTheory Set
open scoped ENNReal

/-- Extended-real $\delta$-mollified directional projection density
$g_{\mu, \delta, \theta}^\infty(t) = (2\delta)^{-1}\,\mu(\{z \in \mathbb{C} \mid
|\pi_\theta(z) - t| < \delta\})$ for $\delta > 0$, and $0$ for $\delta \le 0$. -/
noncomputable def mollifiedProjDensityENNReal (μ : Measure ℂ) (δ θ t : ℝ) : ℝ≥0∞ :=
  if 0 < δ then (ENNReal.ofReal (2 * δ))⁻¹ * μ {z : ℂ | |lineProjCoord θ z - t| < δ} else 0

lemma mollifiedProjDensityENNReal_def (μ : Measure ℂ) (δ θ t : ℝ) :
    mollifiedProjDensityENNReal μ δ θ t =
      if 0 < δ then (ENNReal.ofReal (2 * δ))⁻¹ * μ {z : ℂ | |lineProjCoord θ z - t| < δ} else 0 :=
  rfl

/-- Strip-measure formula for `mollifiedProjDensityENNReal` when $\delta > 0$. -/
theorem mollifiedProjDensityENNReal_of_pos (μ : Measure ℂ) {δ : ℝ} (hδ : 0 < δ) (θ t : ℝ) :
    mollifiedProjDensityENNReal μ δ θ t =
      (ENNReal.ofReal (2 * δ))⁻¹ * μ {z : ℂ | |lineProjCoord θ z - t| < δ} := by
  simp [mollifiedProjDensityENNReal_def, hδ]

/-- `mollifiedProjDensityENNReal` vanishes whenever $\delta \le 0$. -/
@[simp, grind =]
theorem mollifiedProjDensityENNReal_of_nonpos (μ : Measure ℂ) {δ : ℝ} (hδ : δ ≤ 0) (θ t : ℝ) :
    mollifiedProjDensityENNReal μ δ θ t = 0 := by
  simp [mollifiedProjDensityENNReal_def, not_lt.mpr hδ]

/-- Real-valued $\delta$-mollified directional projection density
$g_{\mu, \delta, \theta}(t) = (g_{\mu, \delta, \theta}^\infty(t)).\mathrm{toReal}$. -/
noncomputable def mollifiedProjDensity (μ : Measure ℂ) (δ θ t : ℝ) : ℝ :=
  (mollifiedProjDensityENNReal μ δ θ t).toReal

lemma mollifiedProjDensity_def (μ : Measure ℂ) (δ θ t : ℝ) :
    mollifiedProjDensity μ δ θ t = (mollifiedProjDensityENNReal μ δ θ t).toReal := rfl

/-- `mollifiedProjDensity` is nonnegative everywhere. -/
theorem mollifiedProjDensity_nonneg (μ : Measure ℂ) (δ θ t : ℝ) :
    0 ≤ mollifiedProjDensity μ δ θ t := ENNReal.toReal_nonneg

/-- `mollifiedProjDensity` vanishes whenever $\delta \le 0$. -/
@[simp, grind =]
theorem mollifiedProjDensity_of_nonpos (μ : Measure ℂ) {δ : ℝ} (hδ : δ ≤ 0) (θ t : ℝ) :
    mollifiedProjDensity μ δ θ t = 0 := by
  simp [mollifiedProjDensity_def, mollifiedProjDensityENNReal_of_nonpos μ hδ]

/-- `mollifiedProjDensityENNReal` vanishes on the zero measure. -/
@[simp, grind =] theorem mollifiedProjDensityENNReal_zero (δ θ t : ℝ) :
    mollifiedProjDensityENNReal (0 : Measure ℂ) δ θ t = 0 := by
  simp [mollifiedProjDensityENNReal_def]

/-- `mollifiedProjDensity` vanishes on the zero measure. -/
@[simp, grind =] theorem mollifiedProjDensity_zero (δ θ t : ℝ) :
    mollifiedProjDensity (0 : Measure ℂ) δ θ t = 0 := by simp [mollifiedProjDensity_def]

/-- `mollifiedProjDensityENNReal` is additive in the measure $\mu$. -/
theorem mollifiedProjDensityENNReal_add (μ ν : Measure ℂ) (δ θ t : ℝ) :
    mollifiedProjDensityENNReal (μ + ν) δ θ t =
      mollifiedProjDensityENNReal μ δ θ t + mollifiedProjDensityENNReal ν δ θ t := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · simp [mollifiedProjDensityENNReal_of_pos _ hδ, mul_add]
  · simp [hδ]

/-- `mollifiedProjDensityENNReal` is $[0, \infty]$-homogeneous in the measure $\mu$. -/
theorem mollifiedProjDensityENNReal_smul (c : ℝ≥0∞) (μ : Measure ℂ) (δ θ t : ℝ) :
    mollifiedProjDensityENNReal (c • μ) δ θ t = c * mollifiedProjDensityENNReal μ δ θ t := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · simp only [mollifiedProjDensityENNReal_of_pos _ hδ, smul_apply, smul_eq_mul]; ring
  · simp [hδ]

/-- `mollifiedProjDensityENNReal` is monotone in the measure $\mu$. -/
theorem mollifiedProjDensityENNReal_mono {μ ν : Measure ℂ} (hμν : μ ≤ ν) (δ θ t : ℝ) :
    mollifiedProjDensityENNReal μ δ θ t ≤ mollifiedProjDensityENNReal ν δ θ t := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · rw [mollifiedProjDensityENNReal_of_pos μ hδ, mollifiedProjDensityENNReal_of_pos ν hδ]
    exact mul_le_mul_right (hμν _) _
  · simp [hδ]

private lemma inv_ofReal_mul_ofReal {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r = 1 :=
  ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma isOpen_strip_at (θ t δ : ℝ) : IsOpen {z : ℂ | |lineProjCoord θ z - t| < δ} :=
  isOpen_lt ((continuous_lineProjCoord θ).sub continuous_const).abs continuous_const

/-- Positive witness on $\mathbb{C}$: `mollifiedProjDensityENNReal (Measure.dirac 0) 1 0 0 ≠ 0`. -/
theorem mollifiedProjDensityENNReal_dirac_zero_at_zero_ne_zero :
    mollifiedProjDensityENNReal (Measure.dirac (0 : ℂ)) 1 0 0 ≠ 0 := by
  rw [mollifiedProjDensityENNReal_of_pos _ zero_lt_one,
    Measure.dirac_apply' _ (isOpen_strip_at 0 0 1).measurableSet]
  have hmem : (0 : ℂ) ∈ {z : ℂ | |lineProjCoord 0 z - 0| < 1} := by simp
  rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

/-- Negative witness on $\mathbb{C}$: `mollifiedProjDensityENNReal (Measure.dirac 0) 1 0 2 = 0`. -/
theorem mollifiedProjDensityENNReal_dirac_zero_at_two_eq_zero :
    mollifiedProjDensityENNReal (Measure.dirac (0 : ℂ)) 1 0 2 = 0 := by
  rw [mollifiedProjDensityENNReal_of_pos _ zero_lt_one,
    Measure.dirac_apply' _ (isOpen_strip_at 0 2 1).measurableSet]
  have hnot : (0 : ℂ) ∉ {z : ℂ | |lineProjCoord 0 z - 2| < 1} := by norm_num
  rw [indicator_of_notMem hnot, mul_zero]

/-- Nontrivial separation witness on $\mathbb{C}$ for `mollifiedProjDensityENNReal`. -/
theorem exists_mollifiedProjDensityENNReal_ne_zero_and_eq_zero :
    (∃ t : ℝ, mollifiedProjDensityENNReal (Measure.dirac (0 : ℂ)) 1 0 t ≠ 0) ∧
      (∃ t : ℝ, mollifiedProjDensityENNReal (Measure.dirac (0 : ℂ)) 1 0 t = 0) :=
  ⟨⟨0, mollifiedProjDensityENNReal_dirac_zero_at_zero_ne_zero⟩,
    ⟨2, mollifiedProjDensityENNReal_dirac_zero_at_two_eq_zero⟩⟩

/-- Positive witness on $\mathbb{C}$: `0 < mollifiedProjDensity (Measure.dirac 0) 1 0 0`. -/
theorem mollifiedProjDensity_dirac_zero_at_zero_pos :
    0 < mollifiedProjDensity (Measure.dirac (0 : ℂ)) 1 0 0 := by
  refine ENNReal.toReal_pos mollifiedProjDensityENNReal_dirac_zero_at_zero_ne_zero ?_
  rw [mollifiedProjDensityENNReal_of_pos _ zero_lt_one]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (measure_ne_top _ _)

/-- Negative witness on $\mathbb{C}$: `mollifiedProjDensity (Measure.dirac 0) 1 0 2 = 0`. -/
theorem mollifiedProjDensity_dirac_zero_at_two_eq_zero :
    mollifiedProjDensity (Measure.dirac (0 : ℂ)) 1 0 2 = 0 := by
  rw [mollifiedProjDensity_def, mollifiedProjDensityENNReal_dirac_zero_at_two_eq_zero,
    ENNReal.toReal_zero]

/-- Nontrivial separation witness on $\mathbb{C}$ for `mollifiedProjDensity`. -/
theorem exists_mollifiedProjDensity_pos_and_eq_zero :
    (∃ t : ℝ, 0 < mollifiedProjDensity (Measure.dirac (0 : ℂ)) 1 0 t) ∧
      (∃ t : ℝ, mollifiedProjDensity (Measure.dirac (0 : ℂ)) 1 0 t = 0) :=
  ⟨⟨0, mollifiedProjDensity_dirac_zero_at_zero_pos⟩,
    ⟨2, mollifiedProjDensity_dirac_zero_at_two_eq_zero⟩⟩

/-- **Support containment**: whenever $g_{\mu|_K, \delta, \theta}^\infty(t) \neq 0$, one has
$t \in \pi_\theta(N_\delta^\circ(K))$. -/
theorem mem_image_lineProjCoord_thickening_of_mollifiedProjDensityENNReal_ne_zero
    {μ : Measure ℂ} {K : Set ℂ} {δ θ t : ℝ}
    (hne : mollifiedProjDensityENNReal (μ.restrict K) δ θ t ≠ 0) :
    t ∈ lineProjCoord θ '' Metric.thickening δ K := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (hne (mollifiedProjDensityENNReal_of_nonpos _ hδ θ t)).elim
  rw [mollifiedProjDensityENNReal_of_pos _ hδ] at hne
  have hμ_ne : μ ({z : ℂ | |lineProjCoord θ z - t| < δ} ∩ K) ≠ 0 := by
    rw [← Measure.restrict_apply (isOpen_strip_at θ t δ).measurableSet]
    exact right_ne_zero_of_mul hne
  obtain ⟨z, hzt, hzK⟩ := nonempty_of_measure_ne_zero hμ_ne
  rw [image_lineProjCoord_thickening, Metric.mem_thickening_iff]
  exact ⟨lineProjCoord θ z, ⟨z, hzK, rfl⟩, by simpa [Real.dist_eq, abs_sub_comm] using hzt⟩

private lemma isOpen_strip_prod3 (δ : ℝ) :
    IsOpen {p : (ℝ × ℝ) × ℂ | |lineProjCoord p.1.1 p.2 - p.1.2| < δ} := by
  refine isOpen_lt ?_ continuous_const
  exact ((continuous_lineProjCoord_uncurry.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_snd.comp continuous_fst)).abs

/-- For `[SFinite μ]`, $(\theta, t) \mapsto g_{\mu, \delta, \theta}^\infty(t)$ is Borel measurable
on $\mathbb{R}^2$. -/
theorem measurable_mollifiedProjDensityENNReal_uncurry (μ : Measure ℂ) [SFinite μ] (δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ mollifiedProjDensityENNReal μ δ p.1 p.2) := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · simp_rw [mollifiedProjDensityENNReal_of_pos μ hδ]
    exact (measurable_measure_prodMk_left (isOpen_strip_prod3 δ).measurableSet).const_mul _
  · simp_rw [mollifiedProjDensityENNReal_of_nonpos μ hδ]; exact measurable_const

/-- For `[SFinite μ]`, $t \mapsto g_{\mu, \delta, \theta}^\infty(t)$ is Borel measurable. -/
theorem measurable_mollifiedProjDensityENNReal (μ : Measure ℂ) [SFinite μ] (δ θ : ℝ) :
    Measurable (mollifiedProjDensityENNReal μ δ θ) :=
  Measurable.of_uncurry_left (f := mollifiedProjDensityENNReal μ δ)
    (measurable_mollifiedProjDensityENNReal_uncurry μ δ)

/-- For `[SFinite μ]`, $\theta \mapsto g_{\mu, \delta, \theta}^\infty(t)$ is Borel measurable. -/
theorem measurable_mollifiedProjDensityENNReal_left (μ : Measure ℂ) [SFinite μ] (δ t : ℝ) :
    Measurable (fun θ : ℝ ↦ mollifiedProjDensityENNReal μ δ θ t) :=
  Measurable.of_uncurry_right (f := mollifiedProjDensityENNReal μ δ)
    (measurable_mollifiedProjDensityENNReal_uncurry μ δ)

/-- **Tonelli $L^1$ mass identity** at fixed angle $\theta$: for `[SFinite μ]` and $\delta > 0$,
$\int_{\mathbb{R}}^- g_{\mu, \delta, \theta}^\infty(t)\,d\lambda_1(t) = \mu(\mathbb{C})$. -/
theorem lintegral_mollifiedProjDensityENNReal (μ : Measure ℂ) [SFinite μ] {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ) :
    (∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t) = μ Set.univ := by
  simp_rw [mollifiedProjDensityENNReal_of_pos μ hδ]
  let S : Set (ℝ × ℂ) := {p : ℝ × ℂ | |lineProjCoord θ p.2 - p.1| < δ}
  have hs : MeasurableSet S :=
    (isOpen_lt (((continuous_lineProjCoord θ).comp continuous_snd).sub continuous_fst).abs
      continuous_const).measurableSet
  change (∫⁻ t : ℝ, (ENNReal.ofReal (2 * δ))⁻¹ * μ (Prod.mk t ⁻¹' S)) = μ Set.univ
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    ← Measure.prod_apply (μ := volume) (ν := μ) hs, Measure.prod_apply_symm hs]
  have hvol : ∀ z : ℂ, volume ((fun t : ℝ ↦ (t, z)) ⁻¹' S) = ENNReal.ofReal (2 * δ) := fun z ↦ by
    have heq : (fun t : ℝ ↦ (t, z)) ⁻¹' S = Metric.ball (lineProjCoord θ z) δ := by
      ext t; simp [S, Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    rw [heq, Real.volume_ball]
  simp_rw [hvol, lintegral_const]
  rw [← mul_assoc, inv_ofReal_mul_ofReal (by positivity), one_mul]

/-- **Angular-integrated Tonelli $L^1$ mass identity**: for `[SFinite μ]` and $\delta > 0$,
$\int_{[0, \pi]}^- \int_{\mathbb{R}}^- g_{\mu, \delta, \theta}^\infty(t)\,d\lambda_1(t)\,d\theta =
\pi\,\mu(\mathbb{C})$. -/
theorem setLIntegral_Icc_lintegral_mollifiedProjDensityENNReal (μ : Measure ℂ) [SFinite μ]
    {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t) =
      ENNReal.ofReal Real.pi * μ Set.univ := by
  simp_rw [lintegral_mollifiedProjDensityENNReal μ hδ]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

end MollifiedProjectionDensity

section CauchySchwarzAndStripEnergy

open MeasureTheory Set
open scoped ENNReal

/-- **Cauchy--Schwarz Favard lower bound**: for `[SFinite μ]`, $K \subseteq \mathbb{C}$, and
$\delta > 0$, $\pi\,\mu|_K(\mathbb{C})^2 \le \mathrm{Fav}_\infty(N_\delta^\circ(K)) \cdot
\int_{[0, \pi]}^- \int_{\mathbb{R}}^- g_{\mu|_K, \delta, \theta}^\infty(t)^2\,d\lambda_1(t)
\,d\theta$. -/
theorem pi_mul_sq_le_favardLengthENNReal_thickening_mul_energy (μ : Measure ℂ) [SFinite μ]
    (K : Set ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal Real.pi * (μ.restrict K) Set.univ ^ 2 ≤
      favardLengthENNReal (Metric.thickening δ K) *
        ∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ t : ℝ,
          mollifiedProjDensityENNReal (μ.restrict K) δ θ t ^ 2 := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Set.Icc 0 Real.pi)).prod volume
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ lineProjCoord p.1 '' Metric.thickening δ K}
  have hE_meas : MeasurableSet E := by
    rw [show E = {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ Metric.thickening δ K).Nonempty} by
      ext ⟨θ, t⟩; simp only [E, mem_ofPred_eq, ← setOf_orthNeedleLine_inter_nonempty]]
    exact measurableSet_orthNeedleLine_inter_nonempty_prod_of_isSigmaCompact
      (isSigmaCompact_thickening K δ)
  let f : ℝ × ℝ → ℝ≥0∞ := E.indicator 1
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ mollifiedProjDensityENNReal (μ.restrict K) δ p.1 p.2
  have hf_meas : Measurable f := measurable_one.indicator hE_meas
  have hg_meas : Measurable g := measurable_mollifiedProjDensityENNReal_uncurry (μ.restrict K) δ
  have hfg : ∀ p : ℝ × ℝ, (f * g) p = g p := fun ⟨θ, t⟩ ↦ by
    simp only [Pi.mul_apply, f, g]
    by_cases hg0 : mollifiedProjDensityENNReal (μ.restrict K) δ θ t = 0
    · simp [hg0]
    · simp [indicator_of_mem (show (θ, t) ∈ E from
        mem_image_lineProjCoord_thickening_of_mollifiedProjDensityENNReal_ne_zero hg0)]
  have hsq := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf_meas.aemeasurable hg_meas.aemeasurable) 2
  have hlhs : (∫⁻ p, (f * g) p ∂ν) = ENNReal.ofReal Real.pi * (μ.restrict K) Set.univ := by
    simp_rw [hfg]; rw [lintegral_prod g hg_meas.aemeasurable]
    exact setLIntegral_Icc_lintegral_mollifiedProjDensityENNReal (μ.restrict K) hδ
  have hint_f : (∫⁻ p, f p ^ (2 : ℝ) ∂ν) =
      ENNReal.ofReal Real.pi * favardLengthENNReal (Metric.thickening δ K) := by
    have hf2 : ∀ p : ℝ × ℝ, f p ^ (2 : ℝ) = f p := fun p ↦ by by_cases hp : p ∈ E <;> simp [f, hp]
    simp_rw [hf2]; rw [lintegral_prod f hf_meas.aemeasurable]
    have hslice : ∀ θ : ℝ, (∫⁻ t : ℝ, f (θ, t)) =
        volume (lineProjCoord θ '' Metric.thickening δ K) := fun θ ↦ by
      change (∫⁻ t : ℝ, (Prod.mk θ ⁻¹' E).indicator 1 t) = _; exact lintegral_indicator_one
        (hE_meas.preimage measurable_prodMk_left)
    simp_rw [hslice]
    rw [favardLengthENNReal_def, ← mul_assoc, ENNReal.ofReal_inv_of_pos Real.pi_pos,
      mul_comm (ENNReal.ofReal Real.pi), inv_ofReal_mul_ofReal Real.pi_pos, one_mul]
  have hint_g : (∫⁻ p, g p ^ (2 : ℝ) ∂ν) =
      ∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ t : ℝ,
        mollifiedProjDensityENNReal (μ.restrict K) δ θ t ^ 2 := by
    simp_rw [ENNReal.rpow_ofNat]; exact lintegral_prod _ (hg_meas.pow_const 2).aemeasurable
  have hhalf_sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      ENNReal.rpow_one]
  rw [hlhs, mul_pow, mul_pow, hhalf_sq, hhalf_sq, hint_f, hint_g, sq (ENNReal.ofReal Real.pi),
    mul_assoc (ENNReal.ofReal Real.pi), mul_assoc (ENNReal.ofReal Real.pi)] at hsq
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    ENNReal.ofReal_ne_top).mp hsq

/-- **Fixed-angle strip-incidence $L^2$ energy bound**: for `[SFinite μ]` and $\delta > 0$,
$\int_{\mathbb{R}}^- g_{\mu, \delta, \theta}^\infty(t)^2\,d\lambda_1(t) \le (2\delta)^{-1}
\int_{\mathbb{C}}^- \int_{\mathbb{C}}^- \mathbf{1}_{\{|\pi_\theta(w - z)| < 2\delta\}}(z, w)
\,d\mu(w)\,d\mu(z)$. -/
theorem lintegral_mollifiedProjDensityENNReal_sq_le (μ : Measure ℂ) [SFinite μ] {δ : ℝ}
    (hδ : 0 < δ) (θ : ℝ) :
    (∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t ^ 2) ≤
      (ENNReal.ofReal (2 * δ))⁻¹ *
        ∫⁻ z : ℂ, ∫⁻ w : ℂ,
          Set.indicator {p : ℂ × ℂ | |lineProjCoord θ (p.2 - p.1)| < 2 * δ} 1 (z, w) ∂μ ∂μ := by
  simp_rw [mollifiedProjDensityENNReal_of_pos μ hδ, mul_pow]
  let A : Set (ℝ × ℂ × ℂ) :=
    {q | |lineProjCoord θ q.2.1 - q.1| < δ ∧ |lineProjCoord θ q.2.2 - q.1| < δ}
  have hA : MeasurableSet A :=
    ((isOpen_lt (((continuous_lineProjCoord θ).comp (continuous_fst.comp continuous_snd)).sub
      continuous_fst).abs continuous_const).inter
    (isOpen_lt (((continuous_lineProjCoord θ).comp (continuous_snd.comp continuous_snd)).sub
      continuous_fst).abs continuous_const)).measurableSet
  have hslice : ∀ t : ℝ, μ {z : ℂ | |lineProjCoord θ z - t| < δ} ^ 2 =
      (μ.prod μ) (Prod.mk t ⁻¹' A) := fun t ↦ by
    change _ = (μ.prod μ) ({z | |lineProjCoord θ z - t| < δ} ×ˢ {w | |lineProjCoord θ w - t| < δ})
    rw [Measure.prod_prod, sq]
  simp_rw [hslice]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA),
    ← Measure.prod_apply (μ := volume) (ν := μ.prod μ) hA, Measure.prod_apply_symm hA]
  let B : Set (ℂ × ℂ) := {p : ℂ × ℂ | |lineProjCoord θ (p.2 - p.1)| < 2 * δ}
  have hB : MeasurableSet B := (isOpen_lt (((continuous_lineProjCoord θ).comp
    (continuous_snd.sub continuous_fst)).abs) continuous_const).measurableSet
  have hfiber : ∀ p : ℂ × ℂ,
      volume ((fun t : ℝ ↦ (t, p)) ⁻¹' A) ≤ ENNReal.ofReal (2 * δ) * B.indicator 1 p := by
    rintro ⟨z, w⟩; by_cases hp : (z, w) ∈ B
    · rw [indicator_of_mem hp, Pi.one_apply, mul_one]
      have hsub : (fun t : ℝ ↦ (t, (z, w))) ⁻¹' A ⊆ Metric.ball (lineProjCoord θ z) δ :=
        fun t ht ↦ by simpa [A, Metric.mem_ball, Real.dist_eq, abs_sub_comm] using ht.1
      exact (measure_mono hsub).trans_eq (Real.volume_ball _ _)
    · rw [indicator_of_notMem hp, mul_zero, nonpos_iff_eq_zero]
      have hemp : (fun t : ℝ ↦ (t, (z, w))) ⁻¹' A = ∅ := by
        ext t; simp only [A, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨htz, htw⟩; apply hp; simp only [B, mem_ofPred_eq, lineProjCoord_sub]
        rw [abs_sub_comm] at htz; linarith [abs_sub_le (lineProjCoord θ w) t (lineProjCoord θ z)]
      rw [hemp, measure_empty]
  have hint_le : (∫⁻ p : ℂ × ℂ, volume ((fun t : ℝ ↦ (t, p)) ⁻¹' A) ∂μ.prod μ) ≤
      ENNReal.ofReal (2 * δ) * ∫⁻ z : ℂ, ∫⁻ w : ℂ, B.indicator 1 (z, w) ∂μ ∂μ :=
    (lintegral_mono hfiber).trans_eq <| (lintegral_const_mul _ (measurable_one.indicator hB)).trans
      <| congrArg _ (lintegral_prod _ (measurable_one.indicator hB).aemeasurable)
  refine (mul_le_mul_right hint_le _).trans_eq ?_
  rw [sq, mul_assoc, ← mul_assoc ((ENNReal.ofReal (2 * δ))⁻¹) (ENNReal.ofReal (2 * δ)),
    inv_ofReal_mul_ofReal (by positivity), one_mul]

/-- **Angular strip-indicator bound**: for $\delta > 0$ and $z, w \in \mathbb{C}$,
$\int_{[0, \pi]}^- \mathbf{1}_{\{|\pi_\theta(w - z)| < 2\delta\}}(\theta)\,d\theta \le
\pi \cdot \min(1, 2\delta / |w - z|)$. -/
theorem setLIntegral_Icc_indicator_strip_le {δ : ℝ} (hδ : 0 < δ) (z w : ℂ) :
    (∫⁻ θ in Set.Icc 0 Real.pi, Set.indicator {θ : ℝ | |lineProjCoord θ (w - z)| < 2 * δ} 1 θ) ≤
      ENNReal.ofReal Real.pi * min 1 (ENNReal.ofReal (2 * δ) / ENNReal.ofReal ‖w - z‖) := by
  have hopen : IsOpen {θ : ℝ | |lineProjCoord θ (w - z)| < 2 * δ} :=
    isOpen_lt ((continuous_lineProjCoord_uncurry.comp
      (continuous_id.prodMk continuous_const)).abs) continuous_const
  rw [lintegral_indicator_one hopen.measurableSet, Measure.restrict_apply hopen.measurableSet,
    mul_min_of_nonneg 1 _ bot_le, mul_one]
  refine le_min ((measure_mono inter_subset_right).trans_eq (by rw [Real.volume_Icc, sub_zero])) ?_
  rcases eq_or_ne w z with rfl | hwz
  · rw [sub_self, norm_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.pi_pos).ne']
    exact le_top
  · have hnorm : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    have hset : {θ : ℝ | |lineProjCoord θ (w - z)| < 2 * δ} ∩ Set.Icc 0 Real.pi =
        {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ (2 * δ / ‖w - z‖) z} := by
      ext θ; simp only [mem_inter_iff, mem_ofPred_eq, mem_planarDoubleCone_iff,
        div_mul_cancel₀ _ hnorm.ne', and_comm]
    rw [hset]
    exact (volume_setOf_mem_planarDoubleCone_Icc_le z w (2 * δ / ‖w - z‖)).trans_eq
      (by rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_div_of_pos hnorm])

/-- **Truncated Riesz $1$-energy bound**: for `[SFinite μ]` and $\delta > 0$,
$\pi^{-1} \int_{[0, \pi]}^- \int_{\mathbb{R}}^- g_{\mu, \delta, \theta}^\infty(t)^2\,d\lambda_1(t)
\,d\theta \le \int_{\mathbb{C}}^- \int_{\mathbb{C}}^- \min((2\delta)^{-1}, |z - w|^{-1})
\,d\mu(w)\,d\mu(z)$. -/
theorem pi_inv_mul_setLIntegral_mollifiedProjDensityENNReal_sq_le (μ : Measure ℂ) [SFinite μ]
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t ^ 2 ≤
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹ ∂μ ∂μ := by
  let S : Set (ℝ × ℂ × ℂ) := {q | |lineProjCoord q.1 (q.2.2 - q.2.1)| < 2 * δ}
  have hS : MeasurableSet S :=
    (isOpen_lt ((continuous_lineProjCoord_uncurry.comp (continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)))).abs)
      continuous_const).measurableSet
  let fS : ℝ × ℂ × ℂ → ℝ≥0∞ := S.indicator 1
  have hind : Measurable fS := measurable_one.indicator hS
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 Real.pi)
  have hprod : ∀ θ : ℝ, (∫⁻ z : ℂ, ∫⁻ w : ℂ, fS (θ, z, w) ∂μ ∂μ) =
      ∫⁻ p : ℂ × ℂ, fS (θ, p) ∂(μ.prod μ) := fun θ ↦
    (lintegral_prod _ (hind.comp (measurable_prodMk_left (x := θ))).aemeasurable).symm
  have hstep1 : (∫⁻ θ : ℝ, ∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t ^ 2 ∂volume ∂ν) ≤
      (ENNReal.ofReal (2 * δ))⁻¹ * ∫⁻ θ : ℝ, ∫⁻ z : ℂ, ∫⁻ w : ℂ, fS (θ, z, w) ∂μ ∂μ ∂ν := by
    rw [← lintegral_const_mul _ (by simp_rw [hprod]; exact Measurable.lintegral_prod_right' hind)]
    refine lintegral_mono fun θ ↦ (lintegral_mollifiedProjDensityENNReal_sq_le μ hδ θ).trans ?_
    refine mul_le_mul_right (lintegral_mono fun z ↦ lintegral_mono fun w ↦ ?_) _
    by_cases h : |lineProjCoord θ (w - z)| < 2 * δ <;> simp [fS, S, h]
  have hswap : (∫⁻ θ : ℝ, ∫⁻ z : ℂ, ∫⁻ w : ℂ, fS (θ, z, w) ∂μ ∂μ ∂ν) =
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, ∫⁻ θ : ℝ, fS (θ, z, w) ∂ν ∂μ ∂μ :=
    (lintegral_congr hprod).trans <|
      (lintegral_prod (μ := ν) (ν := μ.prod μ) _ hind.aemeasurable).symm.trans <|
        (lintegral_prod_symm (μ := ν) (ν := μ.prod μ) _ hind.aemeasurable).trans <|
          lintegral_prod _ (Measurable.lintegral_prod_left' (μ := ν) hind).aemeasurable
  have hkernel : ∀ z w : ℂ,
      ENNReal.ofReal Real.pi⁻¹ * ((ENNReal.ofReal (2 * δ))⁻¹ * ∫⁻ θ : ℝ, fS (θ, z, w) ∂ν) ≤
        min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹ := fun z w ↦ by
    have hfun : (fun θ : ℝ ↦ fS (θ, z, w)) =
        Set.indicator {θ : ℝ | |lineProjCoord θ (w - z)| < 2 * δ} 1 := by
      ext θ; by_cases h : |lineProjCoord θ (w - z)| < 2 * δ <;> simp [fS, S, h]
    rw [hfun]
    refine (mul_le_mul_right (mul_le_mul_right (setLIntegral_Icc_indicator_strip_le hδ z w) _)
      _).trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos Real.pi_pos, mul_left_comm (ENNReal.ofReal (2 * δ))⁻¹,
      ← mul_assoc, ← mul_assoc, inv_ofReal_mul_ofReal Real.pi_pos, one_mul,
      mul_min_of_nonneg 1 _ bot_le, mul_one, norm_sub_rev z w]
    congr 1; rw [div_eq_mul_inv, ← mul_assoc, inv_ofReal_mul_ofReal (by positivity), one_mul]
  change ENNReal.ofReal Real.pi⁻¹ *
      (∫⁻ θ : ℝ, ∫⁻ t : ℝ, mollifiedProjDensityENNReal μ δ θ t ^ 2 ∂volume ∂ν) ≤ _
  refine (hswap ▸ mul_le_mul_right hstep1 (ENNReal.ofReal Real.pi⁻¹)).trans ?_
  have hm_pair : Measurable (fun p : ℂ × ℂ ↦ ∫⁻ θ : ℝ, fS (θ, p) ∂ν) :=
    Measurable.lintegral_prod_left' (μ := ν) hind
  have hm1 : ∀ z : ℂ, Measurable (fun w : ℂ ↦ ∫⁻ θ : ℝ, fS (θ, z, w) ∂ν) :=
    fun z ↦ hm_pair.comp (measurable_prodMk_left (x := z))
  have hm2 := Measurable.lintegral_prod_right' (ν := μ) hm_pair
  rw [← lintegral_const_mul _ hm2, ← lintegral_const_mul _ (hm2.const_mul _)]
  refine (lintegral_congr fun z ↦ by
    rw [← lintegral_const_mul _ (hm1 z), ← lintegral_const_mul _ ((hm1 z).const_mul _)]).trans_le
      (lintegral_mono fun z ↦ lintegral_mono fun w ↦ hkernel z w)

end CauchySchwarzAndStripEnergy

section FrostmanMattilaLowerBound

open MeasureTheory Set
open scoped ENNReal

/-- Quantitative upper-bound factor
$B(C, R, \delta) := C \bigl(5 + \frac{2}{\log 2}\,\max(0, \log(2 R / \delta))\bigr)$ for the
truncated Riesz $1$-potential of a $1$-Frostman measure on $\overline{B}(z_0, R)$. -/
noncomputable def mattilaFrostmanBound (C R δ : ℝ) : ℝ :=
  C * (5 + 2 / Real.log 2 * max 0 (Real.log (2 * R / δ)))

lemma mattilaFrostmanBound_def (C R δ : ℝ) :
    mattilaFrostmanBound C R δ = C * (5 + 2 / Real.log 2 * max 0 (Real.log (2 * R / δ))) := rfl

/-- When $C > 0$, `mattilaFrostmanBound C R δ` is strictly positive. -/
theorem mattilaFrostmanBound_pos {C : ℝ} (hC : 0 < C) (R δ : ℝ) :
    0 < mattilaFrostmanBound C R δ := by
  rw [mattilaFrostmanBound_def]; have := Real.log_pos one_lt_two; positivity

/-- When $C \ge 0$, `mattilaFrostmanBound C R δ` is nonnegative. -/
theorem mattilaFrostmanBound_nonneg {C : ℝ} (hC : 0 ≤ C) (R δ : ℝ) :
    0 ≤ mattilaFrostmanBound C R δ := by
  rw [mattilaFrostmanBound_def]; have := Real.log_pos one_lt_two; positivity

/-- Explicit positive constant $c(m, C, R)$ depending only on a mass lower bound $m$, the
$1$-Frostman constant $C$, and $R$ in Mattila's $c / \log(1 / \delta)$ bound on $(0, 1/2)$. -/
noncomputable def mattilaFrostmanLogConst (m C R : ℝ) : ℝ :=
  m / (C * ((5 + 2 / Real.log 2 * max 0 (Real.log (2 * R))) / Real.log 2 + 2 / Real.log 2))

lemma mattilaFrostmanLogConst_def (m C R : ℝ) :
    mattilaFrostmanLogConst m C R =
      m / (C * ((5 + 2 / Real.log 2 * max 0 (Real.log (2 * R))) / Real.log 2 + 2 / Real.log 2)) :=
  rfl

/-- `mattilaFrostmanLogConst m C R` is strictly positive whenever $m > 0$ and $C > 0$. -/
theorem mattilaFrostmanLogConst_pos {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (R : ℝ) :
    0 < mattilaFrostmanLogConst m C R := by
  rw [mattilaFrostmanLogConst_def]; have := Real.log_pos one_lt_two; positivity

/-- **Dyadic-shell truncated Riesz $1$-potential bound**: if $C \ge 0$, $\delta > 0$,
$\mu(B(z, \rho) \cap K) \le C \rho$ for all $\rho > 0$, and $\|z - w\| < 2^N (2\delta)$ on $K$, then
$\int_K^- \min((2\delta)^{-1}, \|z - w\|^{-1})\,d\mu(w) \le C(1 + 2 N)$. -/
theorem setLIntegral_min_inv_norm_le_dyadic {μ : Measure ℂ} {K : Set ℂ} {z : ℂ} {C δ : ℝ}
    (N : ℕ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hFrost : ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ))
    (hK_rad : ∀ w ∈ K, ‖z - w‖ < (2 : ℝ) ^ N * (2 * δ)) :
    (∫⁻ w in K, min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹ ∂μ) ≤
      ENNReal.ofReal (C * (1 + 2 * (N : ℝ))) := by
  let S₀ : Set ℂ := Metric.ball z (2 * δ)
  let S : ℕ → Set ℂ := fun j ↦
    {w : ℂ | (2 : ℝ) ^ j * (2 * δ) ≤ ‖z - w‖ ∧ ‖z - w‖ < (2 : ℝ) ^ (j + 1) * (2 * δ)}
  have hS₀_meas : MeasurableSet S₀ := Metric.isOpen_ball.measurableSet
  have hS_meas : ∀ j : ℕ, MeasurableSet (S j) := fun j ↦
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  let f : ℂ → ℝ≥0∞ := fun w ↦ min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹
  let term : ℕ → ℂ → ℝ≥0∞ :=
    fun j ↦ (S j).indicator (fun _ ↦ (ENNReal.ofReal ((2 : ℝ) ^ j * (2 * δ)))⁻¹)
  let g : ℂ → ℝ≥0∞ := fun w ↦
    S₀.indicator (fun _ ↦ (ENNReal.ofReal (2 * δ))⁻¹) w + ∑ j ∈ Finset.range N, term j w
  have hg_meas : Measurable g := (measurable_const.indicator hS₀_meas).add
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hS_meas j))
  have hshell_find : ∀ (m : ℕ) {r : ℝ}, 2 * δ ≤ r → r < (2 : ℝ) ^ m * (2 * δ) →
      ∃ j < m, (2 : ℝ) ^ j * (2 * δ) ≤ r ∧ r < (2 : ℝ) ^ (j + 1) * (2 * δ) := by
    intro m; induction m with
    | zero => intro r hr hlt; simp only [pow_zero, one_mul] at hlt; linarith
    | succ m ih =>
      intro r hr hlt; rcases lt_or_ge r ((2 : ℝ) ^ m * (2 * δ)) with hm | hm
      · obtain ⟨j, hj, hjr⟩ := ih hr hm; exact ⟨j, Nat.lt_succ_of_lt hj, hjr⟩
      · exact ⟨m, Nat.lt_succ_self m, hm, hlt⟩
  have hfg : ∀ w ∈ K, f w ≤ g w := fun w hw ↦ by
    rcases lt_or_ge ‖z - w‖ (2 * δ) with hlt | hge
    · have hw0 : w ∈ S₀ := by simpa [S₀, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
      dsimp only [f, g]; rw [indicator_of_mem hw0]; exact (min_le_left _ _).trans le_self_add
    · obtain ⟨j, hjN, hwj⟩ := hshell_find N hge (hK_rad w hw); dsimp only [f, g]
      refine ((min_le_right _ _).trans
        (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hwj.1))).trans (le_add_of_le_right ?_)
      have hterm_eq : term j w = (ENNReal.ofReal ((2 : ℝ) ^ j * (2 * δ)))⁻¹ :=
        indicator_of_mem hwj _
      exact hterm_eq ▸ Finset.single_le_sum (f := fun i ↦ term i w) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr hjN)
  have hS₀_le : (∫⁻ w in K, S₀.indicator (fun _ ↦ (ENNReal.ofReal (2 * δ))⁻¹) w ∂μ) ≤
      ENNReal.ofReal C := by
    rw [lintegral_indicator hS₀_meas, lintegral_const, Measure.restrict_restrict hS₀_meas,
      Measure.restrict_apply_univ]
    refine (mul_le_mul_right (hFrost (2 * δ) (by positivity)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hC, mul_comm (ENNReal.ofReal C), ← mul_assoc,
      inv_ofReal_mul_ofReal (by positivity), one_mul]
  have hSj_le : ∀ j : ℕ, (∫⁻ w in K, term j w ∂μ) ≤ ENNReal.ofReal (2 * C) := fun j ↦ by
    let rj : ℝ := (2 : ℝ) ^ j * (2 * δ); have hrj : 0 < rj := by positivity
    change (∫⁻ w in K, (S j).indicator (fun _ ↦ (ENNReal.ofReal rj)⁻¹) w ∂μ) ≤ _
    rw [lintegral_indicator (hS_meas j), lintegral_const, Measure.restrict_restrict (hS_meas j),
      Measure.restrict_apply_univ]
    have hsub : S j ∩ K ⊆ Metric.ball z (2 * rj) ∩ K := fun w ⟨hwS, hwK⟩ ↦
      ⟨by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, rj, pow_succ', mul_assoc] using hwS.2,
       hwK⟩
    refine (mul_le_mul_right ((measure_mono hsub).trans (hFrost (2 * rj) (by positivity)))
      _).trans_eq ?_
    rw [show C * (2 * rj) = (2 * C) * rj by ring, ENNReal.ofReal_mul (mul_nonneg zero_le_two hC),
      mul_comm (ENNReal.ofReal (2 * C)), ← mul_assoc, inv_ofReal_mul_ofReal hrj, one_mul]
  calc (∫⁻ w in K, f w ∂μ)
      ≤ ∫⁻ w in K, g w ∂μ := setLIntegral_mono hg_meas hfg
    _ = (∫⁻ w in K, S₀.indicator (fun _ ↦ (ENNReal.ofReal (2 * δ))⁻¹) w ∂μ) +
          ∑ j ∈ Finset.range N, ∫⁻ w in K, term j w ∂μ := by
        rw [lintegral_add_left (measurable_const.indicator hS₀_meas),
          lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hS_meas j)]
    _ ≤ ENNReal.ofReal C + ∑ _j ∈ Finset.range N, ENNReal.ofReal (2 * C) :=
        add_le_add hS₀_le (Finset.sum_le_sum fun j _ ↦ hSj_le j)
    _ = ENNReal.ofReal (C * (1 + 2 * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_add hC (by positivity)]
        congr 1; ring

/-- **Bounded-disk truncated Riesz $1$-potential bound**: if $C \ge 0$, $R > 0$, $\delta > 0$,
$K \subseteq \overline{B}(z_0, R)$, $z \in \overline{B}(z_0, R)$, and
$\mu(B(z, \rho) \cap K) \le C \rho$ for all $\rho > 0$, then
$\int_K^- \min((2\delta)^{-1}, \|z - w\|^{-1})\,d\mu(w) \le B(C, R, \delta)$. -/
theorem setLIntegral_min_inv_norm_le_mattilaFrostmanBound {μ : Measure ℂ} {K : Set ℂ} {z₀ z : ℂ}
    {C R δ : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hδ : 0 < δ)
    (hK : K ⊆ Metric.closedBall z₀ R) (hz : z ∈ Metric.closedBall z₀ R)
    (hFrost : ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    (∫⁻ w in K, min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹ ∂μ) ≤
      ENNReal.ofReal (mattilaFrostmanBound C R δ) := by
  let L : ℝ := max 0 (Real.log (2 * R / δ) / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let m : ℕ := ⌈L⌉₊; let N : ℕ := m + 1
  have hrad : ∀ w ∈ K, ‖z - w‖ < (2 : ℝ) ^ N * (2 * δ) := fun w hw ↦ by
    have hzw : ‖z - w‖ ≤ 2 * R := by
      have hz0 := Metric.mem_closedBall.mp hz; have hw0 := Metric.mem_closedBall.mp (hK hw)
      rw [← dist_eq_norm]; linarith [dist_triangle_right z w z₀]
    have hexp := Real.exp_le_exp.mpr
      ((div_le_iff₀ hlog2).mp ((le_max_right 0 _).trans (Nat.le_ceil L)))
    rw [Real.exp_log (by positivity), mul_comm (m : ℝ), Real.exp_mul, Real.exp_log zero_lt_two,
      Real.rpow_natCast] at hexp
    have h2R_le : 2 * R ≤ (2 : ℝ) ^ m * δ := (div_le_iff₀ hδ).mp hexp
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    exact hzw.trans_lt (h2R_le.trans_lt (by dsimp only [N]; rw [pow_succ]; nlinarith))
  refine (setLIntegral_min_inv_norm_le_dyadic N hC hδ hFrost hrad).trans ?_
  rw [mattilaFrostmanBound_def]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
  have hN_le : (N : ℝ) ≤ L + 2 := by
    have := Nat.ceil_lt_add_one (le_max_left 0 _ : 0 ≤ L); push_cast [N]; linarith
  have hL_eq : 2 * L = 2 / Real.log 2 * max 0 (Real.log (2 * R / δ)) := by
    dsimp only [L]
    rw [mul_max_of_nonneg _ _ zero_le_two, mul_max_of_nonneg _ _ (by positivity),
      mul_zero, mul_zero]
    congr 1; ring
  linarith

/-- **Mattila's $1$-Frostman extended-real Favard lower bound** on `Metric.thickening`:
$\mu(K) / B(C, R, \delta) \le \mathrm{Fav}_\infty(N_\delta^\circ(K))$. -/
theorem div_mattilaFrostmanBound_le_favardLengthENNReal_thickening (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {R C δ : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ)
    (hμK : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    μ K / ENNReal.ofReal (mattilaFrostmanBound C R δ) ≤
      favardLengthENNReal (Metric.thickening δ K) := by
  rcases eq_or_ne (μ K) 0 with hμ0 | hμ_pos
  · simp [hμ0]
  set B : ℝ := mattilaFrostmanBound C R δ
  have hpot_z : ∀ z ∈ K,
      (∫⁻ w in K, min (ENNReal.ofReal (2 * δ))⁻¹ (ENNReal.ofReal ‖z - w‖)⁻¹ ∂μ) ≤
        ENNReal.ofReal B := fun z hz ↦
    setLIntegral_min_inv_norm_le_mattilaFrostmanBound hC.le hR hδ hK_sub (hK_sub hz) (hFrost z hz)
  have henergy :
      (∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ t : ℝ,
        mollifiedProjDensityENNReal (μ.restrict K) δ θ t ^ 2) ≤
      ENNReal.ofReal Real.pi * (μ K * ENNReal.ofReal B) := by
    have hriesz := pi_inv_mul_setLIntegral_mollifiedProjDensityENNReal_sq_le (μ.restrict K) hδ
    have hint_le :=
      (setLIntegral_mono' (μ := μ) hK_meas hpot_z).trans_eq (by rw [setLIntegral_const, mul_comm])
    have hmul := mul_le_mul_right (hriesz.trans hint_le) (ENNReal.ofReal Real.pi)
    rwa [← mul_assoc, ENNReal.ofReal_inv_of_pos Real.pi_pos, mul_comm (ENNReal.ofReal Real.pi),
      inv_ofReal_mul_ofReal Real.pi_pos, one_mul] at hmul
  have hcs := (pi_mul_sq_le_favardLengthENNReal_thickening_mul_energy μ K hδ).trans
    (mul_le_mul_right henergy _)
  rw [Measure.restrict_apply_univ, sq] at hcs
  have hfactor : (ENNReal.ofReal Real.pi * μ K) * μ K ≤
      (ENNReal.ofReal Real.pi * μ K) *
        (favardLengthENNReal (Metric.thickening δ K) * ENNReal.ofReal B) := by
    refine (mul_assoc (ENNReal.ofReal Real.pi) (μ K) (μ K) ▸ hcs).trans_eq ?_; ring
  exact ENNReal.div_le_of_le_mul ((ENNReal.mul_le_mul_iff_right
    (mul_ne_zero (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hμ_pos)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμK.ne)).mp hfactor)

/-- Combined extended-real Mattila Favard lower bounds for `Metric.thickening` and
`Metric.cthickening`. -/
theorem favardLengthENNReal_thickening_and_cthickening_ge (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {R C δ : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ)
    (hμK : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    μ K / ENNReal.ofReal (mattilaFrostmanBound C R δ) ≤
        favardLengthENNReal (Metric.thickening δ K) ∧
      favardLengthENNReal (Metric.thickening δ K) ≤
        favardLengthENNReal (Metric.cthickening δ K) :=
  ⟨div_mattilaFrostmanBound_le_favardLengthENNReal_thickening μ hK_meas hK_sub hR hC hδ hμK hFrost,
    favardLengthENNReal_mono (Metric.thickening_subset_cthickening δ K)⟩

/-- **Mattila's $1$-Frostman real-valued Favard lower bound** on `Metric.thickening`:
$\mu^{\mathbb{R}}(K) / B(C, R, \delta) \le \mathrm{Fav}(N_\delta^\circ(K))$. -/
theorem div_mattilaFrostmanBound_le_favardLength_thickening (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {R C δ : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ)
    (hμK : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    μ.real K / mattilaFrostmanBound C R δ ≤ favardLength (Metric.thickening δ K) := by
  have hfin : favardLengthENNReal (Metric.thickening δ K) ≠ ⊤ :=
    favardLengthENNReal_ne_top_of_isBounded (Metric.isBounded_closedBall.subset hK_sub).thickening
  have htr := ENNReal.toReal_mono hfin
    (div_mattilaFrostmanBound_le_favardLengthENNReal_thickening μ hK_meas hK_sub hR hC hδ hμK
      hFrost)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (mattilaFrostmanBound_pos hC R δ).le,
    ← measureReal_def, ← favardLength_def] at htr

/-- Combined real-valued Mattila Favard lower bounds for `Metric.thickening` and
`Metric.cthickening`. -/
theorem favardLength_thickening_and_cthickening_ge (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {R C δ : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ)
    (hμK : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    μ.real K / mattilaFrostmanBound C R δ ≤ favardLength (Metric.thickening δ K) ∧
      favardLength (Metric.thickening δ K) ≤ favardLength (Metric.cthickening δ K) := by
  have hfin_ct : favardLengthENNReal (Metric.cthickening δ K) ≠ ⊤ :=
    favardLengthENNReal_ne_top_of_isBounded (Metric.isBounded_closedBall.subset hK_sub).cthickening
  exact ⟨div_mattilaFrostmanBound_le_favardLength_thickening μ hK_meas hK_sub hR hC hδ hμK hFrost,
    favardLength_mono (Metric.thickening_subset_cthickening δ K) hfin_ct⟩

/-- On $\delta \in (0, 1/2)$, `mattilaFrostmanBound C R δ` is bounded by a constant multiple of
$\log(1 / \delta)$ depending only on $C$ and $R$. -/
theorem mattilaFrostmanBound_le_mul_log_inv {C R δ : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    mattilaFrostmanBound C R δ ≤
      C * ((5 + 2 / Real.log 2 * max 0 (Real.log (2 * R))) / Real.log 2 + 2 / Real.log 2) *
        Real.log (1 / δ) := by
  have hδ0 : 0 < δ := hδ.1; have hδ2 : δ < 1 / 2 := hδ.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_gt : Real.log 2 < Real.log (1 / δ) :=
    Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; linarith)
  have hmax_le : max 0 (Real.log (2 * R / δ)) ≤ max 0 (Real.log (2 * R)) + Real.log (1 / δ) := by
    rw [show 2 * R / δ = (2 * R) * (1 / δ) by ring, Real.log_mul (by positivity) (by positivity)]
    exact max_le (add_nonneg (le_max_left _ _) (hlog2.trans hlog_gt).le)
      (add_le_add_left (le_max_right _ _) _)
  rw [mattilaFrostmanBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  let A : ℝ := 5 + 2 / Real.log 2 * max 0 (Real.log (2 * R))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have h1 : 5 + 2 / Real.log 2 * max 0 (Real.log (2 * R / δ)) ≤
      A + 2 / Real.log 2 * Real.log (1 / δ) := by
    have := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 2 / Real.log 2)
    dsimp [A]; linarith
  have h2 : A ≤ (A / Real.log 2) * Real.log (1 / δ) :=
    (div_mul_cancel₀ A hlog2.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlog_gt.le (div_nonneg hA_pos.le hlog2.le))
  dsimp [A] at h1 h2 ⊢; linarith

/-- **Quantitative $c / \log(1 / \delta)$ Mattila Favard lower bound**: for any positive mass lower
bound $0 < m \le \mu^{\mathbb{R}}(K)$ and $\delta \in (0, 1/2)$, the explicit constant
`mattilaFrostmanLogConst m C R` satisfies
$c(m, C, R) / \log(1 / \delta) \le \mathrm{Fav}(N_\delta^\circ(K)) \le
\mathrm{Fav}(\overline{N}_\delta(K))$. -/
theorem div_log_inv_le_favardLength_thickening (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {m R C δ : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C)
    (hm_pos : 0 < m) (hm_le : m ≤ μ.real K) (hμK : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    mattilaFrostmanLogConst m C R / Real.log (1 / δ) ≤ favardLength (Metric.thickening δ K) ∧
      favardLength (Metric.thickening δ K) ≤ favardLength (Metric.cthickening δ K) := by
  obtain ⟨hlow, hmono⟩ :=
    favardLength_thickening_and_cthickening_ge μ hK_meas hK_sub hR hC hδ.1 hμK hFrost
  refine ⟨?_, hmono⟩
  rw [mattilaFrostmanLogConst_def, div_div]
  exact ((div_le_div_of_nonneg_left hm_pos.le (mattilaFrostmanBound_pos hC R δ)
    (mattilaFrostmanBound_le_mul_log_inv hC.le hR hδ)).trans
      (div_le_div_of_nonneg_right hm_le (mattilaFrostmanBound_pos hC R δ).le)).trans hlow

/-- **Existential $c / \log(1 / \delta)$ Mattila Favard lower bound**: when $0 < \mu(K) < \infty$,
there exists $c > 0$ such that for every $\delta \in (0, 1/2)$,
$c / \log(1 / \delta) \le \mathrm{Fav}(N_\delta^\circ(K)) \le
\mathrm{Fav}(\overline{N}_\delta(K))$. -/
theorem exists_pos_div_log_inv_le_favardLength_thickening (μ : Measure ℂ) [SFinite μ]
    {K : Set ℂ} (hK_meas : MeasurableSet K) {z₀ : ℂ} {R C : ℝ}
    (hK_sub : K ⊆ Metric.closedBall z₀ R) (hR : 0 < R) (hC : 0 < C)
    (hμK_pos : 0 < μ K) (hμK_lt : μ K < ⊤)
    (hFrost : ∀ z ∈ K, ∀ ρ > 0, μ (Metric.ball z ρ ∩ K) ≤ ENNReal.ofReal (C * ρ)) :
    ∃ c > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      c / Real.log (1 / δ) ≤ favardLength (Metric.thickening δ K) ∧
        favardLength (Metric.thickening δ K) ≤ favardLength (Metric.cthickening δ K) := by
  have hm_pos : 0 < μ.real K := ENNReal.toReal_pos hμK_pos.ne' hμK_lt.ne
  exact ⟨mattilaFrostmanLogConst (μ.real K) C R, mattilaFrostmanLogConst_pos hm_pos hC R,
    fun δ hδ ↦ div_log_inv_le_favardLength_thickening μ hK_meas hK_sub hR hC hm_pos le_rfl hμK_lt
      hFrost hδ⟩

end FrostmanMattilaLowerBound

namespace MultiscaleBallTree

section MattilaLowerBound

open MeasureTheory Set
open scoped ENNReal

variable {b : ℕ} {T : MultiscaleBallTree b ℂ}

/-- **Mattila Favard lower bound for annular-separated multi-scale ball trees** at scale
$\delta > 0$: $(B(C_T, r_0, \delta))^{-1} \le \mathrm{Fav}(N_\delta^\circ(K_T))$. -/
theorem inv_mattilaFrostmanBound_le_favardLength_thickening (hT : T.IsAnnularSeparated)
    {δ : ℝ} (hδ : 0 < δ) :
    (mattilaFrostmanBound T.frostmanConstant T.r0 δ)⁻¹ ≤
      favardLength (Metric.thickening δ T.limitSet) := by
  have : IsProbabilityMeasure T.frostmanMeasure :=
    T.isProbabilityMeasure_frostmanMeasure hT.isNested
  have hreal_one : T.frostmanMeasure.real T.limitSet = 1 := by
    rw [measureReal_def, T.frostmanMeasure_limitSet hT.isNested, ENNReal.toReal_one]
  have hlow := div_mattilaFrostmanBound_le_favardLength_thickening T.frostmanMeasure
    T.isClosed_limitSet.measurableSet T.limitSet_subset_closedBall_zero hT.1.2.1
    T.frostmanConstant_pos hδ (measure_lt_top _ _) (fun z _ ρ hρ ↦
      T.frostmanMeasure_ball_inter_limitSet_le hT z hρ)
  rwa [hreal_one, one_div] at hlow

/-- Combined open and closed $\delta$-neighborhood Favard lower bounds for an annular-separated
$b$-ary multi-scale closed-ball tree in $\mathbb{C}$. -/
theorem favardLength_thickening_and_cthickening_ge (hT : T.IsAnnularSeparated)
    {δ : ℝ} (hδ : 0 < δ) :
    (mattilaFrostmanBound T.frostmanConstant T.r0 δ)⁻¹ ≤
        favardLength (Metric.thickening δ T.limitSet) ∧
      favardLength (Metric.thickening δ T.limitSet) ≤
        favardLength (Metric.cthickening δ T.limitSet) := by
  have hfin : favardLengthENNReal (Metric.cthickening δ T.limitSet) ≠ ⊤ :=
    favardLengthENNReal_ne_top_of_isBounded
      (Metric.isBounded_closedBall.subset T.limitSet_subset_closedBall_zero).cthickening
  exact ⟨T.inv_mattilaFrostmanBound_le_favardLength_thickening hT hδ,
    favardLength_mono (Metric.thickening_subset_cthickening δ T.limitSet) hfin⟩

/-- Quantitative $c / n$ Favard lower bound at tree scales $\delta = r_0 / b^n$ ($n \ge 1$) for an
annular-separated $b$-ary multi-scale closed-ball tree in $\mathbb{C}$. -/
theorem favardLength_thickening_scaleRadius_ge (hT : T.IsAnnularSeparated) {n : ℕ} (hn : 1 ≤ n) :
    (T.frostmanConstant * (7 + 2 * Real.log b / Real.log 2) * (n : ℝ))⁻¹ ≤
        favardLength (Metric.thickening (T.r0 / (b : ℝ) ^ n) T.limitSet) ∧
      favardLength (Metric.thickening (T.r0 / (b : ℝ) ^ n) T.limitSet) ≤
        favardLength (Metric.cthickening (T.r0 / (b : ℝ) ^ n) T.limitSet) := by
  have hr0 : 0 < T.r0 := hT.1.2.1; have hb2 : 2 ≤ b := hT.1.1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_two.trans_le hb2)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hlow, hmono⟩ := T.favardLength_thickening_and_cthickening_ge hT
    (div_pos hr0 (pow_pos hb0 n))
  refine ⟨?_, hmono⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hC_pos : 0 < T.frostmanConstant := T.frostmanConstant_pos
  have hB_le : mattilaFrostmanBound T.frostmanConstant T.r0 (T.r0 / (b : ℝ) ^ n) ≤
      T.frostmanConstant * (7 + 2 * Real.log b / Real.log 2) * (n : ℝ) := by
    have hratio : 2 * T.r0 / (T.r0 / (b : ℝ) ^ n) = 2 * (b : ℝ) ^ n := by
      have hpow_ne : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0.ne'; field_simp
    have hlog_eq : Real.log (2 * (b : ℝ) ^ n) = Real.log 2 + (n : ℝ) * Real.log b := by
      rw [Real.log_mul two_ne_zero (pow_ne_zero n hb0.ne'), Real.log_pow]
    have hlog_nonneg : 0 ≤ Real.log (2 * (b : ℝ) ^ n) := by rw [hlog_eq]; positivity
    rw [mattilaFrostmanBound_def, hratio, max_eq_right hlog_nonneg, hlog_eq]
    have hsimp : 5 + 2 / Real.log 2 * (Real.log 2 + (n : ℝ) * Real.log b) =
        7 + (2 * Real.log b / Real.log 2) * (n : ℝ) := by field_simp [hlog2.ne']; ring
    rw [hsimp, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hC_pos.le
  exact (inv_anti₀ (mattilaFrostmanBound_pos hC_pos T.r0 _) hB_le).trans hlow

/-- Quantitative $c / n$ Favard lower bound at geometric scales $\delta = (a^n)^{-1}$ ($a > 1$,
$n \ge 1$) for an annular-separated $b$-ary multi-scale closed-ball tree in $\mathbb{C}$. -/
theorem favardLength_thickening_inv_pow_ge (hT : T.IsAnnularSeparated) {a : ℝ} (ha : 1 < a)
    {n : ℕ} (hn : 1 ≤ n) :
    (T.frostmanConstant *
        (5 + 2 / Real.log 2 * (max 0 (Real.log (2 * T.r0)) + Real.log a)) * (n : ℝ))⁻¹ ≤
        favardLength (Metric.thickening ((a ^ n)⁻¹) T.limitSet) ∧
      favardLength (Metric.thickening ((a ^ n)⁻¹) T.limitSet) ≤
        favardLength (Metric.cthickening ((a ^ n)⁻¹) T.limitSet) := by
  have hr0 : 0 < T.r0 := hT.1.2.1; have ha0 : 0 < a := zero_lt_one.trans ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hlow, hmono⟩ :=
    T.favardLength_thickening_and_cthickening_ge hT (inv_pos.mpr (pow_pos ha0 n))
  refine ⟨?_, hmono⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hC_pos : 0 < T.frostmanConstant := T.frostmanConstant_pos
  have hB_le : mattilaFrostmanBound T.frostmanConstant T.r0 ((a ^ n)⁻¹) ≤
      T.frostmanConstant *
        (5 + 2 / Real.log 2 * (max 0 (Real.log (2 * T.r0)) + Real.log a)) * (n : ℝ) := by
    have hratio : 2 * T.r0 / (a ^ n)⁻¹ = (2 * T.r0) * a ^ n := div_inv_eq_mul (2 * T.r0) (a ^ n)
    have hlog_eq : Real.log ((2 * T.r0) * a ^ n) = Real.log (2 * T.r0) + (n : ℝ) * Real.log a := by
      rw [Real.log_mul (by positivity) (pow_ne_zero n ha0.ne'), Real.log_pow]
    have hmax_le : max 0 (Real.log ((2 * T.r0) * a ^ n)) ≤
        (max 0 (Real.log (2 * T.r0)) + Real.log a) * (n : ℝ) := by
      rw [hlog_eq]; have h0 : (0 : ℝ) ≤ max 0 (Real.log (2 * T.r0)) := le_max_left _ _
      have h1 := (le_max_right 0 _).trans (le_mul_of_one_le_right h0 hn1)
      exact max_le (by positivity) (by nlinarith)
    have hinner : 5 + 2 / Real.log 2 * max 0 (Real.log ((2 * T.r0) * a ^ n)) ≤
        (5 + 2 / Real.log 2 * (max 0 (Real.log (2 * T.r0)) + Real.log a)) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 2 / Real.log 2); nlinarith
    rw [mattilaFrostmanBound_def, hratio, mul_assoc T.frostmanConstant]
    exact mul_le_mul_of_nonneg_left hinner hC_pos.le
  exact (inv_anti₀ (mattilaFrostmanBound_pos hC_pos T.r0 _) hB_le).trans hlow

/-- Quantitative $c / n$ Favard lower bound at integer-power geometric scales $\delta = a^{-n}$
(`a ^ (-(n : ℤ))`, $a > 1$, $n \ge 1$) for an annular-separated $b$-ary multi-scale closed-ball
tree in $\mathbb{C}$. -/
theorem favardLength_thickening_zpow_neg_ge (hT : T.IsAnnularSeparated) {a : ℝ} (ha : 1 < a)
    {n : ℕ} (hn : 1 ≤ n) :
    (T.frostmanConstant *
        (5 + 2 / Real.log 2 * (max 0 (Real.log (2 * T.r0)) + Real.log a)) * (n : ℝ))⁻¹ ≤
        favardLength (Metric.thickening (a ^ (-(n : ℤ))) T.limitSet) ∧
      favardLength (Metric.thickening (a ^ (-(n : ℤ))) T.limitSet) ≤
        favardLength (Metric.cthickening (a ^ (-(n : ℤ))) T.limitSet) := by
  rw [zpow_neg, zpow_natCast]; exact T.favardLength_thickening_inv_pow_ge hT ha hn

/-- **Mattila's existential $c / n$ Favard lower bound at scale $4^{-n}$**: for every
annular-separated $b$-ary multi-scale closed-ball tree $T$ in $\mathbb{C}$, there exists $c > 0$
such that for all $n \ge 1$,
$c / n \le \mathrm{Fav}(N_{4^{-n}}^\circ(K_T)) \le \mathrm{Fav}(\overline{N}_{4^{-n}}(K_T))$. -/
theorem exists_pos_div_le_favardLength_thickening_four_pow (hT : T.IsAnnularSeparated) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ≤ favardLength (Metric.thickening ((4 : ℝ) ^ n)⁻¹ T.limitSet) ∧
        favardLength (Metric.thickening ((4 : ℝ) ^ n)⁻¹ T.limitSet) ≤
          favardLength (Metric.cthickening ((4 : ℝ) ^ n)⁻¹ T.limitSet) := by
  let M : ℝ :=
    T.frostmanConstant * (5 + 2 / Real.log 2 * (max 0 (Real.log (2 * T.r0)) + Real.log 4))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC : 0 < T.frostmanConstant := T.frostmanConstant_pos
  refine ⟨M⁻¹, inv_pos.mpr (by dsimp [M]; positivity), fun n hn ↦ ?_⟩
  obtain ⟨hlow, hmono⟩ := T.favardLength_thickening_inv_pow_ge hT (by norm_num : (1 : ℝ) < 4) hn
  refine ⟨?_, hmono⟩; rwa [div_eq_mul_inv, ← mul_inv]

end MattilaLowerBound

end MultiscaleBallTree
