module

public import PaperLib.Probability.ParabolicSPDE.HeatRegularization
public import PaperLib.Probability.ParabolicSPDE.SpaceTimeProcess

/-!
# Walsh Green-Kernel Integral and Bilinear Quadratic Variation

This module develops the analytic and measurability properties of the Euclidean heat semigroup
`rawHeatSemigroup`, the Walsh Green-kernel variation-of-constants integral `walshGreenInt`, and
the bilinear quadratic variation `walshBilinearQuadVar` for a superprocess martingale-problem
environment `SuperprocessEnv`.

## Main declarations

* `rawHeatSemigroup`, `abs_rawHeatSemigroup_le`, `measurable_rawHeatSemigroup`,
  `tendsto_rawHeatSemigroup`.
* `walshGreenInt`, `SuperprocessEnv.stronglyAdapted_walshGreenInt`,
  `SuperprocessEnv.memLp_walshGreenInt`, `tendsto_walshGreenInt`.
* `walshBilinearQuadVar`, `rawWalshQuadVar`, `SuperprocessEnv.integrableOn_walshBilinearIntegrand`,
  `SuperprocessEnv.stronglyAdapted_walshBilinearQuadVar`,
  `SuperprocessEnv.integrable_walshBilinearQuadVar`, `SuperprocessEnv.walshBilinearQuadVar_symm`,
  `SuperprocessEnv.tendsto_walshBilinearQuadVar_left`.
* `martingale_of_const_above_t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Measure-Theoretic and Continuity Helpers -/

section MeasureHelpers

/-- Singletons have zero `nnvolume` measure. -/
lemma nnvolume_singleton (a : ℝ≥0) : nnvolume ({a} : Set ℝ≥0) = 0 := by
  simpa only [Icc_self, tsub_self, ENNReal.coe_zero] using TauCeti.nnvolume_Icc a a

/-- `Ioo a b` and `Ioc a b` agree almost everywhere under `nnvolume`. -/
lemma aeEqSet_Ioo_Ioc_nnvolume (a b : ℝ≥0) :
    (Ioo a b : Set ℝ≥0) =ᵐ[nnvolume] Ioc a b :=
  MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ hr ↦ absurd (Ioo_subset_Ioc_self hr.1) hr.2) measure_empty,
     measure_mono_null
      (fun _ hr ↦ le_antisymm hr.1.2 (not_lt.mp fun hlt ↦ hr.2 ⟨hr.1.1, hlt⟩))
      (nnvolume_singleton b)⟩

/-- Clamping map onto `[0, a]` in `ℝ`. -/
private def timeClamp (a : ℝ≥0) (r : ℝ) : ℝ := max 0 (min r (a : ℝ))

private lemma continuous_timeClamp (a : ℝ≥0) : Continuous (timeClamp a) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma timeClamp_mem_Icc (a : ℝ≥0) (r : ℝ) : timeClamp a r ∈ Icc (0 : ℝ) (a : ℝ) :=
  ⟨le_max_left _ _, max_le a.coe_nonneg (min_le_right _ _)⟩

private lemma timeClamp_eq_of_mem_Icc {a : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (a : ℝ)) :
    timeClamp a r = r := by
  simp only [timeClamp, min_eq_left hr.2, max_eq_right hr.1]

/-- Continuity on `Icc 0 a` of `s ↦ ∫ x, ψ (s : ℝ) x ∂(X s ω)` when `ψ` is bounded and jointly
continuous on `Icc (0 : ℝ) a ×ˢ univ`. -/
theorem SuperprocessEnv.continuousOn_integral_time_dep {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hE : SuperprocessEnv ℱ P μ g X) {a : ℝ≥0} {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc (0 : ℝ) a ×ˢ Set.univ))
    (hψ_bdd : ∃ C, ∀ r ∈ Icc (0 : ℝ) a, ∀ x, |ψ r x| ≤ C) (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 ↦ ∫ x, ψ (s : ℝ) x ∂(X s ω)) (Icc 0 a) := by
  rcases hψ_bdd with ⟨C, hC⟩
  let ψc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦ ψ (timeClamp a r) x
  have hψc_cont : Continuous (Function.uncurry ψc) :=
    hψ_cont.comp_continuous (((continuous_timeClamp a).comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨timeClamp_mem_Icc a p.1, trivial⟩
  have hψc_bdd : ∃ M, ∀ r x, |ψc r x| ≤ M :=
    ⟨C, fun r x ↦ hC (timeClamp a r) (timeClamp_mem_Icc a r) x⟩
  have hcont : Continuous (fun s : ℝ≥0 ↦ ∫ x, ψc (s : ℝ) x ∂(X s ω)) :=
    hE.continuous_pairing_diag hψc_cont hψc_bdd ω
  refine hcont.continuousOn.congr fun s hs ↦ ?_
  have hs' : (s : ℝ) ∈ Icc (0 : ℝ) (a : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs.2⟩
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ψc, timeClamp_eq_of_mem_Icc hs']

/-- Integrability of the inner integral `x ↦ ∫ y, g (x, y) * F x * H y ∂ν` on a finite measure. -/
theorem integrable_inner_double_integral {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ p, |g p| ≤ C)
    {F H : EuclideanSpace ℝ (Fin d) → ℝ} (hF_meas : Measurable F) (hH_meas : Measurable H)
    (hF_bdd : ∃ C, ∀ x, |F x| ≤ C) (hH_bdd : ∃ C, ∀ x, |H x| ≤ C) :
    Integrable (fun x ↦ ∫ y, g (x, y) * F x * H y ∂ν) ν := by
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases hF_bdd with ⟨CF, hCF⟩
  rcases hH_bdd with ⟨CH, hCH⟩
  let Cg' := max Cg 0
  let CF' := max CF 0
  let CH' := max CH 0
  have hsm : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p * F p.1 * H p.2) :=
    ((hg_cont.measurable.mul (hF_meas.comp measurable_fst)).mul
      (hH_meas.comp measurable_snd)).stronglyMeasurable
  refine Integrable.of_bound hsm.integral_prod_right'.aestronglyMeasurable
    (Cg' * CF' * CH' * ν.real Set.univ) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hm : Measurable (fun y ↦ g (x, y) * F x * H y) :=
    ((hg_cont.measurable.comp (measurable_const.prodMk measurable_id)).mul measurable_const).mul
      hH_meas
  refine abs_integral_le_mul_totalMass hm fun y ↦ ?_
  rw [abs_mul, abs_mul]
  have h1 : |g (x, y)| ≤ Cg' := (hCg (x, y)).trans (le_max_left _ _)
  have h2 : |F x| ≤ CF' := (hCF x).trans (le_max_left _ _)
  have h3 : |H y| ≤ CH' := (hCH y).trans (le_max_left _ _)
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) h3 (abs_nonneg _)
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))

end MeasureHelpers

/-! ### Raw Heat Semigroup -/

section RawHeatSemigroup

variable {d : ℕ}

/-- Raw Euclidean heat semigroup, definitionally identical to `heatSemigroupApply`. -/
noncomputable def rawHeatSemigroup (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (t : ℝ) (x - y) * f y else f x

@[simp]
lemma rawHeatSemigroup_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rawHeatSemigroup 0 f x = f x := by
  simp [rawHeatSemigroup]

lemma rawHeatSemigroup_of_pos {t : ℝ≥0} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rawHeatSemigroup t f x =
      ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (t : ℝ) (x - y) * f y :=
  ite_eq_left ht

/-- Identification of `rawHeatSemigroup t f x` with `heatCauchyPotential f (t : ℝ) x`. -/
theorem rawHeatSemigroup_eq_heatCauchyPotential (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rawHeatSemigroup t f x = heatCauchyPotential f (t : ℝ) x := by
  by_cases ht : 0 < t
  · rw [rawHeatSemigroup_of_pos ht,
      integral_heatKernel_sub_mul_eq_heatCauchyPotential (NNReal.coe_pos.mpr ht)]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    simp [rawHeatSemigroup_zero, heatCauchyPotential_zero]

/-- Uniform `L^∞` contraction bound for `rawHeatSemigroup`. -/
theorem abs_rawHeatSemigroup_le (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    |rawHeatSemigroup t f x| ≤ C := by
  by_cases ht : 0 < t
  · rw [rawHeatSemigroup_of_pos ht]
    exact abs_integral_heatKernel_sub_mul_le (NNReal.coe_pos.mpr ht) hC x
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    simpa [rawHeatSemigroup_zero] using hC x

/-- Measurability of `rawHeatSemigroup t f` for any bounded measurable `f`. -/
theorem measurable_rawHeatSemigroup (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable (rawHeatSemigroup t f) := by
  by_cases ht : 0 < t
  · have heq : rawHeatSemigroup t f =
        fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), heatKernel (t : ℝ) (x - y) * f y := by
      ext x; exact rawHeatSemigroup_of_pos ht f x
    rw [heq]
    exact (continuous_integral_heatKernel_sub ht hf_meas hf_bdd).measurable
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    have heq : rawHeatSemigroup 0 f = f := by ext x; exact rawHeatSemigroup_zero f x
    rw [heq]
    exact hf_meas

/-- Additivity of `rawHeatSemigroup` on bounded measurable functions. -/
theorem rawHeatSemigroup_add (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    rawHeatSemigroup t (fun y ↦ f y + h y) x =
      rawHeatSemigroup t f x + rawHeatSemigroup t h x := by
  by_cases ht : 0 < t
  · simp only [rawHeatSemigroup_of_pos ht, mul_add]
    rcases hf_bdd with ⟨Cf, hCf⟩
    rcases hh_bdd with ⟨Ch, hCh⟩
    have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel (t : ℝ) (x - y)) :=
      (integrable_heatKernel (NNReal.coe_pos.mpr ht)).comp_sub_left x
    have hK_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel (t : ℝ) (x - y)) :=
      (contDiff_heatKernel (k := 0) (t : ℝ)).continuous.comp (continuous_const.sub continuous_id)
    have hint_f : Integrable (fun y ↦ heatKernel (t : ℝ) (x - y) * f y) := by
      refine (hK_int.mul_const (max Cf 0)).mono'
        (hK_cont.measurable.mul hf_meas).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos (NNReal.coe_pos.mpr ht) _).le]
      exact mul_le_mul_of_nonneg_left ((hCf y).trans (le_max_left _ _))
        (heatKernel_pos (NNReal.coe_pos.mpr ht) _).le
    have hint_h : Integrable (fun y ↦ heatKernel (t : ℝ) (x - y) * h y) := by
      refine (hK_int.mul_const (max Ch 0)).mono'
        (hK_cont.measurable.mul hh_meas).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos (NNReal.coe_pos.mpr ht) _).le]
      exact mul_le_mul_of_nonneg_left ((hCh y).trans (le_max_left _ _))
        (heatKernel_pos (NNReal.coe_pos.mpr ht) _).le
    exact integral_add hint_f hint_h
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    simp [rawHeatSemigroup_zero]

/-- Scalar linearity of `rawHeatSemigroup`. -/
theorem rawHeatSemigroup_smul (t : ℝ≥0) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rawHeatSemigroup t (fun y ↦ c * f y) x = c * rawHeatSemigroup t f x := by
  by_cases ht : 0 < t
  · simp only [rawHeatSemigroup_of_pos ht]
    have hmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel (t : ℝ) (x - y) * (c * f y)) =
        fun y ↦ c * (heatKernel (t : ℝ) (x - y) * f y) := by ext y; ring
    rw [hmul, integral_const_mul]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    simp [rawHeatSemigroup_zero]

/-- Dominated pointwise convergence of `rawHeatSemigroup t (fn n) x`. -/
theorem tendsto_rawHeatSemigroup (t : ℝ≥0) {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hmeas : ∀ n, Measurable (fn n))
    {C : ℝ} (hbdd : ∀ n y, |fn n y| ≤ C)
    (hlim : ∀ y, Tendsto (fun n ↦ fn n y) atTop (𝓝 (f y))) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ rawHeatSemigroup t (fn n) x) atTop (𝓝 (rawHeatSemigroup t f x)) := by
  by_cases ht : 0 < t
  · simp only [rawHeatSemigroup_of_pos ht]
    exact tendsto_integral_heatKernel_sub_of_tendsto (NNReal.coe_pos.mpr ht) hmeas hbdd hlim x
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    simpa [rawHeatSemigroup_zero] using hlim x

end RawHeatSemigroup

/-! ### Walsh Green-Kernel Integral Process -/

section WalshGreenInt

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Explicit Walsh Green-kernel stochastic integral candidate:
`I(t, f, s, ω) = ⟨P_{t - min(s, t)} f, X_{min(s, t)}(ω)⟩ - ⟨P_t f, μ⟩`. -/
noncomputable def walshGreenInt (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω)) -
    ∫ x, rawHeatSemigroup t f x ∂μ

omit mΩ in
lemma walshGreenInt_def (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) :
    walshGreenInt μ X t f s ω =
      (∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω)) -
        ∫ x, rawHeatSemigroup t f x ∂μ := rfl

omit mΩ in
lemma walshGreenInt_const_above (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ≥0} (hts : t ≤ s) :
    walshGreenInt μ X t f s = walshGreenInt μ X t f t := by
  ext ω
  simp [walshGreenInt, min_eq_right hts]

omit mΩ in
lemma walshGreenInt_voc (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    ∫ x, rawHeatSemigroup (t - s) f x ∂(X s ω) =
      (∫ x, rawHeatSemigroup t f x ∂μ) + walshGreenInt μ X t f s ω := by
  simp only [walshGreenInt, min_eq_left hst]
  ring

theorem SuperprocessEnv.walshGreenInt_zero_ae (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᵐ ω ∂P, walshGreenInt μ X t f 0 ω = 0 := by
  filter_upwards [hE.hX0] with ω hω
  simp [walshGreenInt, hω]

theorem SuperprocessEnv.stronglyAdapted_walshGreenInt (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    StronglyAdapted ℱ (walshGreenInt μ X t f) := by
  intro s
  rcases hf_bdd with ⟨C, hC⟩
  have hsm := hE.stronglyAdapted_pairing
    (measurable_rawHeatSemigroup (t - min s t) hf_meas ⟨C, hC⟩)
    ⟨C, abs_rawHeatSemigroup_le _ hC⟩ (min s t)
  exact (hsm.mono (ℱ.mono (min_le_left s t))).sub stronglyMeasurable_const

theorem SuperprocessEnv.abs_walshGreenInt_le (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    |walshGreenInt μ X t f s ω| ≤ max C 0 * (supMass X t ω + μ.real Set.univ) := by
  have : IsFiniteMeasure (X (min s t) ω) := hE.hX_fin (min s t) ω
  have : IsFiniteMeasure μ := hE.hμ_fin
  have hC' : ∀ x, |f x| ≤ max C 0 := fun x ↦ (hC x).trans (le_max_left _ _)
  have hb1 : |∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω)| ≤
      max C 0 * supMass X t ω :=
    (abs_integral_le_mul_totalMass (measurable_rawHeatSemigroup _ hf_meas ⟨max C 0, hC'⟩)
      (abs_rawHeatSemigroup_le _ hC')).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass (min_le_right s t) ω) (le_max_right _ _))
  have hb2 : |∫ x, rawHeatSemigroup t f x ∂μ| ≤ max C 0 * μ.real Set.univ :=
    abs_integral_le_mul_totalMass (measurable_rawHeatSemigroup _ hf_meas ⟨max C 0, hC'⟩)
      (abs_rawHeatSemigroup_le _ hC')
  have htri := abs_sub (∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω))
    (∫ x, rawHeatSemigroup t f x ∂μ)
  unfold walshGreenInt
  linarith

theorem SuperprocessEnv.memLp_walshGreenInt (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (s : ℝ≥0) :
    MemLp (walshGreenInt μ X t f s) 2 P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  rcases hf_bdd with ⟨C, hC⟩
  have h1 := (hE.hX_meas_L2 (rawHeatSemigroup (t - min s t) f)
    (measurable_rawHeatSemigroup _ hf_meas ⟨C, hC⟩)
    ⟨C, abs_rawHeatSemigroup_le _ hC⟩).2 (min s t)
  exact h1.sub (memLp_const _)

theorem SuperprocessEnv.walshGreenInt_add (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    walshGreenInt μ X t (fun x ↦ f x + h x) s ω =
      walshGreenInt μ X t f s ω + walshGreenInt μ X t h s ω := by
  have : IsFiniteMeasure (X (min s t) ω) := hE.hX_fin (min s t) ω
  have : IsFiniteMeasure μ := hE.hμ_fin
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  have hpf1 : Integrable (rawHeatSemigroup (t - min s t) f) (X (min s t) ω) :=
    Integrable.of_bound (measurable_rawHeatSemigroup _ hf_meas ⟨Cf, hCf⟩).aestronglyMeasurable
      (max Cf 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hCf y).trans (le_max_left _ _)) x)
  have hph1 : Integrable (rawHeatSemigroup (t - min s t) h) (X (min s t) ω) :=
    Integrable.of_bound (measurable_rawHeatSemigroup _ hh_meas ⟨Ch, hCh⟩).aestronglyMeasurable
      (max Ch 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hCh y).trans (le_max_left _ _)) x)
  have hpf2 : Integrable (rawHeatSemigroup t f) μ :=
    Integrable.of_bound (measurable_rawHeatSemigroup _ hf_meas ⟨Cf, hCf⟩).aestronglyMeasurable
      (max Cf 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hCf y).trans (le_max_left _ _)) x)
  have hph2 : Integrable (rawHeatSemigroup t h) μ :=
    Integrable.of_bound (measurable_rawHeatSemigroup _ hh_meas ⟨Ch, hCh⟩).aestronglyMeasurable
      (max Ch 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hCh y).trans (le_max_left _ _)) x)
  simp only [walshGreenInt]
  have h1 : (∫ x, rawHeatSemigroup (t - min s t) (fun y ↦ f y + h y) x ∂(X (min s t) ω)) =
      (∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω)) +
        ∫ x, rawHeatSemigroup (t - min s t) h x ∂(X (min s t) ω) := by
    simp_rw [rawHeatSemigroup_add _ hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩]
    exact integral_add hpf1 hph1
  have h2 : (∫ x, rawHeatSemigroup t (fun y ↦ f y + h y) x ∂μ) =
      (∫ x, rawHeatSemigroup t f x ∂μ) + ∫ x, rawHeatSemigroup t h x ∂μ := by
    simp_rw [rawHeatSemigroup_add _ hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩]
    exact integral_add hpf2 hph2
  rw [h1, h2]
  ring

omit mΩ in
theorem walshGreenInt_smul (t : ℝ≥0) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    walshGreenInt μ X t (fun x ↦ c * f x) s ω = c * walshGreenInt μ X t f s ω := by
  simp only [walshGreenInt, rawHeatSemigroup_smul, integral_const_mul]
  ring

theorem SuperprocessEnv.tendsto_walshGreenInt (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ n, Measurable (fn n)) {C : ℝ} (hbdd : ∀ n x, |fn n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x))) (s : ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ walshGreenInt μ X t (fn n) s ω) atTop (𝓝 (walshGreenInt μ X t f s ω)) := by
  have : IsFiniteMeasure (X (min s t) ω) := hE.hX_fin (min s t) ω
  have : IsFiniteMeasure μ := hE.hμ_fin
  have h1 : Tendsto (fun n ↦ ∫ x, rawHeatSemigroup (t - min s t) (fn n) x ∂(X (min s t) ω))
      atTop (𝓝 (∫ x, rawHeatSemigroup (t - min s t) f x ∂(X (min s t) ω))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0)
      (fun n ↦ (measurable_rawHeatSemigroup _ (hmeas n) ⟨C, hbdd n⟩).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hbdd n y).trans (le_max_left _ _)) x)
      (Eventually.of_forall fun x ↦ tendsto_rawHeatSemigroup _ hmeas hbdd hlim x)
  have h2 : Tendsto (fun n ↦ ∫ x, rawHeatSemigroup t (fn n) x ∂μ)
      atTop (𝓝 (∫ x, rawHeatSemigroup t f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0)
      (fun n ↦ (measurable_rawHeatSemigroup _ (hmeas n) ⟨C, hbdd n⟩).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rawHeatSemigroup_le _ (fun y ↦ (hbdd n y).trans (le_max_left _ _)) x)
      (Eventually.of_forall fun x ↦ tendsto_rawHeatSemigroup _ hmeas hbdd hlim x)
  exact h1.sub h2

end WalshGreenInt

/-! ### Bilinear Walsh Quadratic Variation -/

section WalshBilinearQuadVar

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Bilinear integrand for the Walsh Green-kernel quadratic variation. -/
noncomputable def walshBilinearIntegrand
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (f h : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ x, rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x ∂(X r ω)) +
    ∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
      rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω)

/-- Bilinear quadratic variation functional up to `min s t`. -/
noncomputable def walshBilinearQuadVar
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (f h : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ≥0) (min s t), walshBilinearIntegrand g X t f h r ω ∂nnvolume

/-- Raw Walsh quadratic variation, definitionally identical to `walshGreenQuadVar`. -/
noncomputable def rawWalshQuadVar
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ≥0) (min s t),
    ((∫ x, (rawHeatSemigroup (t - r) f x) ^ 2 ∂(X r ω)) +
      ∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
        rawHeatSemigroup (t - r) f y ∂(X r ω)) ∂(X r ω)) ∂nnvolume

omit mΩ in
lemma rawWalshQuadVar_def (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    rawWalshQuadVar g X t f s ω =
      ∫ r in Ioc (0 : ℝ≥0) (min s t),
        ((∫ x, (rawHeatSemigroup (t - r) f x) ^ 2 ∂(X r ω)) +
          ∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
            rawHeatSemigroup (t - r) f y ∂(X r ω)) ∂(X r ω)) ∂nnvolume := rfl

omit mΩ in
lemma rawWalshQuadVar_eq_bilinear (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    rawWalshQuadVar g X t f s ω = walshBilinearQuadVar g X t f f s ω := by
  simp only [rawWalshQuadVar, walshBilinearQuadVar, walshBilinearIntegrand, sq]

omit mΩ in
lemma walshBilinearQuadVar_zero_time (f h : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    walshBilinearQuadVar g X 0 f h s ω = 0 := by
  simp [walshBilinearQuadVar]

omit mΩ in
lemma walshBilinearQuadVar_const_above (t : ℝ≥0) (f h : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ≥0} (hts : t ≤ s) :
    walshBilinearQuadVar g X t f h s = walshBilinearQuadVar g X t f h t := by
  ext ω
  simp [walshBilinearQuadVar, min_eq_right hts]

/-- On `[0, a]` with `a < t`, `r ↦ walshBilinearIntegrand g X t f h r ω` is continuous for any
bounded measurable `f, h`. -/
theorem SuperprocessEnv.continuousOn_walshBilinearIntegrand (hE : SuperprocessEnv ℱ P μ g X)
    {t a : ℝ≥0} (ha : a < t) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (ω : Ω) :
    ContinuousOn (fun r : ℝ≥0 ↦ walshBilinearIntegrand g X t f h r ω) (Icc 0 a) := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ∫ y : EuclideanSpace ℝ (Fin d), heatKernel ((t : ℝ) - u) (x - y) * f y
  let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ∫ y : EuclideanSpace ℝ (Fin d), heatKernel ((t : ℝ) - u) (x - y) * h y
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Icc (0 : ℝ) a ×ˢ Set.univ) :=
    continuousOn_integral_heatKernel_sub ha hf_meas ⟨Cf, hCf⟩
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (Icc (0 : ℝ) a ×ˢ Set.univ) :=
    continuousOn_integral_heatKernel_sub ha hh_meas ⟨Ch, hCh⟩
  have hΦ_bdd : ∃ C, ∀ u ∈ Icc (0 : ℝ) a, ∀ x, |Φ u x| ≤ C := by
    refine ⟨max Cf 0, fun u hu x ↦ ?_⟩
    have htu : 0 < (t : ℝ) - u := sub_pos.mpr (lt_of_le_of_lt hu.2 (by exact_mod_cast ha))
    exact abs_integral_heatKernel_sub_mul_le htu (fun y ↦ (hCf y).trans (le_max_left _ _)) x
  have hΨ_bdd : ∃ C, ∀ u ∈ Icc (0 : ℝ) a, ∀ x, |Ψ u x| ≤ C := by
    refine ⟨max Ch 0, fun u hu x ↦ ?_⟩
    have htu : 0 < (t : ℝ) - u := sub_pos.mpr (lt_of_le_of_lt hu.2 (by exact_mod_cast ha))
    exact abs_integral_heatKernel_sub_mul_le htu (fun y ↦ (hCh y).trans (le_max_left _ _)) x
  have hprod_cont : ContinuousOn (Function.uncurry fun u x ↦ Φ u x * Ψ u x)
      (Icc (0 : ℝ) a ×ˢ Set.univ) := hΦ_cont.mul hΨ_cont
  have hprod_bdd : ∃ C, ∀ u ∈ Icc (0 : ℝ) a, ∀ x, |Φ u x * Ψ u x| ≤ C := by
    rcases hΦ_bdd with ⟨C1, hC1⟩
    rcases hΨ_bdd with ⟨C2, hC2⟩
    refine ⟨max C1 0 * max C2 0, fun u hu x ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hC1 u hu x).trans (le_max_left _ _))
      ((hC2 u hu x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  have hc1 : ContinuousOn (fun r : ℝ≥0 ↦ ∫ x, Φ (r : ℝ) x * Ψ (r : ℝ) x ∂(X r ω)) (Icc 0 a) :=
    hE.continuousOn_integral_time_dep hprod_cont hprod_bdd ω
  have hc2 : ContinuousOn
      (fun r : ℝ≥0 ↦ ∫ x, (∫ y, g (x, y) * Φ (r : ℝ) x * Ψ (r : ℝ) y ∂(X r ω)) ∂(X r ω))
      (Icc 0 a) :=
    continuousOn_double_integral_time_dep (fun s ↦ hE.hX_fin s ω)
      (fun φ hφ hb ↦ hE.hX_cont φ hφ hb ω) hE.hg_cont hE.hg_bdd hΦ_cont hΦ_bdd hΨ_cont hΨ_bdd
  refine (hc1.add hc2).congr fun r hr ↦ ?_
  have hrt : r < t := lt_of_le_of_lt hr.2 ha
  have hpos : 0 < t - r := tsub_pos_of_lt hrt
  have hcoe : ((t - r : ℝ≥0) : ℝ) = (t : ℝ) - (r : ℝ) := NNReal.coe_sub hrt.le
  have hΦeq : ∀ x, rawHeatSemigroup (t - r) f x = Φ (r : ℝ) x := fun x ↦ by
    rw [rawHeatSemigroup_of_pos hpos, hcoe]
  have hΨeq : ∀ x, rawHeatSemigroup (t - r) h x = Ψ (r : ℝ) x := fun x ↦ by
    rw [rawHeatSemigroup_of_pos hpos, hcoe]
  simp only [walshBilinearIntegrand, hΦeq, hΨeq, Pi.add_apply]

/-- `r ↦ walshBilinearIntegrand g X t f h r ω` is continuous on `Iio t`. -/
theorem SuperprocessEnv.continuousOn_Iio_walshBilinearIntegrand (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (ω : Ω) :
    ContinuousOn (fun r : ℝ≥0 ↦ walshBilinearIntegrand g X t f h r ω) (Iio t) := by
  intro r₀ hr₀
  have hlt : r₀ < t := hr₀
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  have hcont_a := hE.continuousOn_walshBilinearIntegrand ha2 hf_meas hf_bdd hh_meas hh_bdd ω
  have hmem : Icc (0 : ℝ≥0) a ∈ 𝓝 r₀ :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ha1) fun r hr ↦ ⟨zero_le, hr.le⟩
  exact ((hcont_a r₀ ⟨zero_le, ha1.le⟩).continuousAt hmem).continuousWithinAt

/-- Uniform pointwise bound on `walshBilinearIntegrand` for `r ≤ t`. -/
theorem SuperprocessEnv.abs_walshBilinearIntegrand_le (hE : SuperprocessEnv ℱ P μ g X)
    {t r : ℝ≥0} (hrt : r ≤ t) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Cf : ℝ} (hCf : ∀ x, |f x| ≤ Cf)
    (hh_meas : Measurable h) {Ch : ℝ} (hCh : ∀ x, |h x| ≤ Ch)
    {Cg : ℝ} (hCg : ∀ p, |g p| ≤ Cg) (ω : Ω) :
    |walshBilinearIntegrand g X t f h r ω| ≤
      (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
        (supMass X t ω + (supMass X t ω) ^ 2) := by
  have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
  let Cf' := max Cf 0
  let Ch' := max Ch 0
  let Cg' := max Cg 0
  have hCf' : ∀ x, |f x| ≤ Cf' := fun x ↦ (hCf x).trans (le_max_left _ _)
  have hCh' : ∀ x, |h x| ≤ Ch' := fun x ↦ (hCh x).trans (le_max_left _ _)
  have hCg' : ∀ p, |g p| ≤ Cg' := fun p ↦ (hCg p).trans (le_max_left _ _)
  have hm_f : Measurable (rawHeatSemigroup (t - r) f) :=
    measurable_rawHeatSemigroup _ hf_meas ⟨Cf', hCf'⟩
  have hm_h : Measurable (rawHeatSemigroup (t - r) h) :=
    measurable_rawHeatSemigroup _ hh_meas ⟨Ch', hCh'⟩
  have hb1 : |∫ x, rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x ∂(X r ω)| ≤
      Cf' * Ch' * supMass X t ω := by
    refine (abs_integral_le_mul_totalMass (hm_f.mul hm_h) fun x ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω)
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    dsimp only [Pi.mul_apply]
    rw [abs_mul]
    exact mul_le_mul (abs_rawHeatSemigroup_le _ hCf' x) (abs_rawHeatSemigroup_le _ hCh' x)
      (abs_nonneg _) (le_max_right _ _)
  have hb2 : |∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
      rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω)| ≤
      Cg' * Cf' * Ch' * (supMass X t ω) ^ 2 := by
    have h0 := abs_double_integral_le_mul_sq_totalMass (ν := X r ω)
      (Cg := Cg') (Cf := Cf') (Ch := Ch') hE.hg_cont.measurable hm_f hm_h hCg'
      (abs_rawHeatSemigroup_le _ hCf') (abs_rawHeatSemigroup_le _ hCh')
      (le_max_right _ _) (le_max_right _ _)
    have hsq : (totalMass X r ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
      pow_le_pow_left₀ measureReal_nonneg (hE.le_supMass hrt ω) 2
    exact h0.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have htri := abs_add_le
    (∫ x, rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x ∂(X r ω))
    (∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
      rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω))
  have hsm_nn := hE.supMass_nonneg t ω
  have hc1 : 0 ≤ Cf' * Ch' * (supMass X t ω) ^ 2 := by positivity
  have hc2 : 0 ≤ Cg' * Cf' * Ch' * supMass X t ω := by positivity
  unfold walshBilinearIntegrand
  linarith

/-- `IntegrableOn` of `walshBilinearIntegrand` on `Ioc 0 (min s t)` wrt `nnvolume`. -/
theorem SuperprocessEnv.integrableOn_walshBilinearIntegrand (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun r : ℝ≥0 ↦ walshBilinearIntegrand g X t f h r ω)
      (Ioc (0 : ℝ≥0) (min s t)) nnvolume := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  have hcont_ioo : ContinuousOn (fun r : ℝ≥0 ↦ walshBilinearIntegrand g X t f h r ω)
      (Ioo (0 : ℝ≥0) (min s t)) :=
    (hE.continuousOn_Iio_walshBilinearIntegrand t hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩ ω).mono
      fun r hr ↦ lt_of_lt_of_le hr.2 (min_le_right s t)
  have hasm : AEStronglyMeasurable (fun r : ℝ≥0 ↦ walshBilinearIntegrand g X t f h r ω)
      (nnvolume.restrict (Ioc (0 : ℝ≥0) (min s t))) := by
    rw [← Measure.restrict_congr_set (aeEqSet_Ioo_Ioc_nnvolume 0 (min s t))]
    exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
  have hfin : nnvolume (Ioc (0 : ℝ≥0) (min s t)) ≠ ∞ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  refine (integrableOn_const (C := (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
      (supMass X t ω + (supMass X t ω) ^ 2)) hfin).mono' hasm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact hE.abs_walshBilinearIntegrand_le (hr.2.trans (min_le_right s t))
    hf_meas hCf hh_meas hCh hCg ω

/-- Adaptedness of `walshBilinearQuadVar g X t f h` to `ℱ`. -/
theorem SuperprocessEnv.stronglyAdapted_walshBilinearQuadVar (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) :
    StronglyAdapted ℱ (walshBilinearQuadVar g X t f h) := by
  intro s
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let u : ℝ≥0 := min s t
  by_cases hu : u = 0
  · have hzero : walshBilinearQuadVar g X t f h s = fun _ ↦ 0 := by
      ext ω; simp [walshBilinearQuadVar, show min s t = 0 from hu]
    rw [hzero]
    exact stronglyMeasurable_const
  · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu
    let a : ℕ → ℝ≥0 := fun k ↦ (((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2)) * u
    have ha_lt_u : ∀ k, a k < u := fun k ↦ by
      have hfrac : ((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 2)]
        have h12 : ((k : ℝ≥0) + 1) + 1 = (k : ℝ≥0) + 2 := by ring
        rw [← h12]
        exact lt_add_one ((k : ℝ≥0) + 1)
      simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac hu_pos
    have ha_lt_t : ∀ k, a k < t := fun k ↦ lt_of_lt_of_le (ha_lt_u k) (min_le_right s t)
    have hsm_k : ∀ k : ℕ, StronglyMeasurable[ℱ s]
        (fun ω ↦ ∫ r in Ioc (0 : ℝ≥0) (a k), walshBilinearIntegrand g X t f h r ω ∂nnvolume) := by
      intro k
      refine stronglyMeasurable_integral_Ioc_nnvolume zero_le ?_ ?_
      · intro r hr
        have hrs : r ≤ s := (hr.2.trans (ha_lt_u k).le).trans (min_le_left s t)
        have hm_f := measurable_rawHeatSemigroup (t - r) hf_meas ⟨Cf, hCf⟩
        have hm_h := measurable_rawHeatSemigroup (t - r) hh_meas ⟨Ch, hCh⟩
        have hb_f : ∃ C, ∀ x, |rawHeatSemigroup (t - r) f x| ≤ C :=
          ⟨Cf, abs_rawHeatSemigroup_le _ hCf⟩
        have hb_h : ∃ C, ∀ x, |rawHeatSemigroup (t - r) h x| ≤ C :=
          ⟨Ch, abs_rawHeatSemigroup_le _ hCh⟩
        have hb_fh : ∃ C, ∀ x, |rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x| ≤ C :=
          ⟨max Cf 0 * max Ch 0, fun x ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_rawHeatSemigroup_le _ (fun y ↦ (hCf y).trans (le_max_left _ _)) x)
              (abs_rawHeatSemigroup_le _ (fun y ↦ (hCh y).trans (le_max_left _ _)) x)
              (abs_nonneg _) (le_max_right _ _)⟩
        have h1 : StronglyMeasurable[ℱ s]
            (fun ω ↦ ∫ x, rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x ∂(X r ω)) :=
          (hE.stronglyAdapted_pairing (hm_f.mul hm_h) hb_fh r).mono (ℱ.mono hrs)
        have h2 : StronglyMeasurable[ℱ s]
            (fun ω ↦ ∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
              rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω)) := by
          refine stronglyMeasurable_double_integral (fun ω ↦ hE.hX_fin r ω)
            (fun _ hφ hb ↦ (hE.stronglyAdapted_pairing hφ hb r).mono (ℱ.mono hrs))
            hE.hg_cont ⟨Cg, hCg⟩ hm_f hb_f hm_h hb_h
        exact h1.add h2
      · intro ω
        exact hE.continuousOn_walshBilinearIntegrand (ha_lt_t k) hf_meas ⟨Cf, hCf⟩
          hh_meas ⟨Ch, hCh⟩ ω
    refine stronglyMeasurable_of_tendsto atTop hsm_k (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hint := hE.integrableOn_walshBilinearIntegrand t hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩ s ω
    let M : ℝ := (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
      (supMass X t ω + (supMass X t ω) ^ 2)
    have hM_nn : 0 ≤ M := by
      have hsm_nn := hE.supMass_nonneg t ω
      positivity
    have hbound : ∀ k : ℕ,
        |(∫ r in Ioc (0 : ℝ≥0) (a k), walshBilinearIntegrand g X t f h r ω ∂nnvolume) -
          walshBilinearQuadVar g X t f h s ω| ≤ M * ((u : ℝ) - (a k : ℝ)) := by
      intro k
      have hsub := setIntegral_Ioc_sub_eq_Ioc (ha_lt_u k).le hint
      have hdiff : (∫ r in Ioc (0 : ℝ≥0) (a k), walshBilinearIntegrand g X t f h r ω ∂nnvolume) -
          walshBilinearQuadVar g X t f h s ω =
          -(∫ r in Ioc (a k) u, walshBilinearIntegrand g X t f h r ω ∂nnvolume) := by
        unfold walshBilinearQuadVar
        linarith
      rw [hdiff, abs_neg]
      have hint_tail : IntegrableOn (fun r ↦ walshBilinearIntegrand g X t f h r ω)
          (Ioc (a k) u) nnvolume :=
        hint.mono_set (Ioc_subset_Ioc_left zero_le)
      calc |∫ r in Ioc (a k) u, walshBilinearIntegrand g X t f h r ω ∂nnvolume|
          ≤ ∫ r in Ioc (a k) u, |walshBilinearIntegrand g X t f h r ω| ∂nnvolume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (a k) u, M ∂nnvolume :=
            setIntegral_mono_on hint_tail.abs
              (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r hr ↦
                hE.abs_walshBilinearIntegrand_le (hr.2.trans (min_le_right s t))
                  hf_meas hCf hh_meas hCh hCg ω
        _ = M * ((u : ℝ) - (a k : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub (ha_lt_u k).le, mul_comm]
    have hlim_a : Tendsto (fun k : ℕ ↦ (u : ℝ) - (a k : ℝ)) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ (u : ℝ) - (a k : ℝ)) =
          fun k : ℕ ↦ (u : ℝ) * (1 / ((k : ℝ) + 2)) := by
        ext k
        simp only [a, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
          NNReal.coe_one, NNReal.coe_ofNat]
        have hne : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [heq]
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
          h.comp (tendsto_add_atTop_nat 2)
      simpa only [mul_zero] using hdiv.const_mul (u : ℝ)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hlim_M : Tendsto (fun k : ℕ ↦ M * ((u : ℝ) - (a k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_a.const_mul M
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_M) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hMk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hM_nn (sub_nonneg.mpr (by exact_mod_cast (ha_lt_u k).le)))] at hMk
    exact (hbound k).trans_lt hMk

/-- Uniform pointwise bound on `walshBilinearQuadVar` controlled by `supMass X t`. -/
theorem SuperprocessEnv.abs_walshBilinearQuadVar_le (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Cf : ℝ} (hCf : ∀ x, |f x| ≤ Cf)
    (hh_meas : Measurable h) {Ch : ℝ} (hCh : ∀ x, |h x| ≤ Ch)
    {Cg : ℝ} (hCg : ∀ p, |g p| ≤ Cg) (s : ℝ≥0) (ω : Ω) :
    |walshBilinearQuadVar g X t f h s ω| ≤
      (t : ℝ) * (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
        (supMass X t ω + (supMass X t ω) ^ 2) := by
  have hint := hE.integrableOn_walshBilinearIntegrand t hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩ s ω
  let M : ℝ := (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
    (supMass X t ω + (supMass X t ω) ^ 2)
  have hM_nn : 0 ≤ M := by
    have hsm_nn := hE.supMass_nonneg t ω
    positivity
  calc |walshBilinearQuadVar g X t f h s ω|
      ≤ ∫ r in Ioc (0 : ℝ≥0) (min s t), |walshBilinearIntegrand g X t f h r ω| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ≥0) (min s t), M ∂nnvolume :=
        setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun r hr ↦
            hE.abs_walshBilinearIntegrand_le (hr.2.trans (min_le_right s t))
              hf_meas hCf hh_meas hCh hCg ω
    _ = ((min s t : ℝ≥0) : ℝ) * M := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
    _ ≤ (t : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right s t) hM_nn
    _ = (t : ℝ) * (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0) *
        (supMass X t ω + (supMass X t ω) ^ 2) := by ring

/-- `P`-integrability of `walshBilinearQuadVar g X t f h s`. -/
theorem SuperprocessEnv.integrable_walshBilinearQuadVar (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) :
    Integrable (walshBilinearQuadVar g X t f h s) P := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let K : ℝ := (t : ℝ) * (max Cf 0 * max Ch 0 + max Cg 0 * max Cf 0 * max Ch 0)
  refine (((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul K).mono'
    ((hE.stronglyAdapted_walshBilinearQuadVar t hf_meas ⟨Cf, hCf⟩ hh_meas ⟨Ch, hCh⟩ s).mono
      (ℱ.le s)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply, K] using
    hE.abs_walshBilinearQuadVar_le t hf_meas hCf hh_meas hCh hCg s ω

/-- Left additivity of `walshBilinearQuadVar`. -/
theorem SuperprocessEnv.walshBilinearQuadVar_add_left (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f₁ f₂ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁_meas : Measurable f₁) (hf₁_bdd : ∃ C, ∀ x, |f₁ x| ≤ C)
    (hf₂_meas : Measurable f₂) (hf₂_bdd : ∃ C, ∀ x, |f₂ x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    walshBilinearQuadVar g X t (fun x ↦ f₁ x + f₂ x) h s ω =
      walshBilinearQuadVar g X t f₁ h s ω + walshBilinearQuadVar g X t f₂ h s ω := by
  rcases hf₁_bdd with ⟨C₁, hC₁⟩
  rcases hf₂_bdd with ⟨C₂, hC₂⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  have h1 := hE.integrableOn_walshBilinearIntegrand t hf₁_meas ⟨C₁, hC₁⟩ hh_meas ⟨Ch, hCh⟩ s ω
  have h2 := hE.integrableOn_walshBilinearIntegrand t hf₂_meas ⟨C₂, hC₂⟩ hh_meas ⟨Ch, hCh⟩ s ω
  have hpt : ∀ r : ℝ≥0, walshBilinearIntegrand g X t (fun x ↦ f₁ x + f₂ x) h r ω =
      walshBilinearIntegrand g X t f₁ h r ω + walshBilinearIntegrand g X t f₂ h r ω := by
    intro r
    have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
    let F₁ := rawHeatSemigroup (t - r) f₁
    let F₂ := rawHeatSemigroup (t - r) f₂
    let H := rawHeatSemigroup (t - r) h
    have hmF₁ : Measurable F₁ := measurable_rawHeatSemigroup _ hf₁_meas ⟨C₁, hC₁⟩
    have hmF₂ : Measurable F₂ := measurable_rawHeatSemigroup _ hf₂_meas ⟨C₂, hC₂⟩
    have hmH : Measurable H := measurable_rawHeatSemigroup _ hh_meas ⟨Ch, hCh⟩
    have hbF₁ : ∀ x, |F₁ x| ≤ max C₁ 0 :=
      abs_rawHeatSemigroup_le _ fun y ↦ (hC₁ y).trans (le_max_left _ _)
    have hbF₂ : ∀ x, |F₂ x| ≤ max C₂ 0 :=
      abs_rawHeatSemigroup_le _ fun y ↦ (hC₂ y).trans (le_max_left _ _)
    have hbH : ∀ x, |H x| ≤ max Ch 0 :=
      abs_rawHeatSemigroup_le _ fun y ↦ (hCh y).trans (le_max_left _ _)
    have hadd : ∀ x, rawHeatSemigroup (t - r) (fun y ↦ f₁ y + f₂ y) x = F₁ x + F₂ x :=
      rawHeatSemigroup_add _ hf₁_meas ⟨C₁, hC₁⟩ hf₂_meas ⟨C₂, hC₂⟩
    have hint1_a : Integrable (fun x ↦ F₁ x * H x) (X r ω) :=
      Integrable.of_bound (hmF₁.mul hmH).aestronglyMeasurable (max C₁ 0 * max Ch 0)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbF₁ x) (hbH x) (abs_nonneg _) (le_max_right _ _))
    have hint1_b : Integrable (fun x ↦ F₂ x * H x) (X r ω) :=
      Integrable.of_bound (hmF₂.mul hmH).aestronglyMeasurable (max C₂ 0 * max Ch 0)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbF₂ x) (hbH x) (abs_nonneg _) (le_max_right _ _))
    have hterm1 : (∫ x, (F₁ x + F₂ x) * H x ∂(X r ω)) =
        (∫ x, F₁ x * H x ∂(X r ω)) + ∫ x, F₂ x * H x ∂(X r ω) := by
      simp_rw [add_mul]
      exact integral_add hint1_a hint1_b
    rcases hE.hg_bdd with ⟨Cg, hCg⟩
    have hinner : ∀ x, (∫ y, g (x, y) * (F₁ x + F₂ x) * H y ∂(X r ω)) =
        (∫ y, g (x, y) * F₁ x * H y ∂(X r ω)) + ∫ y, g (x, y) * F₂ x * H y ∂(X r ω) := by
      intro x
      have heq_y : (fun y ↦ g (x, y) * (F₁ x + F₂ x) * H y) =
          fun y ↦ g (x, y) * F₁ x * H y + g (x, y) * F₂ x * H y := by ext y; ring
      rw [heq_y]
      have hg_m : Measurable (fun y ↦ g (x, y)) :=
        hE.hg_cont.measurable.comp (measurable_const.prodMk measurable_id)
      have ha_y : Integrable (fun y ↦ g (x, y) * F₁ x * H y) (X r ω) :=
        Integrable.of_bound ((hg_m.mul measurable_const).mul hmH).aestronglyMeasurable
          (max Cg 0 * max C₁ 0 * max Ch 0) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul ((hCg (x, y)).trans (le_max_left _ _)) (hbF₁ x) (abs_nonneg _)
                (le_max_right _ _))
              (hbH y) (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      have hb_y : Integrable (fun y ↦ g (x, y) * F₂ x * H y) (X r ω) :=
        Integrable.of_bound ((hg_m.mul measurable_const).mul hmH).aestronglyMeasurable
          (max Cg 0 * max C₂ 0 * max Ch 0) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul ((hCg (x, y)).trans (le_max_left _ _)) (hbF₂ x) (abs_nonneg _)
                (le_max_right _ _))
              (hbH y) (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      exact integral_add ha_y hb_y
    have hint2_a : Integrable (fun x ↦ ∫ y, g (x, y) * F₁ x * H y ∂(X r ω)) (X r ω) :=
      integrable_inner_double_integral hE.hg_cont ⟨Cg, hCg⟩ hmF₁ hmH ⟨_, hbF₁⟩ ⟨_, hbH⟩
    have hint2_b : Integrable (fun x ↦ ∫ y, g (x, y) * F₂ x * H y ∂(X r ω)) (X r ω) :=
      integrable_inner_double_integral hE.hg_cont ⟨Cg, hCg⟩ hmF₂ hmH ⟨_, hbF₂⟩ ⟨_, hbH⟩
    have hterm2 : (∫ x, (∫ y, g (x, y) * (F₁ x + F₂ x) * H y ∂(X r ω)) ∂(X r ω)) =
        (∫ x, (∫ y, g (x, y) * F₁ x * H y ∂(X r ω)) ∂(X r ω)) +
          ∫ x, (∫ y, g (x, y) * F₂ x * H y ∂(X r ω)) ∂(X r ω) := by
      simp_rw [hinner]
      exact integral_add hint2_a hint2_b
    simp only [walshBilinearIntegrand, hadd]
    change (∫ x, (F₁ x + F₂ x) * H x ∂(X r ω)) +
        (∫ x, (∫ y, g (x, y) * (F₁ x + F₂ x) * H y ∂(X r ω)) ∂(X r ω)) =
      ((∫ x, F₁ x * H x ∂(X r ω)) + (∫ x, (∫ y, g (x, y) * F₁ x * H y ∂(X r ω)) ∂(X r ω))) +
      ((∫ x, F₂ x * H x ∂(X r ω)) + (∫ x, (∫ y, g (x, y) * F₂ x * H y ∂(X r ω)) ∂(X r ω)))
    rw [hterm1, hterm2]
    ring
  simp only [walshBilinearQuadVar, hpt]
  exact integral_add h1 h2

omit mΩ in
/-- Left scalar linearity of `walshBilinearQuadVar`. -/
theorem walshBilinearQuadVar_smul_left (t : ℝ≥0) (c : ℝ)
    (f h : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) :
    walshBilinearQuadVar g X t (fun x ↦ c * f x) h s ω =
      c * walshBilinearQuadVar g X t f h s ω := by
  have hpt : ∀ r : ℝ≥0, walshBilinearIntegrand g X t (fun x ↦ c * f x) h r ω =
      c * walshBilinearIntegrand g X t f h r ω := by
    intro r
    simp only [walshBilinearIntegrand, rawHeatSemigroup_smul]
    have h1 : (fun x ↦ c * rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x) =
        fun x ↦ c * (rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x) := by
      ext x; ring
    have h2 : (fun x ↦ ∫ y, g (x, y) * (c * rawHeatSemigroup (t - r) f x) *
        rawHeatSemigroup (t - r) h y ∂(X r ω)) =
        fun x ↦ c * ∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
          rawHeatSemigroup (t - r) h y ∂(X r ω) := by
      ext x
      have h2y : (fun y ↦ g (x, y) * (c * rawHeatSemigroup (t - r) f x) *
          rawHeatSemigroup (t - r) h y) =
          fun y ↦ c * (g (x, y) * rawHeatSemigroup (t - r) f x *
            rawHeatSemigroup (t - r) h y) := by ext y; ring
      rw [h2y, integral_const_mul]
    rw [h1, h2, integral_const_mul, integral_const_mul, mul_add]
  simp only [walshBilinearQuadVar, hpt, integral_const_mul]

/-- Symmetry of `walshBilinearQuadVar` in `(f, h)`. -/
theorem SuperprocessEnv.walshBilinearQuadVar_symm (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    walshBilinearQuadVar g X t f h s ω = walshBilinearQuadVar g X t h f s ω := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
  simp only [walshBilinearIntegrand]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  · exact double_integral_symm hE.hg_cont hE.hg_bdd hE.hg_symm
      (measurable_rawHeatSemigroup _ hf_meas ⟨Cf, hCf⟩)
      ⟨Cf, abs_rawHeatSemigroup_le _ hCf⟩
      (measurable_rawHeatSemigroup _ hh_meas ⟨Ch, hCh⟩)
      ⟨Ch, abs_rawHeatSemigroup_le _ hCh⟩

/-- Joint dominated convergence of `walshBilinearQuadVar` in both test functions. -/
theorem SuperprocessEnv.tendsto_walshBilinearQuadVar (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {fn hn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ n, Measurable (fn n)) {Cf : ℝ} (hf_bdd : ∀ n x, |fn n x| ≤ Cf)
    (hf_lim : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)))
    (hh_meas : ∀ n, Measurable (hn n)) {Ch : ℝ} (hh_bdd : ∀ n x, |hn n x| ≤ Ch)
    (hh_lim : ∀ x, Tendsto (fun n ↦ hn n x) atTop (𝓝 (h x))) (s : ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ walshBilinearQuadVar g X t (fn n) (hn n) s ω) atTop
      (𝓝 (walshBilinearQuadVar g X t f h s ω)) := by
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let Cf' := max Cf 0
  let Ch' := max Ch 0
  let Cg' := max Cg 0
  have hf_m : Measurable f :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_lim)
  have hh_m : Measurable h :=
    measurable_of_tendsto_metrizable hh_meas (tendsto_pi_nhds.mpr hh_lim)
  have hf_b : ∀ x, |f x| ≤ Cf' := fun x ↦
    le_of_tendsto (hf_lim x).abs (Eventually.of_forall fun n ↦ (hf_bdd n x).trans (le_max_left _ _))
  have hh_b : ∀ x, |h x| ≤ Ch' := fun x ↦
    le_of_tendsto (hh_lim x).abs (Eventually.of_forall fun n ↦ (hh_bdd n x).trans (le_max_left _ _))
  have hfin : nnvolume (Ioc (0 : ℝ≥0) (min s t)) ≠ ∞ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ (Cf' * Ch' + Cg' * Cf' * Ch') * (supMass X t ω + (supMass X t ω) ^ 2))
    (fun n ↦ (hE.integrableOn_walshBilinearIntegrand t (hf_meas n) ⟨Cf, hf_bdd n⟩
      (hh_meas n) ⟨Ch, hh_bdd n⟩ s ω).aestronglyMeasurable)
    (integrableOn_const hfin)
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs]
      exact hE.abs_walshBilinearIntegrand_le (hr.2.trans (min_le_right s t))
        (hf_meas n) (hf_bdd n) (hh_meas n) (hh_bdd n) hCg ω)
    (?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
  have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
  have hconv1 : Tendsto
      (fun n ↦ ∫ x, rawHeatSemigroup (t - r) (fn n) x * rawHeatSemigroup (t - r) (hn n) x
        ∂(X r ω))
      atTop (𝓝 (∫ x, rawHeatSemigroup (t - r) f x * rawHeatSemigroup (t - r) h x ∂(X r ω))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cf' * Ch')
      (fun n ↦ ((measurable_rawHeatSemigroup _ (hf_meas n) ⟨Cf, hf_bdd n⟩).mul
        (measurable_rawHeatSemigroup _ (hh_meas n) ⟨Ch, hh_bdd n⟩)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (abs_rawHeatSemigroup_le _ (fun y ↦ (hf_bdd n y).trans (le_max_left _ _)) x)
          (abs_rawHeatSemigroup_le _ (fun y ↦ (hh_bdd n y).trans (le_max_left _ _)) x)
          (abs_nonneg _) (le_max_right _ _))
      (Eventually.of_forall fun x ↦
        (tendsto_rawHeatSemigroup _ hf_meas hf_bdd hf_lim x).mul
          (tendsto_rawHeatSemigroup _ hh_meas hh_bdd hh_lim x))
  have hint_prod_n : ∀ n, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * rawHeatSemigroup (t - r) (fn n) p.1 * rawHeatSemigroup (t - r) (hn n) p.2)
      ((X r ω).prod (X r ω)) := fun n ↦
    Integrable.of_bound
      (((hE.hg_cont.measurable.mul
        ((measurable_rawHeatSemigroup _ (hf_meas n) ⟨Cf, hf_bdd n⟩).comp measurable_fst)).mul
        ((measurable_rawHeatSemigroup _ (hh_meas n) ⟨Ch, hh_bdd n⟩).comp measurable_snd))
          |>.aestronglyMeasurable)
      (Cg' * Cf' * Ch') (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _))
            (abs_rawHeatSemigroup_le _ (fun y ↦ (hf_bdd n y).trans (le_max_left _ _)) p.1)
            (abs_nonneg _) (le_max_right _ _))
          (abs_rawHeatSemigroup_le _ (fun y ↦ (hh_bdd n y).trans (le_max_left _ _)) p.2)
          (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * rawHeatSemigroup (t - r) f p.1 * rawHeatSemigroup (t - r) h p.2)
      ((X r ω).prod (X r ω)) :=
    Integrable.of_bound
      (((hE.hg_cont.measurable.mul
        ((measurable_rawHeatSemigroup _ hf_m ⟨Cf', hf_b⟩).comp measurable_fst)).mul
        ((measurable_rawHeatSemigroup _ hh_m ⟨Ch', hh_b⟩).comp measurable_snd))
          |>.aestronglyMeasurable)
      (Cg' * Cf' * Ch') (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _))
            (abs_rawHeatSemigroup_le _ hf_b p.1) (abs_nonneg _) (le_max_right _ _))
          (abs_rawHeatSemigroup_le _ hh_b p.2)
          (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hconv2 : Tendsto
      (fun n ↦ ∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) (fn n) x *
        rawHeatSemigroup (t - r) (hn n) y ∂(X r ω)) ∂(X r ω))
      atTop
      (𝓝 (∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) f x *
        rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω))) := by
    simp_rw [← integral_prod _ (hint_prod_n _), ← integral_prod _ hint_prod]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg' * Cf' * Ch')
      (fun n ↦ (hint_prod_n n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _))
            (abs_rawHeatSemigroup_le _ (fun y ↦ (hf_bdd n y).trans (le_max_left _ _)) p.1)
            (abs_nonneg _) (le_max_right _ _))
          (abs_rawHeatSemigroup_le _ (fun y ↦ (hh_bdd n y).trans (le_max_left _ _)) p.2)
          (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      (Eventually.of_forall fun p ↦
        ((tendsto_rawHeatSemigroup _ hf_meas hf_bdd hf_lim p.1).const_mul (g p)).mul
          (tendsto_rawHeatSemigroup _ hh_meas hh_bdd hh_lim p.2))
  exact hconv1.add hconv2

/-- Dominated convergence of `walshBilinearQuadVar` in the left test function. -/
theorem SuperprocessEnv.tendsto_walshBilinearQuadVar_left (hE : SuperprocessEnv ℱ P μ g X)
    (t : ℝ≥0) {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ n, Measurable (fn n)) {Cf : ℝ} (hbdd : ∀ n x, |fn n x| ≤ Cf)
    (hlim : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)))
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (s : ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ walshBilinearQuadVar g X t (fn n) h s ω) atTop
      (𝓝 (walshBilinearQuadVar g X t f h s ω)) := by
  rcases hh_bdd with ⟨Ch, hCh⟩
  exact hE.tendsto_walshBilinearQuadVar t hmeas hbdd hlim
    (fun _ ↦ hh_meas) (fun _ ↦ hCh) (fun _ ↦ tendsto_const_nhds) s ω

end WalshBilinearQuadVar

/-! ### Martingale Criterion for Processes Stopped at `t` -/

section StoppedMartingale

/-- A strongly adapted integrable process that is constant for `s ≥ t` is a martingale once its
set-integral martingale property holds for all `s₁ ≤ s₂ ≤ t`. -/
theorem martingale_of_const_above_t {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hadapt : StronglyAdapted ℱ Z) (hint : ∀ s, Integrable (Z s) P)
    (hconst : ∀ s, t ≤ s → Z s = Z t)
    (hset : ∀ s₁ s₂ : ℝ≥0, s₁ ≤ s₂ → s₂ ≤ t →
      ∀ A : Set Ω, MeasurableSet[ℱ s₁] A →
        ∫ ω in A, Z s₁ ω ∂P = ∫ ω in A, Z s₂ ω ∂P) :
    Martingale Z ℱ P := by
  refine (hadapt.martingale_iff_setIntegral_eq hint).mpr fun s₁ s₂ hle A hA ↦ ?_
  by_cases h1 : t ≤ s₁
  · have h2 : t ≤ s₂ := h1.trans hle
    rw [hconst s₁ h1, hconst s₂ h2]
  · have h1_lt : s₁ < t := not_le.mp h1
    have hZ2 : Z s₂ = Z (min s₂ t) := by
      by_cases h2 : s₂ ≤ t
      · rw [min_eq_left h2]
      · rw [min_eq_right (not_le.mp h2).le, hconst s₂ (not_le.mp h2).le]
    rw [hZ2]
    exact hset s₁ (min s₂ t) (le_min hle h1_lt.le) (min_le_right s₂ t) A hA

end StoppedMartingale

end ProbabilityTheory
