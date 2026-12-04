module

public import PaperLib.MeasureTheory.Measure.Lattice
public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.DisplacementInterpolation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Measure Fields and the Geometric Tangent Cone of 2-Wasserstein Space

Develops finite-measure optimal-transport estimates, square-integrable measure fields
`MeasureTheory.MeasureField`, fiberwise transport metric `W_μ`, barycentric orthogonal
decomposition, and Gigli's geometric tangent cone `MeasureTheory.MeasureField.geometricTangentCone`
in `P₂(E)`.

## Main declarations

- **Finite-measure optimal-transport estimates**:
  `MeasureTheory.wassersteinEDist_sum_rpow_le_sum`,
  `MeasureTheory.wassersteinEDist_rpow_le_mul_diam_of_le`,
  `MeasureTheory.wassersteinDist_two_sq_semiconcave`.
- **Measure fields and fiberwise metric**:
  `MeasureTheory.MeasureField`, `MeasureTheory.MeasureField.IsFieldCoupling`,
  `MeasureTheory.MeasureField.fieldEDist`, `MeasureTheory.MeasureField.fieldDist`,
  `MeasureTheory.MeasureField.fieldNorm`,
  `MeasureTheory.MeasureField.smul`, `MeasureTheory.MeasureField.exp`,
  `MeasureTheory.MeasureField.ofMap`, `MeasureTheory.MeasureField.zero`.
- **Barycentric decomposition and geometric tangent cone**:
  `MeasureTheory.MeasureField.barycenter`, `MeasureTheory.MeasureField.centered`,
  `MeasureTheory.MeasureField.fieldNorm_sq_eq_centered_add_barycenter`,
  `MeasureTheory.MeasureField.fieldDist_sq_eq_centered_add_barycenter`,
  `MeasureTheory.MeasureField.geometricTangentCone`,
  `MeasureTheory.MeasureField.tendsto_wassersteinDist_exp_div_of_mem_geometricTangentCone`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace MeasureTheory

/-! ### 1. Finite-measure subadditivity, submeasure bounds, and semiconcavity -/

section FiniteEstimates

/-- Finite-sum subadditivity of `W_p^p` for finite equal-mass measures (`0 < p < ∞`). -/
theorem wassersteinEDist_sum_rpow_le_sum {X ι : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (s : Finset ι) (μ ν : ι → Measure X) :
    wassersteinEDist p (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) ^ p.toReal ≤
      ∑ i ∈ s, wassersteinEDist p (μ i) (ν i) ^ p.toReal := by
  classical
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hc0 : IsCoupling (0 : Measure (X × X)) 0 0 := isCoupling_zero
    have hw0 : wassersteinEDist p (0 : Measure X) 0 = 0 :=
      le_antisymm ((wassersteinEDist_le hc0 p).trans_eq eLpNorm_measure_zero) bot_le
    rw [hw0, ENNReal.zero_rpow_of_pos hr]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has]
    exact (wassersteinEDist_add_rpow_le (μ a) (∑ i ∈ s, μ i) (ν a) (∑ i ∈ s, ν i)).trans
      (add_le_add le_rfl ih)

/-- **Submeasure Wasserstein bound** (`\label{prop:gt-subadditivity-and-submeasure}` (b)):
if `α, β ≤ μ` have equal total mass with `μ univ ≤ α univ + ε` and vanish outside `K` of
extended diameter at most `D`, then `W_p(α, β)^p ≤ ε * D^p` for every `0 < p < ∞`. -/
theorem wassersteinEDist_rpow_le_mul_diam_of_le {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {μ α β : Measure X} [IsFiniteMeasure μ]
    (hα : α ≤ μ) (hβ : β ≤ μ) (hmass : α univ = β univ) {ε D : ℝ≥0∞}
    (hε : μ univ ≤ α univ + ε) {K : Set X}
    (hKα : α Kᶜ = 0) (hKβ : β Kᶜ = 0) (hdiam : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ D) :
    wassersteinEDist p α β ^ p.toReal ≤ ε * D ^ p.toReal := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have : IsFiniteMeasure α := isFiniteMeasure_of_le μ hα
  have : IsFiniteMeasure β := isFiniteMeasure_of_le μ hβ
  let γ := α ⊓ β
  have : IsFiniteMeasure γ := isFiniteMeasure_of_le α inf_le_left
  have hsup : α ⊔ β ≤ μ := sup_le hα hβ
  have hadd : γ univ + (α ⊔ β) univ = α univ + β univ := by
    rw [← add_apply, Measure.inf_add_sup, add_apply]
  have hsub_le_ε : (α - γ) univ ≤ ε := by
    rw [Measure.sub_apply .univ inf_le_left]
    have hsum : α univ + β univ ≤ γ univ + μ univ :=
      hadd ▸ add_le_add le_rfl (Measure.measure_mono_left hsup univ)
    have hγle : γ univ ≤ α univ := Measure.measure_mono_left inf_le_left univ
    have hβle : β univ ≤ μ univ := Measure.measure_mono_left hβ univ
    have hsum2 : (α univ - γ univ) + β univ ≤ μ univ := by
      rw [← ENNReal.add_le_add_iff_right (measure_ne_top γ univ)]
      calc
        ((α univ - γ univ) + β univ) + γ univ = ((α univ - γ univ) + γ univ) + β univ := by ac_rfl
        _ = α univ + β univ := by rw [tsub_add_cancel_of_le hγle]
        _ ≤ μ univ + γ univ := by rw [add_comm (μ univ)]; exact hsum
    have h1 : α univ - γ univ ≤ μ univ - β univ := by
      rw [← ENNReal.add_le_add_iff_right (measure_ne_top β univ), tsub_add_cancel_of_le hβle]
      exact hsum2
    refine h1.trans ?_
    rw [← hmass]
    exact tsub_le_iff_left.2 (add_comm ε (α univ) ▸ hε)
  have hcoup : IsCoupling (dobrushinCoupling α β) α β := isCoupling_dobrushinCoupling hmass
  refine (wassersteinEDist_rpow_le_lintegral hd hp0 hp hcoup).trans ?_
  rw [dobrushinCoupling_def, lintegral_add_measure, lintegral_smul_measure]
  have hdiag0 : ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ.diagonalCoupling = 0 := by
    rw [← γ.measurePreserving_diagonal.map_eq, lintegral_map (hd.pow_const _)
      (measurable_id'.prodMk measurable_id')]
    simp [ENNReal.zero_rpow_of_pos hr]
  have hKK : ((α - γ).prod (β - γ)) (K ×ˢ K)ᶜ = 0 := by
    have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ univ) ∪ (univ ×ˢ Kᶜ) := fun z hz ↦ by
      simp only [mem_compl_iff, mem_prod, not_and] at hz
      exact by_cases (fun h : z.1 ∈ K ↦ Or.inr ⟨mem_univ _, hz h⟩) fun h ↦ Or.inl ⟨h, mem_univ _⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
      · rw [Measure.prod_prod]
        have h0 : ∀ ρ ≤ μ, ρ Kᶜ = 0 → (ρ - γ) Kᶜ = 0 := fun ρ _ hρ ↦
          nonpos_iff_eq_zero.1 ((Measure.measure_mono_left Measure.sub_le Kᶜ).trans_eq hρ)
        simp [h0 α hα hKα, h0 β hβ hKβ]
  have hbd : ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂((α - γ).prod (β - γ)) ≤
      (α - γ) univ * (β - γ) univ * D ^ p.toReal := by
    have hae : ∀ᵐ z ∂((α - γ).prod (β - γ)), edist z.1 z.2 ^ p.toReal ≤ D ^ p.toReal :=
      ae_iff.2 (measure_mono_null (t := (K ×ˢ K)ᶜ) (fun z hz hzK ↦ hz (ENNReal.rpow_le_rpow
        (hdiam z.1 hzK.1 z.2 hzK.2) hr.le)) hKK)
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod]
    exact le_of_eq (mul_comm _ _)
  rw [hdiag0, zero_add]
  calc
    ((α - γ) univ)⁻¹ * ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂((α - γ).prod (β - γ))
      ≤ ((α - γ) univ)⁻¹ * ((α - γ) univ * (β - γ) univ * D ^ p.toReal) := by gcongr
    _ = (((α - γ) univ)⁻¹ * (α - γ) univ) * (β - γ) univ * D ^ p.toReal := by ring
    _ ≤ 1 * (β - γ) univ * D ^ p.toReal := by gcongr; exact ENNReal.inv_mul_le_one _
    _ = (α - γ) univ * D ^ p.toReal := by rw [one_mul, sub_inf_univ_eq hmass]
    _ ≤ ε * D ^ p.toReal := by gcongr

/-- **Displacement semiconcavity of squared Wasserstein distance on Hilbert spaces**
(`\label{thm:gt-semiconcavity}`). -/
theorem wassersteinDist_two_sq_semiconcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hμ : HasFiniteMoment 2 μ) (hμ₁ : HasFiniteMoment 2 μ₁)
    (hμ₂ : HasFiniteMoment 2 μ₂) {π₁₂ : Measure (E × E)} (hπ : IsCoupling π₁₂ μ₁ μ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (wassersteinEDist 2 μ μ₁).toReal ^ 2 +
        t * (wassersteinEDist 2 μ μ₂).toReal ^ 2 -
        t * (1 - t) * ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π₁₂ ≤
      (wassersteinEDist 2 μ (π₁₂.map fun z : E × E ↦ (1 - t) • z.1 + t • z.2)).toReal ^ 2 := by
  have : IsProbabilityMeasure π₁₂ := hπ.isProbabilityMeasure
  let f : E × E → E := fun z ↦ (1 - t) • z.1 + t • z.2
  let μt := π₁₂.map f
  have hf_meas : Measurable f := by fun_prop
  have : IsProbabilityMeasure μt :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).2 inferInstance
  have h12_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π₁₂ :=
    integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ hμ₁) (hπ.snd_eq ▸ hμ₂)
  have hμt_mom : HasFiniteMoment 2 μt := by
    rw [hasFiniteMoment_map_iff_memLp_edist hf_meas.aemeasurable (0 : E)]
    have h1 := memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable
      (show HasFiniteMoment 2 (π₁₂.map Prod.fst) from by rw [← Measure.fst]; exact hπ.fst_eq ▸ hμ₁)
    have h2 := memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable
      (show HasFiniteMoment 2 (π₁₂.map Prod.snd) from by rw [← Measure.snd]; exact hπ.snd_eq ▸ hμ₂)
    exact ((h1.const_smul (1 - t)).add (h2.const_smul t)).of_le_eNorm (by fun_prop)
      (.of_forall fun z ↦ by simp [f, eDist_eq_eNorm_sub, Pi.add_apply, Pi.smul_apply])
  have hcoup_t : ∃ γ, IsCoupling γ μ μt := ⟨μ.prod μt, isCoupling_prod μ μt⟩
  obtain ⟨γ₀, hγ₀c, hγ₀opt⟩ :=
    exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero ENNReal.ofNat_ne_top μ μt hcoup_t
  have hγ₀_isOpt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ₀ μ μt := by
    have h0 := (isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ⟨hγ₀c, hγ₀opt⟩
    simpa only [ENNReal.toReal_ofNat] using h0
  let ρ : Measure (E × (E × E)) := π₁₂.map fun z ↦ (f z, z)
  have hρ_fst : ρ.fst = μt := by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  obtain ⟨Θ, hΘ₁, hΘ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right γ₀ ρ
    (hγ₀c.snd_eq.trans hρ_fst.symm)
  have : IsProbabilityMeasure γ₀ := hγ₀c.isProbabilityMeasure
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure Θ := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure (E × E) ↦ m univ) hΘ₁
    simpa [Measure.map_apply (measurable_id.prodMap measurable_fst) .univ] using h
  have hΘ_fst : Θ.map Prod.fst = μ := by
    have h : (Prod.fst : E × E → E) ∘ Prod.map (id : E → E) (Prod.fst : E × (E × E) → E) =
        Prod.fst := rfl
    rw [← hγ₀c.fst_eq, ← hΘ₁, Measure.fst,
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), h]
  have hΘ_22 : Θ.map (fun w : E × E × (E × E) ↦ w.2.2) = π₁₂ := by
    have h := congrArg (Measure.map Prod.snd) hΘ₂
    rw [Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)] at h
    dsimp only [ρ] at h
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    simpa [Function.comp_def] using h
  have hc₁ : IsCoupling (Θ.map fun w : E × E × (E × E) ↦ (w.1, w.2.2.1)) μ μ₁ := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact hΘ_fst, by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    change Θ.map (Prod.fst ∘ fun w : E × E × (E × E) ↦ w.2.2) = μ₁
    rw [← Measure.map_map measurable_fst (by fun_prop), hΘ_22]
    exact hπ.fst_eq⟩
  have hc₂ : IsCoupling (Θ.map fun w : E × E × (E × E) ↦ (w.1, w.2.2.2)) μ μ₂ := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact hΘ_fst, by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    change Θ.map (Prod.snd ∘ fun w : E × E × (E × E) ↦ w.2.2) = μ₂
    rw [← Measure.map_map measurable_snd (by fun_prop), hΘ_22]
    exact hπ.snd_eq⟩
  have h_ae_eq : ∀ᵐ w : E × E × (E × E) ∂Θ, w.2.1 = f w.2.2 := by
    have hset : IsClosed {q : E × (E × E) | q.1 = f q.2} :=
      isClosed_eq continuous_fst (((continuous_const.smul continuous_fst).add
        (continuous_const.smul continuous_snd)).comp continuous_snd)
    have hρ_ae : ∀ᵐ q : E × (E × E) ∂ρ, q.1 = f q.2 :=
      (ae_map_iff (hf_meas.prodMk measurable_id).aemeasurable hset.measurableSet).2
        (.of_forall fun _ ↦ rfl)
    rw [← hΘ₂] at hρ_ae
    exact (ae_map_iff measurable_snd.aemeasurable hset.measurableSet).1 hρ_ae
  have hi₁ : Integrable (fun w : E × E × (E × E) ↦ ‖w.1 - w.2.2.1‖ ^ 2) Θ := by
    have h := integrable_norm_sub_sq_of_hasFiniteMoment (hc₁.fst_eq ▸ hμ) (hc₁.snd_eq ▸ hμ₁)
    exact (integrable_map_measure h.aestronglyMeasurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd.snd)).aemeasurable).1 h
  have hi₂ : Integrable (fun w : E × E × (E × E) ↦ ‖w.1 - w.2.2.2‖ ^ 2) Θ := by
    have h := integrable_norm_sub_sq_of_hasFiniteMoment (hc₂.fst_eq ▸ hμ) (hc₂.snd_eq ▸ hμ₂)
    exact (integrable_map_measure h.aestronglyMeasurable
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd.snd)).aemeasurable).1 h
  have hi₁₂ : Integrable (fun w : E × E × (E × E) ↦ ‖w.2.2.1 - w.2.2.2‖ ^ 2) Θ := by
    have h12' : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (Θ.map fun w ↦ w.2.2) :=
      hΘ_22 ▸ h12_int
    exact (integrable_map_measure h12'.aestronglyMeasurable measurable_snd.snd.aemeasurable).1 h12'
  have hid : ∀ x y₁ y₂ : E, ‖x - ((1 - t) • y₁ + t • y₂)‖ ^ 2 =
      (1 - t) * ‖x - y₁‖ ^ 2 + t * ‖x - y₂‖ ^ 2 - t * (1 - t) * ‖y₁ - y₂‖ ^ 2 := by
    intro x y₁ y₂
    have hexp : x - ((1 - t) • y₁ + t • y₂) = (1 - t) • (x - y₁) + t • (x - y₂) := by module
    rw [hexp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
      Real.norm_of_nonneg ht.1, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      show 2 * ((1 - t) * (t * ⟪x - y₁, x - y₂⟫)) =
        t * (1 - t) * (2 * ⟪x - y₁, x - y₂⟫) from by ring]
    have hsub : ‖y₁ - y₂‖ ^ 2 = ‖x - y₁‖ ^ 2 - 2 * ⟪x - y₁, x - y₂⟫ + ‖x - y₂‖ ^ 2 := by
      have := norm_sub_sq_real (x - y₁) (x - y₂)
      rwa [show (x - y₁) - (x - y₂) = y₂ - y₁ from by abel, norm_sub_rev] at this
    rw [hsub]; ring
  have heq_int : ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂Θ =
      (1 - t) * ∫ w, ‖w.1 - w.2.2.1‖ ^ 2 ∂Θ + t * ∫ w, ‖w.1 - w.2.2.2‖ ^ 2 ∂Θ -
        t * (1 - t) * ∫ w, ‖w.2.2.1 - w.2.2.2‖ ^ 2 ∂Θ := by
    have hcongr : ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂Θ =
        ∫ w, ((1 - t) * ‖w.1 - w.2.2.1‖ ^ 2 + t * ‖w.1 - w.2.2.2‖ ^ 2 -
          t * (1 - t) * ‖w.2.2.1 - w.2.2.2‖ ^ 2) ∂Θ := by
      refine integral_congr_ae (h_ae_eq.mono fun w hw ↦ ?_)
      dsimp only; rw [hw]; exact hid w.1 w.2.2.1 w.2.2.2
    have ha : Integrable (fun w : E × E × (E × E) ↦ (1 - t) * ‖w.1 - w.2.2.1‖ ^ 2) Θ :=
      hi₁.const_mul (1 - t)
    have hb : Integrable (fun w : E × E × (E × E) ↦ t * ‖w.1 - w.2.2.2‖ ^ 2) Θ :=
      hi₂.const_mul t
    have hc : Integrable (fun w : E × E × (E × E) ↦ t * (1 - t) * ‖w.2.2.1 - w.2.2.2‖ ^ 2) Θ :=
      hi₁₂.const_mul (t * (1 - t))
    have hab : Integrable (fun w : E × E × (E × E) ↦
        (1 - t) * ‖w.1 - w.2.2.1‖ ^ 2 + t * ‖w.1 - w.2.2.2‖ ^ 2) Θ := ha.add hb
    rw [hcongr, integral_sub hab hc, integral_add ha hb,
      integral_const_mul, integral_const_mul, integral_const_mul]
  let μp : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let μtp : ProbabilityMeasure E := ⟨μt, inferInstance⟩
  let μ₁p : ProbabilityMeasure E := ⟨μ₁, inferInstance⟩
  let μ₂p : ProbabilityMeasure E := ⟨μ₂, inferInstance⟩
  let μw : WassersteinSpace 2 E := WassersteinSpace.mk μp hμ
  let μtw : WassersteinSpace 2 E := WassersteinSpace.mk μtp hμt_mom
  let μ₁w : WassersteinSpace 2 E := WassersteinSpace.mk μ₁p hμ₁
  let μ₂w : WassersteinSpace 2 E := WassersteinSpace.mk μ₂p hμ₂
  have coeW (q : ProbabilityMeasure E) (hq : HasFiniteMoment 2 (q : Measure E)) :
      ((WassersteinSpace.mk q hq : ProbabilityMeasure E) : Measure E) = (q : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk q hq)
  have hμp : (μp : Measure E) = μ := rfl
  have hμtp : (μtp : Measure E) = μt := rfl
  have hμ₁p : (μ₁p : Measure E) = μ₁ := rfl
  have hμ₂p : (μ₂p : Measure E) = μ₂ := rfl
  have hwt : (wassersteinEDist 2 μ μt).toReal ^ 2 = ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂Θ := by
    have hd := WassersteinSpace.dist_sq_eq_integral (ν₀ := μw) (ν₁ := μtw)
      (by rwa [coeW μp hμ, coeW μtp hμt_mom, hμp, hμtp])
    rw [WassersteinSpace.dist_def, coeW μp hμ, coeW μtp hμt_mom, hμp, hμtp] at hd
    rw [hd, ← hΘ₁, integral_map (measurable_id.prodMap measurable_fst).aemeasurable (by fun_prop)]
    rfl
  have hw₁ : (wassersteinEDist 2 μ μ₁).toReal ^ 2 ≤ ∫ w, ‖w.1 - w.2.2.1‖ ^ 2 ∂Θ := by
    have hd := WassersteinSpace.dist_sq_le_integral (ν₀ := μw) (ν₁ := μ₁w)
      (by rwa [coeW μp hμ, coeW μ₁p hμ₁, hμp, hμ₁p])
    rw [WassersteinSpace.dist_def, coeW μp hμ, coeW μ₁p hμ₁, hμp, hμ₁p] at hd
    have hmap1 : Measurable fun w : E × E × (E × E) ↦ (w.1, w.2.2.1) :=
      measurable_fst.prodMk measurable_snd.snd.fst
    have hm1 : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
        (Θ.map fun w : E × E × (E × E) ↦ (w.1, w.2.2.1)) := by fun_prop
    rw [integral_map hmap1.aemeasurable hm1] at hd; exact hd
  have hw₂ : (wassersteinEDist 2 μ μ₂).toReal ^ 2 ≤ ∫ w, ‖w.1 - w.2.2.2‖ ^ 2 ∂Θ := by
    have hd := WassersteinSpace.dist_sq_le_integral (ν₀ := μw) (ν₁ := μ₂w)
      (by rwa [coeW μp hμ, coeW μ₂p hμ₂, hμp, hμ₂p])
    rw [WassersteinSpace.dist_def, coeW μp hμ, coeW μ₂p hμ₂, hμp, hμ₂p] at hd
    have hmap2 : Measurable fun w : E × E × (E × E) ↦ (w.1, w.2.2.2) :=
      measurable_fst.prodMk measurable_snd.snd.snd
    have hm2 : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
        (Θ.map fun w : E × E × (E × E) ↦ (w.1, w.2.2.2)) := by fun_prop
    rw [integral_map hmap2.aemeasurable hm2] at hd; exact hd
  have hw₁₂ : ∫ w, ‖w.2.2.1 - w.2.2.2‖ ^ 2 ∂Θ = ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π₁₂ := by
    have h12' : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (Θ.map fun w ↦ w.2.2) :=
      hΘ_22 ▸ h12_int
    rw [← hΘ_22, integral_map measurable_snd.snd.aemeasurable h12'.aestronglyMeasurable]
  rw [hwt, heq_int, hw₁₂]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  nlinarith [mul_le_mul_of_nonneg_left hw₁ h1t, mul_le_mul_of_nonneg_left hw₂ ht.1]

end FiniteEstimates

/-! ### 2. Measure fields `P₂(E × E)_μ` and fiberwise transport metric `W_μ` -/

section MeasureFieldsBasic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A square-integrable **measure field** over a base probability measure `μ` on `E`
(`\label{def:gt-measure-field}`): a Borel probability measure `ξ` on `E × E` with finite second
moment whose first marginal equals `μ`. -/
@[ext]
structure MeasureField (μ : Measure E) where
  /-- Underlying element of `TauCeti.WassersteinSpace 2 (E × E)`. -/
  toWassersteinSpace : TauCeti.WassersteinSpace 2 (E × E)
  /-- The first marginal equals the base measure `μ`. -/
  fst_eq : ((toWassersteinSpace : ProbabilityMeasure (E × E)) : Measure (E × E)).fst = μ

namespace MeasureField

variable {μ : Measure E}

/-- Underlying probability measure of a measure field. -/
def toProbabilityMeasure (ξ : MeasureField μ) : ProbabilityMeasure (E × E) :=
  (ξ.toWassersteinSpace : ProbabilityMeasure (E × E))

/-- Underlying Borel measure on `E × E` of a measure field. -/
@[coe]
def toMeasure (ξ : MeasureField μ) : Measure (E × E) :=
  (ξ.toProbabilityMeasure : Measure (E × E))

instance : CoeOut (MeasureField μ) (Measure (E × E)) := ⟨toMeasure⟩

theorem toMeasure_def (ξ : MeasureField μ) :
    (ξ : Measure (E × E)) =
      ((ξ.toWassersteinSpace : ProbabilityMeasure (E × E)) : Measure (E × E)) := by
  unfold toMeasure toProbabilityMeasure; rfl

theorem toMeasure_injective : Function.Injective (toMeasure (μ := μ)) := fun ξ ζ h ↦ by
  rw [toMeasure_def, toMeasure_def] at h
  ext1; exact WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

@[simp]
theorem coe_mk (ξ : TauCeti.WassersteinSpace 2 (E × E))
    (h : ((ξ : ProbabilityMeasure (E × E)) : Measure (E × E)).fst = μ) :
    (mk ξ h : Measure (E × E)) = ((ξ : ProbabilityMeasure (E × E)) : Measure (E × E)) :=
  toMeasure_def _

theorem map_fst (ξ : MeasureField μ) : (ξ : Measure (E × E)).map Prod.fst = μ := by
  rw [toMeasure_def, ← Measure.fst]; exact ξ.fst_eq

theorem measurePreserving_fst (ξ : MeasureField μ) :
    MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ⟨measurable_fst, ξ.map_fst⟩

instance instIsProbabilityMeasure (ξ : MeasureField μ) :
    IsProbabilityMeasure (ξ : Measure (E × E)) := by
  rw [toMeasure_def]; exact (ξ.toWassersteinSpace : ProbabilityMeasure (E × E)).prop

theorem hasFiniteMoment (ξ : MeasureField μ) : HasFiniteMoment 2 (ξ : Measure (E × E)) := by
  rw [toMeasure_def]; exact ξ.toWassersteinSpace.hasFiniteMoment

theorem isProbabilityMeasure_base (ξ : MeasureField μ) : IsProbabilityMeasure μ := by
  rw [← ξ.map_fst]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2
    ξ.instIsProbabilityMeasure

/-- Constructor from a Borel probability measure `ξ` on `E × E` with finite second moment and
first marginal `μ`. -/
def ofMeasure (ξ : Measure (E × E)) [IsProbabilityMeasure ξ] (hfin : HasFiniteMoment 2 ξ)
    (hfst : ξ.fst = μ) : MeasureField μ :=
  let ξp : ProbabilityMeasure (E × E) := ⟨ξ, ‹_›⟩
  ⟨WassersteinSpace.mk ξp hfin, by rw [WassersteinSpace.coe_mk ξp hfin]; exact hfst⟩

@[simp]
theorem coe_ofMeasure (ξ : Measure (E × E)) [IsProbabilityMeasure ξ] (hfin : HasFiniteMoment 2 ξ)
    (hfst : ξ.fst = μ) : (ofMeasure ξ hfin hfst : Measure (E × E)) = ξ := by
  let ξp : ProbabilityMeasure (E × E) := ⟨ξ, ‹_›⟩
  unfold ofMeasure; rw [coe_mk]
  exact congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ξp hfin)

/-- A **fiberwise coupling** `η ∈ Γ_μ(ξ, ζ)` on `E × E × E` of two measure fields over `μ`. -/
def IsFieldCoupling (η : Measure (E × E × E)) (ξ ζ : MeasureField μ) : Prop :=
  η.map (fun w ↦ (w.1, w.2.1)) = (ξ : Measure (E × E)) ∧
    η.map (fun w ↦ (w.1, w.2.2)) = (ζ : Measure (E × E))

theorem isFieldCoupling_def (η : Measure (E × E × E)) (ξ ζ : MeasureField μ) :
    IsFieldCoupling η ξ ζ ↔
      η.map (fun w ↦ (w.1, w.2.1)) = (ξ : Measure (E × E)) ∧
        η.map (fun w ↦ (w.1, w.2.2)) = (ζ : Measure (E × E)) := Iff.rfl

theorem IsFieldCoupling.isProbabilityMeasure {η : Measure (E × E × E)} {ξ ζ : MeasureField μ}
    (hη : IsFieldCoupling η ξ ζ) : IsProbabilityMeasure η := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure (E × E) ↦ m univ) hη.1
  simpa [Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) .univ] using h

/-- Extended fiberwise transport distance `W_μ(ξ, ζ)` in `ℝ≥0∞`. -/
def fieldEDist (ξ ζ : MeasureField μ) : ℝ≥0∞ :=
  ⨅ (η : Measure (E × E × E)) (_ : IsFieldCoupling η ξ ζ),
    eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η

theorem fieldEDist_def (ξ ζ : MeasureField μ) :
    fieldEDist ξ ζ = ⨅ (η : Measure (E × E × E)) (_ : IsFieldCoupling η ξ ζ),
      eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η := by unfold fieldEDist; rfl

theorem fieldEDist_le {η : Measure (E × E × E)} {ξ ζ : MeasureField μ}
    (hη : IsFieldCoupling η ξ ζ) :
    fieldEDist ξ ζ ≤ eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η := by
  rw [fieldEDist_def]; exact iInf₂_le η hη

theorem le_fieldEDist {a : ℝ≥0∞} {ξ ζ : MeasureField μ}
    (h : ∀ η, IsFieldCoupling η ξ ζ → a ≤ eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η) :
    a ≤ fieldEDist ξ ζ := by rw [fieldEDist_def]; exact le_iInf₂ h

theorem fieldEDist_lt_iff {a : ℝ≥0∞} {ξ ζ : MeasureField μ} :
    fieldEDist ξ ζ < a ↔
      ∃ η, IsFieldCoupling η ξ ζ ∧ eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η < a := by
  rw [fieldEDist_def]; simp only [iInf_lt_iff, exists_prop]

/-- Real-valued fiberwise transport distance `W_μ(ξ, ζ)`. -/
def fieldDist (ξ ζ : MeasureField μ) : ℝ := (fieldEDist ξ ζ).toReal

theorem fieldDist_def (ξ ζ : MeasureField μ) :
    fieldDist ξ ζ = (fieldEDist ξ ζ).toReal := by unfold fieldDist; rfl

/-- Fiberwise `L²` norm `‖ξ‖_μ := √(∫ ‖v‖² dξ)`. -/
def fieldNorm (ξ : MeasureField μ) : ℝ :=
  √(∫ p : E × E, ‖p.2‖ ^ 2 ∂(ξ : Measure (E × E)))

theorem fieldNorm_def (ξ : MeasureField μ) :
    fieldNorm ξ = √(∫ p : E × E, ‖p.2‖ ^ 2 ∂(ξ : Measure (E × E))) := by unfold fieldNorm; rfl

theorem fieldNorm_nonneg (ξ : MeasureField μ) : 0 ≤ fieldNorm ξ := by
  rw [fieldNorm_def]; exact Real.sqrt_nonneg _

theorem fieldNorm_sq (ξ : MeasureField μ) :
    fieldNorm ξ ^ 2 = ∫ p : E × E, ‖p.2‖ ^ 2 ∂(ξ : Measure (E × E)) := by
  rw [fieldNorm_def]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)

end MeasureField

end MeasureFieldsBasic

section MeasureFieldsNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E]

namespace MeasureField

section FieldOpsBasic

variable {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem hasFiniteMoment_base (ξ : MeasureField μ) : HasFiniteMoment 2 μ := by
  have _ : IsProbabilityMeasure (ξ : Measure (E × E)) := ξ.instIsProbabilityMeasure
  rw [← ξ.map_fst, hasFiniteMoment_map_iff_memLp_edist measurable_fst.aemeasurable (0 : E)]
  have hmem := ξ.hasFiniteMoment.memLp (x := (0, 0)) measurable_edist_right.aestronglyMeasurable
  refine hmem.of_le_eNorm (measurable_fst.edist measurable_const).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  simp [eNorm_eq_self, edist_dist, Prod.dist_eq]

omit [NormedSpace ℝ E] in
theorem memLp_fst (ξ : MeasureField μ) :
    MemLp (Prod.fst : E × E → E) 2 (ξ : Measure (E × E)) := by
  have hmem := ξ.hasFiniteMoment.memLp (x := (0, 0)) measurable_edist_right.aestronglyMeasurable
  refine hmem.of_le_eNorm measurable_fst.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  simp [eNorm_eq_self, edist_dist, Prod.dist_eq, dist_zero_left]

omit [NormedSpace ℝ E] in
theorem memLp_snd (ξ : MeasureField μ) :
    MemLp (Prod.snd : E × E → E) 2 (ξ : Measure (E × E)) := by
  have hmem := ξ.hasFiniteMoment.memLp (x := (0, 0)) measurable_edist_right.aestronglyMeasurable
  refine hmem.of_le_eNorm measurable_snd.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  simp [eNorm_eq_self, edist_dist, Prod.dist_eq, dist_zero_left]

omit [NormedSpace ℝ E] in
theorem integrable_norm_snd_sq (ξ : MeasureField μ) :
    Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (ξ : Measure (E × E)) :=
  (memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).1 ξ.memLp_snd

/-- Pushforward of a measure field along `(x, v) ↦ (x, T x v)` preserves the base marginal
whenever `T ∈ L²(ξ)`. -/
def mapVel (ξ : MeasureField μ) (T : E × E → E)
    (hTm : AEMeasurable T (ξ : Measure (E × E)))
    (hTL2 : MemLp T 2 (ξ : Measure (E × E))) : MeasureField μ :=
  ofMeasure ((ξ : Measure (E × E)).map fun p ↦ (p.1, T p)) (by
    have _ : IsProbabilityMeasure (ξ : Measure (E × E)) := ξ.instIsProbabilityMeasure
    rw [hasFiniteMoment_iff_memLp_edist (x := (0, 0))
      measurable_edist_right.aestronglyMeasurable,
      memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
        (measurable_fst.aemeasurable.prodMk hTm)]
    refine (ξ.memLp_fst.norm.add hTL2.norm).of_le_eNorm
      ((measurable_edist_right.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk hTm)).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, eNorm_eq_self, edist_dist, Prod.dist_eq, dist_zero_left,
      Pi.add_apply, Real.eNorm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))) (by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (measurable_fst.aemeasurable.prodMk hTm)]
    exact ξ.map_fst)

omit [NormedSpace ℝ E] in
@[simp]
theorem coe_mapVel (ξ : MeasureField μ) (T : E × E → E)
    (hTm : AEMeasurable T (ξ : Measure (E × E))) (hTL2 : MemLp T 2 (ξ : Measure (E × E))) :
    (ξ.mapVel T hTm hTL2 : Measure (E × E)) = (ξ : Measure (E × E)).map fun p ↦ (p.1, T p) :=
  coe_ofMeasure _ _ _

/-- Zero measure field `(id, 0)_# μ`. -/
def zero (μ : Measure E) [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 2 μ) :
    MeasureField μ :=
  ofMeasure (μ.map fun x : E ↦ (x, (0 : E))) (by
    rw [hasFiniteMoment_map_iff_memLp_edist (measurable_id'.aemeasurable.prodMk aemeasurable_const)
      (0, 0)]
    refine (hμ.memLp (x := 0) measurable_edist_right.aestronglyMeasurable).of_le_eNorm
      ((measurable_id'.prodMk measurable_const).edist measurable_const).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simp [eNorm_eq_self, edist_dist, Prod.dist_eq]) (by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id)

omit [NormedSpace ℝ E] in
@[simp]
theorem coe_zero (μ : Measure E) [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 2 μ) :
    (zero μ hμ : Measure (E × E)) = μ.map fun x : E ↦ (x, (0 : E)) :=
  coe_ofMeasure _ _ _

/-- Map-induced measure field `(id, f)_# μ` for `f ∈ L²(μ; E)`. -/
def ofMap (μ : Measure E) [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 2 μ)
    {f : E → E} (hf : MemLp f 2 μ) : MeasureField μ :=
  ofMeasure (μ.map fun x ↦ (x, f x)) (by
    have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
    rw [hasFiniteMoment_map_iff_memLp_edist (measurable_id'.aemeasurable.prodMk hfm) (0, 0)]
    refine ((hμ.memLp (x := 0) measurable_edist_right.aestronglyMeasurable).add
      hf.norm.eNorm).of_le_eNorm (by fun_prop) (.of_forall fun x ↦ ?_)
    simp only [eNorm_eq_self, edist_dist, Prod.dist_eq, dist_zero_left, Pi.add_apply,
      dist_zero_right, Real.eNorm_of_nonneg (norm_nonneg _),
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))) (by
    have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (measurable_id'.aemeasurable.prodMk hfm)]
    exact Measure.map_id)

omit [NormedSpace ℝ E] in
@[simp]
theorem coe_ofMap (μ : Measure E) [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 2 μ)
    {f : E → E} (hf : MemLp f 2 μ) :
    (ofMap μ hμ hf : Measure (E × E)) = μ.map fun x ↦ (x, f x) :=
  coe_ofMeasure _ _ _

/-- Scalar multiplication `λ • ξ := (π_x, λ π_v)_# ξ` on measure fields. -/
def smul (c : ℝ) (ξ : MeasureField μ) : MeasureField μ :=
  ξ.mapVel (fun p ↦ c • p.2) (by fun_prop) (ξ.memLp_snd.const_smul c)

instance instSMulReal : SMul ℝ (MeasureField μ) := ⟨smul⟩

@[simp]
theorem coe_smul (c : ℝ) (ξ : MeasureField μ) :
    ((c • ξ : MeasureField μ) : Measure (E × E)) =
      (ξ : Measure (E × E)).map fun p ↦ (p.1, c • p.2) := by
  change (smul c ξ : Measure (E × E)) = _
  unfold smul; exact coe_mapVel _ _ _ _

/-- Exponential pushforward `exp_μ(h ⋅ ξ) := (π_x + h π_v)_# ξ` in `Measure E`. -/
def exp (h : ℝ) (ξ : MeasureField μ) : Measure E :=
  (ξ : Measure (E × E)).map fun p ↦ p.1 + h • p.2

omit [SecondCountableTopology E] [BorelSpace E] in
theorem exp_def (h : ℝ) (ξ : MeasureField μ) :
    exp h ξ = (ξ : Measure (E × E)).map fun p ↦ p.1 + h • p.2 := by
  unfold exp; rfl

instance instIsProbabilityMeasureExp (h : ℝ) (ξ : MeasureField μ) :
    IsProbabilityMeasure (exp h ξ) := by
  have _ : IsProbabilityMeasure (ξ : Measure (E × E)) := ξ.instIsProbabilityMeasure
  rw [exp_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem hasFiniteMoment_exp (h : ℝ) (ξ : MeasureField μ) :
    HasFiniteMoment 2 (exp h ξ) := by
  have _ : IsProbabilityMeasure (ξ : Measure (E × E)) := ξ.instIsProbabilityMeasure
  rw [exp_def, hasFiniteMoment_map_iff_memLp_edist (by fun_prop) (0 : E)]
  refine (ξ.memLp_fst.add (ξ.memLp_snd.const_smul h)).of_le_eNorm (by fun_prop)
    (.of_forall fun p ↦ ?_)
  simp [eDist_eq_eNorm_sub, Pi.add_apply, Pi.smul_apply]

/-- Exponential pushforward bundled in `TauCeti.WassersteinSpace 2 E`. -/
def expW (h : ℝ) (ξ : MeasureField μ) : WassersteinSpace 2 E :=
  let ep : ProbabilityMeasure E := ⟨exp h ξ, inferInstance⟩
  WassersteinSpace.mk ep (hasFiniteMoment_exp h ξ)

@[simp]
theorem coe_expW (h : ℝ) (ξ : MeasureField μ) :
    ((expW h ξ : ProbabilityMeasure E) : Measure E) = exp h ξ :=
  let ep : ProbabilityMeasure E := ⟨exp h ξ, inferInstance⟩
  congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ep (hasFiniteMoment_exp h ξ))

omit [NormedSpace ℝ E] in
theorem fieldEDist_self (ξ : MeasureField μ) : fieldEDist ξ ξ = 0 := by
  refine le_antisymm ?_ bot_le
  let η : Measure (E × E × E) := (ξ : Measure (E × E)).map fun p ↦ (p.1, p.2, p.2)
  have hη : IsFieldCoupling η ξ ξ :=
    ⟨by dsimp only [η]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id,
     by dsimp only [η]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id⟩
  refine (fieldEDist_le hη).trans_eq ?_
  dsimp only [η]
  have hm_ed : AEStronglyMeasurable (fun w : E × E × E ↦ edist w.2.1 w.2.2)
      (Measure.map (fun p : E × E ↦ (p.1, p.2, p.2)) (ξ : Measure (E × E))) := by fun_prop
  rw [eLpNorm_map_measure hm_ed (by fun_prop)]
  exact eLpNorm_eq_zero_of_ae_zero (.of_forall fun p ↦ by simp)

omit [NormedSpace ℝ E] in
theorem fieldEDist_comm (ξ ζ : MeasureField μ) : fieldEDist ξ ζ = fieldEDist ζ ξ := by
  have key : ∀ ξ ζ : MeasureField μ, fieldEDist ζ ξ ≤ fieldEDist ξ ζ := fun ξ ζ ↦
    le_fieldEDist fun η hη ↦ by
      let η' := η.map fun w : E × E × E ↦ (w.1, w.2.2, w.2.1)
      have hη' : IsFieldCoupling η' ζ ξ :=
        ⟨by dsimp only [η']; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact hη.2,
         by dsimp only [η']; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact hη.1⟩
      refine (fieldEDist_le hη').trans_eq ?_
      dsimp only [η']
      have hm_ed : AEStronglyMeasurable (fun w : E × E × E ↦ edist w.2.1 w.2.2)
          (Measure.map (fun w : E × E × E ↦ (w.1, w.2.2, w.2.1)) η) := by fun_prop
      rw [eLpNorm_map_measure hm_ed (by fun_prop)]
      exact eLpNorm_congr_ae (.of_forall fun w ↦ by simp [edist_comm])
  exact le_antisymm (key ζ ξ) (key ξ ζ)

omit [NormedSpace ℝ E] in
theorem wassersteinEDist_le_fieldEDist (ξ ζ : MeasureField μ) :
    wassersteinEDist 2 (ξ : Measure (E × E)) (ζ : Measure (E × E)) ≤ fieldEDist ξ ζ := by
  refine le_fieldEDist fun η hη ↦ ?_
  let π : Measure ((E × E) × (E × E)) := η.map fun w ↦ ((w.1, w.2.1), (w.1, w.2.2))
  have hπ : IsCoupling π (ξ : Measure (E × E)) (ζ : Measure (E × E)) :=
    ⟨by rw [Measure.fst]; dsimp only [π]
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact hη.1,
     by rw [Measure.snd]; dsimp only [π]
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact hη.2⟩
  refine (wassersteinEDist_le hπ 2).trans_eq ?_
  dsimp only [π]
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
  refine eLpNorm_congr_ae (.of_forall fun w ↦ ?_)
  simp [edist_dist, Prod.dist_eq]

end FieldOpsBasic

section FieldMetric

variable [CompleteSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem exists_isFieldCoupling (ξ ζ : MeasureField μ) :
    ∃ η : Measure (E × E × E), IsFieldCoupling η ξ ζ := by
  let _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let π₁ : Measure (E × E) := (ξ : Measure (E × E)).map Prod.swap
  have hπ₁ : π₁.snd = μ := by rw [Measure.snd_map_swap]; exact ξ.map_fst
  obtain ⟨γ, hγ₁, hγ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁
    (ζ : Measure (E × E)) (hπ₁.trans ζ.map_fst.symm)
  let η : Measure (E × E × E) := γ.map fun w ↦ (w.2.1, w.1, w.2.2)
  refine ⟨η, ?_, ?_⟩
  · dsimp only [η]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun w : E × E × E ↦ (w.1, w.2.1)) ∘ fun w : E × E × E ↦ (w.2.1, w.1, w.2.2)) =
        Prod.swap ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop), hγ₁]
    dsimp only [π₁]
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  · dsimp only [η]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact hγ₂

omit [NormedSpace ℝ E] in
theorem fieldEDist_triangle (ξ₁ ξ₂ ξ₃ : MeasureField μ) :
    fieldEDist ξ₁ ξ₃ ≤ fieldEDist ξ₁ ξ₂ + fieldEDist ξ₂ ξ₃ := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun η₁₂ h₁₂ η₂₃ h₂₃ ↦ ?_
  have : IsProbabilityMeasure η₁₂ := h₁₂.isProbabilityMeasure
  have : IsProbabilityMeasure η₂₃ := h₂₃.isProbabilityMeasure
  let ρ₁ : Measure (E × (E × E)) := η₁₂.map fun w ↦ (w.2.1, (w.1, w.2.2))
  let ρ₂ : Measure ((E × E) × E) := η₂₃.map fun w ↦ ((w.1, w.2.1), w.2.2)
  have hρ : ρ₁.snd = ρ₂.fst := by
    rw [Measure.snd, Measure.fst]
    dsimp only [ρ₁, ρ₂]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    exact h₁₂.2.trans h₂₃.1.symm
  obtain ⟨Θ, hΘ₁, hΘ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right ρ₁ ρ₂ hρ
  let η₁₃ : Measure (E × E × E) := Θ.map fun q : E × (E × E) × E ↦ (q.2.1.1, q.1, q.2.2)
  have hη₁₃ : IsFieldCoupling η₁₃ ξ₁ ξ₃ := by
    constructor
    · dsimp only [η₁₃]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change Θ.map ((fun p : E × (E × E) ↦ (p.2.1, p.1)) ∘ Prod.map id Prod.fst) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), hΘ₁]
      dsimp only [ρ₁]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact h₁₂.1
    · dsimp only [η₁₃]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change Θ.map ((fun p : (E × E) × E ↦ (p.1.1, p.2)) ∘ Prod.snd) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.snd, hΘ₂]
      dsimp only [ρ₂]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact h₂₃.2
  refine (fieldEDist_le hη₁₃).trans ?_
  dsimp only [η₁₃]
  have hm_ed : AEStronglyMeasurable (fun w : E × E × E ↦ edist w.2.1 w.2.2)
      (Measure.map (fun q : E × (E × E) × E ↦ (q.2.1.1, q.1, q.2.2)) Θ) := by fun_prop
  rw [eLpNorm_map_measure hm_ed (by fun_prop)]
  have hleft : eLpNorm (fun q : E × (E × E) × E ↦ edist q.1 q.2.1.2) 2 Θ =
      eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η₁₂ := by
    change eLpNorm ((fun p : E × (E × E) ↦ edist p.1 p.2.2) ∘ Prod.map id Prod.fst) 2 Θ = _
    rw [← eLpNorm_map_measure (by fun_prop) (by fun_prop), hΘ₁]
    dsimp only [ρ₁]; rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]; rfl
  have hright : eLpNorm (fun q : E × (E × E) × E ↦ edist q.2.1.2 q.2.2) 2 Θ =
      eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η₂₃ := by
    change eLpNorm ((fun p : (E × E) × E ↦ edist p.1.2 p.2) ∘ Prod.snd) 2 Θ = _
    rw [← eLpNorm_map_measure (by fun_prop) (by fun_prop), ← Measure.snd, hΘ₂]
    dsimp only [ρ₂]; rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]; rfl
  let f₁ : E × (E × E) × E → ℝ≥0∞ := fun q ↦ edist q.1 q.2.1.2
  let f₂ : E × (E × E) × E → ℝ≥0∞ := fun q ↦ edist q.2.1.2 q.2.2
  refine (eLpNorm_mono_eNorm (f := fun q : E × (E × E) × E ↦ edist q.1 q.2.2)
    (g := f₁ + f₂) (by fun_prop) fun q ↦ ?_).trans ?_
  · simpa [Function.comp_apply, eNorm_eq_self, f₁, f₂] using edist_triangle q.1 q.2.1.2 q.2.2
  · exact (eLpNorm_add_le (f := f₁) (g := f₂) one_le_two).trans_eq (by rw [← hleft, ← hright])

omit [NormedSpace ℝ E] in
theorem fieldEDist_ne_top (ξ ζ : MeasureField μ) : fieldEDist ξ ζ ≠ ∞ := by
  obtain ⟨η, hη⟩ := exists_isFieldCoupling ξ ζ
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  refine ne_top_of_le_ne_top ?_ (fieldEDist_le hη)
  have h1 : MemLp (fun w : E × E × E ↦ w.2.1) 2 η :=
    ξ.memLp_snd.comp_measurePreserving
      (⟨by fun_prop, hη.1⟩ : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.1)) η ξ)
  have h2 : MemLp (fun w : E × E × E ↦ w.2.2) 2 η :=
    show MemLp (Prod.snd ∘ fun w : E × E × E ↦ (w.1, w.2.2)) 2 η from
      ζ.memLp_snd.comp_measurePreserving ⟨by fun_prop, hη.2⟩
  exact ((h1.sub h2).of_le_eNorm (measurable_edist.comp
    (measurable_snd.fst.prodMk measurable_snd.snd)).aestronglyMeasurable
    (.of_forall fun w ↦ by simp [eDist_eq_eNorm_sub, Pi.sub_apply])).eLpNorm_ne_top

omit [NormedSpace ℝ E] in
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (MeasureField μ) :=
  PseudoEMetricSpace.ofEDist fieldEDist fieldEDist_self fieldEDist_comm fieldEDist_triangle

omit [NormedSpace ℝ E] in
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (MeasureField μ) :=
  PseudoEMetricSpace.toPseudoMetricSpace fieldEDist_ne_top

omit [NormedSpace ℝ E] in
/-- `W_μ` is a genuine metric on `MeasureField μ`
(`\label{prop:gt-measure-field-metric}` (a)). -/
noncomputable instance instMetricSpace : MetricSpace (MeasureField μ) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero {ξ ζ} h := by
    apply toMeasure_injective
    refine eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ ?_
    refine nonpos_iff_eq_zero.1 ((wassersteinEDist_le_fieldEDist ξ ζ).trans ?_)
    have hed : edist ξ ζ = 0 := by rw [edist_dist, h]; simp
    exact hed.le

omit [NormedSpace ℝ E] in
@[simp]
theorem edist_def (ξ ζ : MeasureField μ) : edist ξ ζ = fieldEDist ξ ζ := rfl

omit [NormedSpace ℝ E] in
@[simp]
theorem dist_eq_fieldDist (ξ ζ : MeasureField μ) : dist ξ ζ = fieldDist ξ ζ := by
  rw [fieldDist_def]; rfl

omit [NormedSpace ℝ E] in
theorem fieldNorm_eq_fieldDist_zero [IsProbabilityMeasure μ] (ξ : MeasureField μ) :
    fieldNorm ξ = fieldDist ξ (zero μ ξ.hasFiniteMoment_base) := by
  let z0 := zero μ ξ.hasFiniteMoment_base
  have hed : fieldEDist ξ z0 =
      eLpNorm (fun p : E × E ↦ edist p.2 (0 : E)) 2 (ξ : Measure (E × E)) := by
    refine le_antisymm ?_ (le_fieldEDist fun η hη ↦ ?_)
    · let η : Measure (E × E × E) := (ξ : Measure (E × E)).map fun p ↦ (p.1, p.2, (0 : E))
      have hη : IsFieldCoupling η ξ z0 := ⟨by
        dsimp only [η]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id, by
        dsimp only [η]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; dsimp only [z0]
        rw [coe_zero]; conv_rhs => rw [← ξ.map_fst]
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl⟩
      refine (fieldEDist_le hη).trans_eq ?_
      dsimp only [η]; rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]; rfl
    · have _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
      have hzero : (fun w : E × E × E ↦ w.2.2) =ᵐ[η] fun _ ↦ (0 : E) := by
        have hm : (η.map fun w : E × E × E ↦ w.2.2) = Measure.dirac (0 : E) := by
          have : (fun w : E × E × E ↦ w.2.2) = Prod.snd ∘ fun w ↦ (w.1, w.2.2) := rfl
          rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), hη.2]
          dsimp only [z0]
          rw [coe_zero, Measure.map_map (by fun_prop) (by fun_prop),
            show (Prod.snd ∘ fun x : E ↦ (x, (0 : E))) = fun _ ↦ (0 : E) from rfl,
            Measure.map_const, measure_univ, one_smul]
        exact ae_iff.2 <| by
          rw [show {w : E × E × E | w.2.2 ≠ (0 : E)} = (fun w ↦ w.2.2) ⁻¹' {(0 : E)}ᶜ from rfl,
            ← Measure.map_apply (by fun_prop) (measurableSet_singleton _).compl, hm]
          simp
      have hzero' : (fun w : E × E × E ↦ edist w.2.1 w.2.2) =ᵐ[η] fun w ↦ edist w.2.1 (0 : E) :=
        hzero.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
      rw [eLpNorm_congr_ae hzero']
      have hmap : (fun w : E × E × E ↦ edist w.2.1 (0 : E)) =
          (fun p : E × E ↦ edist p.2 (0 : E)) ∘ fun w ↦ (w.1, w.2.1) := rfl
      rw [hmap, ← eLpNorm_map_measure (by fun_prop) (by fun_prop), hη.1]
  rw [fieldDist_def, hed, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (by fun_prop), fieldNorm_def]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, edist_dist, dist_zero_right]
  have hlin : ∫⁻ p : E × E, ENNReal.ofReal ‖p.2‖ ^ (2 : ℝ) ∂(ξ : Measure (E × E)) =
      ENNReal.ofReal (∫ p : E × E, ‖p.2‖ ^ 2 ∂(ξ : Measure (E × E))) := by
    rw [ofReal_integral_eq_lintegral_ofReal ξ.integrable_norm_snd_sq
      (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun p ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [hlin, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_eq_rpow, one_div]

/-- Exponential pushforward is Lipschitz in `W_μ`:
`W₂(exp_μ(h ⋅ ξ), exp_μ(h ⋅ ζ)) ≤ |h| W_μ(ξ, ζ)`. -/
theorem wassersteinEDist_exp_le (h : ℝ) (ξ ζ : MeasureField μ) :
    wassersteinEDist 2 (exp h ξ) (exp h ζ) ≤ ENNReal.ofReal |h| * fieldEDist ξ ζ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hh : h = 0
  · subst hh
    have h0 : exp 0 ξ = μ := by rw [exp_def]; simpa using ξ.map_fst
    have h1 : exp 0 ζ = μ := by rw [exp_def]; simpa using ζ.map_fst
    rw [h0, h1, wassersteinEDist_self_of_measurable_edist measurable_edist]
    exact bot_le
  have hpos : 0 < ENNReal.ofReal |h| := ENNReal.ofReal_pos.2 (abs_pos.2 hh)
  have hdiv : 0 < (ε : ℝ≥0∞) / ENNReal.ofReal |h| :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofReal_ne_top
  obtain ⟨η, hη, hηlt⟩ :=
    fieldEDist_lt_iff.1 (ENNReal.lt_add_right (fieldEDist_ne_top ξ ζ) hdiv.ne')
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  let π : Measure (E × E) := η.map fun w ↦ (w.1 + h • w.2.1, w.1 + h • w.2.2)
  have hπ : IsCoupling π (exp h ξ) (exp h ζ) := ⟨by
    rw [Measure.fst]; dsimp only [π]
    rw [Measure.map_map (by fun_prop) (by fun_prop), exp_def, ← hη.1,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl, by
    rw [Measure.snd]; dsimp only [π]
    rw [Measure.map_map (by fun_prop) (by fun_prop), exp_def, ← hη.2,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl⟩
  calc
    wassersteinEDist 2 (exp h ξ) (exp h ζ)
      ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π := wassersteinEDist_le hπ 2
    _ = eLpNorm (fun w : E × E × E ↦ edist (w.1 + h • w.2.1) (w.1 + h • w.2.2)) 2 η := by
        dsimp only [π]; rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]; rfl
    _ ≤ ENNReal.ofReal |h| * eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η := by
        have hle : ∀ w : E × E × E,
            ‖edist (w.1 + h • w.2.1) (w.1 + h • w.2.2)‖ₑ ≤
              ‖ENNReal.ofReal |h| * edist w.2.1 w.2.2‖ₑ := by
          intro w
          simp only [eNorm_eq_self, edist_dist, dist_eq_norm]
          rw [show (w.1 + h • w.2.1) - (w.1 + h • w.2.2) = h • (w.2.1 - w.2.2) from by
            rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
        refine (eLpNorm_mono_eNorm (by fun_prop) hle).trans (le_of_eq ?_)
        have hm1 : AEStronglyMeasurable (fun x : E × E × E ↦ ENNReal.ofReal |h| * edist x.2.1 x.2.2)
            η :=
          (measurable_const.mul (measurable_snd.fst.edist measurable_snd.snd)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun w : E × E × E ↦ edist w.2.1 w.2.2) η := by fun_prop
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm1,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm2]
        simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div]
        have hm : ∫⁻ w : E × E × E, (ENNReal.ofReal |h| * edist w.2.1 w.2.2) ^ (2 : ℝ) ∂η =
            ENNReal.ofReal |h| ^ (2 : ℝ) * ∫⁻ w : E × E × E, edist w.2.1 w.2.2 ^ (2 : ℝ) ∂η := by
          rw [← lintegral_const_mul _ ((measurable_snd.fst.edist measurable_snd.snd).pow_const _)]
          exact lintegral_congr fun w ↦ ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
        rw [hm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal |h| * (fieldEDist ξ ζ + (ε : ℝ≥0∞) / ENNReal.ofReal |h|) := by gcongr
    _ = ENNReal.ofReal |h| * fieldEDist ξ ζ + ε := by
        rw [mul_add, ENNReal.mul_div_cancel hpos.ne' ENNReal.ofReal_ne_top]

/-- Real-valued exponential Lipschitz bound: `W₂(exp_μ(h ⋅ ξ), exp_μ(h ⋅ ζ)) ≤ |h| W_μ(ξ, ζ)`. -/
theorem wassersteinDist_exp_le (h : ℝ) (ξ ζ : MeasureField μ) :
    dist (expW h ξ) (expW h ζ) ≤ |h| * fieldDist ξ ζ := by
  rw [WassersteinSpace.dist_def, coe_expW, coe_expW, fieldDist_def,
    ← ENNReal.toReal_ofReal (abs_nonneg h), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fieldEDist_ne_top ξ ζ))
    (wassersteinEDist_exp_le h ξ ζ)

/-- `W₂(μ, exp_μ(h ⋅ ξ)) ≤ |h| ‖ξ‖_μ`. -/
theorem wassersteinDist_base_exp_le (h : ℝ) (ξ : MeasureField μ) :
    (wassersteinEDist 2 μ (exp h ξ)).toReal ≤ |h| * fieldNorm ξ := by
  have _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let z0 := zero μ ξ.hasFiniteMoment_base
  have hexp0 : exp h z0 = μ := by
    rw [exp_def]; dsimp only [z0]
    rw [coe_zero, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have h1 := wassersteinDist_exp_le h ξ z0
  rw [WassersteinSpace.dist_def, coe_expW, coe_expW, hexp0,
    wassersteinEDist_comm measurable_edist, ← fieldNorm_eq_fieldDist_zero] at h1
  exact h1

end FieldMetric

end MeasureField

end MeasureFieldsNormed

/-! ### 3. Barycenter via Riesz representation and centered decomposition -/

section MeasureFieldsHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

namespace MeasureField

section Barycenter

variable {μ : Measure E}

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private lemma integrable_inner_fst (ξ : MeasureField μ) (φ : Lp E 2 μ) {T : E × E → E}
    (hT : MemLp T 2 (ξ : Measure (E × E))) :
    Integrable (fun p : E × E ↦ ⟪φ p.1, T p⟫) (ξ : Measure (E × E)) := by
  let _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  have hφm : MemLp (fun p : E × E ↦ φ p.1) 2 (ξ : Measure (E × E)) :=
    (Lp.memLp φ).comp_measurePreserving hmp
  let φ' : Lp E 2 (ξ : Measure (E × E)) := hφm.toLp (fun p ↦ φ p.1)
  let g : Lp E 2 (ξ : Measure (E × E)) := hT.toLp T
  exact (L2.integrable_inner φ' g).congr
    ((hφm.coeFn_toLp.and hT.coeFn_toLp).mono fun p ⟨hp1, hp2⟩ ↦ by
      dsimp only at hp1 hp2 ⊢; rw [hp1, hp2])

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private lemma integral_comp_mp {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μa : Measure α} {μb : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μa μb) {g : β → F} (hg : AEStronglyMeasurable g μb) :
    ∫ x, g (f x) ∂μa = ∫ y, g y ∂μb := by
  rw [← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

omit [CompleteSpace E] in
private lemma barycenterFunctional_bound (ξ : MeasureField μ) (φ : Lp E 2 μ) :
    ‖∫ p : E × E, ⟪φ p.1, p.2⟫ ∂(ξ : Measure (E × E))‖ ≤ fieldNorm ξ * ‖φ‖ := by
  let _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let g : Lp E 2 (ξ : Measure (E × E)) := ξ.memLp_snd.toLp Prod.snd
  let hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  have hφ_mem : MemLp (φ ∘ Prod.fst) 2 (ξ : Measure (E × E)) :=
    (Lp.memLp φ).comp_measurePreserving hmp
  let φ' : Lp E 2 (ξ : Measure (E × E)) := hφ_mem.toLp (φ ∘ Prod.fst)
  have hint : ∫ p : E × E, ⟪φ p.1, p.2⟫ ∂(ξ : Measure (E × E)) = ⟪φ', g⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp, ξ.memLp_snd.coeFn_toLp] with p hp1 hp2
    exact congrArg₂ (⟪·, ·⟫) hp1.symm hp2.symm
  have hnormφ : ‖φ'‖ = ‖φ‖ := by
    rw [Lp.norm_toLp, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ) hmp, Lp.norm_def]
  have hnormg : ‖g‖ = fieldNorm ξ := by
    rw [Lp.norm_toLp, ξ.memLp_snd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), fieldNorm_def, Real.sqrt_eq_rpow, one_div]
  rw [hint, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm φ' g).trans_eq (by rw [hnormφ, hnormg, mul_comm])

private def barycenterFunctional (ξ : MeasureField μ) : StrongDual ℝ (Lp E 2 μ) :=
  let _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ p : E × E, ⟪φ p.1, p.2⟫ ∂(ξ : Measure (E × E))
      map_add' := fun φ ψ ↦ by
        have hadd : (fun p : E × E ↦ ⟪(φ + ψ) p.1, p.2⟫) =ᵐ[(ξ : Measure (E × E))]
            fun p ↦ ⟪φ p.1, p.2⟫ + ⟪ψ p.1, p.2⟫ := by
          filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_add φ ψ)] with p hp
          rw [hp, Pi.add_apply, inner_add_left]
        rw [integral_congr_ae hadd, integral_add (integrable_inner_fst ξ φ ξ.memLp_snd)
          (integrable_inner_fst ξ ψ ξ.memLp_snd)]
      map_smul' := fun c φ ↦ by
        have hsmul : (fun p : E × E ↦ ⟪(c • φ) p.1, p.2⟫) =ᵐ[(ξ : Measure (E × E))]
            fun p ↦ c * ⟪φ p.1, p.2⟫ := by
          filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c φ)] with p hp
          rw [hp, Pi.smul_apply, real_inner_smul_left]
        rw [integral_congr_ae hsmul, integral_const_mul]; rfl }
    (fieldNorm ξ) (barycenterFunctional_bound ξ)

/-- The **barycenter** `b_ξ ∈ L²(μ; E)` of a measure field `ξ ∈ P₂(E × E)_μ`, defined via
Riesz representation of `φ ↦ ∫ ⟪φ(x), v⟫ dξ(x, v)`. -/
def barycenter (ξ : MeasureField μ) : Lp E 2 μ :=
  (InnerProductSpace.toDual ℝ (Lp E 2 μ)).symm (barycenterFunctional ξ)

theorem inner_barycenter (ξ : MeasureField μ) (φ : Lp E 2 μ) :
    ⟪φ, barycenter ξ⟫ = ∫ p : E × E, ⟪φ p.1, p.2⟫ ∂(ξ : Measure (E × E)) := by
  unfold barycenter; rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl

theorem norm_barycenter_le (ξ : MeasureField μ) : ‖barycenter ξ‖ ≤ fieldNorm ξ := by
  unfold barycenter barycenterFunctional
  rw [LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (fieldNorm_nonneg ξ) (barycenterFunctional_bound ξ)

/-- The **centered measure field** `ξ⁰ := (π_x, π_v - b_ξ(π_x))_# ξ` with null barycenter. -/
def centered (ξ : MeasureField μ) : MeasureField μ :=
  let hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  ξ.mapVel (fun p ↦ p.2 - (barycenter ξ) p.1)
    ((ξ.memLp_snd.sub ((Lp.memLp (barycenter ξ)).comp_measurePreserving
      hmp)).aestronglyMeasurable.aemeasurable)
    (ξ.memLp_snd.sub ((Lp.memLp (barycenter ξ)).comp_measurePreserving hmp))

theorem coe_centered (ξ : MeasureField μ) :
    (centered ξ : Measure (E × E)) =
      (ξ : Measure (E × E)).map fun p ↦ (p.1, p.2 - (barycenter ξ) p.1) := by
  unfold centered; exact coe_mapVel _ _ _ _

@[simp]
theorem barycenter_centered (ξ : MeasureField μ) : barycenter (centered ξ) = 0 := by
  have hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  have hbm : Measurable ((barycenter ξ : E → E)) :=
    (Lp.stronglyMeasurable (barycenter ξ)).measurable
  have hmapm : Measurable fun p : E × E ↦ (p.1, p.2 - (barycenter ξ) p.1) :=
    measurable_fst.prodMk (measurable_snd.sub (hbm.comp measurable_fst))
  have hzero : ∀ φ : Lp E 2 μ, ⟪φ, barycenter (centered ξ)⟫ = 0 := fun φ ↦ by
    have haes : AEStronglyMeasurable (fun p : E × E ↦ ⟪φ p.1, p.2⟫)
        (centered ξ : Measure (E × E)) :=
      ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
        (centered ξ).measurePreserving_fst.quasiMeasurePreserving).inner
        measurable_snd.aestronglyMeasurable
    rw [coe_centered] at haes
    rw [inner_barycenter, coe_centered, integral_map hmapm.aemeasurable haes]
    have hb : Integrable (fun p : E × E ↦ ⟪φ p.1, (barycenter ξ) p.1⟫) (ξ : Measure (E × E)) :=
      hmp.integrable_comp_of_integrable (L2.integrable_inner φ (barycenter ξ))
    have hv := integrable_inner_fst ξ φ ξ.memLp_snd
    have hsub : (fun p : E × E ↦ ⟪φ p.1, p.2 - (barycenter ξ) p.1⟫) =
        fun p ↦ ⟪φ p.1, p.2⟫ - ⟪φ p.1, (barycenter ξ) p.1⟫ := funext fun p ↦ inner_sub_right _ _ _
    change ∫ p : E × E, ⟪φ p.1, p.2 - (barycenter ξ) p.1⟫ ∂(ξ : Measure (E × E)) = 0
    rw [hsub, integral_sub hv hb,
      integral_comp_mp hmp (g := fun x : E ↦ ⟪φ x, (barycenter ξ) x⟫)
        ((Lp.aestronglyMeasurable φ).inner (Lp.aestronglyMeasurable _)),
      ← L2.inner_def, ← inner_barycenter, sub_self]
  have hnorm : ‖barycenter (centered ξ)‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq, hzero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)

private lemma integral_inner_sub_barycenter (χ : MeasureField μ) (φ : Lp E 2 μ) :
    ∫ p : E × E, ⟪φ p.1, p.2 - (barycenter χ) p.1⟫ ∂(χ : Measure (E × E)) = 0 := by
  have hbm : Measurable ((barycenter χ : E → E)) :=
    (Lp.stronglyMeasurable (barycenter χ)).measurable
  have haes : AEStronglyMeasurable (fun p : E × E ↦ ⟪φ p.1, p.2⟫)
      (centered χ : Measure (E × E)) :=
    ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (centered χ).measurePreserving_fst.quasiMeasurePreserving).inner
      measurable_snd.aestronglyMeasurable
  rw [coe_centered] at haes
  have hm : Measurable fun p : E × E ↦ (p.1, p.2 - (barycenter χ) p.1) :=
    measurable_fst.prodMk (measurable_snd.sub (hbm.comp measurable_fst))
  have hmap := integral_map hm.aemeasurable haes
  change ∫ y : E × E, ⟪φ y.1, y.2⟫
      ∂((χ : Measure (E × E)).map fun p ↦ (p.1, p.2 - (barycenter χ) p.1)) =
    ∫ p : E × E, ⟪φ p.1, p.2 - (barycenter χ) p.1⟫ ∂(χ : Measure (E × E)) at hmap
  rw [← coe_centered, ← inner_barycenter, barycenter_centered, inner_zero_right] at hmap
  exact hmap.symm

/-- Adding an `L²(μ)` map shift preserves centered orthogonality:
`‖(π_x, π_v + b(π_x))_# ξ‖_μ² = ‖ξ‖_μ² + ‖b‖²` whenever `barycenter ξ = 0`. -/
theorem fieldNorm_sq_mapVel_add_of_barycenter_eq_zero {ξ : MeasureField μ}
    (hξ : barycenter ξ = 0) (b : Lp E 2 μ) :
    fieldNorm (ξ.mapVel (fun p ↦ p.2 + b p.1)
      ((ξ.memLp_snd.add ((Lp.memLp b).comp_measurePreserving
        ξ.measurePreserving_fst)).aestronglyMeasurable.aemeasurable)
      (ξ.memLp_snd.add ((Lp.memLp b).comp_measurePreserving
        ξ.measurePreserving_fst))) ^ 2 =
      fieldNorm ξ ^ 2 + ‖b‖ ^ 2 := by
  let hmp : MeasurePreserving Prod.fst (ξ : Measure (E × E)) μ := ξ.measurePreserving_fst
  have hmapm : Measurable fun p : E × E ↦ (p.1, p.2 + b p.1) :=
    measurable_fst.prodMk (measurable_snd.add ((Lp.stronglyMeasurable b).measurable.comp
      measurable_fst))
  rw [fieldNorm_sq, coe_mapVel, integral_map hmapm.aemeasurable
    ((measurable_snd.norm.pow_const 2).aestronglyMeasurable)]
  have hv2 := ξ.integrable_norm_snd_sq
  have hb2 : Integrable (fun p : E × E ↦ ‖b p.1‖ ^ 2) (ξ : Measure (E × E)) :=
    hmp.integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).1 (Lp.memLp b))
  have hbv := integrable_inner_fst ξ b ξ.memLp_snd
  have hsum1 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2 + 2 * ⟪b p.1, p.2⟫) (ξ : Measure (E × E)) :=
    hv2.add (hbv.const_mul 2)
  have hexp : (fun p : E × E ↦ ‖(p.1, p.2 + b p.1).2‖ ^ 2) =
      fun p ↦ ‖p.2‖ ^ 2 + 2 * ⟪b p.1, p.2⟫ + ‖b p.1‖ ^ 2 := funext fun p ↦ by
    dsimp only; rw [norm_add_sq_real, real_inner_comm]
  change ∫ p : E × E, ‖(p.1, p.2 + b p.1).2‖ ^ 2 ∂(ξ : Measure (E × E)) = fieldNorm ξ ^ 2 + ‖b‖ ^ 2
  rw [hexp, integral_add hsum1 hb2, integral_add hv2 (hbv.const_mul 2),
    integral_const_mul, ← inner_barycenter, hξ, inner_zero_right, mul_zero, add_zero,
    integral_comp_mp hmp (g := fun x : E ↦ ‖b x‖ ^ 2) ((Lp.aestronglyMeasurable b).norm.pow 2),
    ← fieldNorm_sq]
  congr 1
  rw [← real_inner_self_eq_norm_sq b, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (b x)).symm)

/-- Pythagorean norm decomposition `‖ξ‖_μ² = ‖ξ⁰‖_μ² + ‖b_ξ‖²`. -/
theorem fieldNorm_sq_eq_centered_add_barycenter (ξ : MeasureField μ) :
    fieldNorm ξ ^ 2 = fieldNorm (centered ξ) ^ 2 + ‖barycenter ξ‖ ^ 2 := by
  have hrec : ξ = (centered ξ).mapVel (fun p ↦ p.2 + (barycenter ξ) p.1)
      (((centered ξ).memLp_snd.add ((Lp.memLp (barycenter ξ)).comp_measurePreserving
        (centered ξ).measurePreserving_fst)).aestronglyMeasurable.aemeasurable)
      ((centered ξ).memLp_snd.add ((Lp.memLp (barycenter ξ)).comp_measurePreserving
        (centered ξ).measurePreserving_fst)) := by
    apply toMeasure_injective
    rw [coe_mapVel, coe_centered, Measure.map_map (by fun_prop) (by fun_prop)]
    symm; refine (Measure.map_congr (.of_forall fun p ↦ ?_)).trans Measure.map_id
    dsimp only [Function.comp_apply, id_eq]; ext <;> simp
  conv_lhs => rw [hrec]
  exact fieldNorm_sq_mapVel_add_of_barycenter_eq_zero (barycenter_centered ξ) (barycenter ξ)

/-- Orthogonal distance decomposition `W_μ(ξ, ζ)² = W_μ(ξ⁰, ζ⁰)² + ‖b_ξ - b_ζ‖²`. -/
theorem fieldDist_sq_eq_centered_add_barycenter (ξ ζ : MeasureField μ) :
    fieldDist ξ ζ ^ 2 =
      fieldDist (centered ξ) (centered ζ) ^ 2 + ‖barycenter ξ - barycenter ζ‖ ^ 2 := by
  let _ : IsProbabilityMeasure μ := ξ.isProbabilityMeasure_base
  let b₁ := barycenter ξ
  let b₂ := barycenter ζ
  have hshift_eq : ∀ (η : Measure (E × E × E)), IsFieldCoupling η ξ ζ →
      ∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂η =
        ∫ w : E × E × E, ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2 ∂η + ‖b₁ - b₂‖ ^ 2 := by
    intro η hη
    have _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
    have hmp1 : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.1)) η ξ := ⟨by fun_prop, hη.1⟩
    have hmp2 : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.2)) η ζ := ⟨by fun_prop, hη.2⟩
    let hmpη : MeasurePreserving (fun w : E × E × E ↦ w.1) η μ :=
      ξ.measurePreserving_fst.comp hmp1
    let b12 := b₁ - b₂
    have hb12_ae : (fun x : E ↦ b12 x) =ᵐ[μ] fun x ↦ b₁ x - b₂ x := Lp.coeFn_sub b₁ b₂
    have hv1 : MemLp (fun w : E × E × E ↦ w.2.1 - b₁ w.1) 2 η :=
      (ξ.memLp_snd.comp_measurePreserving hmp1).sub ((Lp.memLp b₁).comp_measurePreserving hmpη)
    have hv2 : MemLp (fun w : E × E × E ↦ w.2.2 - b₂ w.1) 2 η :=
      (ζ.memLp_snd.comp_measurePreserving hmp2).sub ((Lp.memLp b₂).comp_measurePreserving hmpη)
    have hbd : MemLp (fun w : E × E × E ↦ b₁ w.1 - b₂ w.1) 2 η :=
      ((Lp.memLp b₁).comp_measurePreserving hmpη).sub ((Lp.memLp b₂).comp_measurePreserving hmpη)
    have hd_int : Integrable (fun w : E × E × E ↦ ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2) η :=
      (memLp_two_iff_integrable_sq_norm (hv1.sub hv2).aestronglyMeasurable).1 (hv1.sub hv2)
    have hb_int : Integrable (fun w : E × E × E ↦ ‖b₁ w.1 - b₂ w.1‖ ^ 2) η :=
      (memLp_two_iff_integrable_sq_norm hbd.aestronglyMeasurable).1 hbd
    have hcr1 : Integrable (fun w : E × E × E ↦ ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫) η :=
      (hmp1.integrable_comp_of_integrable (integrable_inner_fst ξ b12 (ξ.memLp_snd.sub
        ((Lp.memLp b₁).comp_measurePreserving ξ.measurePreserving_fst)))).congr
        ((hmpη.quasiMeasurePreserving.ae hb12_ae).mono fun w hw ↦
          (congrArg (⟪·, w.2.1 - b₁ w.1⟫) (hw : b12 w.1 = b₁ w.1 - b₂ w.1)).trans
            (real_inner_comm _ _))
    have hcr2 : Integrable (fun w : E × E × E ↦ ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫) η :=
      (hmp2.integrable_comp_of_integrable (integrable_inner_fst ζ b12 (ζ.memLp_snd.sub
        ((Lp.memLp b₂).comp_measurePreserving ζ.measurePreserving_fst)))).congr
        ((hmpη.quasiMeasurePreserving.ae hb12_ae).mono fun w hw ↦
          (congrArg (⟪·, w.2.2 - b₂ w.1⟫) (hw : b12 w.1 = b₁ w.1 - b₂ w.1)).trans
            (real_inner_comm _ _))
    have hexp : (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) =
        fun w ↦ ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2 +
          (2 * ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫ - 2 * ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫) +
          ‖b₁ w.1 - b₂ w.1‖ ^ 2 := funext fun w ↦ by
      have h1 : w.2.1 - w.2.2 = ((w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)) + (b₁ w.1 - b₂ w.1) := by
        abel
      rw [h1, norm_add_sq_real, inner_sub_left]; ring
    have hz1 : ∫ w : E × E × E, ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫ ∂η = 0 := by
      have hae : (fun w : E × E × E ↦ ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫) =ᵐ[η]
          fun w ↦ ⟪b12 w.1, w.2.1 - b₁ w.1⟫ :=
        (hmpη.quasiMeasurePreserving.ae hb12_ae).mono fun w hw ↦ by
          dsimp only at hw ⊢; rw [real_inner_comm, hw]
      rw [integral_congr_ae hae,
        integral_comp_mp hmp1 (g := fun p : E × E ↦ ⟪b12 p.1, p.2 - b₁ p.1⟫) (by fun_prop)]
      exact integral_inner_sub_barycenter ξ b12
    have hz2 : ∫ w : E × E × E, ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫ ∂η = 0 := by
      have hae : (fun w : E × E × E ↦ ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫) =ᵐ[η]
          fun w ↦ ⟪b12 w.1, w.2.2 - b₂ w.1⟫ :=
        (hmpη.quasiMeasurePreserving.ae hb12_ae).mono fun w hw ↦ by
          dsimp only at hw ⊢; rw [real_inner_comm, hw]
      rw [integral_congr_ae hae,
        integral_comp_mp hmp2 (g := fun p : E × E ↦ ⟪b12 p.1, p.2 - b₂ p.1⟫) (by fun_prop)]
      exact integral_inner_sub_barycenter ζ b12
    have hnb : ∫ w : E × E × E, ‖b₁ w.1 - b₂ w.1‖ ^ 2 ∂η = ‖b₁ - b₂‖ ^ 2 := by
      rw [integral_comp_mp hmpη (g := fun x : E ↦ ‖b₁ x - b₂ x‖ ^ 2) (by fun_prop)]
      have hceq : ∫ x : E, ‖b₁ x - b₂ x‖ ^ 2 ∂μ = ∫ x : E, ‖b12 x‖ ^ 2 ∂μ :=
        integral_congr_ae (hb12_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      rw [hceq, ← real_inner_self_eq_norm_sq b12, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (b12 x)).symm)
    have h21 : Integrable (fun w : E × E × E ↦ 2 * ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫) η :=
      hcr1.const_mul 2
    have h22 : Integrable (fun w : E × E × E ↦ 2 * ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫) η :=
      hcr2.const_mul 2
    have hdiff : Integrable (fun w : E × E × E ↦
        2 * ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫ - 2 * ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫) η :=
      h21.sub h22
    have hsum : Integrable (fun w : E × E × E ↦ ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2 +
        (2 * ⟪w.2.1 - b₁ w.1, b₁ w.1 - b₂ w.1⟫ - 2 * ⟪w.2.2 - b₂ w.1, b₁ w.1 - b₂ w.1⟫)) η :=
      hd_int.add hdiff
    rw [hexp, integral_add hsum hb_int, integral_add hd_int hdiff, integral_sub h21 h22,
      integral_const_mul, integral_const_mul, hz1, hz2, mul_zero, sub_self, add_zero, hnb]
  have hmap_bi : ∀ η, IsFieldCoupling η ξ ζ →
      IsFieldCoupling (η.map fun w ↦ (w.1, w.2.1 - b₁ w.1, w.2.2 - b₂ w.1))
        (centered ξ) (centered ζ) := fun η hη ↦ ⟨by
      rw [Measure.map_map (by fun_prop) (by fun_prop), coe_centered, ← hη.1,
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl, by
      rw [Measure.map_map (by fun_prop) (by fun_prop), coe_centered, ← hη.2,
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl⟩
  have hmap_inv : ∀ η', IsFieldCoupling η' (centered ξ) (centered ζ) →
      IsFieldCoupling (η'.map fun w ↦ (w.1, w.2.1 + b₁ w.1, w.2.2 + b₂ w.1)) ξ ζ := fun η' hη' ↦ ⟨by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change (η'.map ((fun p : E × E ↦ (p.1, p.2 + b₁ p.1)) ∘ fun w ↦ (w.1, w.2.1))) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), hη'.1, coe_centered,
        Measure.map_map (by fun_prop) (by fun_prop)]
      exact (Measure.map_congr (.of_forall fun p ↦ by ext <;> dsimp only [b₁] <;> simp)).trans
        Measure.map_id, by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change (η'.map ((fun p : E × E ↦ (p.1, p.2 + b₂ p.1)) ∘ fun w ↦ (w.1, w.2.2))) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), hη'.2, coe_centered,
        Measure.map_map (by fun_prop) (by fun_prop)]
      exact (Measure.map_congr (.of_forall fun p ↦ by ext <;> dsimp only [b₂] <;> simp)).trans
        Measure.map_id⟩
  have heq_lp : ∀ (η : Measure (E × E × E)), IsFieldCoupling η ξ ζ →
      eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η ^ (2 : ℝ) =
        eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2
          (η.map fun w ↦ (w.1, w.2.1 - b₁ w.1, w.2.2 - b₂ w.1)) ^ (2 : ℝ) +
        ENNReal.ofReal (‖b₁ - b₂‖ ^ 2) := by
    intro η hη
    have _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
    have _ : IsProbabilityMeasure (η.map fun w ↦ (w.1, w.2.1 - b₁ w.1, w.2.2 - b₂ w.1)) :=
      (hmap_bi η hη).isProbabilityMeasure
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    have hlin1 : eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η ^ (2 : ℝ) =
        ENNReal.ofReal (∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂η) := by
      rw [h2, eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top (by fun_prop),
        ENNReal.toReal_ofNat]
      have h1 := ξ.memLp_snd.comp_measurePreserving
        (⟨by fun_prop, hη.1⟩ : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.1)) η ξ)
      have h2 := ζ.memLp_snd.comp_measurePreserving
        (⟨by fun_prop, hη.2⟩ : MeasurePreserving (fun w : E × E × E ↦ (w.1, w.2.2)) η ζ)
      have hi : Integrable (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) η :=
        (memLp_two_iff_integrable_sq_norm (h1.sub h2).aestronglyMeasurable).1 (h1.sub h2)
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun w ↦ by
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two]
    have hlin2 : eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2
          (η.map fun w ↦ (w.1, w.2.1 - b₁ w.1, w.2.2 - b₂ w.1)) ^ (2 : ℝ) =
        ENNReal.ofReal (∫ w : E × E × E, ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2 ∂η) := by
      rw [h2, eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top (by fun_prop),
        ENNReal.toReal_ofNat, lintegral_map (by fun_prop) (by fun_prop)]
      have hmpη : MeasurePreserving (fun w : E × E × E ↦ w.1) η μ :=
        ξ.measurePreserving_fst.comp ⟨by fun_prop, hη.1⟩
      have hv1 := (ξ.memLp_snd.comp_measurePreserving ⟨by fun_prop, hη.1⟩).sub
        ((Lp.memLp b₁).comp_measurePreserving hmpη)
      have hv2 := (ζ.memLp_snd.comp_measurePreserving ⟨by fun_prop, hη.2⟩).sub
        ((Lp.memLp b₂).comp_measurePreserving hmpη)
      have hi : Integrable (fun w : E × E × E ↦ ‖(w.2.1 - b₁ w.1) - (w.2.2 - b₂ w.1)‖ ^ 2) η :=
        (memLp_two_iff_integrable_sq_norm (hv1.sub hv2).aestronglyMeasurable).1 (hv1.sub hv2)
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun w ↦ by
        dsimp only [Function.comp_apply]
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two]
    rw [hlin1, hlin2, hshift_eq η hη, ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity)
      (by positivity)]
  refine le_antisymm ?_ ?_
  · let d₀ := fieldDist (centered ξ) (centered ζ)
    have hbd_eps : ∀ ε : ℝ, 0 < ε → fieldDist ξ ζ ^ 2 ≤ (d₀ + ε) ^ 2 + ‖b₁ - b₂‖ ^ 2 := by
      intro ε hε
      have hd₀_nonneg : 0 ≤ d₀ := ENNReal.toReal_nonneg
      have hlt : fieldEDist (centered ξ) (centered ζ) < ENNReal.ofReal (d₀ + ε) := by
        rw [← ENNReal.ofReal_toReal (fieldEDist_ne_top (centered ξ) (centered ζ)), ← fieldDist_def]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hd₀_nonneg hε)).2
          (lt_add_of_pos_right d₀ hε)
      obtain ⟨η', hη', hη'lt⟩ := fieldEDist_lt_iff.1 hlt
      let η := η'.map fun w : E × E × E ↦ (w.1, w.2.1 + b₁ w.1, w.2.2 + b₂ w.1)
      have hη := hmap_inv η' hη'
      have hback : (η.map fun w : E × E × E ↦ (w.1, w.2.1 - b₁ w.1, w.2.2 - b₂ w.1)) = η' := by
        dsimp only [η]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
        convert Measure.map_id using 2; ext w <;> simp
      have hel_le : fieldEDist ξ ζ ^ (2 : ℝ) ≤
          ENNReal.ofReal (d₀ + ε) ^ (2 : ℝ) + ENNReal.ofReal (‖b₁ - b₂‖ ^ 2) := by
        calc
          fieldEDist ξ ζ ^ (2 : ℝ)
            ≤ eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow (fieldEDist_le hη) zero_le_two
          _ = eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η' ^ (2 : ℝ) +
                ENNReal.ofReal (‖b₁ - b₂‖ ^ 2) := by rw [heq_lp η hη, hback]
          _ ≤ ENNReal.ofReal (d₀ + ε) ^ (2 : ℝ) + ENNReal.ofReal (‖b₁ - b₂‖ ^ 2) :=
              add_le_add (ENNReal.rpow_le_rpow hη'lt.le zero_le_two) le_rfl
      simp only [ENNReal.rpow_two] at hel_le
      have hr_le := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hel_le
      rw [ENNReal.toReal_pow, ← fieldDist_def,
        ENNReal.toReal_add (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (add_nonneg hd₀_nonneg hε.le),
        ENNReal.toReal_ofReal (sq_nonneg _)] at hr_le
      exact hr_le
    have hcont : Continuous fun ε : ℝ ↦ (d₀ + ε) ^ 2 + ‖b₁ - b₂‖ ^ 2 := by fun_prop
    have htend : Tendsto (fun ε : ℝ ↦ (d₀ + ε) ^ 2 + ‖b₁ - b₂‖ ^ 2) (𝓝[>] 0)
        (𝓝 (d₀ ^ 2 + ‖b₁ - b₂‖ ^ 2)) := by
      simpa using hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    change fieldDist ξ ζ ^ 2 ≤ d₀ ^ 2 + ‖b₁ - b₂‖ ^ 2
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbd_eps)
  · have hel_ge : (fieldEDist (centered ξ) (centered ζ) ^ (2 : ℝ) +
        ENNReal.ofReal (‖b₁ - b₂‖ ^ 2)) ^ (2 : ℝ)⁻¹ ≤ fieldEDist ξ ζ := by
      refine le_fieldEDist fun η hη ↦ ?_
      have h1 : fieldEDist (centered ξ) (centered ζ) ^ (2 : ℝ) + ENNReal.ofReal (‖b₁ - b₂‖ ^ 2) ≤
          eLpNorm (fun w : E × E × E ↦ edist w.2.1 w.2.2) 2 η ^ (2 : ℝ) := by
        rw [heq_lp η hη]
        exact add_le_add (ENNReal.rpow_le_rpow (fieldEDist_le (hmap_bi η hη)) zero_le_two) le_rfl
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at h2
    have hel_sq := ENNReal.rpow_le_rpow hel_ge zero_le_two
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hel_sq
    simp only [ENNReal.rpow_two] at hel_sq
    have hr_ge := ENNReal.toReal_mono (ENNReal.pow_ne_top (fieldEDist_ne_top _ _)) hel_sq
    rw [ENNReal.toReal_add (ENNReal.pow_ne_top (fieldEDist_ne_top _ _)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _),
      ← fieldDist_def, ← fieldDist_def] at hr_ge
    exact hr_ge

end Barycenter

/-! ### 4. Geometric tangent cone `Tan_μ` and initial geodesic speed -/

section GeometricTangentCone

/-- The **geometric tangent cone** `Tan_μ ⊆ P₂(E × E)_μ`: the `W_μ`-closure of nonnegative
scalings of measure fields whose displacement `(π_x, π_x + π_v)_# ξ` is a `W₂`-optimal
coupling (`\label{prop:gt-measure-field-metric}` (c)). -/
def geometricTangentCone (μ : Measure E) : Set (MeasureField μ) :=
  closure {ξ : MeasureField μ | ∃ (c : ℝ) (ζ : MeasureField μ), 0 ≤ c ∧ ξ = c • ζ ∧
    IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      ((ζ : Measure (E × E)).map fun p ↦ (p.1, p.1 + p.2)) μ (exp 1 ζ)}

theorem mem_geometricTangentCone_iff {μ : Measure E} {ξ : MeasureField μ} :
    ξ ∈ geometricTangentCone μ ↔
      ξ ∈ closure {ξ₀ : MeasureField μ | ∃ (c : ℝ) (ζ : MeasureField μ), 0 ≤ c ∧ ξ₀ = c • ζ ∧
        IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
          ((ζ : Measure (E × E)).map fun p ↦ (p.1, p.1 + p.2)) μ (exp 1 ζ)} := by
  unfold geometricTangentCone; rfl

/-- Every element `ξ ∈ Tan_μ` generates a curve `h ↦ exp_μ(h ⋅ ξ)` with initial Wasserstein
speed `lim_{h → 0^+} W₂(μ, exp_μ(h ⋅ ξ)) / h = ‖ξ‖_μ`. -/
theorem tendsto_wassersteinDist_exp_div_of_mem_geometricTangentCone {μ : Measure E}
    {ξ : MeasureField μ} (hξ : ξ ∈ geometricTangentCone μ) :
    Tendsto (fun h : ℝ ↦ (wassersteinEDist 2 μ (exp h ξ)).toReal / h) (𝓝[>] 0)
      (𝓝 (fieldNorm ξ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ξ₀, ⟨c, ζ, hc, rfl, hζopt⟩, hdist⟩ :=
    Metric.mem_closure_iff.1 hξ (ε / 2) (half_pos hε)
  let _ : IsProbabilityMeasure μ := ζ.isProbabilityMeasure_base
  let μp : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let μw : WassersteinSpace 2 E := WassersteinSpace.mk μp ζ.hasFiniteMoment_base
  have hμw : ((μw : ProbabilityMeasure E) : Measure E) = μ :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk μp ζ.hasFiniteMoment_base)
  have hspeed : ∀ h : ℝ, 0 < h → h * c ≤ 1 →
      (wassersteinEDist 2 μ (exp h (c • ζ))).toReal / h = fieldNorm (c • ζ) := by
    intro h hh hhc
    rcases hc.eq_or_lt with rfl | hcpos
    · have hexp0 : exp h ((0 : ℝ) • ζ) = μ := by
        rw [exp_def, coe_smul, Measure.map_map (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def] using ζ.map_fst
      have hnorm0 : fieldNorm ((0 : ℝ) • ζ) = 0 := by
        rw [fieldNorm_def, coe_smul, integral_map (by fun_prop) (by fun_prop)]; simp
      rw [hexp0, wassersteinEDist_self_of_measurable_edist measurable_edist,
        ENNReal.toReal_zero, zero_div, hnorm0]
    · let t : I := ⟨h * c, mul_nonneg hh.le hc, hhc⟩
      let π : Measure (E × E) := (ζ : Measure (E × E)).map fun p ↦ (p.1, p.1 + p.2)
      let ν : I → ProbabilityMeasure E := fun s ↦
        ⟨π.map fun z ↦ (1 - (s : ℝ)) • z.1 + (s : ℝ) • z.2,
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩
      have hν0 : (ν 0 : Measure E) = μ := by
        change π.map (fun z : E × E ↦ (1 - ((0 : I) : ℝ)) • z.1 + ((0 : I) : ℝ) • z.2) = μ
        dsimp only [π]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def] using ζ.map_fst
      have hν1 : (ν 1 : Measure E) = exp 1 ζ := by
        change π.map (fun z : E × E ↦ (1 - ((1 : I) : ℝ)) • z.1 + ((1 : I) : ℝ) • z.2) = exp 1 ζ
        dsimp only [π]; rw [Measure.map_map (by fun_prop) (by fun_prop), exp_def]
        congr 1; ext p; simp [Function.comp_apply]
      have hopt : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π =
          wassersteinEDist 2 (ν 0 : Measure E) (ν 1 : Measure E) := by
        rw [hν0, hν1]
        exact ((isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top).1 (by simpa [ENNReal.toReal_ofNat] using hζopt)).2
      have hdisp : IsDisplacementInterpolation 2 ν :=
        isDisplacementInterpolation_of_map_smul_add_smul hopt (fun _ ↦ rfl)
      have hfin : wassersteinEDist 2 (ν 0 : Measure E) (ν 1 : Measure E) ≠ ∞ := by
        rw [hν0, hν1, ← coe_expW 1 ζ]
        have hne := WassersteinSpace.wassersteinEDist_ne_top measurable_edist μw (expW 1 ζ)
        rwa [hμw] at hne
      have hW := hdisp.wassersteinEDist_eq one_le_two hfin 0 t
      have hνt : (ν t : Measure E) = exp h (c • ζ) := by
        change π.map (fun z : E × E ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2) = exp h (c • ζ)
        dsimp only [π, t]
        rw [exp_def, coe_smul, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext p; simp only [Function.comp_apply]; module
      rw [hν0, hν1, hνt] at hW
      have hed0t : edist (0 : I) t = ENNReal.ofReal (h * c) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg hh.le hc)]
      have hW1 : (wassersteinEDist 2 μ (exp 1 ζ)).toReal = fieldNorm ζ := by
        have hcost := hζopt.lintegral_edist_rpow_eq measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcost
        have hsq : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π = fieldNorm ζ ^ 2 := by
          dsimp only [π]; rw [integral_map (by fun_prop) (by fun_prop), fieldNorm_sq]
          exact integral_congr_ae (.of_forall fun p ↦ by simp)
        have hlin : ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂π =
            ENNReal.ofReal (fieldNorm ζ ^ 2) := by
          have hi : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
            (integrable_map_measure (by fun_prop) (by fun_prop)).2
              (ζ.integrable_norm_snd_sq.congr (.of_forall fun p ↦ by simp))
          rw [← hsq, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
          exact lintegral_congr fun z ↦ by
            rw [edist_dist, dist_eq_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
        have hWsq := congrArg ENNReal.toReal hcost
        rw [hlin, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow] at hWsq
        exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm.trans
          ((congrArg Real.sqrt hWsq.symm).trans (Real.sqrt_sq (fieldNorm_nonneg ζ)))
      have hc_norm : fieldNorm (c • ζ) = c * fieldNorm ζ := by
        rw [fieldNorm_def, coe_smul, integral_map (by fun_prop) (by fun_prop), show
          (fun p : E × E ↦ ‖(p.1, c • p.2).2‖ ^ 2) = fun p ↦ c ^ 2 * ‖p.2‖ ^ 2 from
            funext fun p ↦ by simp [norm_smul, mul_pow],
          integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, ← fieldNorm_def]
      rw [hW, hed0t, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hh.le hc), hW1, hc_norm]
      field_simp [hh.ne']
  let δ : ℝ := if c ≤ 0 then 1 else 1 / c
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hc0
    · exact one_pos
    · exact one_div_pos.2 (lt_of_not_ge hc0)
  refine ⟨δ, hδ, fun {h} hh0 hhδ ↦ ?_⟩
  have hhp : 0 < h := hh0
  have hhc : h * c ≤ 1 := by
    by_cases hc0 : c ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hhp.le hc0).trans zero_le_one
    · have hlt : h < 1 / c := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hhp] at hhδ; simpa [δ, hc0] using hhδ
      exact (le_div_iff₀ (lt_of_not_ge hc0)).1 hlt.le
  have htri1 : |(wassersteinEDist 2 μ (exp h ξ)).toReal / h -
      (wassersteinEDist 2 μ (exp h (c • ζ))).toReal / h| ≤ fieldDist ξ (c • ζ) := by
    have htri := abs_dist_sub_le (expW h ξ) (expW h (c • ζ)) μw
    have h1 := wassersteinDist_exp_le h ξ (c • ζ)
    rw [WassersteinSpace.dist_def, coe_expW, coe_expW] at h1
    rw [dist_comm (expW h ξ), dist_comm (expW h (c • ζ)),
      WassersteinSpace.dist_def, WassersteinSpace.dist_def, coe_expW, coe_expW, hμw] at htri
    rw [← sub_div, abs_div, abs_of_pos hhp, div_le_iff₀ hhp]
    exact htri.trans (by simpa [abs_of_pos hhp, mul_comm] using h1)
  have htri2 : |fieldNorm (c • ζ) - fieldNorm ξ| ≤ fieldDist ξ (c • ζ) := by
    rw [fieldNorm_eq_fieldDist_zero, fieldNorm_eq_fieldDist_zero, ← dist_eq_fieldDist,
      ← dist_eq_fieldDist, ← dist_eq_fieldDist, abs_sub_comm]
    exact abs_dist_sub_le ξ (c • ζ) (zero μ ξ.hasFiniteMoment_base)
  rw [Real.dist_eq]
  calc
    |(wassersteinEDist 2 μ (exp h ξ)).toReal / h - fieldNorm ξ|
      ≤ |(wassersteinEDist 2 μ (exp h ξ)).toReal / h -
          (wassersteinEDist 2 μ (exp h (c • ζ))).toReal / h| +
          |fieldNorm (c • ζ) - fieldNorm ξ| := by rw [← hspeed h hhp hhc]; exact abs_sub_le _ _ _
    _ ≤ fieldDist ξ (c • ζ) + fieldDist ξ (c • ζ) := add_le_add htri1 htri2
    _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
    _ = ε := add_halves ε

end GeometricTangentCone

end MeasureField

end MeasureFieldsHilbert

end MeasureTheory
