module

public import PaperLib.Analysis.Fourier.PontryaginDuality.DualHaar

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Plancherel Unitary Equivalence and Fourier Inversion on General LCA Groups

Building on the dual Haar measure constructed in
`PaperLib.Analysis.Fourier.PontryaginDuality.DualHaar`, this module establishes the $L^2$
Plancherel unitary equivalence and Fourier inversion for convolution products $u * \widetilde{v}$ on
every locally compact Hausdorff abelian (LCA) additive group `G` equipped with a regular Haar
measure `m`, without second countability or compactness assumptions:

1. **Plancherel linear isometry**: `MeasureTheory.addPlancherelIsometry` extends
   `MeasureTheory.ccToDualLpLM` by density from `C_c(G, ℂ)` to
   `Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m)`.
2. **Fourier–Stieltjes annihilation and surjectivity**:
   `MeasureTheory.eq_zero_ae_of_forall_integral_mul_eq_zero` proves that an integrable function on
   the dual whose Fourier–Stieltjes transform vanishes everywhere is zero almost everywhere,
   yielding `MeasureTheory.addPlancherelIsometry_surjective` and the unitary equivalence
   `MeasureTheory.plancherelEquiv : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m)`.
3. **Parseval and Fourier inversion on `u * ~v`**: `MeasureTheory.inner_addL1FourierTransform_eq`,
   `MeasureTheory.integrable_addL1FourierTransform_addConv_starReflect`, and
   `MeasureTheory.addConv_starReflect_eq_integral_addL1FourierTransform`.

## Main declarations

* `MeasureTheory.ccToDualLpLM`, `MeasureTheory.addPlancherelIsometry`,
  `MeasureTheory.plancherelIsometry_ccToLp`, `MeasureTheory.coeFn_plancherelIsometry_ccToLp`
* `MeasureTheory.eq_zero_ae_of_forall_integral_mul_eq_zero`,
  `MeasureTheory.addPlancherelIsometry_surjective`, `MeasureTheory.plancherelEquiv`,
  `MeasureTheory.inner_addL1FourierTransform_eq`
* `MeasureTheory.integrable_addL1FourierTransform_addConv_starReflect`,
  `MeasureTheory.addConv_starReflect_eq_integral_addL1FourierTransform`
* `MeasureTheory.plancherelEquiv_int_witness`
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory PontryaginDual Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise

namespace MeasureTheory

section Plancherel

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsAddHaarMeasure] [m.Regular]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]

/-- `addL1FourierTransform` on `C_c(G, ℂ)` as a `ℂ`-linear map into `Lp ℂ 2 (dualHaarMeasure m)`.
-/
@[expose]
def ccToDualLpLM : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 (dualHaarMeasure m) where
  toFun φ := (memLp_addL1FourierTransform m φ).toLp (addL1FourierTransform m φ)
  map_add' φ₁ φ₂ := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform m (φ₁ + φ₂)),
      Lp.coeFn_add ((memLp_addL1FourierTransform m φ₁).toLp (addL1FourierTransform m φ₁))
        ((memLp_addL1FourierTransform m φ₂).toLp (addL1FourierTransform m φ₂)),
      MemLp.coeFn_toLp (memLp_addL1FourierTransform m φ₁),
      MemLp.coeFn_toLp (memLp_addL1FourierTransform m φ₂)] with χ h1 h2 h3 h4
    have hf : ∀ (f : C_c(G, ℂ)), Integrable (fun x ↦ f x * star (χ (.ofAdd x) : ℂ)) m :=
      fun f ↦ integrable_mul_star_char (G := Multiplicative G)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) χ
    have hadd : addL1FourierTransform m (⇑(φ₁ + φ₂)) χ =
        addL1FourierTransform m (⇑φ₁) χ + addL1FourierTransform m (⇑φ₂) χ := by
      simp only [addL1FourierTransform_apply]
      rw [show (fun x ↦ (⇑(φ₁ + φ₂)) x * star (χ (.ofAdd x) : ℂ)) =
          fun x ↦ φ₁ x * star (χ (.ofAdd x) : ℂ) + φ₂ x * star (χ (.ofAdd x) : ℂ) from
        funext fun x ↦ by change (φ₁ x + φ₂ x) * _ = _; ring,
        integral_add (hf φ₁) (hf φ₂)]
    rw [h1, hadd, h2, Pi.add_apply, h3, h4]
  map_smul' c φ := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform m (c • φ)),
      Lp.coeFn_smul c ((memLp_addL1FourierTransform m φ).toLp (addL1FourierTransform m φ)),
      MemLp.coeFn_toLp (memLp_addL1FourierTransform m φ)] with χ h1 h2 h3
    have hsmul : addL1FourierTransform m (⇑(c • φ)) χ = c * addL1FourierTransform m (⇑φ) χ := by
      simp only [addL1FourierTransform_apply]
      rw [show (fun x ↦ (⇑(c • φ)) x * star (χ (.ofAdd x) : ℂ)) =
          fun x ↦ c * (φ x * star (χ (.ofAdd x) : ℂ)) from
        funext fun x ↦ by change (c * φ x) * _ = _; ring, integral_const_mul]
    rw [RingHom.id_apply, h1, hsmul, h2, Pi.smul_apply, smul_eq_mul, h3]

@[simp, grind =]
theorem ccToDualLpLM_apply (φ : C_c(G, ℂ)) :
    ccToDualLpLM m φ = (memLp_addL1FourierTransform m φ).toLp (addL1FourierTransform m φ) :=
  rfl

/-- The $L^2$ Plancherel linear isometry `Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m)`. -/
@[expose]
def addPlancherelIsometry : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m) :=
  (ccToDualLpLM m).extendOfIsometry (denseRange_ccToLp m) fun φ ↦ by
    have hsq1 : ‖ccToDualLpLM m φ‖ ^ 2 =
        ∫ χ, ‖addL1FourierTransform m φ χ‖ ^ 2 ∂(dualHaarMeasure m) := by
      have hself : (‖ccToDualLpLM m φ‖ ^ 2 : ℂ) = ⟪ccToDualLpLM m φ, ccToDualLpLM m φ⟫_ℂ := by
        simp [Complex.coe_algebraMap]
      rw [← Complex.ofReal_inj, Complex.ofReal_pow, hself, L2.inner_def]
      have hint : Integrable (fun χ ↦ ‖addL1FourierTransform m φ χ‖ ^ 2) (dualHaarMeasure m) := by
        simpa [← memLp_one_iff_integrable] using
          (memLp_addL1FourierTransform m φ).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      change _ = Complex.ofRealCLM _
      rw [← Complex.ofRealCLM.integral_comp_comm hint]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform m φ)] with χ hχ
      change inner ℂ (ccToDualLpLM m φ χ) (ccToDualLpLM m φ χ) = _
      rw [ccToDualLpLM_apply, hχ, inner_self_eq_norm_sq_to_K]; simp
    have hsq : ‖ccToDualLpLM m φ‖ ^ 2 = ‖ccToLpLM m φ‖ ^ 2 := by
      rw [hsq1, norm_addL1FourierTransform_sq_eq m φ]; rfl
    nlinarith [norm_nonneg (ccToDualLpLM m φ), norm_nonneg (ccToLpLM m φ)]

/-- Action of `addPlancherelIsometry m` on compactly supported continuous functions. -/
@[simp, grind =]
theorem plancherelIsometry_ccToLp (φ : C_c(G, ℂ)) :
    addPlancherelIsometry m (ccToLp m φ) =
      (memLp_addL1FourierTransform m φ).toLp (addL1FourierTransform m φ) := by
  change addPlancherelIsometry m (ccToLpLM m φ) = ccToDualLpLM m φ
  exact LinearMap.extendOfIsometry_eq _ _ _ φ

/-- Almost-everywhere representative of `addPlancherelIsometry m (ccToLp m φ)`. -/
theorem coeFn_plancherelIsometry_ccToLp (φ : C_c(G, ℂ)) :
    ⇑(addPlancherelIsometry m (ccToLp m φ)) =ᵐ[dualHaarMeasure m] addL1FourierTransform m φ :=
  (plancherelIsometry_ccToLp m φ).symm ▸ MemLp.coeFn_toLp _

private lemma ae_eq_zero_of_withDensity_eq
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {a b : X → ℝ}
    (ha_meas : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hdisj : ∀ x, 0 < a x → b x = 0)
    (heq : ν.withDensity (fun x ↦ ENNReal.ofReal (a x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (b x))) :
    a =ᵐ[ν] 0 := by
  let S : Set X := {x | 0 < a x}
  have hS_meas : MeasurableSet S := ha_meas measurableSet_Ioi
  have hzero : ∫⁻ x in S, ENNReal.ofReal (a x) ∂ν = 0 := by
    have h0 : Set.EqOn (fun x ↦ ENNReal.ofReal (b x)) (fun _ ↦ 0) S := fun x hx ↦ by
      simp [hdisj x hx]
    rw [← withDensity_apply _ hS_meas, heq, withDensity_apply _ hS_meas,
      setLIntegral_congr_fun hS_meas h0, lintegral_zero]
  change (∫⁻ x in S, (ENNReal.ofReal ∘ a) x ∂ν) = 0 at hzero
  rw [setLIntegral_eq_zero_iff hS_meas (ENNReal.continuous_ofReal.measurable.comp ha_meas)] at hzero
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  have hpos : 0 < a x := lt_of_le_of_ne (ha0 x) (Ne.symm hx)
  exact fun hmem ↦ (ENNReal.ofReal_pos.mpr hpos).ne' (hmem hpos)

section
variable (G)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- If an integrable function `k : PontryaginDual (Multiplicative G) → ℂ` has vanishing
Fourier–Stieltjes integrals against every evaluation character, then `k = 0` almost everywhere. -/
theorem eq_zero_ae_of_forall_integral_mul_eq_zero
    {ν : Measure (PontryaginDual (Multiplicative G))} [ν.InnerRegularCompactLTTop]
    {k : PontryaginDual (Multiplicative G) → ℂ} (hk : Integrable k ν)
    (h : ∀ x : G, ∫ χ, (χ (.ofAdd x) : ℂ) * k χ ∂ν = 0) :
    k =ᵐ[ν] 0 := by
  let k₀ := hk.aestronglyMeasurable.mk k
  have hk₀_ae : k =ᵐ[ν] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hk₀_m : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hk₀_int : Integrable k₀ ν := hk.congr hk₀_ae
  let k₁ : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ max (k₀ χ).re 0
  let k₂ : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ max (-(k₀ χ).re) 0
  let k₃ : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ max (k₀ χ).im 0
  let k₄ : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ max (-(k₀ χ).im) 0
  have hint : Integrable k₁ ν ∧ Integrable k₂ ν ∧ Integrable k₃ ν ∧ Integrable k₄ ν :=
    ⟨(Complex.reCLM.integrable_comp hk₀_int).pos_part,
     (Complex.reCLM.integrable_comp hk₀_int).neg.pos_part,
     (Complex.imCLM.integrable_comp hk₀_int).pos_part,
     (Complex.imCLM.integrable_comp hk₀_int).neg.pos_part⟩
  have mkIR : ∀ {f : PontryaginDual (Multiplicative G) → ℝ}, Measurable f → Integrable f ν →
      (∀ χ, 0 ≤ f χ) →
      IsFiniteMeasure (ν.withDensity (fun χ ↦ ENNReal.ofReal (f χ))) ∧
        (ν.withDensity (fun χ ↦ ENNReal.ofReal (f χ))).InnerRegular := by
    intro f hfm hf hf0
    have hU_fin : ∀ n : ℕ, ν {x | (1 : ℝ) / ((n : ℝ) + 1) < f x} < ∞ := fun n ↦ by
      have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ν {x | (1 : ℝ) / ((n : ℝ) + 1) < f x} ≤
          ∫⁻ x, ‖f x‖ₑ ∂ν := calc
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ν {x | (1 : ℝ) / ((n : ℝ) + 1) < f x}
            = ∫⁻ _ in {x | (1 : ℝ) / ((n : ℝ) + 1) < f x},
                ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x | (1 : ℝ) / ((n : ℝ) + 1) < f x}, ‖f x‖ₑ ∂ν :=
            setLIntegral_mono' (hfm measurableSet_Ioi) fun x hx ↦ by
              rw [Real.eNorm_of_nonneg (hf0 x)]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
        _ ≤ ∫⁻ x, ‖f x‖ₑ ∂ν := setLIntegral_le_lintegral _ _
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      calc ν {x | (1 : ℝ) / ((n : ℝ) + 1) < f x}
          ≤ (ENNReal.ofReal (1 / ((n : ℝ) + 1)))⁻¹ * ∫⁻ x, ‖f x‖ₑ ∂ν := by
            rw [← ENNReal.mul_le_iff_le_inv hpos.ne' ENNReal.ofReal_ne_top]; exact h1
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hf.2
    have hρ_le : ∀ n : ℕ, (ν.withDensity (fun χ ↦ ENNReal.ofReal (f χ)))
        {x | (1 : ℝ) / ((n : ℝ) + 1) < f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν := fun n ↦ by
      change (ν.withDensity (fun χ ↦ ENNReal.ofReal (f χ))) (f ⁻¹' Set.Ioi _) ≤ _
      rw [withDensity_apply _ (hfm measurableSet_Ioi)]
      exact (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ by
        rw [Real.eNorm_of_nonneg (hf0 x)])
    exact innerRegular_withDensity_of_level_fin hfm hf0 hU_fin hf.2 hρ_le
  have hk₁m : Measurable k₁ := (Complex.continuous_re.measurable.comp hk₀_m).max measurable_const
  have hk₂m : Measurable k₂ :=
    (Complex.continuous_re.measurable.comp hk₀_m).neg.max measurable_const
  have hk₃m : Measurable k₃ := (Complex.continuous_im.measurable.comp hk₀_m).max measurable_const
  have hk₄m : Measurable k₄ :=
    (Complex.continuous_im.measurable.comp hk₀_m).neg.max measurable_const
  have h1 := mkIR hk₁m hint.1 (fun _ ↦ le_max_right _ _)
  have h2 := mkIR hk₂m hint.2.1 (fun _ ↦ le_max_right _ _)
  have h3 := mkIR hk₃m hint.2.2.1 (fun _ ↦ le_max_right _ _)
  have h4 := mkIR hk₄m hint.2.2.2 (fun _ ↦ le_max_right _ _)
  let ρ₁ : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨ν.withDensity (fun χ ↦ ENNReal.ofReal (k₁ χ)), h1.1⟩
  let ρ₂ : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨ν.withDensity (fun χ ↦ ENNReal.ofReal (k₂ χ)), h2.1⟩
  let ρ₃ : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨ν.withDensity (fun χ ↦ ENNReal.ofReal (k₃ χ)), h3.1⟩
  let ρ₄ : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨ν.withDensity (fun χ ↦ ENNReal.ofReal (k₄ χ)), h4.1⟩
  have htr : ∀ (f : PontryaginDual (Multiplicative G) → ℝ) (hf : Integrable f ν)
      (hf0 : ∀ χ, 0 ≤ f χ) (x : G),
      ∫ χ, (χ (.ofAdd x) : ℂ) ∂(ν.withDensity (fun χ ↦ ENNReal.ofReal (f χ))) =
        ∫ χ, (χ (.ofAdd x) : ℂ) * (f χ : ℂ) ∂ν := fun f hf hf0 x ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf0 χ), Complex.real_smul, mul_comm]
  have hmul_int : ∀ (f : PontryaginDual (Multiplicative G) → ℝ), Integrable f ν → ∀ x : G,
      Integrable (fun χ ↦ (χ (.ofAdd x) : ℂ) * (f χ : ℂ)) ν := fun f hf x ↦ by
    have hfC : Integrable (fun χ ↦ (f χ : ℂ)) ν := Complex.ofRealCLM.integrable_comp hf
    have hasm : AEStronglyMeasurable (fun χ ↦ (χ (.ofAdd x) : ℂ) * (f χ : ℂ)) ν := by
      simpa only [smul_eq_mul, mul_comm] using
        (Integrable.aefinStronglyMeasurable hfC).aestronglyMeasurable_smul
          (TauCeti.PontryaginDual.continuous_coe_eval_const (.ofAdd x))
    exact hf.norm.mono' hasm (.of_forall fun χ ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real])
  have hcomb : ∀ x : G,
      (ρ₁.pontryaginMeasureTransform x - ρ₂.pontryaginMeasureTransform x) +
        Complex.I * (ρ₃.pontryaginMeasureTransform x - ρ₄.pontryaginMeasureTransform x) = 0 := by
    intro x
    rw [FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply]
    dsimp [ρ₁, ρ₂, ρ₃, ρ₄]
    rw [htr k₁ hint.1 (fun _ ↦ le_max_right _ _) x,
      htr k₂ hint.2.1 (fun _ ↦ le_max_right _ _) x,
      htr k₃ hint.2.2.1 (fun _ ↦ le_max_right _ _) x,
      htr k₄ hint.2.2.2 (fun _ ↦ le_max_right _ _) x]
    have h12i := hmul_int k₁ hint.1 x; have h22i := hmul_int k₂ hint.2.1 x
    have h32i := hmul_int k₃ hint.2.2.1 x; have h42i := hmul_int k₄ hint.2.2.2 x
    have hsub12 :
        (∫ χ, (χ (.ofAdd x) : ℂ) * (k₁ χ : ℂ) ∂ν) -
          (∫ χ, (χ (.ofAdd x) : ℂ) * (k₂ χ : ℂ) ∂ν) =
          ∫ χ, ((χ (.ofAdd x) : ℂ) * (k₁ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₂ χ : ℂ)) ∂ν :=
      (integral_sub h12i h22i).symm
    have hsub34 :
        (∫ χ, (χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) ∂ν) -
          (∫ χ, (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ) ∂ν) =
          ∫ χ, ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ)) ∂ν :=
      (integral_sub h32i h42i).symm
    have hcmul :
        Complex.I * ∫ χ, ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ)) ∂ν =
          ∫ χ, Complex.I *
            ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ)) ∂ν :=
      (integral_const_mul Complex.I _).symm
    have hadd12 :
        (∫ χ, ((χ (.ofAdd x) : ℂ) * (k₁ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₂ χ : ℂ)) ∂ν) +
          (∫ χ, Complex.I *
            ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ)) ∂ν) =
          ∫ χ, (((χ (.ofAdd x) : ℂ) * (k₁ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₂ χ : ℂ)) +
            Complex.I *
              ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ))) ∂ν :=
      (integral_add (h12i.sub h22i) ((h32i.sub h42i).const_mul Complex.I)).symm
    rw [hsub12, hsub34, hcmul, hadd12]
    have hae_x : (fun χ ↦ ((χ (.ofAdd x) : ℂ) * (k₁ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₂ χ : ℂ)) +
        Complex.I * ((χ (.ofAdd x) : ℂ) * (k₃ χ : ℂ) - (χ (.ofAdd x) : ℂ) * (k₄ χ : ℂ))) =ᵐ[ν]
        fun χ ↦ (χ (.ofAdd x) : ℂ) * k χ := by
      filter_upwards [hk₀_ae] with χ hχ
      have hre : (k₁ χ - k₂ χ : ℝ) = (k₀ χ).re := max_zero_sub_max_neg_zero_eq_self _
      have him : (k₃ χ - k₄ χ : ℝ) = (k₀ χ).im := max_zero_sub_max_neg_zero_eq_self _
      have hdecomp : (k₀ χ : ℂ) =
          ((k₁ χ - k₂ χ : ℝ) : ℂ) + Complex.I * ((k₃ χ - k₄ χ : ℝ) : ℂ) := by
        rw [hre, him, mul_comm Complex.I]; exact (Complex.re_add_im (k₀ χ)).symm
      rw [hχ, hdecomp]; push_cast; ring
    rw [integral_congr_ae hae_x]
    exact h x
  have hconj : ∀ (ρ : FiniteMeasure (PontryaginDual (Multiplicative G))) (x : G),
      (starRingEnd ℂ) (ρ.pontryaginMeasureTransform (-x)) = ρ.pontryaginMeasureTransform x := by
    intro ρ x
    rw [FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply, ← integral_conj]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    change (starRingEnd ℂ) (χ (.ofAdd (-x)) : ℂ) = (χ (.ofAdd x) : ℂ)
    rw [ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  have h12 : ρ₁ = ρ₂ := by
    refine FiniteMeasure.pontryaginMeasureTransform_injOn_innerRegular h1.2 h2.2
      (funext fun x ↦ ?_)
    have hp := hcomb x
    have hm := congrArg (starRingEnd ℂ) (hcomb (-x))
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_zero,
      Complex.conj_I, hconj] at hm
    have hadd : 2 * (ρ₁.pontryaginMeasureTransform x - ρ₂.pontryaginMeasureTransform x) = 0 := by
      linear_combination hp + hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hadd).resolve_left two_ne_zero)
  have h34 : ρ₃ = ρ₄ := by
    refine FiniteMeasure.pontryaginMeasureTransform_injOn_innerRegular h3.2 h4.2
      (funext fun x ↦ ?_)
    have hp := hcomb x
    have hm := congrArg (starRingEnd ℂ) (hcomb (-x))
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_zero,
      Complex.conj_I, hconj] at hm
    have hsub : 2 * Complex.I *
        (ρ₃.pontryaginMeasureTransform x - ρ₄.pontryaginMeasureTransform x) = 0 := by
      linear_combination hp - hm
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hm12 : ρ₁.toMeasure = ρ₂.toMeasure := congrArg FiniteMeasure.toMeasure h12
  have hm34 : ρ₃.toMeasure = ρ₄.toMeasure := congrArg FiniteMeasure.toMeasure h34
  have hk₁0 := ae_eq_zero_of_withDensity_eq hk₁m (fun _ ↦ le_max_right _ _)
    (fun χ hχ ↦ by
      dsimp [k₁, k₂] at hχ ⊢; rcases le_total (k₀ χ).re 0 with hr | hr <;> simp_all) hm12
  have hk₂0 := ae_eq_zero_of_withDensity_eq hk₂m (fun _ ↦ le_max_right _ _)
    (fun χ hχ ↦ by
      dsimp [k₁, k₂] at hχ ⊢; rcases le_total (k₀ χ).re 0 with hr | hr <;> simp_all) hm12.symm
  have hk₃0 := ae_eq_zero_of_withDensity_eq hk₃m (fun _ ↦ le_max_right _ _)
    (fun χ hχ ↦ by
      dsimp [k₃, k₄] at hχ ⊢; rcases le_total (k₀ χ).im 0 with hi | hi <;> simp_all) hm34
  have hk₄0 := ae_eq_zero_of_withDensity_eq hk₄m (fun _ ↦ le_max_right _ _)
    (fun χ hχ ↦ by
      dsimp [k₃, k₄] at hχ ⊢; rcases le_total (k₀ χ).im 0 with hi | hi <;> simp_all) hm34.symm
  filter_upwards [hk₀_ae, hk₁0, hk₂0, hk₃0, hk₄0] with χ hχ h1' h2' h3' h4'
  have h1'' : k₁ χ = 0 := h1'
  have h2'' : k₂ χ = 0 := h2'
  have h3'' : k₃ χ = 0 := h3'
  have h4'' : k₄ χ = 0 := h4'
  have hre : (k₀ χ).re = 0 := by
    rw [← max_zero_sub_max_neg_zero_eq_self (k₀ χ).re]; exact sub_eq_zero.mpr (h1''.trans h2''.symm)
  have him : (k₀ χ).im = 0 := by
    rw [← max_zero_sub_max_neg_zero_eq_self (k₀ χ).im]; exact sub_eq_zero.mpr (h3''.trans h4''.symm)
  rw [hχ]; exact Complex.ext hre him

end

/-- Surjectivity of `addPlancherelIsometry m`. -/
theorem addPlancherelIsometry_surjective : Function.Surjective (addPlancherelIsometry m) := by
  let K : Submodule ℂ (Lp ℂ 2 (dualHaarMeasure m)) :=
    LinearMap.range (addPlancherelIsometry m).toLinearMap
  have hclosed : IsClosed (K : Set (Lp ℂ 2 (dualHaarMeasure m))) :=
    (addPlancherelIsometry m).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hclosed.completeSpace_coe
  suffices hbot : Kᗮ = ⊥ by
    intro y; exact ((Submodule.orthogonal_eq_bot_iff.mp hbot).symm ▸ trivial : y ∈ K)
  rw [Submodule.eq_bot_iff]
  intro h hh
  have horth : ∀ φ : C_c(G, ℂ), ∀ x : G,
      ∫ χ, (χ (.ofAdd x) : ℂ) * (star (addL1FourierTransform m φ χ) * h χ) ∂(dualHaarMeasure m) =
        0 := by
    intro φ x
    let φx : C_c(G, ℂ) :=
      { toFun := fun y ↦ φ (y - x)
        continuous_toFun := φ.continuous.comp (continuous_id.sub continuous_const)
        hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x) }
    have h0 : ⟪addPlancherelIsometry m (ccToLp m φx), h⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ h).mp hh _ ⟨ccToLp m φx, rfl⟩
    rw [L2.inner_def] at h0; rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_plancherelIsometry_ccToLp m φx] with χ hχ
    rw [RCLike.inner_apply, hχ]
    change (χ (.ofAdd x) : ℂ) * (star (addL1FourierTransform m φ χ) * h χ) =
      h χ * (starRingEnd ℂ) (addL1FourierTransform m (fun y ↦ φ (y - x)) χ)
    rw [addL1FourierTransform_translate_neg m φ x χ, _root_.map_mul, ← RCLike.star_def,
      star_star, RCLike.star_def]
    ring
  have hprod_zero : ∀ φ : C_c(G, ℂ),
      (fun χ ↦ star (addL1FourierTransform m φ χ) * h χ) =ᵐ[dualHaarMeasure m] 0 := by
    intro φ
    have hint : Integrable (fun χ ↦ star (addL1FourierTransform m φ χ) * h χ)
        (dualHaarMeasure m) := by
      refine (L2.integrable_inner (addPlancherelIsometry m (ccToLp m φ)) h).congr ?_
      filter_upwards [coeFn_plancherelIsometry_ccToLp m φ] with χ hχ
      rw [RCLike.inner_apply, hχ, RCLike.star_def, mul_comm]
    exact eq_zero_ae_of_forall_integral_mul_eq_zero G hint (horth φ)
  let h₀ := (Lp.aestronglyMeasurable h).mk (⇑h)
  have hh_ae : (⇑h : PontryaginDual (Multiplicative G) → ℂ) =ᵐ[dualHaarMeasure m] h₀ :=
    (Lp.aestronglyMeasurable h).ae_eq_mk
  have hh₀_m : Measurable h₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hh₀_mem : MemLp h₀ 2 (dualHaarMeasure m) := (Lp.memLp h).ae_eq hh_ae
  let E : ℕ → Set (PontryaginDual (Multiplicative G)) :=
    fun n ↦ {χ | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖h₀ χ‖}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (continuous_norm.measurable.comp hh₀_m) measurableSet_Ici
  have hE_fin : ∀ n, (dualHaarMeasure m) (E n) < ∞ := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have h1 : ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) * (dualHaarMeasure m) (E n) ≤
        ∫⁻ χ, ‖h₀ χ‖ₑ ^ (2 : ℝ) ∂(dualHaarMeasure m) := calc
      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) * (dualHaarMeasure m) (E n)
          = ∫⁻ _ in E n, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) ∂(dualHaarMeasure m) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ χ in E n, ‖h₀ χ‖ₑ ^ (2 : ℝ) ∂(dualHaarMeasure m) :=
          setLIntegral_mono' (hE_meas n) fun χ hx ↦ by
            rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hx 2)
      _ ≤ ∫⁻ χ, ‖h₀ χ‖ₑ ^ (2 : ℝ) ∂(dualHaarMeasure m) := setLIntegral_le_lintegral _ _
    have hlt : ∫⁻ χ, ‖h₀ χ‖ₑ ^ (2 : ℝ) ∂(dualHaarMeasure m) < ∞ := by
      have h_eq := hh₀_mem.eLpNorm_lt_top
      rwa [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh₀_mem.aestronglyMeasurable] at h_eq
    calc (dualHaarMeasure m) (E n)
        ≤ (ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2))⁻¹ *
            ∫⁻ χ, ‖h₀ χ‖ₑ ^ (2 : ℝ) ∂(dualHaarMeasure m) := by
          rw [← ENNReal.mul_le_iff_le_inv hpos.ne' ENNReal.ofReal_ne_top]; exact h1
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hlt
  have hE_zero : ∀ n, (dualHaarMeasure m) (E n) = 0 := fun n ↦ by
    rw [(hE_meas n).measure_eq_iSup_isCompact_of_ne_top (hE_fin n).ne]
    refine le_antisymm (iSup₂_le fun K hKE ↦ iSup_le fun hK ↦ ?_) bot_le
    obtain ⟨k, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos m hK
    have hall : ∀ᵐ χ ∂(dualHaarMeasure m), ∀ i : Fin k,
        star (addL1FourierTransform m (g i) χ) * h₀ χ = 0 := by
      rw [ae_all_iff]
      intro i; filter_upwards [hprod_zero (g i), hh_ae] with χ hχ1 hχ2; simpa [hχ2] using hχ1
    have hK_null : ∀ᵐ χ ∂(dualHaarMeasure m), χ ∉ K := hall.mono fun χ hχ hχK ↦ by
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hg χ hχK).ne'
      have hft : addL1FourierTransform m (⇑(g i)) χ ≠ 0 := fun h0 ↦
        hi (by rw [h0, norm_zero, sq, mul_zero])
      have h0 : h₀ χ = 0 := (mul_eq_zero.mp (hχ i)).resolve_left (star_ne_zero.mpr hft)
      have hge : (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 := by simpa [E, h0] using hKE hχK
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hK_eq : {a | ¬a ∉ K} = K := Set.ext fun _ ↦ not_not
    exact hK_eq ▸ (ae_iff.mp hK_null).le
  apply Lp.ext
  filter_upwards [hh_ae, Lp.coeFn_zero ℂ 2 (dualHaarMeasure m),
    ae_iff.mpr (show (dualHaarMeasure m) {χ | ¬ h₀ χ = 0} = 0 from
      measure_mono_null (fun χ hχ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hχ)
        exact Set.mem_iUnion.mpr ⟨n, hn.le⟩) (measure_iUnion_null hE_zero))] with χ h1 h2 h3
  rw [h1, h3, h2]; rfl

/-- **Plancherel unitary equivalence**: for every LCA Hausdorff additive group `G` with regular
Haar measure `m`, the Fourier transform extends to a `ℂ`-linear isometric equivalence
`Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m)`. -/
@[expose]
def plancherelEquiv : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (dualHaarMeasure m) :=
  LinearIsometryEquiv.ofSurjective (addPlancherelIsometry m) (addPlancherelIsometry_surjective m)

/-- Action of `plancherelEquiv m` on compactly supported continuous functions. -/
@[simp, grind =]
theorem plancherelEquiv_ccToLp (φ : C_c(G, ℂ)) :
    plancherelEquiv m (ccToLp m φ) =
      (memLp_addL1FourierTransform m φ).toLp (addL1FourierTransform m φ) :=
  plancherelIsometry_ccToLp m φ

/-- **Parseval inner-product identity** on `C_c(G, ℂ)`. -/
theorem inner_addL1FourierTransform_eq (u v : C_c(G, ℂ)) :
    ⟪ccToLp m u, ccToLp m v⟫_ℂ =
      ∫ χ, star (addL1FourierTransform m u χ) * addL1FourierTransform m v χ ∂
        (dualHaarMeasure m) := by
  rw [← (plancherelEquiv m).inner_map_map (ccToLp m u) (ccToLp m v), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform m u),
    MemLp.coeFn_toLp (memLp_addL1FourierTransform m v)] with χ hχ1 hχ2
  rw [plancherelEquiv_ccToLp, plancherelEquiv_ccToLp, hχ1, hχ2, RCLike.inner_apply,
    RCLike.star_def, mul_comm]

/-! ### Fourier Inversion on `u * ~v` -/

/-- The Fourier transform of `u * ~v` (`addConv m u (starReflect v)`) is integrable with respect to
`dualHaarMeasure m` for any `u v : C_c(G, ℂ)`. -/
theorem integrable_addL1FourierTransform_addConv_starReflect (u v : C_c(G, ℂ)) :
    Integrable (addL1FourierTransform m (addConv m u (starReflect v))) (dualHaarMeasure m) := by
  have heq : addL1FourierTransform m (addConv m u (starReflect v)) =
      fun χ ↦ addL1FourierTransform m u χ * star (addL1FourierTransform m v χ) := by
    ext χ
    change addL1FourierTransform m (addConv m u (starReflectCC v)) χ = _
    rw [addL1FourierTransform_addConv m u (starReflectCC v) χ]
    change addL1FourierTransform m u χ * addL1FourierTransform m (starReflect v) χ = _
    rw [addL1FourierTransform_starReflect m v χ]
  rw [heq]
  refine (L2.integrable_inner (plancherelEquiv m (ccToLp m v))
    (plancherelEquiv m (ccToLp m u))).congr ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform m u),
    MemLp.coeFn_toLp (memLp_addL1FourierTransform m v)] with χ hχ1 hχ2
  rw [plancherelEquiv_ccToLp, plancherelEquiv_ccToLp, RCLike.inner_apply, hχ1, hχ2,
    RCLike.star_def]

/-- **Fourier Inversion Theorem** on `u * ~v`: for any `u v : C_c(G, ℂ)` and `x : G`,
`(u * ~v)(x) = ∫ χ, addL1FourierTransform m (u * ~v) χ * (χ (.ofAdd x) : ℂ) ∂(dualHaarMeasure m)`.
-/
theorem addConv_starReflect_eq_integral_addL1FourierTransform (u v : C_c(G, ℂ)) (x : G) :
    addConv m u (starReflect v) x =
      ∫ χ, addL1FourierTransform m (addConv m u (starReflect v)) χ *
        (χ (.ofAdd x) : ℂ) ∂(dualHaarMeasure m) := by
  let vx : C_c(G, ℂ) :=
    { toFun := fun y ↦ v (y - x)
      continuous_toFun := v.continuous.comp (continuous_id.sub continuous_const)
      hasCompactSupport' := v.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x) }
  have hvx : ccToLp m vx = m.translateLp 2 (-x) (ccToLp m v) := Lp.ext <| by
    filter_upwards [coeFn_ccToLp m vx, m.coeFn_translateLp (-x) (ccToLp m v),
      (measurePreserving_add_right m (-x)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_ccToLp m v)] with y hy1 hy2 hy3
    have htr : (m.translateLp 2 (-x) (ccToLp m v)) y = v (y - x) := by
      simpa [Function.comp_apply, sub_eq_add_neg] using hy2.trans hy3
    rw [htr]; exact hy1
  rw [addConv_starReflect_eq_inner_translateLp m u v x, ← hvx,
    inner_addL1FourierTransform_eq m vx u]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  change star (addL1FourierTransform m (fun y ↦ v (y - x)) χ) * addL1FourierTransform m u χ =
    addL1FourierTransform m (addConv m u (starReflectCC v)) χ * (χ (.ofAdd x) : ℂ)
  rw [addL1FourierTransform_translate_neg m v x χ, star_mul', star_star,
    addL1FourierTransform_addConv m u (starReflectCC v) χ]
  change (χ (.ofAdd x) : ℂ) * star (addL1FourierTransform m v χ) * addL1FourierTransform m u χ =
    (addL1FourierTransform m u χ * addL1FourierTransform m (starReflect v) χ) * (χ (.ofAdd x) : ℂ)
  rw [addL1FourierTransform_starReflect m v χ]
  ring

end Plancherel

/-! ### Nontrivial Witness -/

section Witnesses

/-- Nontrivial witness for `plancherelEquiv` and `dualHaarMeasure` on `ℤ` with Haar measure:
the indicator of `{0}` maps to a nonzero $L^2(\widehat{\mathbb{Z}}, \nu_{\widehat{\mathbb{Z}}})$
element. -/
theorem plancherelEquiv_int_witness :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩
    (dualHaarMeasure (Measure.addHaar : Measure ℤ)).IsHaarMeasure ∧
      (dualHaarMeasure (Measure.addHaar : Measure ℤ)).Regular ∧
      ∃ u : C_c(ℤ, ℂ),
        0 < ‖plancherelEquiv (Measure.addHaar : Measure ℤ) (ccToLp Measure.addHaar u)‖ := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩
  let u : C_c(ℤ, ℂ) :=
    { toFun := fun n ↦ if n = 0 then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      hasCompactSupport' := HasCompactSupport.intro (isCompact_singleton (x := (0 : ℤ)))
        fun n hn ↦ by simp [Set.mem_singleton_iff.not.mp hn] }
  refine ⟨inferInstance, inferInstance, u, ?_⟩
  rw [(plancherelEquiv (Measure.addHaar : Measure ℤ)).norm_map]
  rw [norm_pos_iff]
  intro h0
  have h1 : (Measure.addHaar : Measure ℤ) {0} = 0 := by
    have hae : ∀ᵐ n : ℤ ∂Measure.addHaar, u n = 0 := by
      filter_upwards [coeFn_ccToLp (Measure.addHaar : Measure ℤ) u,
        Lp.coeFn_zero ℂ 2 (Measure.addHaar : Measure ℤ)] with n hn1 hn2
      rw [← hn1, h0, hn2, Pi.zero_apply]
    rw [ae_iff] at hae
    refine measure_mono_null (fun n hn ↦ ?_) hae
    rw [Set.mem_singleton_iff.mp hn]
    change u 0 ≠ 0
    simp [u]
  exact ((isOpen_discrete {0}).measure_pos (Measure.addHaar : Measure ℤ)
    (Set.singleton_nonempty 0)).ne' h1

end Witnesses

end MeasureTheory

end
