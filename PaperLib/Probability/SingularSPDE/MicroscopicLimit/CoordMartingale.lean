module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PathInterp
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Canonical Coordinate Filtrations, Trig-Cylinder Martingale Criteria, and Weak-Limit Transfer

Provides three foundational tools for passing lattice martingale problems to continuous-path
subsequential limits on $C([0, T], C(\mathbb{R}))$ and $C((0, T], C(\mathbb{R}))$:

1. Canonical coordinate filtrations `coordNearFiltration` and `coordPosFiltration` and their
   measurability/adaptedness properties.
2. `isAeMartingaleOn_coordNearFiltration_of_trig` and `isAeMartingaleOn_coordPosFiltration_of_trig`:
   Fourier/$\pi$-$\lambda$ criteria showing that a process is an `IsAeMartingaleOn` if its
   increments have mean $0$ and are orthogonal to trig-cylinder functionals
   $\cos(\sum \xi_q f(r_q, x_q))$ and $\sin(\sum \xi_q f(r_q, x_q))$ for $r_q \le s$.
3. Uniform-$L^p$ weak-convergence integral and Fatou transfer lemmas under
   `Tendsto μk atTop (𝓝 ν)`,
   together with continuity of `sheLinearMartingale`, `sheQuadMartingale`,
   `shePosLinearMartingale`, and `shePosQuadMartingale`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section CanonicalFiltrations

/-- Canonical coordinate filtration on $C([0, T], C(\mathbb{R}))$. -/
noncomputable def coordNearFiltration (T : ℝ) :
    Filtration ℝ (inferInstance : MeasurableSpace C(Icc (0 : ℝ) T, C(ℝ, ℝ))) where
  seq t := ⨆ (s : Icc (0 : ℝ) T) (_ : s.1 ≤ t) (x : ℝ),
    MeasurableSpace.comap (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s x) inferInstance
  mono' _ _ hst := iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun x ↦
    le_iSup_of_le s (le_iSup_of_le (hs.trans hst) (le_iSup_of_le x le_rfl))
  le' _ := iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun x ↦
    (((continuous_eval_const x).comp (continuous_eval_const s)).measurable).comap_le

lemma coordNearFiltration_eval_measurable {T : ℝ} (s : Icc (0 : ℝ) T) (x : ℝ) :
    Measurable[coordNearFiltration T s.1]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s x) :=
  measurable_iff_comap_le.mpr
    (le_iSup_of_le s (le_iSup_of_le le_rfl (le_iSup_of_le x le_rfl)))

lemma coordNearFiltration_adapted {T : ℝ} :
    ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ,
        Measurable[(coordNearFiltration T) t.1] Y ∧
          (fun f ↦ f t x) = Y := fun t x ↦
  ⟨fun f ↦ f t x, coordNearFiltration_eval_measurable t x, rfl⟩

/-- Canonical coordinate filtration on $C((0, T], C(\mathbb{R}))$. -/
noncomputable def coordPosFiltration (T : ℝ) :
    Filtration ℝ (inferInstance : MeasurableSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) where
  seq t := ⨆ (s : Ioc (0 : ℝ) T) (_ : s.1 ≤ t) (x : ℝ),
    MeasurableSpace.comap (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s x) inferInstance
  mono' _ _ hst := iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun x ↦
    le_iSup_of_le s (le_iSup_of_le (hs.trans hst) (le_iSup_of_le x le_rfl))
  le' _ := iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun x ↦
    (((continuous_eval_const x).comp (continuous_eval_const s)).measurable).comap_le

lemma coordPosFiltration_eval_measurable {T : ℝ} (s : Ioc (0 : ℝ) T) (x : ℝ) :
    Measurable[coordPosFiltration T s.1]
      (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s x) :=
  measurable_iff_comap_le.mpr
    (le_iSup_of_le s (le_iSup_of_le le_rfl (le_iSup_of_le x le_rfl)))

lemma coordPosFiltration_adapted {T : ℝ} :
    ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ,
        Measurable[(coordPosFiltration T) t.1] Y ∧
          (fun f ↦ f t x) = Y := fun t x ↦
  ⟨fun f ↦ f t x, coordPosFiltration_eval_measurable t x, rfl⟩

end CanonicalFiltrations

section TrigCylinderMartingale

private lemma integrable_posPart_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) : Integrable (fun om ↦ max (g om) 0) μ :=
  hg.sup (integrable_zero _ _ μ)

private lemma integrable_negPart_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) : Integrable (fun om ↦ max (-g om) 0) μ :=
  hg.neg.sup (integrable_zero _ _ μ)

private lemma withDensity_posPart_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) :
    (μ.withDensity (fun om ↦ ENNReal.ofReal (max (g om) 0))) univ ≠ ⊤ := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hfin := (integrable_posPart_of_integrable hg).hasFiniteIntegral
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] at hfin
  have hle : (∫⁻ om, ENNReal.ofReal (max (g om) 0) ∂μ) ≤
      ∫⁻ om, ENNReal.ofReal |max (g om) 0| ∂μ :=
    lintegral_mono fun om ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (hle.trans_lt hfin).ne

private lemma integral_withDensity_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (hh_m : Measurable h) (hh_nn : ∀ om, 0 ≤ h om)
    (hh_int : Integrable h μ) {ψ : Ω → ℝ} (hψ_m : Measurable ψ) {C : ℝ}
    (hψ_bd : ∀ om, |ψ om| ≤ C) :
    ∫ om, ψ om ∂(μ.withDensity (fun om ↦ ENNReal.ofReal (h om))) =
      ∫ om, ψ om * h om ∂μ := by
  have hm_dens : Measurable (fun om ↦ ENNReal.ofReal (h om)) :=
    ENNReal.measurable_ofReal.comp hh_m
  have hlt : ∀ᵐ om ∂μ, ENNReal.ofReal (h om) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have _ : Integrable (fun om ↦ (ENNReal.ofReal (h om)).toReal • ψ om) μ := by
    have heq : (fun om ↦ (ENNReal.ofReal (h om)).toReal • ψ om) = fun om ↦ ψ om * h om := by
      ext om; rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn om), mul_comm]
    rw [heq]
    exact hh_int.bdd_mul hψ_m.aestronglyMeasurable
      (Eventually.of_forall fun om ↦ by simpa only [Real.norm_eq_abs] using hψ_bd om)
  rw [integral_withDensity_eq_integral_toReal_smul hm_dens hlt]
  congr 1; ext om
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn om), mul_comm]

private lemma setIntegral_eq_zero_of_iSup_comap_trig {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω}
    {ι : Type*} (ev : ι → Ω → ℝ) (hev_m : ∀ i, Measurable (ev i))
    {g : Ω → ℝ} (hg : Integrable g μ) (h0 : ∫ om, g om ∂μ = 0)
    (htrig : ∀ (k : ℕ) (p : Fin k → ι) (ξ : Fin k → ℝ),
      ∫ om, Real.cos (∑ q : Fin k, ξ q * ev (p q) om) * g om ∂μ = 0 ∧
      ∫ om, Real.sin (∑ q : Fin k, ξ q * ev (p q) om) * g om ∂μ = 0) :
    ∀ A : Set Ω,
      MeasurableSet[⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance] A →
      ∫ om in A, g om ∂μ = 0 := by
  let gm : Ω → ℝ := hg.aestronglyMeasurable.mk g
  have hgm_ae : g =ᵐ[μ] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hgm_m : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_int : Integrable gm μ := hg.congr hgm_ae
  let gp : Ω → ℝ := fun om ↦ max (gm om) 0
  let gn : Ω → ℝ := fun om ↦ max (-gm om) 0
  have hgp_m : Measurable gp := hgm_m.max measurable_const
  have hgn_m : Measurable gn := hgm_m.neg.max measurable_const
  have hgp_nn : ∀ om, 0 ≤ gp om := fun om ↦ le_max_right _ _
  have hgn_nn : ∀ om, 0 ≤ gn om := fun om ↦ le_max_right _ _
  have hgp_int : Integrable gp μ := integrable_posPart_of_integrable hgm_int
  have hgn_int : Integrable gn μ := integrable_negPart_of_integrable hgm_int
  have hgm_sub : ∀ om, gp om - gn om = gm om := fun om ↦ by
    dsimp only [gp, gn]; linarith [max_zero_sub_max_neg_zero_eq_self (gm om)]
  let μp : Measure Ω := μ.withDensity (fun om ↦ ENNReal.ofReal (gp om))
  let μn : Measure Ω := μ.withDensity (fun om ↦ ENNReal.ofReal (gn om))
  have _ : IsFiniteMeasure μp := ⟨(withDensity_posPart_ne_top hgm_int).lt_top⟩
  have _ : IsFiniteMeasure μn := ⟨(withDensity_posPart_ne_top hgm_int.neg).lt_top⟩
  have hbdd_eq : ∀ {ψ : Ω → ℝ} (hψ_m : Measurable ψ) (C : ℝ)
      (hψ_bd : ∀ om, |ψ om| ≤ C),
      ∫ om, ψ om ∂μp - ∫ om, ψ om ∂μn = ∫ om, ψ om * g om ∂μ :=
    fun hψ_m C hψ_bd ↦ by
    rw [integral_withDensity_bdd hgp_m hgp_nn hgp_int hψ_m hψ_bd,
      integral_withDensity_bdd hgn_m hgn_nn hgn_int hψ_m hψ_bd,
      ← integral_sub
        (hgp_int.bdd_mul hψ_m.aestronglyMeasurable
          (Eventually.of_forall fun om ↦ by simpa only [Real.norm_eq_abs] using hψ_bd om))
        (hgn_int.bdd_mul hψ_m.aestronglyMeasurable
          (Eventually.of_forall fun om ↦ by simpa only [Real.norm_eq_abs] using hψ_bd om))]
    refine integral_congr_ae (hgm_ae.mono fun om hom ↦ ?_)
    dsimp only; rw [hom, ← mul_sub, hgm_sub om]
  have huniv : μp univ = μn univ := by
    have hdiff : ∫ om, (1 : ℝ) ∂μp - ∫ om, (1 : ℝ) ∂μn = 0 := by
      rw [hbdd_eq measurable_const 1 (fun _ ↦ by norm_num)]
      simpa only [one_mul] using h0
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def] at hdiff
    have hlt1 : μp univ ≠ ⊤ := measure_ne_top μp univ
    have hlt2 : μn univ ≠ ⊤ := measure_ne_top μn univ
    rw [← ENNReal.ofReal_toReal hlt1, ← ENNReal.ofReal_toReal hlt2]
    congr 1; linarith
  let C : Set (Set Ω) := {S | ∃ (k : ℕ) (p : Fin k → ι) (B : Set (Fin k → ℝ)),
    MeasurableSet B ∧ S = (fun om i ↦ ev (p i) om) ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro S₁ ⟨k₁, p₁, B₁, hB₁, rfl⟩ S₂ ⟨k₂, p₂, B₂, hB₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.addCases p₁ p₂,
      {v : Fin (k₁ + k₂) → ℝ |
        (fun i : Fin k₁ ↦ v (Fin.castAdd k₂ i)) ∈ B₁ ∧
          (fun j : Fin k₂ ↦ v (Fin.natAdd k₁ j)) ∈ B₂}, ?_, ?_⟩
    · exact (hB₁.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).inter
        (hB₂.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    · ext om
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Fin.addCases_left, Fin.addCases_right]
  have hm₀_gen : (⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i ↦ ?_
      refine (@measurable_iff_comap_le Ω ℝ (MeasurableSpace.generateFrom C) _ (ev i)).mp ?_
      intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ i, {v : Fin 1 → ℝ | v 0 ∈ A},
          hA.preimage (measurable_pi_apply 0), rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨k, p, B, hB, rfl⟩
      have hm_ev : @Measurable Ω (Fin k → ℝ)
          (⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance) _
          (fun om (q : Fin k) ↦ ev (p q) om) := by
        refine @Measurable.of_eval Ω (Fin k) (fun _ ↦ ℝ)
          (⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance) _ _ fun q ↦ ?_
        exact @measurable_iff_comap_le Ω ℝ
          (⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance) _ (ev (p q)) |>.mpr
          (le_iSup_of_le (p q) le_rfl)
      exact hB.preimage hm_ev
  have hC_eq : ∀ S ∈ C, μp S = μn S := by
    rintro S ⟨k, p, B, hB, rfl⟩
    let evalk : Ω → (Fin k → ℝ) := fun om q ↦ ev (p q) om
    have hevalk_m : Measurable evalk := Measurable.of_eval fun q ↦ hev_m (p q)
    let φ : Ω → EuclideanSpace ℝ (Fin k) := fun om ↦ WithLp.toLp 2 (evalk om)
    have hφ_m : Measurable φ := (PiLp.continuous_toLp 2 _).measurable.comp hevalk_m
    have hmap_φ : μp.map φ = μn.map φ := by
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      have heq_inner : ∀ om,
          ⟪φ om, ξ⟫_ℝ = ∑ q : Fin k, ξ.ofLp q * ev (p q) om := fun om ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rfl
      have hcexp_c : Continuous (fun v : EuclideanSpace ℝ (Fin k) ↦
          Complex.exp (↑⟪v, ξ⟫_ℝ * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
      rw [charFun_apply, charFun_apply,
        integral_map hφ_m.aemeasurable hcexp_c.aestronglyMeasurable,
        integral_map hφ_m.aemeasurable hcexp_c.aestronglyMeasurable]
      simp_rw [heq_inner]
      let θ : Ω → ℝ := fun om ↦ ∑ q : Fin k, ξ.ofLp q * ev (p q) om
      have hθ_m : Measurable θ := Finset.measurable_sum _ fun q _ ↦
        measurable_const.mul (hev_m (p q))
      have hsplit_int : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
          ∫ om, Complex.exp (↑(θ om) * Complex.I) ∂ν =
            Complex.ofRealCLM (∫ om, Real.cos (θ om) ∂ν) +
              Complex.ofRealCLM (∫ om, Real.sin (θ om) ∂ν) * Complex.I :=
        fun ν _ ↦ by
          have heq_cs : (fun om ↦ Complex.exp (↑(θ om) * Complex.I)) =
              fun om ↦ Complex.ofRealCLM (Real.cos (θ om)) +
                Complex.ofRealCLM (Real.sin (θ om)) * Complex.I := by
            ext om
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
          rw [heq_cs]
          have hcos_r : Integrable (fun om ↦ Real.cos (θ om)) ν :=
            Integrable.of_bound
              (Real.continuous_cos.measurable.comp hθ_m |>.aestronglyMeasurable) 1
              (Eventually.of_forall fun om ↦ by
                simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
          have hsin_r : Integrable (fun om ↦ Real.sin (θ om)) ν :=
            Integrable.of_bound
              (Real.continuous_sin.measurable.comp hθ_m |>.aestronglyMeasurable) 1
              (Eventually.of_forall fun om ↦ by
                simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _)
          have hcos_int : Integrable (fun om ↦ Complex.ofRealCLM (Real.cos (θ om))) ν :=
            Complex.ofRealCLM.integrable_comp hcos_r
          have hsin_int :
              Integrable (fun om ↦ Complex.ofRealCLM (Real.sin (θ om)) * Complex.I) ν :=
            (Complex.ofRealCLM.integrable_comp hsin_r).mul_const Complex.I
          rw [integral_add hcos_int hsin_int, integral_mul_const,
            Complex.ofRealCLM.integral_comp_comm hcos_r,
            Complex.ofRealCLM.integral_comp_comm hsin_r]
      rw [hsplit_int μp, hsplit_int μn]
      have hcos_eq : ∫ om, Real.cos (θ om) ∂μp = ∫ om, Real.cos (θ om) ∂μn :=
        sub_eq_zero.mp ((hbdd_eq (Real.continuous_cos.measurable.comp hθ_m) 1
          (fun om ↦ Real.abs_cos_le_one _)).trans (htrig k p ξ.ofLp).1)
      have hsin_eq : ∫ om, Real.sin (θ om) ∂μp = ∫ om, Real.sin (θ om) ∂μn :=
        sub_eq_zero.mp ((hbdd_eq (Real.continuous_sin.measurable.comp hθ_m) 1
          (fun om ↦ Real.abs_sin_le_one _)).trans (htrig k p ξ.ofLp).2)
      rw [hcos_eq, hsin_eq]
    have hmap_evalk : μp.map evalk = μn.map evalk := by
      have hback : (μp.map φ).map WithLp.ofLp = (μn.map φ).map WithLp.ofLp := by rw [hmap_φ]
      rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).measurable hφ_m,
        Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).measurable hφ_m] at hback
      exact hback
    rw [← Measure.map_apply hevalk_m hB, ← Measure.map_apply hevalk_m hB, hmap_evalk]
  have hm₀ : (⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance) ≤ mΩ :=
    iSup_le fun i ↦ (hev_m i).comap_le
  have htrim_eq : μp.trim hm₀ = μn.trim hm₀ :=
    ext_of_generate_finite C hm₀_gen hpi
      (fun S hS ↦ by
        have hSm₀ : MeasurableSet[⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance] S :=
          hm₀_gen ▸ MeasurableSpace.measurableSet_generateFrom hS
        rw [trim_measurableSet_eq hm₀ hSm₀, trim_measurableSet_eq hm₀ hSm₀]
        exact hC_eq S hS)
      (by
        rw [trim_measurableSet_eq hm₀ MeasurableSet.univ,
          trim_measurableSet_eq hm₀ MeasurableSet.univ]
        exact huniv)
  intro A hAm₀
  have hA_eq : μp A = μn A := by
    rw [← trim_measurableSet_eq hm₀ hAm₀, htrim_eq, trim_measurableSet_eq hm₀ hAm₀]
  have hgpA : IntegrableOn gp A μ := hgp_int.integrableOn
  have hgnA : IntegrableOn gn A μ := hgn_int.integrableOn
  have hset_sub : ∫ om in A, gp om ∂μ - ∫ om in A, gn om ∂μ = 0 := by
    have h1 : ENNReal.ofReal (∫ om in A, gp om ∂μ) = μp A := by
      rw [ofReal_integral_eq_lintegral_ofReal hgpA (ae_of_all _ fun om ↦ hgp_nn om),
        ← withDensity_apply _ (hm₀ A hAm₀)]
    have h2 : ENNReal.ofReal (∫ om in A, gn om ∂μ) = μn A := by
      rw [ofReal_integral_eq_lintegral_ofReal hgnA (ae_of_all _ fun om ↦ hgn_nn om),
        ← withDensity_apply _ (hm₀ A hAm₀)]
    have heq_enn : ENNReal.ofReal (∫ om in A, gp om ∂μ) =
        ENNReal.ofReal (∫ om in A, gn om ∂μ) := h1.trans (hA_eq.trans h2.symm)
    have hr1 : 0 ≤ ∫ om in A, gp om ∂μ :=
      setIntegral_nonneg (hm₀ A hAm₀) fun om _ ↦ hgp_nn om
    have hr2 : 0 ≤ ∫ om in A, gn om ∂μ :=
      setIntegral_nonneg (hm₀ A hAm₀) fun om _ ↦ hgn_nn om
    linarith [(ENNReal.ofReal_eq_ofReal_iff hr1 hr2).mp heq_enn]
  rw [integral_congr_ae (ae_restrict_of_ae hgm_ae)]
  have heq_sub : (fun om ↦ gm om) = fun om ↦ gp om - gn om :=
    funext fun om ↦ (hgm_sub om).symm
  rw [heq_sub, integral_sub hgpA hgnA, hset_sub]

private lemma ae_eq_condExp_of_setIntegral_diff_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ mΩ)
    {Xt Xs Ys : Ω → ℝ} (hXt_int : Integrable Xt μ) (hXs_int : Integrable Xs μ)
    (hYsm : Measurable[m₀] Ys) (hYsae : Xs =ᵐ[μ] Ys)
    (hset : ∀ A : Set Ω, MeasurableSet[m₀] A → ∫ om in A, (Xt om - Xs om) ∂μ = 0) :
    μ[Xt | m₀] =ᵐ[μ] Xs := by
  have hYsm_str : StronglyMeasurable[m₀] Ys := hYsm.stronglyMeasurable
  have hYs_int : Integrable Ys μ := hXs_int.congr hYsae
  have hce : Ys =ᵐ[μ] μ[Xt | m₀] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hXt_int
      (fun _ _ _ ↦ hYs_int.integrableOn) (fun S hSm _ ↦ ?_) hYsm_str.aestronglyMeasurable
    have h1 := hset S hSm
    rw [integral_sub hXt_int.integrableOn hXs_int.integrableOn] at h1
    have h2 : ∫ om in S, Xs om ∂μ = ∫ om in S, Ys om ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hYsae)
    linarith
  exact hce.symm.trans hYsae.symm

/-- Fourier/$\pi$-$\lambda$ criterion for `IsAeMartingaleOn` with respect to `coordNearFiltration`:
if $X$ is integrable and adapted on $[a, b]$ and every increment $X_t - X_s$ has zero integral
against $\cos(\sum \xi_q f(r_q, x_q))$ and $\sin(\sum \xi_q f(r_q, x_q))$ for $r_q \le s$, then
$X$ is an `IsAeMartingaleOn`. -/
theorem isAeMartingaleOn_coordNearFiltration_of_trig {T : ℝ}
    {μ : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} [IsFiniteMeasure μ]
    {a b : ℝ} {X : ℝ → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ}
    (hint : ∀ t ∈ Icc a b, Integrable (X t) μ)
    (hadapt : ∀ t ∈ Icc a b, ∃ Y, Measurable[coordNearFiltration T t] Y ∧ X t =ᵐ[μ] Y)
    (htrig : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      (∫ f, (X t f - X s f) ∂μ = 0) ∧
      ∀ (k : ℕ) (r : Fin k → Icc (0 : ℝ) T), (∀ q, (r q).1 ≤ s) →
        ∀ (x : Fin k → ℝ) (ξ : Fin k → ℝ),
          ∫ f, Real.cos (∑ q : Fin k, ξ q * f (r q) (x q)) * (X t f - X s f) ∂μ = 0 ∧
          ∫ f, Real.sin (∑ q : Fin k, ξ q * f (r q) (x q)) * (X t f - X s f) ∂μ = 0) :
    IsAeMartingaleOn μ (coordNearFiltration T) a b X := by
  refine ⟨hint, hadapt, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨Ys, hYsm, hYsae⟩ := hadapt s hs
  let ι := Σ r : {u : Icc (0 : ℝ) T // u.1 ≤ s}, ℝ
  let ev : ι → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun i f ↦ f i.1.1 i.2
  have hev_m : ∀ i : ι, Measurable (ev i) := fun i ↦
    ((continuous_eval_const i.2).comp (continuous_eval_const i.1.1)).measurable
  have hgen : coordNearFiltration T s =
      ⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun x ↦ ?_
      exact le_iSup_of_le ⟨⟨u, hu⟩, x⟩ le_rfl
    · refine iSup_le fun i ↦ ?_
      exact le_iSup_of_le i.1.1 (le_iSup_of_le i.1.2 (le_iSup_of_le i.2 le_rfl))
  have hset_sup := setIntegral_eq_zero_of_iSup_comap_trig ev hev_m
    ((hint t ht).sub (hint s hs)) (htrig s hs t ht hst).1
    (fun k p ξ ↦ (htrig s hs t ht hst).2 k (fun q ↦ (p q).1.1) (fun q ↦ (p q).1.2)
      (fun q ↦ (p q).2) ξ)
  rw [← hgen] at hset_sup
  exact ae_eq_condExp_of_setIntegral_diff_eq_zero (coordNearFiltration T s)
    ((coordNearFiltration T).le s) (hint t ht) (hint s hs) hYsm hYsae hset_sup

/-- Fourier/$\pi$-$\lambda$ criterion for `IsAeMartingaleOn` with respect to
`coordPosFiltration`. -/
theorem isAeMartingaleOn_coordPosFiltration_of_trig {T : ℝ}
    {μ : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} [IsFiniteMeasure μ]
    {a b : ℝ} {X : ℝ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ}
    (hint : ∀ t ∈ Icc a b, Integrable (X t) μ)
    (hadapt : ∀ t ∈ Icc a b, ∃ Y, Measurable[coordPosFiltration T t] Y ∧ X t =ᵐ[μ] Y)
    (htrig : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      (∫ f, (X t f - X s f) ∂μ = 0) ∧
      ∀ (k : ℕ) (r : Fin k → Ioc (0 : ℝ) T), (∀ q, (r q).1 ≤ s) →
        ∀ (x : Fin k → ℝ) (ξ : Fin k → ℝ),
          ∫ f, Real.cos (∑ q : Fin k, ξ q * f (r q) (x q)) * (X t f - X s f) ∂μ = 0 ∧
          ∫ f, Real.sin (∑ q : Fin k, ξ q * f (r q) (x q)) * (X t f - X s f) ∂μ = 0) :
    IsAeMartingaleOn μ (coordPosFiltration T) a b X := by
  refine ⟨hint, hadapt, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨Ys, hYsm, hYsae⟩ := hadapt s hs
  let ι := Σ r : {u : Ioc (0 : ℝ) T // u.1 ≤ s}, ℝ
  let ev : ι → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun i f ↦ f i.1.1 i.2
  have hev_m : ∀ i : ι, Measurable (ev i) := fun i ↦
    ((continuous_eval_const i.2).comp (continuous_eval_const i.1.1)).measurable
  have hgen : coordPosFiltration T s =
      ⨆ i : ι, MeasurableSpace.comap (ev i) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun x ↦ ?_
      exact le_iSup_of_le ⟨⟨u, hu⟩, x⟩ le_rfl
    · refine iSup_le fun i ↦ ?_
      exact le_iSup_of_le i.1.1 (le_iSup_of_le i.1.2 (le_iSup_of_le i.2 le_rfl))
  have hset_sup := setIntegral_eq_zero_of_iSup_comap_trig ev hev_m
    ((hint t ht).sub (hint s hs)) (htrig s hs t ht hst).1
    (fun k p ξ ↦ (htrig s hs t ht hst).2 k (fun q ↦ (p q).1.1) (fun q ↦ (p q).1.2)
      (fun q ↦ (p q).2) ξ)
  rw [← hgen] at hset_sup
  exact ae_eq_condExp_of_setIntegral_diff_eq_zero (coordPosFiltration T s)
    ((coordPosFiltration T).le s) (hint t ht) (hint s hs) hYsm hYsae hset_sup

end TrigCylinderMartingale

section WeakLimitTransfer

/-- Lower semicontinuity / Fatou bound for non-negative continuous functions under weak convergence
of probability measures. -/
theorem integral_le_liminf_of_tendsto_nonneg {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μk : ℕ → ProbabilityMeasure M} {ν : ProbabilityMeasure M}
    (hlim : Tendsto μk atTop (𝓝 ν)) {G : M → ℝ} (hGc : Continuous G)
    (hGnn : ∀ x, 0 ≤ G x) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ k, Integrable G (μk k : Measure M))
    (hbd : ∀ k, ∫ x, G x ∂(μk k : Measure M) ≤ C) :
    Integrable G (ν : Measure M) ∧ ∫ x, G x ∂(ν : Measure M) ≤ C := by
  let Gm : ℕ → (M →ᵇ ℝ) := fun m ↦
    { toFun := fun x ↦ min (G x) (m : ℝ)
      continuous_toFun := hGc.min continuous_const
      map_bounded' := by
        refine ⟨(m : ℝ), fun x y ↦ ?_⟩
        rw [Real.dist_eq, abs_le]
        have h1 : 0 ≤ min (G x) (m : ℝ) := le_min (hGnn x) (Nat.cast_nonneg m)
        have h2 : min (G x) (m : ℝ) ≤ (m : ℝ) := min_le_right _ _
        have h3 : 0 ≤ min (G y) (m : ℝ) := le_min (hGnn y) (Nat.cast_nonneg m)
        have h4 : min (G y) (m : ℝ) ≤ (m : ℝ) := min_le_right _ _
        constructor <;> linarith }
  have hGm_bd : ∀ m : ℕ, ∫ x, Gm m x ∂(ν : Measure M) ≤ C := fun m ↦ by
    have htend : Tendsto (fun k ↦ ∫ x, Gm m x ∂(μk k : Measure M)) atTop
        (𝓝 (∫ x, Gm m x ∂(ν : Measure M))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (Gm m)
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    refine (integral_mono ((Gm m).integrable _) (hint k) fun x ↦ min_le_left _ _).trans
      (hbd k)
  have hmono : Monotone (fun m x ↦ ENNReal.ofReal (Gm m x)) := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn))
  have hsup : (fun x ↦ ⨆ m : ℕ, ENNReal.ofReal (Gm m x)) =
      fun x ↦ ENNReal.ofReal (G x) := by
    ext x
    obtain ⟨m, hm⟩ := exists_nat_ge (G x)
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    refine le_iSup_of_le m (le_of_eq ?_)
    simp only [Gm, BoundedContinuousFunction.coe_mk, min_eq_left hm]
  have hlint_bd : ∫⁻ x, ENNReal.ofReal (G x) ∂(ν : Measure M) ≤ ENNReal.ofReal C := by
    have heq_sup : ∫⁻ x, ENNReal.ofReal (G x) ∂(ν : Measure M) =
        ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (Gm m x) ∂(ν : Measure M) := by
      congr 1; exact hsup.symm
    have hls := lintegral_iSup (μ := (ν : Measure M))
      (fun m ↦ ENNReal.measurable_ofReal.comp (Gm m).continuous.measurable) hmono
    rw [heq_sup]
    refine le_of_eq_of_le hls (iSup_le fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal ((Gm m).integrable _)
      (Eventually.of_forall fun x ↦ le_min (hGnn x) (Nat.cast_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (hGm_bd m)
  have hint_G : Integrable G (ν : Measure M) := by
    refine ⟨hGc.measurable.aestronglyMeasurable, ?_⟩
    have heq : (fun x ↦ (‖G x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (G x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGnn x)]
    rw [HasFiniteIntegral, heq]
    exact hlint_bd.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_G, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal hint_G (Eventually.of_forall hGnn)]
  exact hlint_bd

/-- Uniform $L^p$ ($p > 1$) weak-convergence transfer for continuous functionals under
`Tendsto μk atTop (𝓝 ν)`. -/
theorem tendsto_integral_of_tendsto_probMeas_unif_rpow {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μk : ℕ → ProbabilityMeasure M} {ν : ProbabilityMeasure M}
    (hlim : Tendsto μk atTop (𝓝 ν)) {F : M → ℝ} (hFc : Continuous F)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hint_p : ∀ k, Integrable (fun x ↦ |F x| ^ p) (μk k : Measure M))
    (hbd_p : ∀ k, ∫ x, |F x| ^ p ∂(μk k : Measure M) ≤ C) :
    Integrable F (ν : Measure M) ∧
      Tendsto (fun k ↦ ∫ x, F x ∂(μk k : Measure M)) atTop
        (𝓝 (∫ x, F x ∂(ν : Measure M))) := by
  have hG_nu := integral_le_liminf_of_tendsto_nonneg hlim
    (hFc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
    (fun x ↦ Real.rpow_nonneg (abs_nonneg _) p) hC hint_p hbd_p
  have hint_abs : ∀ (μ : ProbabilityMeasure M),
      Integrable (fun x ↦ |F x| ^ p) (μ : Measure M) → Integrable F (μ : Measure M) :=
    fun μ hμp ↦ by
      refine hμp.add (integrable_const (1 : ℝ)) |>.mono' hFc.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply]
      by_cases hx : |F x| ≤ 1
      · linarith [Real.rpow_nonneg (abs_nonneg (F x)) p]
      · have hx1 : 1 ≤ |F x| := le_of_not_ge hx
        have hpow : |F x| ≤ |F x| ^ p := by
          calc |F x| = |F x| ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ |F x| ^ p := Real.rpow_le_rpow_of_exponent_le hx1 hp.le
        linarith
  have hint_F_k : ∀ k, Integrable F (μk k : Measure M) := fun k ↦ hint_abs (μk k) (hint_p k)
  have hint_F_nu : Integrable F (ν : Measure M) := hint_abs ν hG_nu.1
  refine ⟨hint_F_nu, ?_⟩
  let trunc : ℝ → M →ᵇ ℝ := fun R ↦
    { toFun := fun x ↦ max (-R) (min R (F x))
      continuous_toFun := continuous_const.max (continuous_const.min hFc)
      map_bounded' := by
        refine ⟨2 * |R|, fun x y ↦ ?_⟩
        rw [Real.dist_eq, abs_le]
        have hbx : -|R| ≤ max (-R) (min R (F x)) ∧
            max (-R) (min R (F x)) ≤ |R| :=
          ⟨le_trans (neg_le_neg (le_abs_self R)) (le_max_left _ _),
            max_le (neg_le_abs R) (le_trans (min_le_left _ _) (le_abs_self R))⟩
        have hby : -|R| ≤ max (-R) (min R (F y)) ∧
            max (-R) (min R (F y)) ≤ |R| :=
          ⟨le_trans (neg_le_neg (le_abs_self R)) (le_max_left _ _),
            max_le (neg_le_abs R) (le_trans (min_le_left _ _) (le_abs_self R))⟩
        constructor <;> linarith }
  have htail_le : ∀ (μ : ProbabilityMeasure M),
      Integrable (fun x ↦ |F x| ^ p) (μ : Measure M) →
      Integrable F (μ : Measure M) →
      ∫ x, |F x| ^ p ∂(μ : Measure M) ≤ C → ∀ R : ℝ, 1 ≤ R →
      |∫ x, F x ∂(μ : Measure M) - ∫ x, trunc R x ∂(μ : Measure M)| ≤ C / R ^ (p - 1) :=
    fun μ hμp hμF hμbd R hR ↦ by
      have hR_pos : 0 < R := by linarith
      have hsub := (integral_sub hμF ((trunc R).integrable _)).symm
      rw [hsub]
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt : ∀ x : M, |F x - trunc R x| ≤ (|F x| ^ p) / R ^ (p - 1) := fun x ↦ by
        have hp1 : 0 ≤ p - 1 := by linarith
        by_cases hx : |F x| ≤ R
        · have hmin : min R (F x) = F x := min_eq_right (le_trans (le_abs_self _) hx)
          have hmax : max (-R) (F x) = F x := max_eq_right (by linarith [neg_abs_le (F x)])
          have heq : trunc R x = F x := by
            change max (-R) (min R (F x)) = F x; rw [hmin, hmax]
          rw [heq, sub_self, abs_zero]
          positivity
        · have hgt : R < |F x| := lt_of_not_ge hx
          have hdiff : |F x - trunc R x| ≤ |F x| := by
            dsimp only [trunc]
            simp only [BoundedContinuousFunction.coe_mk]
            rcases le_or_gt (F x) (-R) with hlo | hlo
            · have hm : min R (F x) = F x := min_eq_right (by linarith)
              rw [hm, max_eq_left hlo]
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            · rcases le_or_gt (F x) R with hmid | hhi
              · have hm : min R (F x) = F x := min_eq_right hmid
                rw [hm, max_eq_right hlo.le, sub_self, abs_zero]; positivity
              · have hm : min R (F x) = R := min_eq_left hhi.le
                rw [hm, max_eq_right (by linarith)]
                rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
          have hpow_mul : R ^ (p - 1) * |F x| ≤ |F x| ^ p := by
            have hr1 : R ^ (p - 1) ≤ |F x| ^ (p - 1) :=
              Real.rpow_le_rpow hR_pos.le hgt.le hp1
            calc R ^ (p - 1) * |F x| ≤ |F x| ^ (p - 1) * |F x| :=
                  mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
              _ = |F x| ^ (p - 1) * |F x| ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = |F x| ^ p := by
                  rw [← Real.rpow_add (hR_pos.trans hgt), sub_add_cancel]
          exact hdiff.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hR_pos _)).mpr
            (by linarith))
      calc ∫ x, |F x - trunc R x| ∂(μ : Measure M)
          ≤ ∫ x, |F x| ^ p / R ^ (p - 1) ∂(μ : Measure M) :=
            integral_mono (hμF.sub ((trunc R).integrable _)).abs
              (hμp.div_const _) hpt
        _ = (∫ x, |F x| ^ p ∂(μ : Measure M)) / R ^ (p - 1) := integral_div _ _
        _ ≤ C / R ^ (p - 1) := by gcongr
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1_pos : 0 < p - 1 := by linarith
  have htend_tail : Tendsto (fun R : ℝ ↦ C / R ^ (p - 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ ↦ (R ^ (p - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp1_pos)
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul C
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε / 3) (by positivity)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  have hR_tail : C / R ^ (p - 1) < ε / 3 := by
    have h1 := hR₀ R (le_max_right 1 R₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have htrunc_lim : Tendsto (fun k ↦ ∫ x, trunc R x ∂(μk k : Measure M)) atTop
      (𝓝 (∫ x, trunc R x ∂(ν : Measure M))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (trunc R)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htrunc_lim) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := htail_le (μk k) (hint_p k) (hint_F_k k) (hbd_p k) R hR1
  have h2 := htail_le ν hG_nu.1 hint_F_nu hG_nu.2 R hR1
  have h3 := hK k hk
  rw [Real.dist_eq] at h3
  calc |∫ x, F x ∂(μk k : Measure M) - ∫ x, F x ∂(ν : Measure M)|
      = |(∫ x, F x ∂(μk k : Measure M) - ∫ x, trunc R x ∂(μk k : Measure M)) +
          (∫ x, trunc R x ∂(μk k : Measure M) - ∫ x, trunc R x ∂(ν : Measure M)) +
          (∫ x, trunc R x ∂(ν : Measure M) - ∫ x, F x ∂(ν : Measure M))| := by
        congr 1; ring
    _ ≤ |∫ x, F x ∂(μk k : Measure M) - ∫ x, trunc R x ∂(μk k : Measure M)| +
          |∫ x, trunc R x ∂(μk k : Measure M) - ∫ x, trunc R x ∂(ν : Measure M)| +
          |∫ x, trunc R x ∂(ν : Measure M) - ∫ x, F x ∂(ν : Measure M)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C / R ^ (p - 1) + |∫ x, trunc R x ∂(μk k : Measure M) -
          ∫ x, trunc R x ∂(ν : Measure M)| + C / R ^ (p - 1) := by
        rw [abs_sub_comm (∫ x, trunc R x ∂(ν : Measure M)) (∫ x, F x ∂(ν : Measure M))]
        exact add_le_add (add_le_add h1 le_rfl) h2
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hR_tail h3) hR_tail
    _ = ε := by ring

end WeakLimitTransfer

section FunctionalContinuity

private lemma intervalIntegral_compactSupport_eq_lineSpatialPairing
    {f ψ : ℝ → ℝ} {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hψc : Continuous ψ) (hsupp : ∀ z, K₀ ≤ |z| → ψ z = 0)
    (hfc : Continuous f) :
    lineSpatialPairing f ψ = ∫ x in (-K₀)..K₀, f x * ψ x := by
  have _ := hfc
  have _ := hψc
  rw [lineSpatialPairing_def, intervalIntegral.integral_of_le (by linarith)]
  have heq : (fun x ↦ f x * ψ x) = Set.indicator (Ioc (-K₀) K₀) (fun x ↦ f x * ψ x) := by
    ext x
    by_cases hx : x ∈ Ioc (-K₀) K₀
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hK : K₀ ≤ |x| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hx | hx
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans hx.le (le_abs_self x)
      rw [hsupp x hK, mul_zero]
  rw [← integral_indicator measurableSet_Ioc, ← heq]

private lemma exists_radius_and_bound_of_compactSupport {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψsupp : HasCompactSupport ψ) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 ≤ C ∧ (∀ z : ℝ, K₀ ≤ |z| → ψ z = 0) ∧
      ∀ z : ℝ, |ψ z| ≤ C := by
  obtain ⟨R, hR⟩ := hψsupp.isCompact.isBounded.subset_ball (0 : ℝ)
  let K₀ : ℝ := max R 0 + 1
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; linarith [le_max_right R (0 : ℝ)]
  have hsupp : ∀ z : ℝ, K₀ ≤ |z| → ψ z = 0 := fun z hz ↦ by
    by_contra hnz
    have hlt := mem_ball_zero_iff.mp (hR (subset_tsupport ψ (Function.mem_support.mpr hnz)))
    rw [Real.norm_eq_abs] at hlt
    dsimp only [K₀] at hz; linarith [le_max_left R (0 : ℝ)]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hψc.abs.continuousOn
  refine ⟨K₀, max M 0, hK₀, le_max_right _ _, hsupp, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ K₀
  · exact (hM ⟨x, abs_le.mp hx, rfl⟩).trans (le_max_left _ _)
  · rw [hsupp x (le_of_not_ge hx), abs_zero]; exact le_max_right _ _

private lemma continuous_compactPairing_metric {K₀ C : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 ≤ C)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hbd : ∀ z, |ψ z| ≤ C) :
    Continuous (fun g : C(Icc (-K₀) K₀, ℝ) ↦ ∫ x in (-K₀)..K₀,
      (if hx : x ∈ Icc (-K₀) K₀ then g ⟨x, hx⟩ else 0) * ψ x) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hLp : 0 < 2 * K₀ * (C + 1) := by positivity
  refine ⟨ε / (2 * K₀ * (C + 1)), div_pos hε hLp, fun {g} hg ↦ ?_⟩
  have hle : -K₀ ≤ K₀ := by linarith
  have hi : ∀ h : C(Icc (-K₀) K₀, ℝ), IntervalIntegrable
      (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x)
        volume (-K₀) K₀ :=
    fun h ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hcont_on : ContinuousOn
          (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x)
            (Icc (-K₀) K₀) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Icc (-K₀) K₀).domRestrict
            (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x) =
            fun x : Icc (-K₀) K₀ ↦ h x * ψ x.1 := by
          ext x; simp only [Set.domRestrict_apply, dite_eq_left x.2]
        rw [heq]
        exact h.continuous.mul (hψc.comp continuous_subtype_val)
      exact (hcont_on.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hi g) (hi g₀), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -K₀) (b := K₀)
    (C := dist g g₀ * C) fun x hx ↦ ?_).trans_lt ?_
  · rw [Set.uIoc_of_le hle] at hx
    have hxIcc : x ∈ Icc (-K₀) K₀ := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, dite_eq_left hxIcc, dite_eq_left hxIcc, ← sub_mul, abs_mul]
    exact mul_le_mul ((Real.dist_eq _ _).symm.trans_le
      ((ContinuousMap.dist_le (f := g) (g := g₀) dist_nonneg).mp le_rfl ⟨x, hxIcc⟩))
      (hbd x) (abs_nonneg _) dist_nonneg
  · rw [show |K₀ - (-K₀)| = 2 * K₀ by rw [abs_of_nonneg (by linarith)]; ring]
    calc dist g g₀ * C * (2 * K₀) ≤ dist g g₀ * (C + 1) * (2 * K₀) := by gcongr; linarith
      _ < (ε / (2 * K₀ * (C + 1))) * (C + 1) * (2 * K₀) := by gcongr
      _ = ε := by field_simp [hLp.ne']

/-- Continuity of `f ↦ lineSpatialPairing (f t) ψ` on `C(X, C(ℝ, ℝ))` for compactly supported
continuous `ψ`. -/
theorem continuous_lineSpatialPairing_eval {X : Type*} [TopologicalSpace X]
    (t : X) {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψsupp : HasCompactSupport ψ) :
    Continuous (fun f : C(X, C(ℝ, ℝ)) ↦ lineSpatialPairing (f t) ψ) := by
  obtain ⟨K₀, C, hK₀, hC_nn, hsupp, hC_bd⟩ :=
    exists_radius_and_bound_of_compactSupport hψc hψsupp
  let restr : C(X, C(ℝ, ℝ)) → C(Icc (-K₀) K₀, ℝ) := fun f ↦
    (f t).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hrestr_c : Continuous restr :=
    (ContinuousMap.continuous_precomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (-K₀) K₀, ℝ))).comp
      (continuous_eval_const t)
  have heq : (fun f : C(X, C(ℝ, ℝ)) ↦ lineSpatialPairing (f t) ψ) =
      (fun g : C(Icc (-K₀) K₀, ℝ) ↦ ∫ x in (-K₀)..K₀,
        (if hx : x ∈ Icc (-K₀) K₀ then g ⟨x, hx⟩ else 0) * ψ x) ∘ restr := by
    ext f
    dsimp only [Function.comp_apply, restr]
    rw [intervalIntegral_compactSupport_eq_lineSpatialPairing (by linarith) hψc hsupp
      (f t).continuous]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [dite_eq_left hx]; rfl
  rw [heq]
  exact (continuous_compactPairing_metric hK₀ hC_nn hψc hC_bd).comp hrestr_c

private theorem continuous_time_lineSpatialPairing_of_map {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {a b : ℝ} (hab : a ≤ b) (incl : C(Icc a b, X))
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψsupp : HasCompactSupport ψ) :
    Continuous (fun f : C(X, C(ℝ, ℝ)) ↦
      ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Icc a b then (f (incl ⟨s, hs⟩) : ℝ → ℝ) else 0) ψ) := by
  obtain ⟨K₀, C, hK₀, hC_nn, hsupp, hC_bd⟩ :=
    exists_radius_and_bound_of_compactSupport hψc hψsupp
  let inclProd : C(Icc a b × Icc (-K₀) K₀, X × ℝ) :=
    ⟨fun p ↦ (incl p.1, p.2.1),
      (incl.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)⟩
  let curryH : C(X × ℝ, ℝ) ≃ₜ C(X, C(ℝ, ℝ)) :=
    @Homeomorph.curry X ℝ ℝ _ _ _ _ inferInstance
  let restr : C(X, C(ℝ, ℝ)) → C(Icc a b × Icc (-K₀) K₀, ℝ) := fun f ↦
    (curryH.symm f).comp inclProd
  have hrestr_c : Continuous restr :=
    (ContinuousMap.continuous_precomp inclProd).comp curryH.symm.continuous
  let boxInt : C(Icc a b × Icc (-K₀) K₀, ℝ) → ℝ := fun g ↦
    ∫ s in a..b, ∫ x in (-K₀)..K₀,
      (if hs : s ∈ Icc a b then
        if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) * ψ x
  have heq : (fun f : C(X, C(ℝ, ℝ)) ↦ ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Icc a b then (f (incl ⟨s, hs⟩) : ℝ → ℝ) else 0) ψ) =
      boxInt ∘ restr := by
    ext f
    dsimp only [Function.comp_apply, boxInt, restr]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [dite_eq_left hs, intervalIntegral_compactSupport_eq_lineSpatialPairing
      (by linarith) hψc hsupp (f (incl ⟨s, hs⟩)).continuous]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [dite_eq_left hs, dite_eq_left hx, ContinuousMap.comp_apply]
    rfl
  rw [heq]
  have hbox_c : Continuous boxInt := by
    have hslice_ii : ∀ (g : C(Icc a b × Icc (-K₀) K₀, ℝ)),
        ContinuousOn (fun s ↦ ∫ x in (-K₀)..K₀,
          (if hs : s ∈ Icc a b then
            if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) * ψ x)
          (Icc a b) := fun g ↦ by
      let sl : C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
        ⟨fun s ↦
            ⟨fun x ↦ g (s, x), g.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          by
            let ch :
                C(Icc a b × Icc (-K₀) K₀, ℝ) ≃ₜ C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
              @Homeomorph.curry (Icc a b) (Icc (-K₀) K₀) ℝ _ _ _ _ inferInstance
            exact (ch g).continuous⟩
      have hcont : Continuous (fun s : Icc a b ↦ ∫ x in (-K₀)..K₀,
          (if hx : x ∈ Icc (-K₀) K₀ then (sl s) ⟨x, hx⟩ else 0) * ψ x) :=
        (continuous_compactPairing_metric hK₀ hC_nn hψc hC_bd).comp sl.continuous
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (Icc a b).domRestrict (fun s ↦ ∫ x in (-K₀)..K₀,
            (if hs : s ∈ Icc a b then
              if hx : x ∈ Icc (-K₀) K₀ then
                g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) * ψ x) =
          fun s : Icc a b ↦ ∫ x in (-K₀)..K₀,
            (if hx : x ∈ Icc (-K₀) K₀ then (sl s) ⟨x, hx⟩ else 0) * ψ x := by
        ext s
        simp only [Set.domRestrict_apply, dite_eq_left s.2]
        rfl
      rw [hres]; exact hcont
    refine continuous_iff_continuousAt.mpr fun g₀ ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hLp : 0 < (b - a + 1) * (2 * K₀ * (C + 1)) := by
      have : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    refine ⟨ε / ((b - a + 1) * (2 * K₀ * (C + 1))), div_pos hε hLp, fun {g} hg ↦ ?_⟩
    have hi_g := (hslice_ii g).intervalIntegrable_of_Icc (μ := volume) hab
    have hi_g₀ := (hslice_ii g₀).intervalIntegrable_of_Icc (μ := volume) hab
    rw [Real.dist_eq]
    dsimp only [boxInt]
    rw [← intervalIntegral.integral_sub hi_g hi_g₀, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 2 * K₀ * (C + 1) * dist g g₀) fun s hs ↦ ?_).trans_lt ?_
    · rw [Set.uIoc_of_le hab] at hs
      have hsab : s ∈ Icc a b := Ioc_subset_Icc_self hs
      have hxi : ∀ h : C(Icc a b × Icc (-K₀) K₀, ℝ), IntervalIntegrable (fun x ↦
          (if hs' : s ∈ Icc a b then
            if hx : x ∈ Icc (-K₀) K₀ then h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) * ψ x)
          volume (-K₀) K₀ := fun h ↦ by
        have hleK : -K₀ ≤ K₀ := by linarith
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hleK]
        have hcon_on : ContinuousOn (fun x ↦
            (if hs' : s ∈ Icc a b then
              if hx : x ∈ Icc (-K₀) K₀ then
                h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) * ψ x)
            (Icc (-K₀) K₀) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heqx : (Icc (-K₀) K₀).domRestrict (fun x ↦
              (if hs' : s ∈ Icc a b then
                if hx : x ∈ Icc (-K₀) K₀ then h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) *
                ψ x) = fun x : Icc (-K₀) K₀ ↦ h (⟨s, hsab⟩, x) * ψ x.1 := by
            ext x; simp only [Set.domRestrict_apply, dite_eq_left hsab, dite_eq_left x.2]
          rw [heqx]
          exact (h.continuous.comp (continuous_const.prodMk continuous_id)).mul
            (hψc.comp continuous_subtype_val)
        exact hcon_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (hxi g) (hxi g₀),
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -K₀) (b := K₀)
        (C := dist g g₀ * C) fun x hx ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hx
        have hxab : x ∈ Icc (-K₀) K₀ := Ioc_subset_Icc_self hx
        rw [Real.norm_eq_abs, dite_eq_left hsab, dite_eq_left hsab, dite_eq_left hxab,
          dite_eq_left hxab, ← sub_mul, abs_mul]
        exact mul_le_mul ((Real.dist_eq _ _).symm.trans_le
          ((ContinuousMap.dist_le (f := g) (g := g₀) dist_nonneg).mp le_rfl
            (⟨s, hsab⟩, ⟨x, hxab⟩)))
          (hC_bd x) (abs_nonneg _) dist_nonneg
      · rw [show |K₀ - (-K₀)| = 2 * K₀ by rw [abs_of_nonneg (by linarith)]; ring]
        nlinarith [dist_nonneg (x := g) (y := g₀)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      calc 2 * K₀ * (C + 1) * dist g g₀ * (b - a)
          ≤ (b - a + 1) * (2 * K₀ * (C + 1)) * dist g g₀ := by
            have : 0 ≤ dist g g₀ := dist_nonneg; nlinarith
        _ < (b - a + 1) * (2 * K₀ * (C + 1)) * (ε / ((b - a + 1) * (2 * K₀ * (C + 1)))) := by
            gcongr
        _ = ε := by field_simp [hLp.ne']
  exact hbox_c.comp hrestr_c

private lemma continuous_sq2 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] :
    Continuous (fun f : C(X, C(ℝ, ℝ)) ↦
      ((@Homeomorph.curry X ℝ ℝ _ _ _ _ inferInstance)
        ((⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩ : C(ℝ, ℝ)).comp
          ((@Homeomorph.curry X ℝ ℝ _ _ _ _ inferInstance).symm f)) : C(X, C(ℝ, ℝ)))) :=
  (@Homeomorph.curry X ℝ ℝ _ _ _ _ inferInstance).continuous.comp
    ((ContinuousMap.continuous_postcomp ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩).comp
      (@Homeomorph.curry X ℝ ℝ _ _ _ _ inferInstance).symm.continuous)

private lemma hasCompactSupport_sq {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (fun x ↦ ψ x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hx ↦
    subset_tsupport ψ (Function.mem_support.mpr fun h0 ↦ hx (by simp [h0]))

/-- Continuity of `sheLinearMartingale α id φ t` on `C(Icc 0 T, C(ℝ, ℝ))`. -/
theorem continuous_sheLinearMartingale {T : ℝ} (α : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (sheLinearMartingale α (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : sheLinearMartingale α id φ t = fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      lineSpatialPairing (f ⟨t, ht⟩) φ -
        lineSpatialPairing (f ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩) φ -
        (α / 2) * ∫ s in (0 : ℝ)..t,
          lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) t then (f ⟨s, hs.1, hs.2.trans ht.2⟩)
            else 0) (deriv (deriv φ)) := by
    ext f
    rw [sheLinearMartingale_of_mem α id φ ht f]
    congr 2; apply intervalIntegral.integral_congr
    intro s hs; dsimp only
    rw [Set.uIcc_of_le ht.1] at hs
    rw [dite_eq_left hs, dite_eq_left ⟨hs.1, hs.2.trans ht.2⟩]; rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have hsupp2 : HasCompactSupport (deriv (deriv φ)) := (hsupp.deriv).deriv
  let incl : C(Icc (0 : ℝ) t, Icc (0 : ℝ) T) :=
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2.trans ht.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact ((continuous_lineSpatialPairing_eval ⟨t, ht⟩ hφ.continuous hsupp).sub
    (continuous_lineSpatialPairing_eval ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩
      hφ.continuous hsupp)).sub
    (continuous_const.mul (continuous_time_lineSpatialPairing_of_map ht.1 incl
      h2.continuous hsupp2))

/-- Continuity of `sheQuadMartingale α lam id φ t` on `C(Icc 0 T, C(ℝ, ℝ))`. -/
theorem continuous_sheQuadMartingale {T : ℝ} (α lam : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (sheQuadMartingale α lam (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : sheQuadMartingale α lam id φ t = fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      sheLinearMartingale α id φ t f ^ 2 - lam ^ 2 * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing
          (if hs : s ∈ Icc (0 : ℝ) t then
            fun x ↦ (f ⟨s, hs.1, hs.2.trans ht.2⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := by
    ext f
    rw [sheQuadMartingale_of_mem α lam id φ ht f]
    congr 2; apply intervalIntegral.integral_congr
    intro s hs; dsimp only
    rw [Set.uIcc_of_le ht.1] at hs
    rw [dite_eq_left hs, dite_eq_left ⟨hs.1, hs.2.trans ht.2⟩]; rfl
  rw [heq]
  let incl : C(Icc (0 : ℝ) t, Icc (0 : ℝ) T) :=
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2.trans ht.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hsq_cont : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      ∫ s in (0 : ℝ)..t, lineSpatialPairing
        (if hs : s ∈ Icc (0 : ℝ) t then
          fun x ↦ (f ⟨s, hs.1, hs.2.trans ht.2⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)) :=
    (continuous_time_lineSpatialPairing_of_map ht.1 incl (hφ.continuous.pow 2)
      (hasCompactSupport_sq hsupp)).comp continuous_sq2
  exact ((continuous_sheLinearMartingale α hφ hsupp ht).pow 2).sub (continuous_const.mul hsq_cont)

/-- Continuity of `shePosLinearMartingale α ε id φ t` on `C(Ioc 0 T, C(ℝ, ℝ))`. -/
theorem continuous_shePosLinearMartingale {T : ℝ} (α ε : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) :
    Continuous
      (shePosLinearMartingale α ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : shePosLinearMartingale α ε id φ t = fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      lineSpatialPairing (f ⟨t, h.1.trans_le h.2.1, h.2.2⟩) φ -
        lineSpatialPairing (f ⟨ε, h.1, h.2.1.trans h.2.2⟩) φ -
        (α / 2) * ∫ s in ε..t,
          lineSpatialPairing
            (if hs : s ∈ Icc ε t then (f ⟨s, h.1.trans_le hs.1, hs.2.trans h.2.2⟩) else 0)
            (deriv (deriv φ)) := by
    ext f
    rw [shePosLinearMartingale_of_mem α ε id φ h f]
    congr 2; apply intervalIntegral.integral_congr
    intro s hs; dsimp only
    rw [Set.uIcc_of_le h.2.1] at hs
    rw [dite_eq_left hs, dite_eq_left ⟨h.1.trans_le hs.1, hs.2.trans h.2.2⟩]; rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have hsupp2 : HasCompactSupport (deriv (deriv φ)) := (hsupp.deriv).deriv
  let incl : C(Icc ε t, Ioc (0 : ℝ) T) :=
    ⟨fun s ↦ ⟨s.1, h.1.trans_le s.2.1, s.2.2.trans h.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  exact ((continuous_lineSpatialPairing_eval ⟨t, h.1.trans_le h.2.1, h.2.2⟩
      hφ.continuous hsupp).sub
    (continuous_lineSpatialPairing_eval ⟨ε, h.1, h.2.1.trans h.2.2⟩
      hφ.continuous hsupp)).sub
    (continuous_const.mul (continuous_time_lineSpatialPairing_of_map h.2.1 incl
      h2.continuous hsupp2))

/-- Continuity of `shePosQuadMartingale α lam ε id φ t` on `C(Ioc 0 T, C(ℝ, ℝ))`. -/
theorem continuous_shePosQuadMartingale {T : ℝ} (α lam ε : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) :
    Continuous
      (shePosQuadMartingale α lam ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : shePosQuadMartingale α lam ε id φ t = fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      shePosLinearMartingale α ε id φ t f ^ 2 - lam ^ 2 * ∫ s in ε..t,
        lineSpatialPairing
          (if hs : s ∈ Icc ε t then fun x ↦
            (f ⟨s, h.1.trans_le hs.1, hs.2.trans h.2.2⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := by
    ext f
    rw [shePosQuadMartingale_of_mem α lam ε id φ h f]
    congr 2; apply intervalIntegral.integral_congr
    intro s hs; dsimp only
    rw [Set.uIcc_of_le h.2.1] at hs
    rw [dite_eq_left hs, dite_eq_left ⟨h.1.trans_le hs.1, hs.2.trans h.2.2⟩]; rfl
  rw [heq]
  let incl : C(Icc ε t, Ioc (0 : ℝ) T) :=
    ⟨fun s ↦ ⟨s.1, h.1.trans_le s.2.1, s.2.2.trans h.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hsq_cont : Continuous (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      ∫ s in ε..t, lineSpatialPairing
        (if hs : s ∈ Icc ε t then fun x ↦
          (f ⟨s, h.1.trans_le hs.1, hs.2.trans h.2.2⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)) :=
    (continuous_time_lineSpatialPairing_of_map h.2.1 incl (hφ.continuous.pow 2)
      (hasCompactSupport_sq hsupp)).comp continuous_sq2
  exact ((continuous_shePosLinearMartingale α ε hφ hsupp h).pow 2).sub
    (continuous_const.mul hsq_cont)

end FunctionalContinuity

/-- `lineSpatialPairing` reverses sign under negation of the test function. -/
@[simp] lemma lineSpatialPairing_neg_right (f φ : ℝ → ℝ) :
    lineSpatialPairing f (-φ) = -lineSpatialPairing f φ := by
  simp only [lineSpatialPairing_def, Pi.neg_apply, mul_neg, MeasureTheory.integral_neg]

end ProbabilityTheory.MicroscopicLimit
