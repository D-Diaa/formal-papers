module

public import PaperLib.Analysis.PassiveScalarTransport.TimePrimitive

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hypothesis Sharpness in Dimension One and for Spatially Lipschitz Drift

Sharpness results under standard Lean axioms for passive scalar advection-diffusion on
`UnitAddTorus (Fin d)` establishing that anomalous dissipation is impossible in spatial dimension
$d = 1$ for admissible incompressible velocities and $H^1(\mathbb{T}^1)$ initial data, and
impossible in arbitrary dimension $d$ whenever the smooth divergence-free drift has uniformly
bounded spatial gradient on $[0, \tau] \times \mathbb{T}^d$.

## Main declarations

- `UnitAddTorus.apply_eq_zero_apply_of_isDivergenceFree_dim_one`: every divergence-free vector
  field on `UnitAddTorus (Fin 1)` is spatially constant.
- `UnitAddTorus.integral_dirichletEnergy_le_of_dim_one`,
  `UnitAddTorus.not_hasAnomalousDissipation_dim_one_of_memH1`,
  `UnitAddTorus.not_hasAnomalousDissipation_dim_one_timeReversed_of_memH2`: uniform $L^2(0, \tau)$
  Dirichlet energy bound $\int_0^\tau \mathcal{E}(\theta(t))\,dt \le \tau \|g_0\|_{L^2}^2$ and
  vanishing cumulative dissipation on $\mathbb{T}^1$ (`d = 1` sharpness).
- `UnitAddTorus.dirichletEnergy_le_exp_of_grad_velocity_bound`,
  `UnitAddTorus.not_hasAnomalousDissipation_of_grad_velocity_bound`: exponential Grönwall bound
  $\mathcal{E}(\theta(t)) \le e^{2 d L t} \mathcal{E}(\theta_0)$ and impossibility of anomalous
  dissipation for smooth incompressible drifts with $|\partial_{x_j} u_i| \le L$ ($\alpha = 1$
  endpoint sharpness).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace UnitAddTorus

/-! ### One-dimensional divergence-free rigidity and $H^1(\mathbb{T}^1)$ energy control -/

/-- On the one-dimensional torus `UnitAddTorus (Fin 1)`, every divergence-free vector field is
spatially constant. -/
lemma apply_eq_zero_apply_of_isDivergenceFree_dim_one {w : UnitAddTorus (Fin 1) → Fin 1 → ℝ}
    (hdiv : IsDivergenceFree w) (x : UnitAddTorus (Fin 1)) : w x 0 = w 0 0 := by
  have hdiff : DifferentiableCoord 0 (fun y ↦ w y 0) := (isDivergenceFree_iff.mp hdiv).1 0
  have hpd : ∀ z : UnitAddTorus (Fin 1), coordPartialDeriv 0 (fun y ↦ w y 0) z = 0 := fun z ↦ by
    have hz := (isDivergenceFree_iff.mp hdiv).2 z
    rwa [div_def, Fin.sum_univ_one] at hz
  let f : ℝ → ℝ := fun s ↦ w (coordTranslate 0 0 s) 0
  have hf_hd : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    simpa only [f, hpd (coordTranslate 0 0 s)] using hasDerivAt_coordTranslate hdiff 0 s
  have hf_const : ∀ s : ℝ, f s = f 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hf_hd r).differentiableAt) (fun r ↦ (hf_hd r).deriv) s 0
  obtain ⟨y, rfl⟩ := surjective_mk x
  have hmk : mk y = coordTranslate 0 0 (y 0) := by
    rw [← mk_zero, coordTranslate_mk]; congr 1; ext i; rw [Subsingleton.elim i 0]; simp
  rw [hmk]
  simpa only [f, coordTranslate_zero] using hf_const (y 0)

section DimOneHelpers

private lemma integrable_of_continuous_sharp {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_conv_sub_le {d : ℕ} {K f : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hK : Continuous K) (hC : ∀ z, ‖K z‖ ≤ C) (hf : Integrable f volume)
    (x : UnitAddTorus (Fin d)) :
    ‖∫ y : UnitAddTorus (Fin d), K (x - y) * f y‖ ≤ max C 0 * ∫ y, ‖f y‖ := by
  have hint : Integrable (fun y ↦ K (x - y) * f y) volume :=
    (hf.norm.const_mul (max C 0)).mono'
      ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint.norm
    (hf.norm.const_mul (max C 0)) fun y ↦ ?_).trans (le_of_eq (integral_const_mul _ _)))
  dsimp only; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)

private lemma aestronglyMeasurable_spacetime_conv {d : ℕ} {μ : Measure ℝ} [SFinite μ]
    {K : UnitAddTorus (Fin d) → ℝ} (hK : IsSmoothTorus (⊤ : ℕ∞) K)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume)) :
    AEStronglyMeasurable
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ ∫ y : UnitAddTorus (Fin d), K (p.2 - y) * G p.1 y)
      (μ.prod volume) := by
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  have he1 := MeasureTheory.measurePreserving_prodAssoc μ μT μT
  have he2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μT) (ν := μT))
  have he3 := (MeasureTheory.measurePreserving_prodAssoc μ μT μT).symm MeasurableEquiv.prodAssoc
  have hqmp : QuasiMeasurePreserving
      (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦ (q.1.1, q.2))
      ((μ.prod μT).prod μT) (μ.prod μT) :=
    Measure.quasiMeasurePreserving_fst.comp (he3.comp (he2.comp he1)).quasiMeasurePreserving
  have h1 : Continuous
      (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦ K (q.1.2 - q.2)) :=
    hK.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  exact (h1.aestronglyMeasurable.mul
    (hG.comp_quasiMeasurePreserving hqmp)).integral_prod_right'

private lemma coordPartialDeriv_integral_sub_mul {d : ℕ} {K f : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (hf : Integrable f volume) (i : Fin d)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun z ↦ ∫ y : UnitAddTorus (Fin d), K (z - y) * f y) x =
      ∫ y : UnitAddTorus (Fin d), coordPartialDeriv i K (x - y) * f y := by
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨C1, hC1⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (hK.coordPartialDeriv i).continuous.continuousOn
  have hsh : ∀ (h : ℝ) (y : UnitAddTorus (Fin d)),
      coordTranslate x i h - y = coordTranslate (x - y) i h := fun h y ↦ by
    simp only [coordTranslate_def, sub_eq_add_neg, add_assoc, add_comm (Pi.single i _) (-y)]
  let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun h y ↦ K (coordTranslate x i h - y) * f y
  let F' : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun h y ↦ coordPartialDeriv i K (coordTranslate x i h - y) * f y
  have hF_int : Integrable (F 0) volume :=
    (hf.norm.const_mul (max CK 0)).mono'
      ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        dsimp only [F]; rw [coordTranslate_zero, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hCK _ (Set.mem_univ _)).trans (le_max_left _ _))
          (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (((hK.coordPartialDeriv i).continuous.comp
      ((continuous_const : Continuous fun _ ↦ x).sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ by dsimp [F']; rw [coordTranslate_zero])
  have h_diff : ∀ᵐ y ∂volume, ∀ h ∈ (Set.univ : Set ℝ), HasDerivAt (F · y) (F' h y) h :=
    Eventually.of_forall fun y h _ ↦ by
      have hd := (hasDerivAt_coordTranslate (hK.differentiableCoord i) (x - y) h).mul_const (f y)
      simpa only [F, F', hsh] using hd
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun h ↦
      (hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
    hF_int hF'_meas
    (Eventually.of_forall fun y h _ ↦ by
      dsimp only [F']; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC1 _ (Set.mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _))
    (hf.norm.const_mul (max C1 0)) h_diff).2
  rw [coordPartialDeriv_def]
  exact hmain.deriv.trans
    (integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [F']; rw [coordTranslate_zero]))

private lemma laplacian_dim_one_eq (f : UnitAddTorus (Fin 1) → ℝ) (x : UnitAddTorus (Fin 1)) :
    laplacian f x = coordPartialDeriv 0 (coordPartialDeriv 0 f) x := by
  rw [laplacian_def, Fin.sum_univ_one]

private lemma dirichletEnergy_dim_one_eq (f : UnitAddTorus (Fin 1) → ℝ) :
    dirichletEnergy f = l2NormSq (coordPartialDeriv 0 f) := by
  rw [dirichletEnergy_def, l2NormSq_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by rw [gradNormSq_def, Fin.sum_univ_one])

private lemma coordPartialDeriv_mollifiedTimePrimitive_dim_one {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin 1) → Fin 1 → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin 1, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {θ₀ : UnitAddTorus (Fin 1) → ℝ} (hθ₀ : Integrable θ₀ volume)
    {θ : ℝ → UnitAddTorus (Fin 1) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ) :
    let K₁ := coordPartialDeriv 0 (@periodicMollifier 1 δ)
    let K₃ := coordPartialDeriv 0 (coordPartialDeriv 0 K₁)
    ∃ domD : ℝ → ℝ,
      Integrable domD (volume.restrict (Set.Ioc 0 T)) ∧
      (∀ s, 0 ≤ domD s) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ∀ x : UnitAddTorus (Fin 1),
        ‖coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x‖ ≤ domD s) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ∀ x : UnitAddTorus (Fin 1),
        coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x =
          -(∫ y, K₁ (x - y) * dotGrad (u s) (θ s) y) + κ * ∫ y, K₃ (x - y) * θ s y) ∧
      (∀ x : UnitAddTorus (Fin 1),
        IntervalIntegrable
          (fun s ↦ coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x) volume 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin 1),
        coordPartialDeriv 0 (mollifiedTimePrimitive δ κ u θ₀ θ t) x =
          coordPartialDeriv 0 (periodicMollify δ θ₀) x +
            ∫ s in (0 : ℝ)..t, coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x) := by
  intro K₁ K₃
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  have hdg_int := (memLp_dotGrad_spacetime hu hsol).integrable one_le_two
  have hK₁ : IsSmoothTorus (⊤ : ℕ∞) K₁ := (isSmoothTorus_periodicMollifier δ).coordPartialDeriv 0
  have hK₂ : IsSmoothTorus (⊤ : ℕ∞) (coordPartialDeriv 0 K₁) := hK₁.coordPartialDeriv 0
  have hK₃ : IsSmoothTorus (⊤ : ℕ∞) K₃ := hK₂.coordPartialDeriv 0
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hK₁.continuous.continuousOn
  obtain ⟨C3, hC3⟩ := isCompact_univ.exists_bound_of_continuousOn hK₃.continuous.continuousOn
  let domD : ℝ → ℝ := fun s ↦
    max C1 0 * (∫ y : UnitAddTorus (Fin 1), ‖dotGrad (u s) (θ s) y‖) +
      |κ| * max C3 0 * ∫ y : UnitAddTorus (Fin 1), ‖θ s y‖
  have hdom_int : Integrable domD μT :=
    (hdg_int.norm.integral_prod_left.const_mul (max C1 0)).add
      (hθ_int.norm.integral_prod_left.const_mul (|κ| * max C3 0))
  have hdom_nonneg : ∀ s, 0 ≤ domD s := fun s ↦
    add_nonneg (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _))
        (integral_nonneg fun _ ↦ norm_nonneg _))
  have hslice : ∀ᵐ s ∂μT,
      IsSmoothTorus (⊤ : ℕ∞) (mollifiedTimeRate δ κ u θ s) ∧
      (∀ z : UnitAddTorus (Fin 1),
        coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) z =
          -(∫ y, K₁ (z - y) * dotGrad (u s) (θ s) y) + κ * ∫ y, K₃ (z - y) * θ s y) ∧
      (∀ z : UnitAddTorus (Fin 1),
        ‖coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) z‖ ≤ domD s) := by
    filter_upwards [hθ_int.prod_right_ae, hdg_int.prod_right_ae] with s hθs' hdgs'
    have hθs : Integrable (θ s) volume := hθs'
    have hdgs : Integrable (dotGrad (u s) (θ s)) volume := hdgs'
    have hm_dg := isSmoothTorus_periodicMollify δ hdgs
    have hm_θ := isSmoothTorus_periodicMollify δ hθs
    have hlap_eq : laplacian (periodicMollify δ (θ s)) =
        coordPartialDeriv 0 (coordPartialDeriv 0 (periodicMollify δ (θ s))) :=
      funext (laplacian_dim_one_eq _)
    have hm_lap : IsSmoothTorus (⊤ : ℕ∞) (laplacian (periodicMollify δ (θ s))) := by
      rw [hlap_eq]; exact (hm_θ.coordPartialDeriv 0).coordPartialDeriv 0
    have hm_rate : IsSmoothTorus (⊤ : ℕ∞) (mollifiedTimeRate δ κ u θ s) := by
      rw [isSmoothTorus_iff, show mollifiedTimeRate δ κ u θ s ∘ mk =
          fun y ↦ -(periodicMollify δ (dotGrad (u s) (θ s)) ∘ mk) y +
            κ * (laplacian (periodicMollify δ (θ s)) ∘ mk) y from
        funext fun y ↦ mollifiedTimeRate_def δ κ u θ s (mk y)]
      exact (isSmoothTorus_iff.mp hm_dg).neg.add (contDiff_const.mul (isSmoothTorus_iff.mp hm_lap))
    have hform : ∀ z : UnitAddTorus (Fin 1),
        coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) z =
          -(∫ y, K₁ (z - y) * dotGrad (u s) (θ s) y) + κ * ∫ y, K₃ (z - y) * θ s y := fun z ↦ by
      rw [show mollifiedTimeRate δ κ u θ s = _ from funext (mollifiedTimeRate_def δ κ u θ s),
        coordPartialDeriv_add (fun x ↦ (hm_dg.differentiableCoord 0 x).neg)
          (fun x ↦ (hm_lap.differentiableCoord 0 x).const_mul κ),
        coordPartialDeriv_neg, coordPartialDeriv_smul, coordPartialDeriv_periodicMollify δ hdgs 0 z,
        show laplacian (periodicMollify δ (θ s)) =
            fun w ↦ ∫ y, coordPartialDeriv 0 K₁ (w - y) * θ s y
          from funext fun w ↦ (laplacian_dim_one_eq _ w).trans
            (coordPartialDeriv_coordPartialDeriv_periodicMollify δ hθs 0 0 w),
        coordPartialDeriv_integral_sub_mul hK₂ hθs 0 z]
    refine ⟨hm_rate, hform, fun z ↦ ?_⟩
    rw [hform z]
    have hb1 := norm_conv_sub_le hK₁.continuous (fun w ↦ hC1 w (Set.mem_univ w)) hdgs z
    have hb3 : ‖κ * ∫ y, K₃ (z - y) * θ s y‖ ≤ |κ| * max C3 0 * ∫ y, ‖θ s y‖ := by
      rw [norm_mul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_conv_sub_le hK₃.continuous (fun w ↦ hC3 w (Set.mem_univ w)) hθs z) (abs_nonneg κ)
    have htri := norm_add_le (-(∫ y, K₁ (z - y) * dotGrad (u s) (θ s) y))
      (κ * ∫ y, K₃ (z - y) * θ s y)
    rw [norm_neg] at htri
    exact htri.trans (add_le_add hb1 hb3)
  have hrate_ivl := (ae_periodicMollify_eq_mollifiedTimePrimitive hT hu hu_div hθ₀ hsol δ).1
  have hpd_meas : ∀ x : UnitAddTorus (Fin 1),
      AEStronglyMeasurable
        (fun s ↦ coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x) μT := fun x ↦
    (((hK₁.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul
      hdg_int.aestronglyMeasurable).integral_prod_right'.neg.add
      (((hK₃.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul
        hθ_int.aestronglyMeasurable).integral_prod_right'.const_mul κ)).congr
      (hslice.mono fun _ hs ↦ (hs.2.1 x).symm)
  have hpd_ivl : ∀ x : UnitAddTorus (Fin 1),
      IntervalIntegrable (fun s ↦ coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x) volume 0 T :=
    fun x ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hdom_int.mono' (hpd_meas x) (hslice.mono fun _ hs ↦ hs.2.2 x))
  refine ⟨domD, hdom_int, hdom_nonneg, hslice.mono fun _ hs ↦ hs.2.2,
    hslice.mono fun _ hs ↦ hs.2.1, hpd_ivl, ?_⟩
  intro t ht x
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hμt_le : μt ≤ μT := Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  let F : ℝ → ℝ → ℝ := fun h s ↦ mollifiedTimeRate δ κ u θ s (coordTranslate x 0 h)
  let F' : ℝ → ℝ → ℝ :=
    fun h s ↦ coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) (coordTranslate x 0 h)
  have hF_int_all : ∀ h : ℝ, Integrable (F h) μt := fun h ↦ by
    have hT_int : Integrable (F h) μT :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hrate_ivl (coordTranslate x 0 h))
    exact hT_int.mono_measure hμt_le
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun h ↦ (hF_int_all h).aestronglyMeasurable) (hF_int_all 0)
    (((hpd_meas x).mono_measure hμt_le).congr
      (Eventually.of_forall fun s ↦ by dsimp [F']; rw [coordTranslate_zero]))
    (Filter.Eventually.mono (ae_mono hμt_le hslice) fun _ hs h _ ↦ hs.2.2 (coordTranslate x 0 h))
    (hdom_int.mono_measure hμt_le)
    (Filter.Eventually.mono (ae_mono hμt_le hslice) fun _ hs h _ ↦
      hasDerivAt_coordTranslate (hs.1.differentiableCoord 0) x h)).2
  have hd_tot : HasDerivAt (fun h ↦ mollifiedTimePrimitive δ κ u θ₀ θ t (coordTranslate x 0 h))
      (coordPartialDeriv 0 (periodicMollify δ θ₀) x + ∫ s, F' 0 s ∂μt) 0 := by
    have heq : (fun h ↦ mollifiedTimePrimitive δ κ u θ₀ θ t (coordTranslate x 0 h)) =
        fun h ↦ periodicMollify δ θ₀ (coordTranslate x 0 h) + ∫ s, F h s ∂μt :=
      funext fun h ↦ by rw [mollifiedTimePrimitive_def, intervalIntegral.integral_of_le ht.1]
    rw [heq]
    exact (((isSmoothTorus_periodicMollify δ hθ₀).differentiableCoord 0 x).hasDerivAt).add hd_int
  rw [coordPartialDeriv_def, hd_tot.deriv, intervalIntegral.integral_of_le ht.1]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp [F']; rw [coordTranslate_zero])

private lemma spatial_diss_nonpos_of_const_drift {v κ : ℝ} (hκ : 0 ≤ κ)
    {w : UnitAddTorus (Fin 1) → ℝ} (hw : IsSmoothTorus (⊤ : ℕ∞) w) :
    (∫ x : UnitAddTorus (Fin 1),
      2 * w x * (-v * coordPartialDeriv 0 w x +
        κ * coordPartialDeriv 0 (coordPartialDeriv 0 w) x)) ≤ 0 := by
  have hsq_sm : IsSmoothTorus (⊤ : ℕ∞) (fun y ↦ (w y) ^ 2) :=
    isSmoothTorus_iff.mpr ((isSmoothTorus_iff.mp hw).pow 2)
  have h1 : (fun x : UnitAddTorus (Fin 1) ↦
      2 * w x * (-v * coordPartialDeriv 0 w x +
        κ * coordPartialDeriv 0 (coordPartialDeriv 0 w) x)) =
      fun x ↦ -v * coordPartialDeriv 0 (fun y ↦ (w y) ^ 2) x +
        (2 * κ) * (coordPartialDeriv 0 (coordPartialDeriv 0 w) x * w x) := funext fun x ↦ by
    have hsq : coordPartialDeriv 0 (fun y ↦ (w y) ^ 2) x = 2 * w x * coordPartialDeriv 0 w x := by
      have hm := coordPartialDeriv_mul (hw.differentiableCoord 0) (hw.differentiableCoord 0) x
      simpa only [sq] using hm.trans (by ring)
    rw [hsq]; ring
  have hint1 : Integrable
      (fun x : UnitAddTorus (Fin 1) ↦ -v * coordPartialDeriv 0 (fun y ↦ (w y) ^ 2) x) volume :=
    integrable_of_continuous_sharp ((hsq_sm.coordPartialDeriv 0).continuous.const_mul (-v))
  have hint2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
      (2 * κ) * (coordPartialDeriv 0 (coordPartialDeriv 0 w) x * w x)) volume :=
    integrable_of_continuous_sharp
      ((((hw.coordPartialDeriv 0).coordPartialDeriv 0).continuous.mul
        hw.continuous).const_mul (2 * κ))
  have hibp := integral_coordPartialDeriv_mul (hw.coordPartialDeriv 0).continuous hw.continuous
    ((hw.coordPartialDeriv 0).differentiableCoord 0) (hw.differentiableCoord 0)
    ((hw.coordPartialDeriv 0).coordPartialDeriv 0).continuous (hw.coordPartialDeriv 0).continuous
  rw [h1, integral_add hint1 hint2, integral_const_mul,
    integral_coordPartialDeriv_eq_zero (hsq_sm.differentiableCoord 0)
      (hsq_sm.coordPartialDeriv 0).continuous,
    mul_zero, zero_add, integral_const_mul, hibp]
  have hnn : 0 ≤ ∫ x : UnitAddTorus (Fin 1), coordPartialDeriv 0 w x * coordPartialDeriv 0 w x :=
    integral_nonneg fun _ ↦ mul_self_nonneg _
  nlinarith

private lemma l2NormSq_W_le_of_chain_dim_one {τ : ℝ} (hτ : 0 < τ)
    {g₀ : UnitAddTorus (Fin 1) → ℝ} (hg₀_l2 : MemLp g₀ 2 volume)
    (W : ℝ → UnitAddTorus (Fin 1) → ℝ) (fRate : UnitAddTorus (Fin 1) → ℝ → ℝ)
    (domD : ℝ → ℝ) {MW δ : ℝ}
    (hdom_int : Integrable domD (volume.restrict (Set.Ioc 0 τ)))
    (hdom_bound : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 τ),
      ∀ x : UnitAddTorus (Fin 1), ‖fRate x s‖ ≤ domD s)
    (hW_eq : ∀ s ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin 1),
      W s x = periodicMollify δ g₀ x + ∫ r in (0 : ℝ)..s, fRate x r)
    (hfRate_ivl : ∀ x : UnitAddTorus (Fin 1), IntervalIntegrable (fRate x) volume 0 τ)
    (hW_bdd : ∀ s ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin 1), ‖W s x‖ ≤ MW)
    (hW_meas : AEStronglyMeasurable (Function.uncurry W)
      ((volume.restrict (Set.Ioc 0 τ)).prod volume))
    (hfR_meas : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin 1) ↦ fRate p.2 p.1)
      ((volume.restrict (Set.Ioc 0 τ)).prod volume))
    (hae_nonpos : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 τ),
      (∫ x : UnitAddTorus (Fin 1), 2 * W s x * fRate x s) ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 τ) :
    l2NormSq (W t) ≤ l2NormSq g₀ := by
  let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have ht_icc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, ht.2⟩
  have hμt_le : μt ≤ μτ := Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  have hg₀_int : Integrable g₀ volume := hg₀_l2.integrable one_le_two
  have hchain_x : ∀ x : UnitAddTorus (Fin 1),
      (W t x) ^ 2 = (periodicMollify δ g₀ x) ^ 2 + ∫ s, (2 * W s x * fRate x s) ∂μt := fun x ↦ by
    have hcr := (comp_primitive_eq_add_integral (Φ := fun y : ℝ ↦ y ^ 2) hτ.le
      (contDiff_id.pow 2) (periodicMollify δ g₀ x) (hfRate_ivl x) ht_icc).2
    dsimp only at hcr
    rw [← hW_eq t ht_icc x] at hcr
    rw [hcr, intervalIntegral.integral_of_le ht.1.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hdΦ : deriv (fun z : ℝ ↦ z ^ 2) (W s x) = 2 * W s x := by
      simp [(hasDerivAt_pow 2 (W s x)).deriv]
    rw [← hW_eq s ⟨hs.1.le, hs.2.trans ht.2⟩ x, hdΦ]
  let H : ℝ → UnitAddTorus (Fin 1) → ℝ := fun s x ↦ 2 * W s x * fRate x s
  have hH_int : Integrable (Function.uncurry H) (μt.prod volume) := by
    refine (((hdom_int.mono_measure hμt_le).const_mul (2 * MW)).mul_prod
      (integrable_const (1 : ℝ))).mono'
      (((hW_meas.const_mul 2).mul hfR_meas).mono_measure (Measure.prod_mono hμt_le le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_fst.ae (ae_mono hμt_le hdom_bound)]
      with p hp_mem hp_dom
    change ‖2 * W p.1 p.2 * fRate p.2 p.1‖ ≤ ((2 * MW) * domD p.1) * 1
    have hMW_nonneg : 0 ≤ MW := (norm_nonneg (W t 0)).trans (hW_bdd t ht_icc 0)
    rw [mul_one, norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hW_bdd p.1 ⟨hp_mem.1.le, hp_mem.2.trans ht.2⟩ p.2) zero_le_two)
      (hp_dom p.2) (norm_nonneg _) (by positivity)
  have hH_right : Integrable (fun x : UnitAddTorus (Fin 1) ↦ ∫ s, (2 * W s x * fRate x s) ∂μt)
      volume := hH_int.integral_prod_right
  have hint_Wt : l2NormSq (W t) =
      l2NormSq (periodicMollify δ g₀) + ∫ s, (∫ x : UnitAddTorus (Fin 1), H s x) ∂μt := by
    rw [l2NormSq_def, l2NormSq_def, show (fun x ↦ (W t x) ^ 2) = _ from funext hchain_x,
      integral_add (f := fun x ↦ (periodicMollify δ g₀ x) ^ 2)
        (integrable_of_continuous_sharp
          ((isSmoothTorus_periodicMollify δ hg₀_int).continuous.pow 2))
        hH_right]
    exact congrArg (l2NormSq (periodicMollify δ g₀) + ·)
      (MeasureTheory.integral_integral_swap hH_int).symm
  have hμt_fin : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hnonpos_t : (∫ s, (∫ x : UnitAddTorus (Fin 1), H s x) ∂μt) ≤ 0 := by
    simpa using integral_mono_ae hH_int.integral_prod_left (integrable_const (0 : ℝ))
      (ae_mono hμt_le hae_nonpos)
  exact (by linarith : l2NormSq (W t) ≤ l2NormSq (periodicMollify δ g₀)).trans
    (l2NormSq_periodicMollify_le δ hg₀_l2)

private lemma ae_l2NormSq_periodicMollify_grad_le_of_dim_one {τ T κ : ℝ} (hτ : 0 < τ)
    (hτT : τ < T) {α : ℝ≥0} {u : ℝ → UnitAddTorus (Fin 1) → Fin 1 → ℝ}
    (hu : IsAdmissibleSingularVelocity τ T α u) {θ₀ g₀ : UnitAddTorus (Fin 1) → ℝ}
    (hθ₀_l2 : MemLp θ₀ 2 volume) (hg₀_l2 : MemLp g₀ 2 volume)
    (hibp₀ : ∀ φ : UnitAddTorus (Fin 1) → ℝ, IsSmoothTorus (⊤ : ℕ∞) φ →
      (∫ x : UnitAddTorus (Fin 1), θ₀ x * coordPartialDeriv 0 φ x) =
        - ∫ x : UnitAddTorus (Fin 1), g₀ x * φ x)
    (hκ : 0 ≤ κ) {θ : ℝ → UnitAddTorus (Fin 1) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 τ),
      l2NormSq (periodicMollify δ (coordPartialDeriv 0 (θ t))) ≤ l2NormSq g₀ := by
  have hT : 0 < T := hτ.trans hτT
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hμ_le : μτ ≤ μT := Measure.restrict_mono (Set.Ioc_subset_Ioc_right hτT.le) le_rfl
  have hθ₀_int : Integrable θ₀ volume := hθ₀_l2.integrable one_le_two
  have hg₀_int : Integrable g₀ volume := hg₀_l2.integrable one_le_two
  have hu_linfty := (isAdmissibleSingularVelocity_iff.mp hu).2.2.2
  have hu_ae := hu.ae_smooth_and_divergenceFree
  obtain ⟨_, hae_prim⟩ :=
    ae_periodicMollify_eq_mollifiedTimePrimitive hT hu_linfty hu_ae hθ₀_int hsol δ
  obtain ⟨domD, hdom_int, hdom_nonneg, hdom_bound, hpd_formula, hpd_ivl, hW_prim⟩ :=
    coordPartialDeriv_mollifiedTimePrimitive_dim_one hT hu_linfty hu_ae hθ₀_int hsol δ
  let W : ℝ → UnitAddTorus (Fin 1) → ℝ :=
    fun s x ↦ coordPartialDeriv 0 (mollifiedTimePrimitive δ κ u θ₀ θ s) x
  let fRate : UnitAddTorus (Fin 1) → ℝ → ℝ :=
    fun x s ↦ coordPartialDeriv 0 (mollifiedTimeRate δ κ u θ s) x
  have hW_eq : ∀ s ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin 1),
      W s x = periodicMollify δ g₀ x + ∫ r in (0 : ℝ)..s, fRate x r := fun s hs x ↦ by
    rw [show W s x = coordPartialDeriv 0 (mollifiedTimePrimitive δ κ u θ₀ θ s) x from rfl,
      hW_prim s ⟨hs.1, hs.2.trans hτT.le⟩ x,
      coordPartialDeriv_periodicMollify_eq_of_ibp δ hθ₀_int 0 hibp₀ x]
  have hfRate_ivl : ∀ x : UnitAddTorus (Fin 1), IntervalIntegrable (fRate x) volume 0 τ :=
    fun x ↦ (hpd_ivl x).mono_set
      (by rw [Set.uIcc_of_le hτ.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hτT.le)
  obtain ⟨Cg₀, hCg₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmoothTorus_periodicMollify δ hg₀_int).continuous.continuousOn
  let MW : ℝ := max Cg₀ 0 + ∫ r, domD r ∂μτ
  have hW_bdd : ∀ s ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin 1), ‖W s x‖ ≤ MW := fun s hs x ↦ by
    rw [hW_eq s hs x, intervalIntegral.integral_of_le hs.1]
    refine (norm_add_le _ _).trans (add_le_add
      ((hCg₀ x (Set.mem_univ x)).trans (le_max_left _ _))
      ((norm_integral_le_integral_norm _).trans ?_))
    have hμs_le : volume.restrict (Set.Ioc 0 s) ≤ μτ :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs.2) le_rfl
    have hf_int_s : Integrable (fRate x) (volume.restrict (Set.Ioc 0 s)) := by
      have hf_int_τ : Integrable (fRate x) μτ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mp (hfRate_ivl x)
      exact hf_int_τ.mono_measure hμs_le
    exact (integral_mono_ae hf_int_s.norm ((hdom_int.mono_measure hμ_le).mono_measure hμs_le)
      (Filter.Eventually.mono (ae_mono (hμs_le.trans hμ_le) hdom_bound) fun _ hr ↦ hr x)).trans
      (setIntegral_mono_set (hdom_int.mono_measure hμ_le)
        (Eventually.of_forall hdom_nonneg) (Set.Ioc_subset_Ioc_right hs.2).eventuallySubset)
  have hae_ioo : ∀ᵐ s ∂μτ, s ∈ Set.Ioo 0 τ := by
    dsimp only [μτ]; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  have hsol_iff := isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol
  have hae_W_slice : ∀ᵐ s ∂μτ,
      (∀ x : UnitAddTorus (Fin 1), W s x = periodicMollify δ (coordPartialDeriv 0 (θ s)) x) ∧
      (∫ x : UnitAddTorus (Fin 1), 2 * W s x * fRate x s) ≤ 0 := by
    filter_upwards [hae_ioo, ae_mono hμ_le hu_ae, ae_mono hμ_le hae_prim,
      ae_mono hμ_le hθ_int.prod_right_ae, ae_mono hμ_le hsol_iff.2.2.2.2]
      with s _ ⟨hu_sm, hu_df⟩ hprim_s hθs' hibp_s
    have hθs : Integrable (θ s) volume := hθs'
    have hWs_eq : W s = coordPartialDeriv 0 (periodicMollify δ (θ s)) := by
      ext x; simp only [W, funext hprim_s]
    have hWs_sm : IsSmoothTorus (⊤ : ℕ∞) (W s) :=
      hWs_eq ▸ (isSmoothTorus_periodicMollify δ hθs).coordPartialDeriv 0
    have hWs_comm : ∀ x, W s x = periodicMollify δ (coordPartialDeriv 0 (θ s)) x := fun x ↦
      hWs_eq ▸ coordPartialDeriv_periodicMollify_eq_of_ibp δ hθs 0 (hibp_s 0) x
    have hu_const : ∀ y : UnitAddTorus (Fin 1), u s y 0 = u s 0 0 :=
      apply_eq_zero_apply_of_isDivergenceFree_dim_one hu_df
    have hdg_eq : dotGrad (u s) (θ s) = fun y ↦ u s 0 0 * coordPartialDeriv 0 (θ s) y :=
      funext fun y ↦ by rw [dotGrad_def, Fin.sum_univ_one, hu_const y]
    have hrate_eq : mollifiedTimeRate δ κ u θ s =
        fun y ↦ -(u s 0 0) * W s y + κ * coordPartialDeriv 0 (W s) y := funext fun y ↦ by
      rw [mollifiedTimeRate_def, hdg_eq, periodicMollify_smul, ← hWs_comm y,
        laplacian_dim_one_eq, ← hWs_eq]; ring
    have hfR_s : ∀ x, fRate x s = -(u s 0 0) * coordPartialDeriv 0 (W s) x +
        κ * coordPartialDeriv 0 (coordPartialDeriv 0 (W s)) x :=
      fun x ↦ by
        dsimp [fRate]
        rw [hrate_eq, coordPartialDeriv_add (fun y ↦ (hWs_sm.differentiableCoord 0 y).const_mul _)
          (fun y ↦ ((hWs_sm.coordPartialDeriv 0).differentiableCoord 0 y).const_mul κ),
          coordPartialDeriv_smul, coordPartialDeriv_smul]
    refine ⟨hWs_comm, ?_⟩
    simp_rw [hfR_s]
    exact spatial_diss_nonpos_of_const_drift hκ hWs_sm
  have hK₀ : IsSmoothTorus (⊤ : ℕ∞) (@periodicMollifier 1 δ) := isSmoothTorus_periodicMollifier δ
  have hK₁ : IsSmoothTorus (⊤ : ℕ∞) (coordPartialDeriv 0 (@periodicMollifier 1 δ)) :=
    hK₀.coordPartialDeriv 0
  have hW_meas : AEStronglyMeasurable (Function.uncurry W) (μτ.prod volume) :=
    (aestronglyMeasurable_spacetime_conv hK₀
      ((hsol_iff.2.2.2.1 0).aestronglyMeasurable.mono_measure
        (Measure.prod_mono hμ_le le_rfl))).congr
      (Filter.Eventually.mono (Measure.quasiMeasurePreserving_fst.ae hae_W_slice)
        fun p hp ↦ (hp.1 p.2).symm)
  have hfR_meas : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin 1) ↦ fRate p.2 p.1)
      (μτ.prod volume) := by
    have hdg_int := (memLp_dotGrad_spacetime hu_linfty hsol).integrable one_le_two
    refine ((aestronglyMeasurable_spacetime_conv hK₁
        (hdg_int.aestronglyMeasurable.mono_measure (Measure.prod_mono hμ_le le_rfl))).neg.add
      ((aestronglyMeasurable_spacetime_conv ((hK₁.coordPartialDeriv 0).coordPartialDeriv 0)
        (hθ_int.aestronglyMeasurable.mono_measure (Measure.prod_mono hμ_le le_rfl))).const_mul
          κ)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mono hμ_le hpd_formula)] with p hp
    exact (hp p.2).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_W_slice] with t ht ⟨hWt_comm, _⟩
  have hle := l2NormSq_W_le_of_chain_dim_one hτ hg₀_l2 W fRate domD
    (hdom_int.mono_measure hμ_le) (ae_mono hμ_le hdom_bound) hW_eq hfRate_ivl hW_bdd
    hW_meas hfR_meas (hae_W_slice.mono fun _ hs ↦ hs.2) ht
  rwa [show periodicMollify δ (coordPartialDeriv 0 (θ t)) = W t from (funext hWt_comm).symm]

private lemma l2NormSq_mollify_sub_and_young {d : ℕ} (δ : ℝ) {h : UnitAddTorus (Fin d) → ℝ}
    (hh : MemLp h 2 volume) :
    l2NormSq (fun x ↦ periodicMollify δ h x - h x) ≤ 4 * l2NormSq h ∧
      ∀ {η : ℝ}, 0 < η →
        η * l2NormSq h ≤
          (η + η ^ 2) * l2NormSq (periodicMollify δ h) +
            (1 + η) * l2NormSq (fun x ↦ periodicMollify δ h x - h x) := by
  have hm_lp := (isSmoothTorus_periodicMollify δ (hh.integrable one_le_two)).memLp 2
  have hm_sq : Integrable (fun x ↦ (periodicMollify δ h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hm_lp.aestronglyMeasurable).mp hm_lp
  have hh_sq : Integrable (fun x ↦ (h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have hd_lp : MemLp (fun x ↦ periodicMollify δ h x - h x) 2 volume := hm_lp.sub hh
  have hd_sq : Integrable (fun x ↦ (periodicMollify δ h x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hd_lp.aestronglyMeasurable).mp hd_lp
  refine ⟨?_, fun {η} _ ↦ ?_⟩
  · have hle : (∫ x, (periodicMollify δ h x - h x) ^ 2) ≤
        ∫ x, (2 * (periodicMollify δ h x) ^ 2 + 2 * (h x) ^ 2) :=
      integral_mono hd_sq ((hm_sq.const_mul 2).add (hh_sq.const_mul 2)) fun x ↦ by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (periodicMollify δ h x + h x)]
    rw [integral_add (f := fun x ↦ 2 * (periodicMollify δ h x) ^ 2)
        (g := fun x ↦ 2 * (h x) ^ 2) (hm_sq.const_mul 2) (hh_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hle
    have hc := l2NormSq_periodicMollify_le δ hh
    rw [l2NormSq_def, l2NormSq_def] at hc ⊢
    linarith
  · have h1 : (∫ x, η * (h x) ^ 2) ≤
        ∫ x, ((η + η ^ 2) * (periodicMollify δ h x) ^ 2 +
          (1 + η) * (periodicMollify δ h x - h x) ^ 2) :=
      integral_mono (hh_sq.const_mul η)
        ((hm_sq.const_mul (η + η ^ 2)).add (hd_sq.const_mul (1 + η))) fun x ↦ by
        dsimp only [Pi.add_apply]
        have hident : (η + η ^ 2) * (periodicMollify δ h x) ^ 2 +
            (1 + η) * (periodicMollify δ h x - h x) ^ 2 - η * (h x) ^ 2 =
            (η * periodicMollify δ h x + (periodicMollify δ h x - h x)) ^ 2 := by ring
        linarith [sq_nonneg (η * periodicMollify δ h x + (periodicMollify δ h x - h x))]
    rw [integral_const_mul, integral_add
        (f := fun x ↦ (η + η ^ 2) * (periodicMollify δ h x) ^ 2)
        (g := fun x ↦ (1 + η) * (periodicMollify δ h x - h x) ^ 2)
        (hm_sq.const_mul _) (hd_sq.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    simpa only [l2NormSq_def] using h1

end DimOneHelpers

/-- One-dimensional Dirichlet energy bound: for any admissible singular-time velocity `u` on
`[0, T)` (`0 < τ < T`), any initial datum `θ₀ ∈ L^2(𝕋^1)` with weak derivative `g₀ ∈ L^2(𝕋^1)`,
any viscosity `κ ≥ 0`, and any weak energy advection-diffusion solution `θ` on `[0, T] × 𝕋^1`,
the integrated Dirichlet energy on `[0, τ]` satisfies
`∫ t in 0..τ, dirichletEnergy (θ t) ≤ τ * l2NormSq g₀`. -/
theorem integral_dirichletEnergy_le_of_dim_one {τ T κ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {α : ℝ≥0} {u : ℝ → UnitAddTorus (Fin 1) → Fin 1 → ℝ}
    (hu : IsAdmissibleSingularVelocity τ T α u)
    {θ₀ g₀ : UnitAddTorus (Fin 1) → ℝ}
    (hθ₀_l2 : MemLp θ₀ 2 volume) (hg₀_l2 : MemLp g₀ 2 volume)
    (hibp₀ : ∀ φ : UnitAddTorus (Fin 1) → ℝ, IsSmoothTorus (⊤ : ℕ∞) φ →
      (∫ x : UnitAddTorus (Fin 1), θ₀ x * coordPartialDeriv 0 φ x) =
        - ∫ x : UnitAddTorus (Fin 1), g₀ x * φ x)
    (hκ : 0 ≤ κ) {θ : ℝ → UnitAddTorus (Fin 1) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (∫ t in (0 : ℝ)..τ, dirichletEnergy (θ t)) ≤ τ * l2NormSq g₀ := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hμ_le : μτ ≤ μT := Measure.restrict_mono (Set.Ioc_subset_Ioc_right hτT.le) le_rfl
  let G : ℝ → UnitAddTorus (Fin 1) → ℝ := fun t x ↦ coordPartialDeriv 0 (θ t) x
  have hG_lp : MemLp (Function.uncurry G) 2 (μτ.prod volume) :=
    ((isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1 0).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  have hG_sq_prod : Integrable (Function.uncurry fun t (x : UnitAddTorus (Fin 1)) ↦ (G t x) ^ 2)
      (μτ.prod volume) := (memLp_two_iff_integrable_sq hG_lp.aestronglyMeasurable).mp hG_lp
  have hae_G_slice : ∀ᵐ t ∂μτ, MemLp (G t) 2 volume := by
    filter_upwards [(hG_lp.integrable one_le_two).prod_right_ae, hG_sq_prod.prod_right_ae]
      with t h1 h2
    exact (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2
  let δSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δSeq n := fun n ↦ by dsimp [δSeq]; positivity
  have hδ_lim : Tendsto δSeq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  let D : ℕ → ℝ :=
    fun n ↦ ∫ t, l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x) ∂μτ
  have hD_lim : Tendsto D atTop (nhds 0) := by
    simpa only [D, μτ, intervalIntegral.integral_of_le hτ.le] using
      tendsto_spacetime_l2_periodicMollify_sub_zero hτ.le hG_lp hδ_pos hδ_lim
  have hD_int : ∀ n : ℕ,
      Integrable (fun t ↦ l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x)) μτ :=
    fun n ↦ by
      have hm_conv : AEStronglyMeasurable
          (Function.uncurry fun t x ↦ periodicMollify (δSeq n) (G t) x) (μτ.prod volume) :=
        (aestronglyMeasurable_spacetime_conv
          (isSmoothTorus_periodicMollifier (δSeq n)) hG_lp.aestronglyMeasurable).congr
          (Eventually.of_forall fun p ↦ (periodicMollify_def (δSeq n) (G p.1) p.2).symm)
      refine (hG_sq_prod.integral_prod_left.const_mul 4).mono'
        ((hm_conv.sub hG_lp.aestronglyMeasurable).pow 2).integral_prod_right' ?_
      filter_upwards [hae_G_slice] with t ht
      rw [Real.norm_of_nonneg (l2NormSq_nonneg _)]
      exact (l2NormSq_mollify_sub_and_young (δSeq n) ht).1.trans (by rw [l2NormSq_def]; rfl)
  have hyoung : ∀ {η : ℝ}, 0 < η →
      (∫ t in (0 : ℝ)..τ, dirichletEnergy (θ t)) ≤ (1 + η) * (τ * l2NormSq g₀) := by
    intro η hη
    have hbound_n : ∀ n : ℕ,
        η * (∫ t in (0 : ℝ)..τ, dirichletEnergy (θ t)) ≤
          (η + η ^ 2) * (τ * l2NormSq g₀) + (1 + η) * D n := fun n ↦ by
      have hae_le := ae_l2NormSq_periodicMollify_grad_le_of_dim_one hτ hτT hu hθ₀_l2 hg₀_l2
        hibp₀ hκ hsol (δSeq n)
      have hae_pt : ∀ᵐ t ∂μτ, η * l2NormSq (G t) ≤
          (η + η ^ 2) * l2NormSq g₀ +
            (1 + η) * l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x) := by
        filter_upwards [hae_G_slice, hae_le] with t ht ht_g0
        have h1 := (l2NormSq_mollify_sub_and_young (δSeq n) ht).2 hη
        have h2 := mul_le_mul_of_nonneg_left ht_g0 (by positivity : 0 ≤ η + η ^ 2)
        linarith
      have hG_t_int : Integrable (fun t ↦ l2NormSq (G t)) μτ := hG_sq_prod.integral_prod_left
      have hint_t : (∫ t, η * l2NormSq (G t) ∂μτ) ≤
          ∫ t, ((η + η ^ 2) * l2NormSq g₀ +
            (1 + η) * l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x)) ∂μτ :=
        integral_mono_ae (hG_t_int.const_mul η)
          ((integrableOn_const measure_Ioc_lt_top.ne).add ((hD_int n).const_mul (1 + η))) hae_pt
      rw [integral_const_mul, integral_add
          (f := fun _ ↦ (η + η ^ 2) * l2NormSq g₀)
          (g := fun t ↦ (1 + η) * l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x))
          (integrableOn_const measure_Ioc_lt_top.ne) ((hD_int n).const_mul (1 + η)),
        integral_const_mul, integral_const_mul] at hint_t
      have hc_int : (∫ _ : ℝ, l2NormSq g₀ ∂μτ) = τ * l2NormSq g₀ := by
        simp [μτ, Real.volume_real_Ioc_of_le hτ.le]
      have hlhs : (∫ t in (0 : ℝ)..τ, dirichletEnergy (θ t)) =
          ∫ t, l2NormSq (G t) ∂μτ := by
        rw [intervalIntegral.integral_of_le hτ.le]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ dirichletEnergy_dim_one_eq (θ t))
      rw [hc_int, ← hlhs] at hint_t
      exact hint_t
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (η + η ^ 2) * (τ * l2NormSq g₀) + (1 + η) * D n)
        atTop (nhds ((η + η ^ 2) * (τ * l2NormSq g₀))) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hD_lim.const_mul (1 + η))
    have hlim_le := ge_of_tendsto hrhs_lim (Eventually.of_forall hbound_n)
    exact le_of_mul_le_mul_left (by linarith : η * _ ≤ η * ((1 + η) * (τ * l2NormSq g₀))) hη
  by_contra hlt
  push Not at hlt
  set E := ∫ t in (0 : ℝ)..τ, dirichletEnergy (θ t)
  set B := τ * l2NormSq g₀
  have hB_nonneg : 0 ≤ B := mul_nonneg hτ.le (l2NormSq_nonneg g₀)
  let η₀ : ℝ := (E - B) / (2 * (B + 1))
  have hη₀_pos : 0 < η₀ := div_pos (sub_pos.mpr hlt) (by positivity)
  have hle := hyoung hη₀_pos
  have h1 : η₀ * B ≤ η₀ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hη₀_pos.le
  have h2 : η₀ * (B + 1) = (E - B) / 2 := by
    dsimp [η₀]; field_simp [show B + 1 ≠ 0 by positivity]
  linarith

/-- Impossibility of anomalous dissipation on `UnitAddTorus (Fin 1)` for `H^1(𝕋^1)` initial data
and admissible singular-time velocities (`0 < τ < T`). -/
theorem not_hasAnomalousDissipation_dim_one_of_memH1 {τ T : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {α : ℝ≥0} {u : ℝ → UnitAddTorus (Fin 1) → Fin 1 → ℝ}
    (hu : IsAdmissibleSingularVelocity τ T α u)
    {θ₀ : UnitAddTorus (Fin 1) → ℝ} (hθ₀ : MemH1 θ₀)
    {θFam : ℝ → ℝ → UnitAddTorus (Fin 1) → ℝ}
    (hsol : ∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ (θFam κ)) :
    Tendsto (fun κ : ℝ ↦ cumulativeDissipation κ τ (θFam κ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ c : ℝ, ¬ HasAnomalousDissipation τ c θFam := by
  obtain ⟨hθ₀_l2, g, hg_l2, hibp⟩ := memH1_iff.mp hθ₀
  have hbound : ∀ κ > 0, (∫ t in (0 : ℝ)..τ, dirichletEnergy (θFam κ t)) ≤ τ * l2NormSq (g 0) :=
    fun κ hκ ↦ integral_dirichletEnergy_le_of_dim_one hτ hτT hu hθ₀_l2 (hg_l2 0) (hibp 0) hκ.le
      (hsol κ hκ)
  exact ⟨tendsto_cumulativeDissipation_zero_of_energy_bound hτ.le hbound,
    not_hasAnomalousDissipation_of_energy_bound hτ.le hbound⟩

/-- Dimension-one sharpness for time-reversed admissible half-interval velocities (`τ = T / 2`)
and `H^2(𝕋^1)` initial data, showing that the spatial dimension hypothesis `2 ≤ d` for anomalous
dissipation cannot be relaxed to `d = 1`. -/
theorem not_hasAnomalousDissipation_dim_one_timeReversed_of_memH2 {T : ℝ} (hT : 0 < T)
    {α : ℝ≥0} {uStar : ℝ → UnitAddTorus (Fin 1) → Fin 1 → ℝ}
    (huStar : IsAdmissibleHalfTimeVelocity T α uStar)
    {θ₀ : UnitAddTorus (Fin 1) → ℝ} (hθ₀ : MemH2 θ₀)
    {θFam : ℝ → ℝ → UnitAddTorus (Fin 1) → ℝ}
    (hsol : ∀ κ > 0,
      IsWeakEnergyAdvectionDiffusionSolution T κ (timeReversedVelocity T uStar) θ₀ (θFam κ)) :
    Tendsto (fun κ : ℝ ↦ cumulativeDissipation κ (T / 2) (θFam κ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ c : ℝ, ¬ HasAnomalousDissipation (T / 2) c θFam :=
  not_hasAnomalousDissipation_dim_one_of_memH1 (by linarith) (by linarith)
    (isAdmissibleSingularVelocity_timeReversedVelocity huStar) hθ₀.memH1 hsol

/-! ### Spatially Lipschitz drift-gradient Grönwall bound ($\alpha = 1$ endpoint) -/

section LipschitzDriftHelpers

variable {d : ℕ}

private lemma isSmoothTorus_slice_of_contDiffOn_Icc {τ : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2))
      (Set.Icc 0 τ ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    IsSmoothTorus (⊤ : ℕ∞) (ψ t) :=
  isSmoothTorus_iff.mpr <| contDiffOn_univ.mp <|
    hψ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ ↦ ⟨ht, Set.mem_univ y⟩

private lemma coordPartialDeriv_comm_of_isSmoothTorus {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (i j : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      coordPartialDeriv j (coordPartialDeriv i f) x := by
  obtain ⟨y₀, rfl⟩ := surjective_mk x
  let F : (Fin d → ℝ) → ℝ := f ∘ mk
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := isSmoothTorus_iff.mp hf
  have hF' : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ F y₀ := (hF.contDiffAt).isSymmSndFDerivAt (by simp)
  have hcalc : ∀ a b : Fin d,
      coordPartialDeriv a (coordPartialDeriv b f) (mk y₀) =
        fderiv ℝ (fderiv ℝ F) y₀ (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    rw [(hf.coordPartialDeriv b).coordPartialDeriv_mk a y₀,
      show coordPartialDeriv b f ∘ mk = fun y ↦ fderiv ℝ F y (Pi.single b 1) from
        funext (hf.coordPartialDeriv_mk b)]
    have hd := ((hF' y₀).hasFDerivAt).clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) y₀)
    simpa only [ContinuousLinearMap.comp_id, add_apply, zero_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply, zero_add] using
      DFunLike.congr_fun hd.fderiv (Pi.single a 1)
  rw [hcalc i j, hcalc j i]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma coordPartialDeriv_laplacian_comm {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (j : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv j (laplacian f) x = laplacian (coordPartialDeriv j f) x := by
  have hsum : ∀ (g : Fin d → UnitAddTorus (Fin d) → ℝ), (∀ i, IsSmoothTorus (⊤ : ℕ∞) (g i)) →
      coordPartialDeriv j (fun y ↦ ∑ i : Fin d, g i y) x =
        ∑ i : Fin d, coordPartialDeriv j (g i) x :=
    fun g hg ↦ by
      rw [coordPartialDeriv_def]
      exact (HasDerivAt.fun_sum fun i _ ↦ ((hg i).differentiableCoord j x).hasDerivAt).deriv
  rw [show laplacian f = fun y ↦ ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) y from
      funext (laplacian_def f),
    hsum _ (fun i ↦ (hf.coordPartialDeriv i).coordPartialDeriv i), laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartialDeriv_comm_of_isSmoothTorus (hf.coordPartialDeriv i) j i x,
    show coordPartialDeriv j (coordPartialDeriv i f) =
        coordPartialDeriv i (coordPartialDeriv j f) from
      funext (coordPartialDeriv_comm_of_isSmoothTorus hf j i)]

private lemma continuousOn_dirichletEnergy_of_contDiffOn_Icc {τ : ℝ} (hτ : 0 < τ)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ θ p.1 (mk p.2))
      (Set.Icc 0 τ ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ dirichletEnergy (θ t)) (Set.Icc 0 τ) := by
  let S : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 τ ×ˢ Set.univ
  let Θ : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ θ p.1 (mk p.2)
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hτ).prod uniqueDiffOn_univ
  have hpd_cont : ∀ j : Fin d,
      Continuous (Function.uncurry fun t x ↦ coordPartialDeriv j (θ (Set.projIcc 0 τ hτ.le t)) x) :=
    fun j ↦ by
      have hfderiv_cont : ContinuousOn (fun p ↦ fderivWithin ℝ Θ S p (0, Pi.single j 1)) S :=
        (hθ.continuousOn_fderivWithin hS_ud (by simp)).clm_apply continuousOn_const
      have heq_S : ∀ p ∈ S, coordPartialDeriv j (θ p.1) (mk p.2) =
          fderivWithin ℝ Θ S p (0, Pi.single j 1) := fun p hp ↦ by
        have hF : HasFDerivWithinAt Θ (fderivWithin ℝ Θ S p) S
            (p.1, p.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
          simpa using (hθ.differentiableOn (by simp) p hp).hasFDerivWithinAt
        have hpath2 : HasDerivAt (fun s : ℝ ↦ p.2 + s • Pi.single j (1 : ℝ))
            (Pi.single j (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add p.2
        have hpath0 : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j (1 : ℝ)))
            (0, Pi.single j (1 : ℝ)) 0 := (hasDerivAt_const (0 : ℝ) p.1).prodMk hpath2
        have hmaps : Set.MapsTo (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j (1 : ℝ))) Set.univ S :=
          fun _ _ ↦ ⟨hp.1, Set.mem_univ _⟩
        have hcomp : HasDerivAt (Θ ∘ fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j (1 : ℝ)))
            (fderivWithin ℝ Θ S p (0, Pi.single j 1)) 0 :=
          hasDerivWithinAt_univ.mp (hF.comp_hasDerivWithinAt 0
            (hasDerivWithinAt_univ.mpr hpath0) hmaps)
        have hfun : (Θ ∘ fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j (1 : ℝ))) =
            fun s : ℝ ↦ θ p.1 (coordTranslate (mk p.2) j s) := by
          ext s
          have hsingle : s • Pi.single j (1 : ℝ) = Pi.single j s := by ext k; simp [Pi.single_apply]
          simp [Θ, coordTranslate_mk, hsingle]
        rw [hfun] at hcomp
        exact hcomp.deriv
      have hproj_maps : Set.MapsTo
          (fun p : ℝ × (Fin d → ℝ) ↦ ((Set.projIcc 0 τ hτ.le p.1 : ℝ), p.2)) Set.univ S :=
        fun p _ ↦ ⟨(Set.projIcc 0 τ hτ.le p.1).2, Set.mem_univ p.2⟩
      have hproj_cont : Continuous
          (fun p : ℝ × (Fin d → ℝ) ↦ ((Set.projIcc 0 τ hτ.le p.1 : ℝ), p.2)) :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          continuous_snd
      have hlift_cont : Continuous
          (fun p : ℝ × (Fin d → ℝ) ↦
            coordPartialDeriv j (θ (Set.projIcc 0 τ hτ.le p.1)) (mk p.2)) := by
        rw [show (fun p : ℝ × (Fin d → ℝ) ↦
            coordPartialDeriv j (θ (Set.projIcc 0 τ hτ.le p.1)) (mk p.2)) =
            fun p ↦ fderivWithin ℝ Θ S ((Set.projIcc 0 τ hτ.le p.1 : ℝ), p.2) (0, Pi.single j 1)
          from funext fun p ↦ heq_S _ (hproj_maps (Set.mem_univ p))]
        exact continuousOn_univ.mp (hfderiv_cont.comp hproj_cont.continuousOn hproj_maps)
      exact continuous_uncurry_of_continuous_lift hlift_cont
  have hgn_cont : Continuous
      (Function.uncurry fun t x ↦ gradNormSq (θ (Set.projIcc 0 τ hτ.le t)) x) := by
    rw [show (Function.uncurry fun t x ↦ gradNormSq (θ (Set.projIcc 0 τ hτ.le t)) x) =
        fun p : ℝ × UnitAddTorus (Fin d) ↦
          ∑ j : Fin d, (coordPartialDeriv j (θ (Set.projIcc 0 τ hτ.le p.1)) p.2) ^ 2 from
      funext fun p ↦ gradNormSq_def _ _]
    exact continuous_finsetSum _ fun j _ ↦ (hpd_cont j).pow 2
  have hint_cont : Continuous (fun t : ℝ ↦ dirichletEnergy (θ (Set.projIcc 0 τ hτ.le t))) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ) hgn_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ C)
      (Eventually.of_forall fun _ ↦
        (hgn_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const C)
      (Eventually.of_forall fun _ ↦
        (hgn_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    exact Eventually.of_forall fun x ↦ hC (t, x) ⟨ht, Set.mem_univ x⟩
  exact hint_cont.continuousOn.congr fun t ht ↦ by dsimp only; rw [Set.projIcc_of_mem hτ.le ht]

private lemma mixed_deriv_lift_Ioo {τ : ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ θ p.1 (mk p.2))
      (Set.Icc 0 τ ×ˢ Set.univ))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 τ) (j : Fin d) (y : Fin d → ℝ) :
    let Θ : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ θ p.1 (mk p.2)
    coordPartialDeriv j (θ s) (mk y) = fderiv ℝ Θ (s, y) (0, Pi.single j 1) ∧
    HasDerivAt (fun r ↦ coordPartialDeriv j (θ r) (mk y))
      (fderiv ℝ (fderiv ℝ Θ) (s, y) (1, 0) (0, Pi.single j 1)) s ∧
    coordPartialDeriv j (timeDeriv θ s) (mk y) =
      fderiv ℝ (fderiv ℝ Θ) (s, y) (1, 0) (0, Pi.single j 1) := by
  intro Θ
  let U : Set (ℝ × (Fin d → ℝ)) := Set.Ioo 0 τ ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hΘ_U : ContDiffOn ℝ (⊤ : ℕ∞) Θ U :=
    hθ.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  have hfderiv_U : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Θ) U := hΘ_U.fderiv_of_isOpen hU_open (by simp)
  have hpd_U : ∀ {r : ℝ}, r ∈ Set.Ioo 0 τ → ∀ z : Fin d → ℝ,
      coordPartialDeriv j (θ r) (mk z) = fderiv ℝ Θ (r, z) (0, Pi.single j 1) := by
    intro r hr z
    have hF : HasFDerivAt Θ (fderiv ℝ Θ (r, z)) (r, z + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      simpa using ((hΘ_U.contDiffAt
        (hU_open.mem_nhds ⟨hr, Set.mem_univ z⟩)).differentiableAt (by simp)).hasFDerivAt
    have hpath2 : HasDerivAt (fun h : ℝ ↦ z + h • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z
    have hpath : HasDerivAt (fun h : ℝ ↦ (r, z + h • Pi.single j (1 : ℝ)))
        (0, Pi.single j 1) 0 := (hasDerivAt_const (0 : ℝ) r).prodMk hpath2
    have hcomp := hF.comp_hasDerivAt 0 hpath
    have hfun : (Θ ∘ fun h : ℝ ↦ (r, z + h • Pi.single j (1 : ℝ))) =
        fun h : ℝ ↦ θ r (coordTranslate (mk z) j h) := by
      ext h
      have hsingle : h • Pi.single j (1 : ℝ) = Pi.single j h := by ext k; simp [Pi.single_apply]
      simp [Θ, coordTranslate_mk, hsingle]
    rw [hfun] at hcomp
    exact hcomp.deriv
  have htd_U : ∀ z : Fin d → ℝ, timeDeriv θ s (mk z) = fderiv ℝ Θ (s, z) (1, 0) := fun z ↦ by
    have hF : HasFDerivAt Θ (fderiv ℝ Θ (s, z)) (s, z) :=
      ((hΘ_U.contDiffAt
        (hU_open.mem_nhds ⟨hs, Set.mem_univ z⟩)).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, z)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (hF.comp_hasDerivAt s hpath).deriv
  have hp : (s, y) ∈ U := ⟨hs, Set.mem_univ y⟩
  have hF' : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (s, y)) (s, y) :=
    ((hfderiv_U.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ Θ (s, y) :=
    (hΘ_U.contDiffAt (hU_open.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  have hd1_raw : HasDerivAt (fun r : ℝ ↦ fderiv ℝ Θ (r, y) (0, Pi.single j 1))
      (fderiv ℝ (fderiv ℝ Θ) (s, y) (1, 0) (0, Pi.single j 1)) s := by
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    convert (hF'.clm_apply (hasFDerivAt_const ((0 : ℝ), Pi.single j (1 : ℝ))
      (s, y))).comp_hasDerivAt s hpath using 1
    · rfl
    · simp
  have hd1 : HasDerivAt (fun r ↦ coordPartialDeriv j (θ r) (mk y))
      (fderiv ℝ (fderiv ℝ Θ) (s, y) (1, 0) (0, Pi.single j 1)) s :=
    hd1_raw.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun _ hr ↦ hpd_U hr y)
  have hd2_raw : HasDerivAt (fun r : ℝ ↦ fderiv ℝ Θ (s, y + r • Pi.single j (1 : ℝ)) (1, 0))
      (fderiv ℝ (fderiv ℝ Θ) (s, y) (0, Pi.single j 1) (1, 0)) 0 := by
    have hpath2 : HasDerivAt (fun r : ℝ ↦ y + r • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
    have hpath : HasDerivAt (fun r : ℝ ↦ (s, y + r • Pi.single j (1 : ℝ)))
        (0, Pi.single j 1) 0 := (hasDerivAt_const (0 : ℝ) s).prodMk hpath2
    have hF'_0 : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (s, y))
        (s, y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by simpa using hF'
    convert (hF'_0.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Fin d → ℝ)) _)).comp_hasDerivAt
      0 hpath using 1
    · rfl
    · simp
  have hd2 : HasDerivAt (fun r ↦ timeDeriv θ s (coordTranslate (mk y) j r))
      (fderiv ℝ (fderiv ℝ Θ) (s, y) (0, Pi.single j 1) (1, 0)) 0 := by
    refine hd2_raw.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    have hsingle : r • Pi.single j (1 : ℝ) = Pi.single j r := by ext k; simp [Pi.single_apply]
    dsimp only; rw [coordTranslate_mk, ← hsingle]; exact htd_U _
  exact ⟨hpd_U hs y, hd1, hd2.deriv.trans (hsymm.eq (0, Pi.single j 1) (1, 0))⟩

private lemma hasDerivAt_dirichletEnergy_Ioo {τ : ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ θ p.1 (mk p.2))
      (Set.Icc 0 τ ×ˢ Set.univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 τ) :
    HasDerivAt (fun s ↦ dirichletEnergy (θ s))
      (∫ x : UnitAddTorus (Fin d), ∑ j : Fin d,
        2 * coordPartialDeriv j (θ t₀) x * coordPartialDeriv j (timeDeriv θ t₀) x) t₀ := by
  let U : Set (ℝ × (Fin d → ℝ)) := Set.Ioo 0 τ ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let Θ : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ θ p.1 (mk p.2)
  have hΘ_U : ContDiffOn ℝ (⊤ : ℕ∞) Θ U :=
    hθ.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  have hfderiv_U : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Θ) U := hΘ_U.fderiv_of_isOpen hU_open (by simp)
  have hfderiv2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ Θ)) U :=
    hfderiv_U.continuousOn_fderiv_of_isOpen hU_open (by simp)
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + τ) / 2
  have hab_mem : Set.Ioo a b ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [a]; linarith [ht₀.1], by dsimp [b]; linarith [ht₀.1, ht₀.2]⟩
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo 0 τ := fun s hs ↦ by
    dsimp [a, b] at hs; exact ⟨by linarith [ht₀.1, hs.1], by linarith [ht₀.2, hs.2]⟩
  let G_lift : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
    ∑ j : Fin d, 2 * fderiv ℝ Θ p (0, Pi.single j 1) *
      fderiv ℝ (fderiv ℝ Θ) p (1, 0) (0, Pi.single j 1)
  have hG_lift_cont : ContinuousOn G_lift (Set.Icc a b ×ˢ Set.univ) := by
    have hsub : Set.Icc a b ×ˢ (Set.univ : Set (Fin d → ℝ)) ⊆ U :=
      Set.prod_mono hIcc_sub Set.Subset.rfl
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_const.mul ((hfderiv_U.continuousOn.mono hsub).clm_apply continuousOn_const)).mul
        (((hfderiv2_cont.mono hsub).clm_apply continuousOn_const).clm_apply continuousOn_const)
  let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦ gradNormSq (θ s) x
  let F' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    ∑ j : Fin d, 2 * coordPartialDeriv j (θ s) x * coordPartialDeriv j (timeDeriv θ s) x
  have hF'_eq_lift : ∀ {s : ℝ}, s ∈ Set.Icc a b → ∀ y : Fin d → ℝ,
      F' s (mk y) = G_lift (s, y) := fun {s} hs y ↦
    Finset.sum_congr rfl fun j _ ↦ by
      have hm := mixed_deriv_lift_Ioo hθ (hIcc_sub hs) j y
      rw [hm.1, hm.2.2]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (isCompact_univ_pi fun _ : Fin d ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hG_lift_cont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
  have hF'_bdd : ∀ s ∈ Set.Ioo a b, ∀ x : UnitAddTorus (Fin d), ‖F' s x‖ ≤ M := by
    intro s hs x
    let y : Fin d → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (x i) : ℝ)
    have hy_mk : mk y = x := by ext i; simp [y, mk_apply, AddCircle.coe_equivIoc]
    have hy_mem : y ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
      have hi := (AddCircle.equivIoc (1 : ℝ) 0 (x i)).2
      exact ⟨hi.1.le, by simpa using hi.2⟩
    rw [← hy_mk, hF'_eq_lift (Set.Ioo_subset_Icc_self hs) y]
    exact hM (s, y) ⟨Set.Ioo_subset_Icc_self hs, hy_mem⟩
  have hF_cont : ∀ s ∈ Set.Ioo a b, Continuous (F s) := fun s hs ↦ by
    have hsm := isSmoothTorus_slice_of_contDiffOn_Icc hθ
      (Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self hs)))
    rw [show F s = fun x ↦ ∑ j : Fin d, (coordPartialDeriv j (θ s) x) ^ 2 from
      funext (gradNormSq_def (θ s))]
    exact continuous_finsetSum _ fun j _ ↦ ((hsm.coordPartialDeriv j).continuous).pow 2
  have ht0_ab : t₀ ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [ht₀.1], by dsimp [b]; linarith [ht₀.1, ht₀.2]⟩
  have hF'_t0_cont : Continuous (F' t₀) := by
    rw [← continuous_comp_mk_iff, show F' t₀ ∘ mk = fun y ↦ G_lift (t₀, y) from
      funext (hF'_eq_lift (Set.Ioo_subset_Icc_self ht0_ab))]
    exact hG_lift_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨Set.Ioo_subset_Icc_self ht0_ab, Set.mem_univ y⟩
  have h_diff : ∀ x : UnitAddTorus (Fin d), ∀ s ∈ Set.Ioo a b,
      HasDerivAt (F · x) (F' s x) s := by
    intro x s hs
    obtain ⟨y, rfl⟩ := surjective_mk x
    have hs_ioo : s ∈ Set.Ioo 0 τ := hIcc_sub (Set.Ioo_subset_Icc_self hs)
    dsimp [F, F']
    rw [show (fun r ↦ gradNormSq (θ r) (mk y)) =
        fun r ↦ ∑ j : Fin d, (coordPartialDeriv j (θ r) (mk y)) ^ 2 from
      funext fun r ↦ gradNormSq_def (θ r) (mk y)]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hm := mixed_deriv_lift_Ioo hθ hs_ioo j y
    rw [hm.2.2]
    convert hm.2.1.pow 2 using 1
    simp [mul_assoc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hab_mem
    (Filter.Eventually.mono hab_mem fun s hs ↦ (hF_cont s hs).aestronglyMeasurable)
    (integrable_of_continuous_sharp (hF_cont t₀ ht0_ab))
    hF'_t0_cont.aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ hF'_bdd s hs x)
    (integrable_const M)
    (Eventually.of_forall h_diff)).2

private lemma coordPartialDeriv_dotGrad_eq {w : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hw_sm : ∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ w x i))
    {f : UnitAddTorus (Fin d) → ℝ} (hf_sm : IsSmoothTorus (⊤ : ℕ∞) f)
    (j : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv j (dotGrad w f) x =
      (∑ i : Fin d, coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x) +
        dotGrad w (coordPartialDeriv j f) x := by
  have hsum : coordPartialDeriv j (dotGrad w f) x =
      ∑ i : Fin d, coordPartialDeriv j (fun y ↦ w y i * coordPartialDeriv i f y) x := by
    rw [coordPartialDeriv_def, show (fun s ↦ dotGrad w f (coordTranslate x j s)) =
        fun s ↦ ∑ i : Fin d,
          w (coordTranslate x j s) i * coordPartialDeriv i f (coordTranslate x j s) from
      funext fun _ ↦ dotGrad_def w f _]
    exact (HasDerivAt.fun_sum fun i _ ↦
      ((((hw_sm i).differentiableCoord j).mul
        ((hf_sm.coordPartialDeriv i).differentiableCoord j)) x).hasDerivAt).deriv
  rw [hsum, dotGrad_def]
  simp_rw [coordPartialDeriv_mul ((hw_sm _).differentiableCoord j)
    ((hf_sm.coordPartialDeriv _).differentiableCoord j) x,
    coordPartialDeriv_comm_of_isSmoothTorus hf_sm j _ x]
  rw [Finset.sum_add_distrib]

private lemma dirichletEnergy_rate_le_of_grad_velocity_bound {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    {w : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hw_sm : ∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ w x i))
    (hw_div : IsDivergenceFree w)
    (hw_grad : ∀ x : UnitAddTorus (Fin d), ∀ i j : Fin d,
      |coordPartialDeriv j (fun y ↦ w y i) x| ≤ L)
    {f tf : UnitAddTorus (Fin d) → ℝ} (hf_sm : IsSmoothTorus (⊤ : ℕ∞) f)
    (hpde : ∀ x : UnitAddTorus (Fin d), tf x + dotGrad w f x = κ * laplacian f x) :
    (∫ x : UnitAddTorus (Fin d),
        ∑ j : Fin d, 2 * coordPartialDeriv j f x * coordPartialDeriv j tf x) ≤
      2 * (d : ℝ) * L * dirichletEnergy f := by
  have htf_eq : tf = fun x ↦ -dotGrad w f x + κ * laplacian f x :=
    funext fun x ↦ by linarith [hpde x]
  have hdg_sm : IsSmoothTorus (⊤ : ℕ∞) (dotGrad w f) := by
    rw [isSmoothTorus_iff, show dotGrad w f ∘ mk =
        fun y ↦ ∑ i : Fin d, ((fun x ↦ w x i) ∘ mk) y * (coordPartialDeriv i f ∘ mk) y from
      funext fun y ↦ dotGrad_def w f (mk y)]
    exact ContDiff.sum fun i _ ↦
      (isSmoothTorus_iff.mp (hw_sm i)).mul (isSmoothTorus_iff.mp (hf_sm.coordPartialDeriv i))
  have hlap_sm : IsSmoothTorus (⊤ : ℕ∞) (laplacian f) := by
    rw [isSmoothTorus_iff, show laplacian f ∘ mk =
        fun y ↦ ∑ i : Fin d, (coordPartialDeriv i (coordPartialDeriv i f) ∘ mk) y from
      funext fun y ↦ laplacian_def f (mk y)]
    exact ContDiff.sum fun i _ ↦
      isSmoothTorus_iff.mp ((hf_sm.coordPartialDeriv i).coordPartialDeriv i)
  have hpd_tf : ∀ (j : Fin d) (x : UnitAddTorus (Fin d)),
      coordPartialDeriv j tf x =
        -(∑ i : Fin d, coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x) -
          dotGrad w (coordPartialDeriv j f) x +
          κ * laplacian (coordPartialDeriv j f) x := fun j x ↦ by
    rw [htf_eq, coordPartialDeriv_add (fun y ↦ (hdg_sm.differentiableCoord j y).neg)
        (fun y ↦ (hlap_sm.differentiableCoord j y).const_mul κ),
      coordPartialDeriv_neg, coordPartialDeriv_smul, coordPartialDeriv_dotGrad_eq hw_sm hf_sm j x,
      coordPartialDeriv_laplacian_comm hf_sm j x]
    ring
  have hint_j : ∀ j : Fin d,
      Integrable
        (fun x : UnitAddTorus (Fin d) ↦ 2 * coordPartialDeriv j f x * coordPartialDeriv j tf x)
        volume := fun j ↦ by
    have htf_sm : IsSmoothTorus (⊤ : ℕ∞) tf := by
      rw [htf_eq, isSmoothTorus_iff]
      exact (isSmoothTorus_iff.mp hdg_sm).neg.add
        (contDiff_const.mul (isSmoothTorus_iff.mp hlap_sm))
    exact integrable_of_continuous_sharp
      ((continuous_const.mul (hf_sm.coordPartialDeriv j).continuous).mul
        (htf_sm.coordPartialDeriv j).continuous)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have hj_bound : ∀ j : Fin d,
      (∫ x : UnitAddTorus (Fin d), 2 * coordPartialDeriv j f x * coordPartialDeriv j tf x) ≤
        ∫ x : UnitAddTorus (Fin d),
          ∑ i : Fin d,
            (-2 * coordPartialDeriv j (fun y ↦ w y i) x *
              coordPartialDeriv i f x * coordPartialDeriv j f x) :=
    fun j ↦ by
      let gj : UnitAddTorus (Fin d) → ℝ := coordPartialDeriv j f
      have hgj : IsSmoothTorus (⊤ : ℕ∞) gj := hf_sm.coordPartialDeriv j
      have hstr_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
          ∑ i : Fin d,
            (-2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x)) :=
        continuous_finsetSum _ fun i _ ↦
          (((continuous_const.mul ((hw_sm i).coordPartialDeriv j).continuous).mul
            (hf_sm.coordPartialDeriv i).continuous).mul hgj.continuous)
      have hadv_cont : Continuous (fun x ↦ -2 * (dotGrad w gj x * gj x)) :=
        continuous_const.mul
          ((continuous_finsetSum _ fun i _ ↦
            (hw_sm i).continuous.mul (hgj.coordPartialDeriv i).continuous).mul hgj.continuous)
      have hvisc_cont : Continuous (fun x ↦ (2 * κ) * (laplacian gj x * gj x)) :=
        continuous_const.mul
          ((continuous_finsetSum _ fun i _ ↦
            ((hgj.coordPartialDeriv i).coordPartialDeriv i).continuous).mul hgj.continuous)
      have hdecomp : (fun x : UnitAddTorus (Fin d) ↦
            2 * coordPartialDeriv j f x * coordPartialDeriv j tf x) =
          fun x ↦ (∑ i : Fin d,
              (-2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x)) +
            (-2 * (dotGrad w gj x * gj x) + (2 * κ) * (laplacian gj x * gj x)) := funext fun x ↦ by
        rw [hpd_tf j x]
        change 2 * gj x * (-(∑ i : Fin d,
            coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x) -
            dotGrad w gj x + κ * laplacian gj x) = _
        have hsum_mul : 2 * gj x *
            (∑ i : Fin d, coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x) =
            ∑ i : Fin d,
              2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hneg_sum : -(∑ i : Fin d,
            2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x) =
            ∑ i : Fin d,
              (-2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      rw [hdecomp, integral_add
          (f := fun x ↦ ∑ i : Fin d,
            (-2 * coordPartialDeriv j (fun y ↦ w y i) x * coordPartialDeriv i f x * gj x))
          (g := fun x ↦ -2 * (dotGrad w gj x * gj x) + (2 * κ) * (laplacian gj x * gj x))
          (integrable_of_continuous_sharp hstr_cont)
          (integrable_of_continuous_sharp (hadv_cont.add hvisc_cont)),
        integral_add
          (f := fun x ↦ -2 * (dotGrad w gj x * gj x))
          (g := fun x ↦ (2 * κ) * (laplacian gj x * gj x))
          (integrable_of_continuous_sharp hadv_cont)
          (integrable_of_continuous_sharp hvisc_cont),
        integral_const_mul, integral_const_mul]
      have hskew := integral_dotGrad_mul_of_isDivergenceFree hw_div
        (fun i ↦ (hw_sm i).continuous)
        (fun i ↦ ((hw_sm i).coordPartialDeriv i).continuous) hgj.continuous hgj.continuous
        hgj.differentiableCoord hgj.differentiableCoord
        (fun i ↦ (hgj.coordPartialDeriv i).continuous)
        (fun i ↦ (hgj.coordPartialDeriv i).continuous)
      have hadv_zero : (∫ x : UnitAddTorus (Fin d), dotGrad w gj x * gj x) = 0 := by
        have hcomm : (∫ x : UnitAddTorus (Fin d), gj x * dotGrad w gj x) =
            ∫ x : UnitAddTorus (Fin d), dotGrad w gj x * gj x :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
        linarith
      have hlap := integral_laplacian_mul hgj.continuous
        (fun i ↦ (hgj.coordPartialDeriv i).differentiableCoord i) hgj.differentiableCoord
        (fun i ↦ (hgj.coordPartialDeriv i).continuous)
        (fun i ↦ ((hgj.coordPartialDeriv i).coordPartialDeriv i).continuous)
        (fun i ↦ (hgj.coordPartialDeriv i).continuous)
      have hlap_nonpos : (∫ x : UnitAddTorus (Fin d), laplacian gj x * gj x) ≤ 0 := by
        rw [hlap]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
          integral_nonneg fun _ ↦ mul_self_nonneg _)
      nlinarith
  refine (Finset.sum_le_sum fun j _ ↦ hj_bound j).trans ?_
  have hint_str_j : ∀ j : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∑ i : Fin d,
        (-2 * coordPartialDeriv j (fun y ↦ w y i) x *
          coordPartialDeriv i f x * coordPartialDeriv j f x))
      volume := fun j ↦
    integrable_of_continuous_sharp (continuous_finsetSum _ fun i _ ↦
      (((continuous_const.mul ((hw_sm i).coordPartialDeriv j).continuous).mul
        (hf_sm.coordPartialDeriv i).continuous).mul (hf_sm.coordPartialDeriv j).continuous))
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_str_j j, dirichletEnergy_def,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint_str_j j)
    (integrable_of_continuous_sharp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((hf_sm.coordPartialDeriv j).continuous).pow 2)))
    fun x ↦ ?_
  dsimp only
  calc (∑ j : Fin d, ∑ i : Fin d,
        (-2 * coordPartialDeriv j (fun y ↦ w y i) x *
          coordPartialDeriv i f x * coordPartialDeriv j f x))
      ≤ ∑ j : Fin d, ∑ i : Fin d,
          L * ((coordPartialDeriv i f x) ^ 2 + (coordPartialDeriv j f x) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
          rcases le_total 0 (coordPartialDeriv i f x * coordPartialDeriv j f x) with hbc | hbc
          · nlinarith [(abs_le.mp (hw_grad x i j)).1,
              sq_nonneg (coordPartialDeriv i f x - coordPartialDeriv j f x)]
          · nlinarith [(abs_le.mp (hw_grad x i j)).2,
              sq_nonneg (coordPartialDeriv i f x + coordPartialDeriv j f x)]
    _ = 2 * (d : ℝ) * L * gradNormSq f x := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, gradNormSq_def]
        ring

end LipschitzDriftHelpers

/-- Exponential Grönwall bound for smooth classical advection-diffusion solutions under a uniform
spatial velocity-gradient bound `|∂_{x_j} u_i(t, x)| ≤ L` (`L ≥ 0`, `κ ≥ 0`, `τ > 0`):
for every `t ∈ [0, τ]`, `dirichletEnergy (θ t) ≤ exp (2 * d * L * t) * dirichletEnergy θ₀`. -/
theorem dirichletEnergy_le_exp_of_grad_velocity_bound {d : ℕ} {τ L κ : ℝ}
    (hτ : 0 < τ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu_smooth : ∀ i : Fin d,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
        (Set.Icc 0 τ ×ˢ Set.univ))
    (hu_div : ∀ t ∈ Set.Icc 0 τ, IsDivergenceFree (u t))
    (hu_grad : ∀ t ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin d), ∀ i j : Fin d,
      |coordPartialDeriv j (fun y ↦ u t y i) x| ≤ L)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ θ p.1 (mk p.2))
      (Set.Icc 0 τ ×ˢ Set.univ))
    (hsol : IsStrongAdvectionDiffusionSolution τ κ u θ₀ θ) :
    ∀ t ∈ Set.Icc 0 τ,
      dirichletEnergy (θ t) ≤ Real.exp (2 * (d : ℝ) * L * t) * dirichletEnergy θ₀ := by
  let c : ℝ := 2 * (d : ℝ) * L
  let F : ℝ → ℝ := fun s ↦ Real.exp (-(c * s)) * dirichletEnergy (θ s)
  have hE_cont : ContinuousOn (fun s ↦ dirichletEnergy (θ s)) (Set.Icc 0 τ) :=
    continuousOn_dirichletEnergy_of_contDiffOn_Icc hτ hθ_smooth
  have hF_cont : ContinuousOn F (Set.Icc 0 τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hE_cont
  have hF_hasDeriv : ∀ t ∈ Set.Ioo 0 τ, ∃ f' : ℝ, HasDerivAt F f' t ∧ f' ≤ 0 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self ht
    have hdE := hasDerivAt_dirichletEnergy_Ioo hθ_smooth ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-c) * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      convert hlin.exp using 1
      · ext s; simp [neg_mul]
      · simp [mul_comm]
    refine ⟨_, hexp.mul hdE, ?_⟩
    have hpde := (isStrongAdvectionDiffusionSolution_iff.mp hsol).2.2.2.2 t ht_icc
    have hrate_le := dirichletEnergy_rate_le_of_grad_velocity_bound hL hκ
      (fun i ↦ isSmoothTorus_slice_of_contDiffOn_Icc (ψ := fun s x ↦ u s x i) (hu_smooth i) ht_icc)
      (hu_div t ht_icc) (hu_grad t ht_icc)
      (isSmoothTorus_slice_of_contDiffOn_Icc hθ_smooth ht_icc) hpde
    nlinarith [Real.exp_pos (-(c * t))]
  have hF_anti : AntitoneOn F (Set.Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hF_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, hd, _⟩ := hF_hasDeriv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨f', hd, hle⟩ := hF_hasDeriv t ht
      rwa [hd.deriv]
  intro t ht
  have hle0 : F t ≤ F 0 := hF_anti ⟨le_rfl, hτ.le⟩ ht ht.1
  have hθ0_eq : θ 0 = θ₀ := funext (isStrongAdvectionDiffusionSolution_iff.mp hsol).1
  rw [show F 0 = dirichletEnergy θ₀ by simp [F, hθ0_eq]] at hle0
  have hmul := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos (c * t)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

/-- Endpoint sharpness (`α = 1`): any family of smooth classical advection-diffusion solutions on
`[0, τ] × 𝕋^d` (`τ > 0`) driven by a smooth divergence-free velocity with uniformly bounded spatial
gradient `|∂_{x_j} u_i| ≤ L` (`L ≥ 0`) has vanishing cumulative dissipation as `κ → 0^+` and
cannot exhibit anomalous dissipation on `[0, τ]`. -/
theorem not_hasAnomalousDissipation_of_grad_velocity_bound {d : ℕ} {τ L : ℝ}
    (hτ : 0 < τ) (hL : 0 ≤ L)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu_smooth : ∀ i : Fin d,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
        (Set.Icc 0 τ ×ˢ Set.univ))
    (hu_div : ∀ t ∈ Set.Icc 0 τ, IsDivergenceFree (u t))
    (hu_grad : ∀ t ∈ Set.Icc 0 τ, ∀ x : UnitAddTorus (Fin d), ∀ i j : Fin d,
      |coordPartialDeriv j (fun y ↦ u t y i) x| ≤ L)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ_smooth : ∀ κ > 0,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ θFam κ p.1 (mk p.2))
        (Set.Icc 0 τ ×ˢ Set.univ))
    (hsol : ∀ κ > 0, IsStrongAdvectionDiffusionSolution τ κ u θ₀ (θFam κ)) :
    Tendsto (fun κ : ℝ ↦ cumulativeDissipation κ τ (θFam κ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ c : ℝ, ¬ HasAnomalousDissipation τ c θFam := by
  let C : ℝ := τ * (Real.exp (2 * (d : ℝ) * L * τ) * dirichletEnergy θ₀)
  have hbound : ∀ κ > 0, (∫ s in (0 : ℝ)..τ, dirichletEnergy (θFam κ s)) ≤ C := fun κ hκ ↦ by
    have hpt := dirichletEnergy_le_exp_of_grad_velocity_bound hτ hL hκ.le hu_smooth hu_div hu_grad
      (hθ_smooth κ hκ) (hsol κ hκ)
    have hivl : IntervalIntegrable (fun s ↦ dirichletEnergy (θFam κ s)) volume 0 τ :=
      (continuousOn_dirichletEnergy_of_contDiffOn_Icc hτ
        (hθ_smooth κ hκ)).intervalIntegrable_of_Icc hτ.le
    calc (∫ s in (0 : ℝ)..τ, dirichletEnergy (θFam κ s))
        ≤ ∫ _ in (0 : ℝ)..τ, Real.exp (2 * (d : ℝ) * L * τ) * dirichletEnergy θ₀ := by
          refine intervalIntegral.integral_mono_on hτ.le hivl intervalIntegrable_const fun s hs ↦ ?_
          refine (hpt s hs).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (dirichletEnergy_nonneg θ₀))
          exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = C := by simp only [C, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact ⟨tendsto_cumulativeDissipation_zero_of_energy_bound hτ.le hbound,
    not_hasAnomalousDissipation_of_energy_bound hτ.le hbound⟩

end UnitAddTorus
