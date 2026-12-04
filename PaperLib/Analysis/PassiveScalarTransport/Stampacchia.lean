module

public import PaperLib.Analysis.PassiveScalarTransport.Compactness
public import PaperLib.Analysis.PassiveScalarTransport.Renormalization

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative $L^2$ Tail Dissipation, Stampacchia $L^\infty$ Principle, and Vanishing Viscosity

Spatial energy identities for bounded-derivative $C^2$ renormalizations, global $L^2$ energy
balance, quantitative level-set $L^2$ tail dissipation bounds, Stampacchia's $L^\infty$ maximum
principle, constant-datum rigidity against anomalous dissipation, and unconditional weak-$L^2$
vanishing-viscosity transport limits on `UnitAddTorus (Fin d)`.

## Main declarations

- `PaperLib.UnitAddTorus.ae_renormalized_energy_eq`: almost-everywhere spatial energy and
  dissipation identity for bounded-derivative $C^2$ renormalizations of weak energy
  advection-diffusion solutions.
- `PaperLib.UnitAddTorus.quadDeriv2Approx`, `PaperLib.UnitAddTorus.quadPhiApprox`,
  `PaperLib.UnitAddTorus.ae_l2NormSq_add_two_mul_cumulativeDissipation_eq`,
  `PaperLib.UnitAddTorus.ae_l2NormSq_add_two_mul_cumulativeDissipation_le`,
  `PaperLib.UnitAddTorus.two_mul_cumulativeDissipation_le`: smooth compactly supported quadratic
  approximations and the global $L^2$ energy equality, inequality, and full-horizon dissipation
  bound.
- `PaperLib.UnitAddTorus.tailDeriv2Approx`, `PaperLib.UnitAddTorus.tailPhiApprox`,
  `PaperLib.UnitAddTorus.ae_l2_tail_add_dissipation_eq`,
  `PaperLib.UnitAddTorus.ae_l2_tail_add_dissipation_le`,
  `PaperLib.UnitAddTorus.two_mul_tail_dissipation_le`: smooth level-set convex tail approximations
  and quantitative $L^2$ tail dissipation identities and bounds for thresholds $M \ge 0$.
- `PaperLib.UnitAddTorus.ae_abs_le_of_isWeakEnergy`: Stampacchia $L^\infty$ maximum principle on
  $(0, T] \times \mathbb{T}^d$.
- `PaperLib.UnitAddTorus.ae_eq_const_and_cumulativeDissipation_eq_zero_of_isWeakEnergy`,
  `PaperLib.UnitAddTorus.not_hasAnomalousDissipation_of_ae_eq_const`: rigidity of almost-everywhere
  constant initial data and impossibility of anomalous dissipation.
- `PaperLib.UnitAddTorus.exists_weakL2_vanishingViscosity_limit`,
  `PaperLib.UnitAddTorus.integral_l2_le_of_hasAnomalousDissipation`: unconditional reflexive
  weak-$L^2$ vanishing-viscosity transport limits and post-dissipation subinterval energy depletion
  under anomalous dissipation.
-/

public section

open MeasureTheory Filter _root_.UnitAddTorus
open scoped NNReal ENNReal ContDiff Topology

namespace PaperLib.UnitAddTorus

variable {d : ℕ}

/-! ### Exact a.e. spatial energy identity for bounded-derivative $C^2$ renormalizations -/

section RenormalizedEnergy

private lemma intervalIntegral_congr_ae_Ioc_st {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), f₁ t = f₂ t) :
    (∫ t in a..b, f₁ t) = ∫ t in a..b, f₂ t :=
  intervalIntegral.integral_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp (by rwa [Set.uIoc_of_le hab]))

private lemma integrable_gradNormSq_spacetime {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {θ₀ : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (θ p.1) p.2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  have hgrad := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (θ p.1) p.2) =
      fun p ↦ ∑ i : Fin d, (coordPartialDeriv i (θ p.1) p.2) ^ 2 from
    funext fun _ ↦ gradNormSq_def _ _]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq (hgrad i).aestronglyMeasurable).mp (hgrad i)

private lemma integrable_comp_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {C₁ : ℝ}
    (hC₁ : ∀ y : ℝ, |deriv Φ y| ≤ C₁) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun a : α ↦ Φ (f a)) μ := by
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  refine ((integrable_const |Φ 0|).add (hf.norm.const_mul (max C₁ 0))).mono'
    (hΦ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ ?_)
  have hlip : |Φ (f a) - Φ 0| ≤ max C₁ 0 * |f a| := by
    simpa only [Real.norm_eq_abs, sub_zero] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hΦ_diff x)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact (hC₁ x).trans (le_max_left C₁ 0))
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (f a))
  have htri : |Φ (f a)| ≤ |Φ (f a) - Φ 0| + |Φ 0| := by
    simpa only [sub_add_cancel] using abs_add_le (Φ (f a) - Φ 0) (Φ 0)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith

private lemma exists_spatialConst_macroTestFunction {T : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_sub : tsupport g ⊆ Set.Ioo 0 T) :
    ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ t : ℝ, HasDerivAt w (g t) t) ∧
      w T = 0 ∧ w 0 = -(∫ s in (0 : ℝ)..T, g s) ∧ (∀ t : ℝ, w t = -∫ s in t..T, g s) ∧
      IsMacroTestFunction T (fun t (_ : UnitAddTorus (Fin d)) ↦ w t) := by
  let w : ℝ → ℝ := fun t ↦ -∫ s in t..T, g s
  have hw_eq : ∀ t : ℝ, w t = (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..T, g s := fun t ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.intervalIntegrable (μ := volume) t T)
    dsimp [w]; linarith
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (g t) t := fun t ↦ by
    rw [show w = _ from funext hw_eq]
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (nhds t))
      hg.continuous.continuousAt).sub_const (∫ s in (0 : ℝ)..T, g s)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hw_deriv t).differentiableAt, (funext fun t ↦ (hw_deriv t).deriv) ▸ hg⟩
  obtain ⟨εT, hεT, hgT⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hg_sub h).2.ne rfl)
  have hw_vanish : ∀ t ≥ T - εT / 2, w t = 0 := fun t ht ↦ by
    dsimp [w]; rw [neg_eq_zero]
    rcases le_or_gt t T with htT | htT
    · rw [intervalIntegral.integral_of_le htT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hgT ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]
    · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le htT.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ (hg_sub h).2.not_ge hs.1.le
  refine ⟨w, hw_cd, hw_deriv, hw_vanish T (by linarith), rfl, fun _ ↦ rfl,
    isMacroTestFunction_iff.mpr ?_⟩
  exact ⟨hw_cd.comp contDiff_fst, T - εT / 2, by linarith, fun t ht _ ↦ hw_vanish t ht⟩

private lemma integral_mul_primitive_eq_neg_integral_antideriv_mul {T : ℝ} (hT : 0 ≤ T)
    {g f : ℝ → ℝ} (hg : Continuous g) (hf : IntervalIntegrable f volume 0 T) :
    (∫ t in (0 : ℝ)..T, g t * ∫ s in (0 : ℝ)..t, f s) =
      -∫ s in (0 : ℝ)..T, (-∫ t in s..T, g t) * f s := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hg_int : Integrable g μ :=
    hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.1 * f p.2) (μ.prod μ) := hg_int.mul_prod hf_int
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let F : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then g t * f s else 0
  have hF_eq : Function.uncurry F = S.indicator (fun p : ℝ × ℝ ↦ g p.1 * f p.2) := by
    ext ⟨t, s⟩; simp [F, S, Set.indicator]
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := hF_eq ▸ hprod.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : (∫ t in (0 : ℝ)..T, g t * ∫ s in (0 : ℝ)..t, f s) =
      ∫ t, (∫ s, F t s ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hset : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    have hind : (fun s : ℝ ↦ F t s) = (Set.Iic t).indicator (fun s ↦ g t * f s) := by
      ext s; simp [F, Set.indicator, Set.mem_Iic]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1.le,
      ← hset, ← setIntegral_indicator measurableSet_Iic]
    exact congr_arg (fun h ↦ ∫ s, h s ∂μ) hind.symm
  have hrhs : (∫ s, (∫ t, F t s ∂μ) ∂μ) =
      -∫ s in (0 : ℝ)..T, (-∫ t in s..T, g t) * f s := by
    simp_rw [neg_mul, intervalIntegral.integral_neg, neg_neg]
    rw [intervalIntegral.integral_of_le hT]
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).symm
    have hset : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩
    have hind : (fun t : ℝ ↦ F t s) = (Set.Ici s).indicator (fun t ↦ g t * f s) := by
      ext t; simp [F, Set.indicator, Set.mem_Ici]
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hs.2,
      ← integral_Icc_eq_integral_Ioc, ← hset, ← setIntegral_indicator measurableSet_Ici]
    exact congr_arg (fun h ↦ ∫ t, h t ∂μ) hind.symm
  rw [hlhs, hswap, hrhs]

/-- Almost-everywhere spatial energy identity on $(0, T]$ for any bounded-derivative $C^2$
renormalization `Φ` of a weak energy advection-diffusion solution `θ`. -/
theorem ae_renormalized_energy_eq {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦ' : ∃ C₁ : ℝ, ∀ y : ℝ, |deriv Φ y| ≤ C₁)
    (hΦ'' : ∃ C₂ : ℝ, ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    (hren : IsWeakRenormalizedSolution T κ u θ₀ Φ θ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), Φ (θ t x)) +
        κ * (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), deriv (deriv Φ) (θ s x) * gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), Φ (θ₀ x) := by
  rcases hΦ' with ⟨C₁, hC₁⟩; rcases hΦ'' with ⟨C₂, hC₂⟩
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμI : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hΦ''_cont : Continuous (deriv (deriv Φ)) :=
    (contDiff_one_iff_deriv.mp (((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hΦ).2.2)).2
  have hΦθ_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ Φ (θ p.1 p.2))
      (μI.prod volume) :=
    integrable_comp_of_integrable hΦ hC₁ (hsol.memLp_two_spacetime.integrable one_le_two)
  have hdiss_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      deriv (deriv Φ) (θ p.1 p.2) * gradNormSq (θ p.1) p.2) (μI.prod volume) :=
    (integrable_gradNormSq_spacetime hsol).bdd_mul
      (hΦ''_cont.comp_aestronglyMeasurable hsol.memLp_two_spacetime.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (hC₂ _).trans (le_max_left C₂ 0))
  let E : ℝ → ℝ := fun t ↦ ∫ x : UnitAddTorus (Fin d), Φ (θ t x)
  let Draw : ℝ → ℝ := fun s ↦
    ∫ x : UnitAddTorus (Fin d), deriv (deriv Φ) (θ s x) * gradNormSq (θ s) x
  let E₀ : ℝ := ∫ x : UnitAddTorus (Fin d), Φ (θ₀ x)
  have hE_int : Integrable E μI := hΦθ_prod.integral_prod_left
  have hDraw_ivl : IntervalIntegrable Draw volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hdiss_prod.integral_prod_left
  have hP_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Draw s) (Set.Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hDraw_ivl
      (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [Set.uIcc_of_le hT.le] at hp
  let diffT : ℝ → ℝ := fun t ↦ E t + κ * (∫ s in (0 : ℝ)..t, Draw s) - E₀
  have hdiff_int : IntegrableOn diffT (Set.Ioo 0 T) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hE_int.add ((hP_cont.const_mul κ).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)).sub (integrableOn_const measure_Ioc_lt_top.ne)
  have hvanish : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo 0 T → ∫ t, g t • diffT t = 0 := by
    intro g hg _ hg_sub
    obtain ⟨w, hw_cd, hw_deriv, _, hw0, hw_eq_int, hψ⟩ :=
      exists_spatialConst_macroTestFunction hg hg_sub
    let ψ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t _ ↦ w t
    have hren_eq := ((isWeakRenormalizedSolution_iff.mp hren) ψ hψ).2.2.2
    have hslice_ae : ∀ᵐ t ∂μI,
        (∫ x : UnitAddTorus (Fin d),
          (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
            κ * Φ (θ t x) * laplacian (ψ t) x -
            κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) =
          g t * E t - κ * (w t * Draw t) := by
      filter_upwards [hΦθ_prod.prod_right_ae, hdiss_prod.prod_right_ae] with t hΦt hDt
      have htψ : ∀ x, timeDeriv ψ t x = g t := fun _ ↦ by
        rw [timeDeriv_def, (hw_deriv t).deriv]
      have hrewrite : (fun x : UnitAddTorus (Fin d) ↦
          Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
            κ * Φ (θ t x) * laplacian (ψ t) x -
            κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x) =
          fun x ↦ g t * Φ (θ t x) - (κ * w t) * (deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x) := by
        ext x; simp only [ψ, htψ x, dotGrad_const_right, laplacian_const]; ring
      rw [hrewrite, integral_sub ((hΦt : Integrable _ volume).const_mul (g t))
        ((hDt : Integrable _ volume).const_mul (κ * w t)), integral_const_mul, integral_const_mul]
      dsimp only [E, Draw]; ring
    have hgE_ivl : IntervalIntegrable (fun t ↦ g t * E t) volume 0 T :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hE_int).continuousOn_mul
        hg.continuous.continuousOn
    have hwD_ivl : IntervalIntegrable (fun t ↦ w t * Draw t) volume 0 T :=
      hDraw_ivl.continuousOn_mul hw_cd.continuous.continuousOn
    have h1 : (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
          κ * Φ (θ t x) * laplacian (ψ t) x -
          κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) =
        (∫ t in (0 : ℝ)..T, g t * E t) - κ * ∫ t in (0 : ℝ)..T, w t * Draw t := by
      rw [intervalIntegral_congr_ae_Ioc_st hT.le hslice_ae,
        intervalIntegral.integral_sub hgE_ivl (hwD_ivl.const_mul κ),
        intervalIntegral.integral_const_mul]
    have hibp : (∫ t in (0 : ℝ)..T, g t * ∫ s in (0 : ℝ)..t, Draw s) =
        -∫ t in (0 : ℝ)..T, w t * Draw t := by
      simpa only [← hw_eq_int] using
        integral_mul_primitive_eq_neg_integral_antideriv_mul hT.le hg.continuous hDraw_ivl
    have h0_eq : (∫ x : UnitAddTorus (Fin d), Φ (θ₀ x) * ψ 0 x) =
        -∫ t in (0 : ℝ)..T, g t * E₀ := by
      simp only [ψ, hw0, mul_neg, integral_neg, integral_mul_const,
        intervalIntegral.integral_mul_const, E₀]; ring
    have hgP_ivl : IntervalIntegrable (fun t ↦ g t * (κ * ∫ s in (0 : ℝ)..t, Draw s)) volume 0 T :=
      (hg.continuous.continuousOn.mul (hP_cont.const_mul κ)).intervalIntegrable_of_Icc hT.le
    have hgE0_ivl : IntervalIntegrable (fun t ↦ g t * E₀) volume 0 T :=
      (hg.continuous.mul continuous_const).intervalIntegrable 0 T
    have hdiff_ivl : (∫ t in (0 : ℝ)..T, g t * diffT t) = 0 := by
      rw [show (fun t ↦ g t * diffT t) = fun t ↦ (g t * E t +
          g t * (κ * ∫ s in (0 : ℝ)..t, Draw s)) - g t * E₀ from funext fun _ ↦ by
            dsimp [diffT]; ring,
        intervalIntegral.integral_sub (hgE_ivl.add hgP_ivl) hgE0_ivl,
        intervalIntegral.integral_add hgE_ivl hgP_ivl,
        show (fun t ↦ g t * (κ * ∫ s in (0 : ℝ)..t, Draw s)) =
          fun t ↦ κ * (g t * ∫ s in (0 : ℝ)..t, Draw s) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, hibp]
      linarith [hren_eq, h1, h0_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Set.Ioo_subset_Ioc_self (hg_sub h)),
        zero_smul]]
    simpa only [smul_eq_mul, intervalIntegral.integral_of_le hT.le] using hdiff_ivl
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), diffT t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hdiff_int.locallyIntegrableOn hvanish)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_ioo
  exact hae_ioo.mono fun _ ht ↦ sub_eq_zero.mp ht

end RenormalizedEnergy

/-! ### Even double-primitive calculus and dominated renormalization limit engine -/

section DoublePrimitiveEngine

private noncomputable def doublePrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, ∫ w in (0 : ℝ)..z, f w

private lemma doublePrimitive_zero (f : ℝ → ℝ) : doublePrimitive f 0 = 0 := by
  simp [doublePrimitive]

private lemma odd_primitive_of_even {f : ℝ → ℝ} (hf_even : ∀ w : ℝ, f (-w) = f w) (z : ℝ) :
    (∫ w in (0 : ℝ)..(-z), f w) = -∫ w in (0 : ℝ)..z, f w := by
  calc (∫ w in (0 : ℝ)..(-z), f w) = ∫ w in (0 : ℝ)..(-z), f (-w) := by simp_rw [hf_even]
    _ = ∫ w in -(-z)..-(0 : ℝ), f w := intervalIntegral.integral_comp_neg f
    _ = -∫ w in (0 : ℝ)..z, f w := by rw [neg_neg, neg_zero, intervalIntegral.integral_symm]

private lemma doublePrimitive_neg_of_even {f : ℝ → ℝ} (hf_even : ∀ w : ℝ, f (-w) = f w)
    (y : ℝ) : doublePrimitive f (-y) = doublePrimitive f y := by
  let F₁ : ℝ → ℝ := fun z ↦ ∫ w in (0 : ℝ)..z, f w
  have hF₁_odd : ∀ z : ℝ, F₁ (-z) = -F₁ z := odd_primitive_of_even hf_even
  calc doublePrimitive f (-y) = ∫ z in (0 : ℝ)..(-y), -F₁ (-z) := by
        simp_rw [hF₁_odd, neg_neg]; rfl
    _ = -(∫ z in (0 : ℝ)..(-y), F₁ (-z)) := intervalIntegral.integral_neg
    _ = -(∫ z in -(-y)..-(0 : ℝ), F₁ z) := by rw [intervalIntegral.integral_comp_neg F₁]
    _ = doublePrimitive f y := by
        rw [neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]; rfl

private lemma doublePrimitive_abs_of_even {f : ℝ → ℝ} (hf_even : ∀ w : ℝ, f (-w) = f w)
    (y : ℝ) : doublePrimitive f |y| = doublePrimitive f y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, doublePrimitive_neg_of_even hf_even]

private lemma contDiff_and_deriv_bounds_doublePrimitive {f : ℝ → ℝ} {R C : ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_even : ∀ w : ℝ, f (-w) = f w) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hf_supp : ∀ w : ℝ, R ≤ |w| → f w = 0) (hf_bd : ∀ w : ℝ, |f w| ≤ C) :
    ContDiff ℝ 2 (doublePrimitive f) ∧
      deriv (deriv (doublePrimitive f)) = f ∧
      (∀ y : ℝ, |deriv (doublePrimitive f) y| ≤ C * R) ∧
      (∀ y : ℝ, |deriv (deriv (doublePrimitive f)) y| ≤ C) := by
  let F₁ : ℝ → ℝ := fun z ↦ ∫ w in (0 : ℝ)..z, f w
  have hF₁_hd : ∀ z : ℝ, HasDerivAt F₁ (f z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right
      (hf_cd.continuous.intervalIntegrable (μ := volume) 0 z)
      (hf_cd.continuous.stronglyMeasurableAtFilter volume (nhds z))
      hf_cd.continuous.continuousAt
  have hF₁_deriv : deriv F₁ = f := funext fun z ↦ (hF₁_hd z).deriv
  have hF₁_cd : ContDiff ℝ ∞ F₁ :=
    contDiff_infty_iff_deriv.mpr ⟨fun z ↦ (hF₁_hd z).differentiableAt, hF₁_deriv ▸ hf_cd⟩
  have hF₂_hd : ∀ y : ℝ, HasDerivAt (doublePrimitive f) (F₁ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right
      (hF₁_cd.continuous.intervalIntegrable (μ := volume) 0 y)
      (hF₁_cd.continuous.stronglyMeasurableAtFilter volume (nhds y))
      hF₁_cd.continuous.continuousAt
  have hF₂_deriv : deriv (doublePrimitive f) = F₁ := funext fun y ↦ (hF₂_hd y).deriv
  have hF₂_cd : ContDiff ℝ ∞ (doublePrimitive f) :=
    contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hF₂_hd y).differentiableAt, hF₂_deriv ▸ hF₁_cd⟩
  have hF₁_bound : ∀ y : ℝ, |F₁ y| ≤ C * R := fun y ↦ by
    have habs_eq : |F₁ y| = |F₁ (|y|)| := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · dsimp [F₁]; rw [abs_of_neg hy, odd_primitive_of_even hf_even y, abs_neg]
    rw [habs_eq]
    let m : ℝ := min |y| R
    have hm0 : 0 ≤ m := le_min (abs_nonneg y) hR
    have hmR : m ≤ R := min_le_right _ _
    have hFm : F₁ |y| = F₁ m := by
      rcases le_or_gt |y| R with hyR | hyR
      · simp [m, min_eq_left hyR]
      · simp only [m, min_eq_right hyR.le]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_cd.continuous.intervalIntegrable (μ := volume) 0 R)
          (hf_cd.continuous.intervalIntegrable (μ := volume) R |y|)
        have htail : (∫ w in R..|y|, f w) = 0 := by
          rw [intervalIntegral.integral_of_le hyR.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦
            hf_supp w ((abs_of_nonneg (hR.trans hw.1.le)).symm ▸ hw.1.le)
        dsimp [F₁] at hsplit ⊢; linarith
    have hnorm : ‖∫ w in (0 : ℝ)..m, f w‖ ≤ C * |m - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun w _ ↦ by
        rw [Real.norm_eq_abs]; exact hf_bd w
    rw [hFm, ← Real.norm_eq_abs]
    rw [sub_zero, abs_of_nonneg hm0] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hmR hC)
  refine ⟨hF₂_cd.of_le (by simp), by rw [hF₂_deriv, hF₁_deriv], fun y ↦ hF₂_deriv ▸ hF₁_bound y, ?_⟩
  intro y; rw [hF₂_deriv, hF₁_deriv]; exact hf_bd y

private lemma integral_two_mul_sub_eq_sq {a r : ℝ} :
    (∫ z in a..r, 2 * (z - a)) = (r - a) ^ 2 := by
  have hd : ∀ z ∈ Set.uIcc a r, HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (z - a)) z :=
    fun z _ ↦ (((hasDerivAt_id z).sub_const a).pow 2).congr_deriv (by dsimp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
      (μ := volume) a r)]
  ring

private lemma doublePrimitive_nonneg_of_even {f : ℝ → ℝ}
    (hf_even : ∀ w : ℝ, f (-w) = f w) (hf_nonneg : ∀ w : ℝ, 0 ≤ f w) (y : ℝ) :
    0 ≤ doublePrimitive f y := by
  rw [← doublePrimitive_abs_of_even hf_even y]
  exact intervalIntegral.integral_nonneg (abs_nonneg y) fun z hz ↦
    intervalIntegral.integral_nonneg hz.1 fun w _ ↦ hf_nonneg w

private lemma doublePrimitive_le_sq_sub {f : ℝ → ℝ} (hf_cont : Continuous f)
    {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hf_zero : a = 0 ∨ ∀ w ∈ Set.Icc 0 a, f w = 0)
    (hf_le : ∀ w ∈ Set.Icc a r, f w ≤ 2) :
    doublePrimitive f r ≤ (r - a) ^ 2 := by
  let F₁ : ℝ → ℝ := fun z ↦ ∫ w in (0 : ℝ)..z, f w
  have hF₁_cont : Continuous F₁ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hf_cont.intervalIntegrable (μ := volume) x y) 0
  have hF₁_zero : ∀ z ∈ Set.Icc 0 a, F₁ z = 0 := fun z hz ↦ by
    rcases hf_zero with rfl | hzero
    · rw [le_antisymm hz.2 hz.1]; simp [F₁]
    · rw [show F₁ z = ∫ w in Set.Ioc 0 z, f w from intervalIntegral.integral_of_le hz.1]
      exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ hzero w ⟨hw.1.le, hw.2.trans hz.2⟩
  have h0a : (∫ z in (0 : ℝ)..a, F₁ z) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ hF₁_zero z ⟨hz.1.le, hz.2⟩
  have hF₁_le : ∀ z ∈ Set.Icc a r, F₁ z ≤ 2 * (z - a) := fun z hz ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 a) (hf_cont.intervalIntegrable (μ := volume) a z)
    have hFa : F₁ a = 0 := hF₁_zero a ⟨ha, le_rfl⟩
    have hle2 : (∫ w in a..z, f w) ≤ ∫ w in a..z, (2 : ℝ) :=
      intervalIntegral.integral_mono_on hz.1 (hf_cont.intervalIntegrable (μ := volume) a z)
        intervalIntegrable_const fun w hw ↦ hf_le w ⟨hw.1, hw.2.trans hz.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle2
    dsimp [F₁] at hsplit hFa ⊢; linarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hF₁_cont.intervalIntegrable (μ := volume) 0 a) (hF₁_cont.intervalIntegrable (μ := volume) a r)
  have hle_ar : (∫ z in a..r, F₁ z) ≤ ∫ z in a..r, 2 * (z - a) :=
    intervalIntegral.integral_mono_on har (hF₁_cont.intervalIntegrable (μ := volume) a r)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
        (μ := volume) a r) hF₁_le
  rw [integral_two_mul_sub_eq_sq] at hle_ar
  dsimp [doublePrimitive, F₁] at hadj ⊢; linarith

private lemma sq_sub_le_doublePrimitive {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ w : ℝ, 0 ≤ f w) {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hf_ge : ∀ w ∈ Set.Icc a r, 2 ≤ f w) :
    (r - a) ^ 2 ≤ doublePrimitive f r := by
  let F₁ : ℝ → ℝ := fun z ↦ ∫ w in (0 : ℝ)..z, f w
  have hF₁_cont : Continuous F₁ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hf_cont.intervalIntegrable (μ := volume) x y) 0
  have hF₁_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ F₁ z := fun z hz ↦
    intervalIntegral.integral_nonneg hz fun w _ ↦ hf_nonneg w
  have h0a : 0 ≤ ∫ z in (0 : ℝ)..a, F₁ z :=
    intervalIntegral.integral_nonneg ha fun z hz ↦ hF₁_nonneg z hz.1
  have hF₁_ge : ∀ z ∈ Set.Icc a r, 2 * (z - a) ≤ F₁ z := fun z hz ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 a) (hf_cont.intervalIntegrable (μ := volume) a z)
    have hFa : 0 ≤ F₁ a := hF₁_nonneg a ha
    have hge2 : (∫ w in a..z, (2 : ℝ)) ≤ ∫ w in a..z, f w :=
      intervalIntegral.integral_mono_on hz.1 intervalIntegrable_const
        (hf_cont.intervalIntegrable (μ := volume) a z) fun w hw ↦ hf_ge w ⟨hw.1, hw.2.trans hz.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hge2
    dsimp [F₁] at hsplit hFa ⊢; linarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hF₁_cont.intervalIntegrable (μ := volume) 0 a) (hF₁_cont.intervalIntegrable (μ := volume) a r)
  have hge_ar : (∫ z in a..r, 2 * (z - a)) ≤ ∫ z in a..r, F₁ z :=
    intervalIntegral.integral_mono_on har
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
        (μ := volume) a r) (hF₁_cont.intervalIntegrable (μ := volume) a r) hF₁_ge
  rw [integral_two_mul_sub_eq_sq] at hge_ar
  dsimp [doublePrimitive, F₁] at hadj ⊢; linarith

private lemma le_at_right_of_continuousOn_of_ae_Ioc {T B : ℝ} (hT : 0 < T) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Set.Icc 0 T)) (hae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), H t ≤ B) :
    H T ≤ B := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    (hH T ⟨hT.le, le_rfl⟩) (H T - B) (sub_pos.mpr hlt)
  let a : ℝ := max 0 (T - δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hT (by linarith)
  have hsub_null : Set.Ioc a T ⊆ {t : ℝ | t ∈ Set.Ioc 0 T ∧ ¬ H t ≤ B} := fun t ht ↦ by
    refine ⟨⟨lt_of_le_of_lt ha0 ht.1, ht.2⟩, not_le.mpr ?_⟩
    have hdist : dist t T < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1, le_max_right 0 (T - δ / 2)]
    have hHt := hball ⟨(lt_of_le_of_lt ha0 ht.1).le, ht.2⟩ hdist
    rw [Real.dist_eq] at hHt
    linarith [(abs_lt.mp hHt).1]
  have hzero : volume {t : ℝ | t ∈ Set.Ioc 0 T ∧ ¬ H t ≤ B} = 0 := by
    have hae' : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 T → H t ≤ B :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae
    rw [ae_iff] at hae'
    have hsub2 : {t : ℝ | t ∈ Set.Ioc 0 T ∧ ¬ H t ≤ B} ⊆
        {t : ℝ | ¬ (t ∈ Set.Ioc 0 T → H t ≤ B)} := fun _ ht h ↦ ht.2 (h ht.1)
    exact measure_mono_null hsub2 hae'
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioc a T) := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr haT)
  exact (measure_mono_null hsub_null hzero).not_gt hvol_pos

private lemma ae_energy_and_horizon_bound_of_doublePrimitive_seq {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {f : ℕ → ℝ → ℝ} {ΦLim fLim : ℝ → ℝ}
    (hf_cd : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hf_even : ∀ (n : ℕ) (w : ℝ), f n (-w) = f n w)
    (hf_supp : ∀ n : ℕ, ∃ R ≥ 0, ∀ w : ℝ, R ≤ |w| → f n w = 0)
    (hf_nonneg : ∀ (n : ℕ) (w : ℝ), 0 ≤ f n w)
    (hf_le_two : ∀ (n : ℕ) (w : ℝ), f n w ≤ 2)
    (hΦLim_nonneg : ∀ y : ℝ, 0 ≤ ΦLim y)
    (hΦ_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ doublePrimitive (f n) y) atTop (nhds (ΦLim y)))
    (hfLim_meas : Measurable fLim)
    (hfLim_nonneg : ∀ y : ℝ, 0 ≤ fLim y)
    (hfLim_le_two : ∀ y : ℝ, fLim y ≤ 2)
    (hf_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ f n y) atTop (nhds (fLim y))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), ΦLim (θ t x)) +
        κ * (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), ΦLim (θ₀ x)) ∧
      (0 ≤ κ →
        κ * (∫ s in (0 : ℝ)..T,
          ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) ≤
          ∫ x : UnitAddTorus (Fin d), ΦLim (θ₀ x)) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hf_abs : ∀ (n : ℕ) (w : ℝ), |f n w| ≤ 2 := fun n w ↦ by
    rw [abs_of_nonneg (hf_nonneg n w)]; exact hf_le_two n w
  have hΦ_nonneg : ∀ (n : ℕ) (y : ℝ), 0 ≤ doublePrimitive (f n) y :=
    fun n y ↦ doublePrimitive_nonneg_of_even (hf_even n) (hf_nonneg n) y
  have hΦ_le_sq : ∀ (n : ℕ) (y : ℝ), doublePrimitive (f n) y ≤ y ^ 2 := fun n y ↦ by
    rw [← doublePrimitive_abs_of_even (hf_even n) y, ← sq_abs y]
    simpa only [sub_zero] using doublePrimitive_le_sq_sub (hf_cd n).continuous le_rfl
      (abs_nonneg y) (Or.inl rfl) fun w _ ↦ hf_le_two n w
  have hΦ_cont : ∀ n : ℕ, Continuous (doublePrimitive (f n)) := fun n ↦ by
    obtain ⟨R, hR, hsupp⟩ := hf_supp n
    exact (contDiff_and_deriv_bounds_doublePrimitive (hf_cd n) (hf_even n) hR zero_le_two hsupp
      (hf_abs n)).1.continuous
  have hae_n : ∀ n : ℕ, ∀ᵐ t ∂μI,
      (∫ x : UnitAddTorus (Fin d), doublePrimitive (f n) (θ t x)) +
        κ * (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), f n (θ s x) * gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), doublePrimitive (f n) (θ₀ x) := fun n ↦ by
    obtain ⟨R, hR, hsupp⟩ := hf_supp n
    obtain ⟨hcd2, hd2, hd1_bd, hd2_bd⟩ := contDiff_and_deriv_bounds_doublePrimitive
      (hf_cd n) (hf_even n) hR zero_le_two hsupp (hf_abs n)
    simpa only [hd2] using ae_renormalized_energy_eq hT hsol hcd2 ⟨2 * R, hd1_bd⟩ ⟨2, hd2_bd⟩
      (isWeakRenormalizedSolution_of_isWeakEnergy hT hu hu_div hθ₀ hsol hcd2
        ⟨2 * R, hd1_bd⟩ ⟨2, hd2_bd⟩)
  have hgrad_prod := integrable_gradNormSq_spacetime hsol
  have hθ_meas := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.1
  have hGLim_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      fLim (θ p.1 p.2) * gradNormSq (θ p.1) p.2) (μI.prod volume) :=
    hgrad_prod.bdd_mul (hfLim_meas.comp_aemeasurable hθ_meas.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfLim_nonneg _)]; exact hfLim_le_two _)
  have hGn_prod : ∀ n : ℕ, Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      f n (θ p.1 p.2) * gradNormSq (θ p.1) p.2) (μI.prod volume) := fun n ↦
    hgrad_prod.bdd_mul ((hf_cd n).continuous.comp_aestronglyMeasurable hθ_meas)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_abs n _)
  have hlim_slice : ∀ {g : UnitAddTorus (Fin d) → ℝ}, MemLp g 2 volume →
      Tendsto (fun n : ℕ ↦ ∫ x : UnitAddTorus (Fin d), doublePrimitive (f n) (g x))
        atTop (nhds (∫ x : UnitAddTorus (Fin d), ΦLim (g x))) := fun {g} hg ↦
    tendsto_integral_of_dominated_convergence (fun x ↦ (g x) ^ 2)
      (fun n ↦ (hΦ_cont n).comp_aestronglyMeasurable hg.aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg n (g x))]; exact hΦ_le_sq n (g x))
      (Eventually.of_forall fun x ↦ hΦ_lim (g x))
  obtain ⟨_, _, hae_memLp⟩ := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.1
  have hae_eq : ∀ᵐ t ∂μI,
      (∫ x : UnitAddTorus (Fin d), ΦLim (θ t x)) +
        κ * (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), ΦLim (θ₀ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_memLp, ae_all_iff.mpr hae_n]
      with t ht ⟨ht_lp, _⟩ ht_all
    let μt : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc 0 t)).prod volume
    have hμt_le : μt ≤ μI.prod volume :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl
    have hprod_lim : Tendsto (fun n : ℕ ↦ ∫ p, f n (θ p.1 p.2) * gradNormSq (θ p.1) p.2 ∂μt)
        atTop (nhds (∫ p, fLim (θ p.1 p.2) * gradNormSq (θ p.1) p.2 ∂μt)) :=
      tendsto_integral_of_dominated_convergence (fun p ↦ 2 * gradNormSq (θ p.1) p.2)
        (fun n ↦ ((hGn_prod n).mono_measure hμt_le).aestronglyMeasurable)
        ((hgrad_prod.mono_measure hμt_le).const_mul 2)
        (fun n ↦ Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nonneg n _) (gradNormSq_nonneg _ _))]
          exact mul_le_mul_of_nonneg_right (hf_le_two n _) (gradNormSq_nonneg _ _))
        (Eventually.of_forall fun p ↦ (hf_lim (θ p.1 p.2)).mul tendsto_const_nhds)
    have hlim_D : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), f n (θ s x) * gradNormSq (θ s) x)
        atTop (nhds (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x)) := by
      have h_eq_n : ∀ n : ℕ, (∫ s in (0 : ℝ)..t,
            ∫ x : UnitAddTorus (Fin d), f n (θ s x) * gradNormSq (θ s) x) =
          ∫ p, f n (θ p.1 p.2) * gradNormSq (θ p.1) p.2 ∂μt := fun n ↦ by
        rw [intervalIntegral.integral_of_le ht.1.le]
        exact (integral_prod _ ((hGn_prod n).mono_measure hμt_le)).symm
      have h_eq_lim : (∫ s in (0 : ℝ)..t,
            ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) =
          ∫ p, fLim (θ p.1 p.2) * gradNormSq (θ p.1) p.2 ∂μt := by
        rw [intervalIntegral.integral_of_le ht.1.le]
        exact (integral_prod _ (hGLim_prod.mono_measure hμt_le)).symm
      simpa only [h_eq_n, h_eq_lim] using hprod_lim
    exact tendsto_nhds_unique ((hlim_slice ht_lp).add (hlim_D.const_mul κ))
      ((hlim_slice hθ₀).congr fun n ↦ (ht_all n).symm)
  refine ⟨hae_eq, fun _ ↦ ?_⟩
  have hDLim_ivl : IntervalIntegrable
      (fun s ↦ ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hGLim_prod.integral_prod_left
  have hH_cont : ContinuousOn
      (fun t ↦ κ * ∫ s in (0 : ℝ)..t,
        ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) (Set.Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hDLim_ivl
      (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rw [Set.uIcc_of_le hT.le] at hp; exact continuousOn_const.mul hp
  refine le_at_right_of_continuousOn_of_ae_Ioc hT hH_cont (hae_eq.mono fun t ht ↦ ?_)
  have hE_nonneg : 0 ≤ ∫ x : UnitAddTorus (Fin d), ΦLim (θ t x) :=
    integral_nonneg fun x ↦ hΦLim_nonneg (θ t x)
  linarith

end DoublePrimitiveEngine

/-! ### Global $L^2$ energy equality, inequality, and full-horizon dissipation bound -/

/-- Smooth compactly supported second-derivative approximation to $y \mapsto 2$:
$\mathrm{quadDeriv2Approx}\,n\,y = 2 \, \chi(n + 1 - y) \, \chi(n + 1 + y)$. -/
@[expose] noncomputable def quadDeriv2Approx (n : ℕ) (y : ℝ) : ℝ :=
  2 * Real.smoothTransition ((n : ℝ) + 1 - y) * Real.smoothTransition ((n : ℝ) + 1 + y)

/-- Unfolding equation for `quadDeriv2Approx`. -/
lemma quadDeriv2Approx_def (n : ℕ) (y : ℝ) :
    quadDeriv2Approx n y =
      2 * Real.smoothTransition ((n : ℝ) + 1 - y) * Real.smoothTransition ((n : ℝ) + 1 + y) := rfl

/-- Evenness of `quadDeriv2Approx n`. -/
@[simp, grind =]
lemma quadDeriv2Approx_neg (n : ℕ) (y : ℝ) :
    quadDeriv2Approx n (-y) = quadDeriv2Approx n y := by
  rw [quadDeriv2Approx_def, quadDeriv2Approx_def,
    show (n : ℝ) + 1 - -y = (n : ℝ) + 1 + y by ring,
    show (n : ℝ) + 1 + -y = (n : ℝ) + 1 - y by ring]; ring

/-- Nonnegativity of `quadDeriv2Approx n y`. -/
lemma quadDeriv2Approx_nonneg (n : ℕ) (y : ℝ) : 0 ≤ quadDeriv2Approx n y :=
  mul_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

/-- Uniform upper bound `quadDeriv2Approx n y ≤ 2`. -/
lemma quadDeriv2Approx_le_two (n : ℕ) (y : ℝ) : quadDeriv2Approx n y ≤ 2 := by
  rw [quadDeriv2Approx_def]
  nlinarith [Real.smoothTransition.le_one ((n : ℝ) + 1 - y),
    Real.smoothTransition.le_one ((n : ℝ) + 1 + y),
    Real.smoothTransition.nonneg ((n : ℝ) + 1 - y),
    Real.smoothTransition.nonneg ((n : ℝ) + 1 + y)]

private lemma quadDeriv2Approx_eq_zero_of_le_abs {n : ℕ} {y : ℝ} (hy : (n : ℝ) + 1 ≤ |y|) :
    quadDeriv2Approx n y = 0 := by
  rw [quadDeriv2Approx_def]
  rcases le_abs.mp hy with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := (n : ℝ) + 1 - y) (by linarith)]; ring
  · rw [Real.smoothTransition.zero_of_nonpos (x := (n : ℝ) + 1 + y) (by linarith)]; ring

private lemma quadDeriv2Approx_eq_two_of_abs_le {n : ℕ} {y : ℝ} (hy : |y| ≤ (n : ℝ)) :
    quadDeriv2Approx n y = 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  rw [quadDeriv2Approx_def, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- Pointwise convergence `quadDeriv2Approx n y → 2` for every $y \in \mathbb{R}$ (including
$y = 0$). -/
lemma tendsto_quadDeriv2Approx (y : ℝ) :
    Tendsto (fun n : ℕ ↦ quadDeriv2Approx n y) atTop (nhds 2) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (quadDeriv2Approx_eq_two_of_abs_le (hN.trans (Nat.cast_le.mpr hn))).symm

/-- Smooth bounded-derivative convex approximation to $y \mapsto y^2$ given by the double primitive
of `quadDeriv2Approx n`. -/
@[expose] noncomputable def quadPhiApprox (n : ℕ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, ∫ w in (0 : ℝ)..z, quadDeriv2Approx n w

/-- Unfolding equation for `quadPhiApprox`. -/
lemma quadPhiApprox_def (n : ℕ) (y : ℝ) :
    quadPhiApprox n y = ∫ z in (0 : ℝ)..y, ∫ w in (0 : ℝ)..z, quadDeriv2Approx n w := rfl

private lemma quadPhiApprox_eq_doublePrimitive (n : ℕ) :
    quadPhiApprox n = doublePrimitive (quadDeriv2Approx n) := rfl

private lemma contDiff_quadDeriv2Approx (n : ℕ) : ContDiff ℝ ∞ (quadDeriv2Approx n) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- Value of `quadPhiApprox n` at $0$. -/
@[simp, grind =]
lemma quadPhiApprox_zero (n : ℕ) : quadPhiApprox n 0 = 0 := doublePrimitive_zero _

/-- Evenness of `quadPhiApprox n`. -/
@[simp, grind =]
lemma quadPhiApprox_neg (n : ℕ) (y : ℝ) : quadPhiApprox n (-y) = quadPhiApprox n y :=
  doublePrimitive_neg_of_even (quadDeriv2Approx_neg n) y

/-- Nonnegativity `0 ≤ quadPhiApprox n y`. -/
lemma quadPhiApprox_nonneg (n : ℕ) (y : ℝ) : 0 ≤ quadPhiApprox n y :=
  doublePrimitive_nonneg_of_even (quadDeriv2Approx_neg n) (quadDeriv2Approx_nonneg n) y

/-- Quadratic upper bound `quadPhiApprox n y ≤ y ^ 2`. -/
lemma quadPhiApprox_le_sq (n : ℕ) (y : ℝ) : quadPhiApprox n y ≤ y ^ 2 := by
  rw [quadPhiApprox_eq_doublePrimitive, ← doublePrimitive_abs_of_even (quadDeriv2Approx_neg n) y,
    ← sq_abs y]
  simpa only [sub_zero] using doublePrimitive_le_sq_sub (contDiff_quadDeriv2Approx n).continuous
    le_rfl (abs_nonneg y) (Or.inl rfl) fun w _ ↦ quadDeriv2Approx_le_two n w

private lemma quadPhiApprox_deriv_data (n : ℕ) :
    ContDiff ℝ 2 (quadPhiApprox n) ∧
      deriv (deriv (quadPhiApprox n)) = quadDeriv2Approx n ∧
      (∀ y : ℝ, |deriv (quadPhiApprox n) y| ≤ 2 * ((n : ℝ) + 1)) ∧
      (∀ y : ℝ, |deriv (deriv (quadPhiApprox n)) y| ≤ 2) :=
  contDiff_and_deriv_bounds_doublePrimitive (contDiff_quadDeriv2Approx n) (quadDeriv2Approx_neg n)
    (by positivity) zero_le_two (fun _ hw ↦ quadDeriv2Approx_eq_zero_of_le_abs hw) fun w ↦ by
      rw [abs_of_nonneg (quadDeriv2Approx_nonneg n w)]; exact quadDeriv2Approx_le_two n w

/-- $C^2$ regularity of `quadPhiApprox n`. -/
lemma contDiff_quadPhiApprox (n : ℕ) : ContDiff ℝ 2 (quadPhiApprox n) :=
  (quadPhiApprox_deriv_data n).1

/-- Second derivative identity `deriv (deriv (quadPhiApprox n)) = quadDeriv2Approx n`. -/
@[simp, grind =]
lemma deriv_deriv_quadPhiApprox (n : ℕ) :
    deriv (deriv (quadPhiApprox n)) = quadDeriv2Approx n :=
  (quadPhiApprox_deriv_data n).2.1

/-- Global first-derivative bound for `quadPhiApprox n`. -/
lemma exists_abs_deriv_quadPhiApprox_le (n : ℕ) :
    ∃ C₁ : ℝ, ∀ y : ℝ, |deriv (quadPhiApprox n) y| ≤ C₁ :=
  ⟨2 * ((n : ℝ) + 1), (quadPhiApprox_deriv_data n).2.2.1⟩

/-- Pointwise convergence `quadPhiApprox n y → y ^ 2` for every $y \in \mathbb{R}$. -/
lemma tendsto_quadPhiApprox (y : ℝ) :
    Tendsto (fun n : ℕ ↦ quadPhiApprox n y) atTop (nhds (y ^ 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (le_antisymm (quadPhiApprox_le_sq n y) ?_).symm
  rw [quadPhiApprox_eq_doublePrimitive, ← doublePrimitive_abs_of_even (quadDeriv2Approx_neg n) y,
    ← sq_abs y]
  simpa only [sub_zero] using sq_sub_le_doublePrimitive (contDiff_quadDeriv2Approx n).continuous
    (quadDeriv2Approx_nonneg n) le_rfl (abs_nonneg y) fun w hw ↦ le_of_eq
      (quadDeriv2Approx_eq_two_of_abs_le
        ((abs_of_nonneg hw.1).trans_le (hw.2.trans (hN.trans (Nat.cast_le.mpr hn))))).symm

section EnergyAndTail

variable {T κ : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
  {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}

private lemma l2NormSq_energy_and_horizon_bound (hT : 0 < T) (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      l2NormSq (θ t) + 2 * cumulativeDissipation κ t θ = l2NormSq θ₀) ∧
      (0 ≤ κ → 2 * cumulativeDissipation κ T θ ≤ l2NormSq θ₀) := by
  obtain ⟨hae, hhor⟩ := ae_energy_and_horizon_bound_of_doublePrimitive_seq hT hu hu_div hθ₀ hsol
    contDiff_quadDeriv2Approx quadDeriv2Approx_neg
    (fun n ↦ ⟨(n : ℝ) + 1, by positivity, fun _ hw ↦ quadDeriv2Approx_eq_zero_of_le_abs hw⟩)
    quadDeriv2Approx_nonneg quadDeriv2Approx_le_two
    (fun y ↦ sq_nonneg y) tendsto_quadPhiApprox
    measurable_const (fun _ ↦ zero_le_two) (fun _ ↦ le_rfl) tendsto_quadDeriv2Approx
  have h2_pull : ∀ t : ℝ, κ * (∫ s in (0 : ℝ)..t,
        ∫ x : UnitAddTorus (Fin d), (2 : ℝ) * gradNormSq (θ s) x) =
      2 * cumulativeDissipation κ t θ := fun t ↦ by
    simp_rw [integral_const_mul, intervalIntegral.integral_const_mul,
      cumulativeDissipation_def, dirichletEnergy_def]; ring
  exact ⟨hae.mono fun t ht ↦ by simpa only [l2NormSq_def, h2_pull t] using ht,
    fun hκ ↦ by simpa only [l2NormSq_def, h2_pull T] using hhor hκ⟩

/-- Global a.e. $L^2$ energy equality on $(0, T]$ for weak energy advection-diffusion solutions
with bounded, almost-everywhere smooth divergence-free drift. -/
theorem ae_l2NormSq_add_two_mul_cumulativeDissipation_eq (hT : 0 < T)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      l2NormSq (θ t) + 2 * cumulativeDissipation κ t θ = l2NormSq θ₀ :=
  (l2NormSq_energy_and_horizon_bound hT hu hu_div hθ₀ hsol).1

/-- Global a.e. $L^2$ energy dissipation inequality on $(0, T]$ for weak energy advection-diffusion
solutions with bounded, almost-everywhere smooth divergence-free drift. -/
theorem ae_l2NormSq_add_two_mul_cumulativeDissipation_le (hT : 0 < T)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      l2NormSq (θ t) + 2 * cumulativeDissipation κ t θ ≤ l2NormSq θ₀ :=
  (ae_l2NormSq_add_two_mul_cumulativeDissipation_eq hT hu hu_div hθ₀ hsol).mono fun _ ht ↦ ht.le

/-- Full-horizon cumulative dissipation bound $2\kappa \int_0^T \mathcal{E}(\theta(s)) \, ds \le
\|\theta_0\|_{L^2}^2$ when $\kappa \ge 0$. -/
theorem two_mul_cumulativeDissipation_le (hT : 0 < T) (hκ : 0 ≤ κ)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    2 * cumulativeDissipation κ T θ ≤ l2NormSq θ₀ :=
  (l2NormSq_energy_and_horizon_bound hT hu hu_div hθ₀ hsol).2 hκ

end EnergyAndTail

/-! ### Quantitative $L^2$ level-set tail equality and inequality ($M \ge 0$) -/

/-- Smooth compactly supported second-derivative approximation to
$y \mapsto 2 \, \mathbf{1}_{\{|y| > M\}}$ with transition width $\eta_n = (n + 1)^{-1}$ and outer
cutoff radius $R_n + 1 = M + n + 2$. -/
@[expose] noncomputable def tailDeriv2Approx (M : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  2 * (Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
      Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹)) *
    Real.smoothTransition (M + (n : ℝ) + 1 + 1 - y) *
    Real.smoothTransition (M + (n : ℝ) + 1 + 1 + y)

/-- Unfolding equation for `tailDeriv2Approx`. -/
lemma tailDeriv2Approx_def (M : ℝ) (n : ℕ) (y : ℝ) :
    tailDeriv2Approx M n y =
      2 * (Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
          Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹)) *
        Real.smoothTransition (M + (n : ℝ) + 1 + 1 - y) *
        Real.smoothTransition (M + (n : ℝ) + 1 + 1 + y) := rfl

/-- Evenness of `tailDeriv2Approx M n`. -/
@[simp, grind =]
lemma tailDeriv2Approx_neg (M : ℝ) (n : ℕ) (y : ℝ) :
    tailDeriv2Approx M n (-y) = tailDeriv2Approx M n y := by
  rw [tailDeriv2Approx_def, tailDeriv2Approx_def, neg_neg,
    show M + (n : ℝ) + 1 + 1 - -y = M + (n : ℝ) + 1 + 1 + y by ring,
    show M + (n : ℝ) + 1 + 1 + -y = M + (n : ℝ) + 1 + 1 - y by ring]; ring

/-- Nonnegativity of `tailDeriv2Approx M n y`. -/
lemma tailDeriv2Approx_nonneg (M : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ tailDeriv2Approx M n y :=
  mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)))
    (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)

private lemma tailDeriv2Approx_eq_zero_of_abs_le (M : ℝ) (n : ℕ) {y : ℝ} (hy : |y| ≤ M) :
    tailDeriv2Approx M n y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have hη : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  rw [tailDeriv2Approx_def,
    Real.smoothTransition.zero_of_nonpos
      (x := (y - M) / ((n : ℝ) + 1)⁻¹) (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
    Real.smoothTransition.zero_of_nonpos
      (x := (-y - M) / ((n : ℝ) + 1)⁻¹) (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]; ring

private lemma tailDeriv2Approx_eq_zero_of_le_abs (M : ℝ) (n : ℕ) {y : ℝ}
    (hy : M + (n : ℝ) + 2 ≤ |y|) : tailDeriv2Approx M n y = 0 := by
  rw [tailDeriv2Approx_def]
  rcases le_abs.mp hy with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := M + (n : ℝ) + 1 + 1 - y) (by linarith)]; ring
  · rw [Real.smoothTransition.zero_of_nonpos (x := M + (n : ℝ) + 1 + 1 + y) (by linarith)]; ring

/-- Pointwise bound `tailDeriv2Approx M n y ≤ 2 * ({z | M < |z|}.indicator 1 y)` for $M \ge 0$. -/
lemma tailDeriv2Approx_le_two_mul_indicator {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (y : ℝ) :
    tailDeriv2Approx M n y ≤ 2 * ({z : ℝ | M < |z|}.indicator (1 : ℝ → ℝ) y) := by
  rcases le_or_gt |y| M with hy | hy
  · rw [tailDeriv2Approx_eq_zero_of_abs_le M n hy, Set.indicator_of_notMem (by simpa using hy),
      mul_zero]
  · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply, mul_one, tailDeriv2Approx_def]
    have hη : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hsum_le : Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
        Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹) ≤ 1 := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [Real.smoothTransition.zero_of_nonpos (x := (-y - M) / ((n : ℝ) + 1)⁻¹)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), add_zero]
        exact Real.smoothTransition.le_one _
      · rw [Real.smoothTransition.zero_of_nonpos (x := (y - M) / ((n : ℝ) + 1)⁻¹)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_add]
        exact Real.smoothTransition.le_one _
    have h1 := Real.smoothTransition.le_one (M + (n : ℝ) + 1 + 1 - y)
    have h2 := Real.smoothTransition.le_one (M + (n : ℝ) + 1 + 1 + y)
    have hn1 := Real.smoothTransition.nonneg (M + (n : ℝ) + 1 + 1 - y)
    have hn2 := Real.smoothTransition.nonneg (M + (n : ℝ) + 1 + 1 + y)
    have hn0 : 0 ≤ Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
        Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹) :=
      add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hprod1 : (Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
        Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹)) *
        Real.smoothTransition (M + (n : ℝ) + 1 + 1 - y) ≤ 1 := by nlinarith
    have hprod0 : 0 ≤ (Real.smoothTransition ((y - M) / ((n : ℝ) + 1)⁻¹) +
        Real.smoothTransition ((-y - M) / ((n : ℝ) + 1)⁻¹)) *
        Real.smoothTransition (M + (n : ℝ) + 1 + 1 - y) := mul_nonneg hn0 hn1
    nlinarith

private lemma tailDeriv2Approx_eq_two_of_mem_plateau {M : ℝ} (hM : 0 ≤ M) {n : ℕ} {w : ℝ}
    (hw_lo : M + ((n : ℝ) + 1)⁻¹ ≤ w) (hw_hi : w ≤ M + (n : ℝ) + 1) :
    tailDeriv2Approx M n w = 2 := by
  have hη : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hw0 : 0 ≤ w := (add_nonneg hM hη.le).trans hw_lo
  rw [tailDeriv2Approx_def,
    Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith)),
    Real.smoothTransition.zero_of_nonpos (x := (-w - M) / ((n : ℝ) + 1)⁻¹)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- Pointwise convergence `tailDeriv2Approx M n y → 2 * ({z | M < |z|}.indicator 1 y)` as
$n \to \infty$ for every $M \ge 0$ and every $y \in \mathbb{R}$. -/
lemma tendsto_tailDeriv2Approx {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ tailDeriv2Approx M n y) atTop
      (nhds (2 * ({z : ℝ | M < |z|}.indicator (1 : ℝ → ℝ) y))) := by
  rcases le_or_gt |y| M with hy | hy
  · simp only [tailDeriv2Approx_eq_zero_of_abs_le M _ hy,
      Set.indicator_of_notMem (show y ∉ {z : ℝ | M < |z|} by simpa using hy),
      mul_zero, tendsto_const_nhds]
  · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply, mul_one]
    obtain ⟨N, hN⟩ := exists_nat_ge (max ((|y| - M)⁻¹) (|y| - M))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_cast : max ((|y| - M)⁻¹) (|y| - M) ≤ (n : ℝ) + 1 :=
      (hN.trans (Nat.cast_le.mpr hn)).trans (by linarith)
    have hη_le : ((n : ℝ) + 1)⁻¹ ≤ |y| - M :=
      (inv_le_comm₀ (by positivity) (sub_pos.mpr hy)).mpr ((le_max_left _ _).trans hn_cast)
    have heq_abs : tailDeriv2Approx M n y = tailDeriv2Approx M n |y| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_neg hy0, tailDeriv2Approx_neg]
    rw [heq_abs, tailDeriv2Approx_eq_two_of_mem_plateau hM (by linarith)
      (by linarith [(le_max_right _ _).trans hn_cast])]

/-- Smooth bounded-derivative convex approximation to $y \mapsto (|y| - M)_+^2$ given by the
double primitive of `tailDeriv2Approx M n`. -/
@[expose] noncomputable def tailPhiApprox (M : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, ∫ w in (0 : ℝ)..z, tailDeriv2Approx M n w

/-- Unfolding equation for `tailPhiApprox`. -/
lemma tailPhiApprox_def (M : ℝ) (n : ℕ) (y : ℝ) :
    tailPhiApprox M n y = ∫ z in (0 : ℝ)..y, ∫ w in (0 : ℝ)..z, tailDeriv2Approx M n w := rfl

private lemma tailPhiApprox_eq_doublePrimitive (M : ℝ) (n : ℕ) :
    tailPhiApprox M n = doublePrimitive (tailDeriv2Approx M n) := rfl

private lemma contDiff_tailDeriv2Approx (M : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (tailDeriv2Approx M n) :=
  ((contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).add
      (Real.smoothTransition.contDiff.comp
        ((contDiff_neg.sub contDiff_const).div_const _)))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- Value of `tailPhiApprox M n` at $0$. -/
@[simp, grind =]
lemma tailPhiApprox_zero (M : ℝ) (n : ℕ) : tailPhiApprox M n 0 = 0 := doublePrimitive_zero _

/-- Evenness of `tailPhiApprox M n`. -/
@[simp, grind =]
lemma tailPhiApprox_neg (M : ℝ) (n : ℕ) (y : ℝ) :
    tailPhiApprox M n (-y) = tailPhiApprox M n y :=
  doublePrimitive_neg_of_even (tailDeriv2Approx_neg M n) y

/-- Nonnegativity `0 ≤ tailPhiApprox M n y`. -/
lemma tailPhiApprox_nonneg (M : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ tailPhiApprox M n y :=
  doublePrimitive_nonneg_of_even (tailDeriv2Approx_neg M n) (tailDeriv2Approx_nonneg M n) y

private lemma tailPhiApprox_eq_zero_of_abs_le {M : ℝ} (n : ℕ) {y : ℝ} (hy : |y| ≤ M) :
    tailPhiApprox M n y = 0 := by
  rw [tailPhiApprox_eq_doublePrimitive, ← doublePrimitive_abs_of_even (tailDeriv2Approx_neg M n) y]
  have hle := doublePrimitive_le_sq_sub (contDiff_tailDeriv2Approx M n).continuous
    (abs_nonneg y) le_rfl (Or.inr fun w hw ↦
      tailDeriv2Approx_eq_zero_of_abs_le M n ((abs_of_nonneg hw.1).trans_le (hw.2.trans hy)))
    fun w hw ↦ by
      rw [tailDeriv2Approx_eq_zero_of_abs_le M n
        ((abs_of_nonneg ((abs_nonneg y).trans hw.1)).trans_le (hw.2.trans hy))]
      exact zero_le_two
  rw [sub_self, zero_pow two_ne_zero] at hle
  exact le_antisymm hle (doublePrimitive_nonneg_of_even (tailDeriv2Approx_neg M n)
    (tailDeriv2Approx_nonneg M n) |y|)

private lemma max_abs_sub_sq_le_sq {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    (max (|y| - M) 0) ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs y]
  rcases le_or_gt |y| M with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy), zero_pow two_ne_zero]; exact sq_nonneg |y|
  · rw [max_eq_left (sub_pos.mpr hy).le]; nlinarith

/-- Upper bound `tailPhiApprox M n y ≤ (max (|y| - M) 0) ^ 2` for $M \ge 0$. -/
lemma tailPhiApprox_le_max_sq {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (y : ℝ) :
    tailPhiApprox M n y ≤ (max (|y| - M) 0) ^ 2 := by
  rcases le_or_gt |y| M with hy | hy
  · rw [tailPhiApprox_eq_zero_of_abs_le n hy, max_eq_right (sub_nonpos.mpr hy),
      zero_pow two_ne_zero]
  · rw [max_eq_left (sub_pos.mpr hy).le, tailPhiApprox_eq_doublePrimitive,
      ← doublePrimitive_abs_of_even (tailDeriv2Approx_neg M n) y]
    refine doublePrimitive_le_sq_sub (contDiff_tailDeriv2Approx M n).continuous hM hy.le
      (Or.inr fun w hw ↦ tailDeriv2Approx_eq_zero_of_abs_le M n
        ((abs_of_nonneg hw.1).trans_le hw.2))
      fun w _ ↦ (tailDeriv2Approx_le_two_mul_indicator hM n w).trans ?_
    by_cases hwM : w ∈ {z : ℝ | M < |z|} <;> simp [hwM]

private lemma tailPhiApprox_deriv_data {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ContDiff ℝ 2 (tailPhiApprox M n) ∧
      deriv (deriv (tailPhiApprox M n)) = tailDeriv2Approx M n ∧
      (∀ y : ℝ, |deriv (tailPhiApprox M n) y| ≤ 2 * (M + (n : ℝ) + 2)) ∧
      (∀ y : ℝ, |deriv (deriv (tailPhiApprox M n)) y| ≤ 2) :=
  contDiff_and_deriv_bounds_doublePrimitive (contDiff_tailDeriv2Approx M n)
    (tailDeriv2Approx_neg M n) (R := M + (n : ℝ) + 2) (by positivity) zero_le_two
    (fun _ hw ↦ tailDeriv2Approx_eq_zero_of_le_abs M n hw) fun w ↦ by
      rw [abs_of_nonneg (tailDeriv2Approx_nonneg M n w)]
      refine (tailDeriv2Approx_le_two_mul_indicator hM n w).trans ?_
      by_cases hwM : w ∈ {z : ℝ | M < |z|} <;> simp [hwM]

/-- $C^2$ regularity of `tailPhiApprox M n` when $M \ge 0$. -/
lemma contDiff_tailPhiApprox {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : ContDiff ℝ 2 (tailPhiApprox M n) :=
  (tailPhiApprox_deriv_data hM n).1

/-- Second derivative identity `deriv (deriv (tailPhiApprox M n)) = tailDeriv2Approx M n` for
$M \ge 0$. -/
lemma deriv_deriv_tailPhiApprox {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    deriv (deriv (tailPhiApprox M n)) = tailDeriv2Approx M n :=
  (tailPhiApprox_deriv_data hM n).2.1

/-- Global first-derivative bound for `tailPhiApprox M n` when $M \ge 0$. -/
lemma exists_abs_deriv_tailPhiApprox_le {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C₁ : ℝ, ∀ y : ℝ, |deriv (tailPhiApprox M n) y| ≤ C₁ :=
  ⟨2 * (M + (n : ℝ) + 2), (tailPhiApprox_deriv_data hM n).2.2.1⟩

/-- Pointwise convergence `tailPhiApprox M n y → (max (|y| - M) 0) ^ 2` as $n \to \infty$ for
every $M \ge 0$ and every $y \in \mathbb{R}$. -/
lemma tendsto_tailPhiApprox {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ tailPhiApprox M n y) atTop (nhds ((max (|y| - M) 0) ^ 2)) := by
  rcases le_or_gt |y| M with hy | hy
  · simp only [tailPhiApprox_eq_zero_of_abs_le _ hy, max_eq_right (sub_nonpos.mpr hy),
      zero_pow two_ne_zero, tendsto_const_nhds]
  · rw [max_eq_left (sub_pos.mpr hy).le]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlow : Tendsto (fun n : ℕ ↦ (|y| - M - ((n : ℝ) + 1)⁻¹) ^ 2) atTop
        (nhds ((|y| - M) ^ 2)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hinv).pow 2
    obtain ⟨N, hN⟩ := exists_nat_ge (max ((|y| - M)⁻¹) (|y| - M))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        simpa only [max_eq_left (sub_pos.mpr hy).le] using tailPhiApprox_le_max_sq hM n y)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_cast : max ((|y| - M)⁻¹) (|y| - M) ≤ (n : ℝ) + 1 :=
      (hN.trans (Nat.cast_le.mpr hn)).trans (by linarith)
    have hη_le : ((n : ℝ) + 1)⁻¹ ≤ |y| - M :=
      (inv_le_comm₀ (by positivity) (sub_pos.mpr hy)).mpr ((le_max_left _ _).trans hn_cast)
    have hhi : |y| ≤ M + (n : ℝ) + 1 := by linarith [(le_max_right _ _).trans hn_cast]
    rw [tailPhiApprox_eq_doublePrimitive,
      ← doublePrimitive_abs_of_even (tailDeriv2Approx_neg M n) y,
      show |y| - M - ((n : ℝ) + 1)⁻¹ = |y| - (M + ((n : ℝ) + 1)⁻¹) by ring]
    exact sq_sub_le_doublePrimitive (contDiff_tailDeriv2Approx M n).continuous
      (tailDeriv2Approx_nonneg M n) (by positivity) (by linarith) fun w hw ↦
      le_of_eq (tailDeriv2Approx_eq_two_of_mem_plateau hM hw.1 (hw.2.trans hhi)).symm

section Consequences

variable {τ T κ M c : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
  {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
  {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ}

private lemma l2_tail_energy_and_horizon_bound (hT : 0 < T) (hM : 0 ≤ M)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), (max (|θ t x| - M) 0) ^ 2) +
        2 * κ * (∫ s in (0 : ℝ)..t,
          ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2) ∧
      (0 ≤ κ →
        2 * κ * (∫ s in (0 : ℝ)..T,
          ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) ≤
          ∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2) := by
  let fLim : ℝ → ℝ := fun y ↦ 2 * ({z : ℝ | M < |z|}.indicator (1 : ℝ → ℝ) y)
  have hfLim_meas : Measurable fLim :=
    ((measurable_const (a := (1 : ℝ))).indicator
      (isOpen_Ioi.preimage continuous_abs).measurableSet).const_mul 2
  have hfLim_nonneg : ∀ y : ℝ, 0 ≤ fLim y := fun y ↦ by
    by_cases hy : y ∈ {z : ℝ | M < |z|} <;> simp [fLim, hy]
  have hfLim_le_two : ∀ y : ℝ, fLim y ≤ 2 := fun y ↦ by
    by_cases hy : y ∈ {z : ℝ | M < |z|} <;> simp [fLim, hy]
  obtain ⟨hae, hhor⟩ := ae_energy_and_horizon_bound_of_doublePrimitive_seq
    (ΦLim := fun y ↦ (max (|y| - M) 0) ^ 2) hT hu hu_div hθ₀ hsol
    (contDiff_tailDeriv2Approx M) (tailDeriv2Approx_neg M)
    (fun n ↦ ⟨M + (n : ℝ) + 2, by positivity,
      fun _ hw ↦ tailDeriv2Approx_eq_zero_of_le_abs M n hw⟩)
    (tailDeriv2Approx_nonneg M)
    (fun n w ↦ (tailDeriv2Approx_le_two_mul_indicator hM n w).trans (hfLim_le_two w))
    (fun _ ↦ sq_nonneg _) (tendsto_tailPhiApprox hM)
    hfLim_meas hfLim_nonneg hfLim_le_two (tendsto_tailDeriv2Approx hM)
  obtain ⟨_, _, hae_memLp⟩ := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.1
  have hslice_eq : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) =
        2 * ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x := by
    filter_upwards [hae_memLp] with s ⟨hs_lp, _⟩
    have hnull : NullMeasurableSet {x : UnitAddTorus (Fin d) | M < |θ s x|} volume :=
      (continuous_abs.measurable.comp_aemeasurable
        hs_lp.aestronglyMeasurable.aemeasurable).nullMeasurable measurableSet_Ioi
    have hpt : (fun x : UnitAddTorus (Fin d) ↦ fLim (θ s x) * gradNormSq (θ s) x) =
        fun x ↦ 2 * ({x : UnitAddTorus (Fin d) | M < |θ s x|}.indicator (gradNormSq (θ s)) x) := by
      ext x; by_cases hx : M < |θ s x| <;> simp [fLim, hx]
    rw [hpt, integral_const_mul, integral_indicator₀ hnull]
  have hivl_eq : ∀ {t : ℝ}, 0 ≤ t → t ≤ T →
      κ * (∫ s in (0 : ℝ)..t,
          ∫ x : UnitAddTorus (Fin d), fLim (θ s x) * gradNormSq (θ s) x) =
        2 * κ * (∫ s in (0 : ℝ)..t,
          ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) :=
    fun {t} ht0 htT ↦ by
      have hae_t := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hslice_eq
      rw [intervalIntegral_congr_ae_Ioc_st ht0 hae_t, intervalIntegral.integral_const_mul]; ring
  refine ⟨?_, fun hκ ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht ht_eq
    rwa [hivl_eq ht.1.le ht.2] at ht_eq
  · have h := hhor hκ; rwa [hivl_eq hT.le le_rfl] at h

/-- Quantitative a.e. $L^2$ level-set tail energy and dissipation identity on $(0, T]$ for every
threshold $M \ge 0$. -/
theorem ae_l2_tail_add_dissipation_eq (hT : 0 < T) (hM : 0 ≤ M) (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), (max (|θ t x| - M) 0) ^ 2) +
        2 * κ * (∫ s in (0 : ℝ)..t,
          ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) =
        ∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2 :=
  (l2_tail_energy_and_horizon_bound hT hM hu hu_div hθ₀ hsol).1

/-- Quantitative a.e. $L^2$ level-set tail energy and dissipation inequality on $(0, T]$ for every
threshold $M \ge 0$. -/
theorem ae_l2_tail_add_dissipation_le (hT : 0 < T) (hM : 0 ≤ M) (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), (max (|θ t x| - M) 0) ^ 2) +
        2 * κ * (∫ s in (0 : ℝ)..t,
          ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) ≤
        ∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2 :=
  (ae_l2_tail_add_dissipation_eq hT hM hu hu_div hθ₀ hsol).mono fun _ ht ↦ ht.le

/-- Full-horizon level-set tail dissipation bound on $[0, T]$ when $\kappa \ge 0$ and $M \ge 0$. -/
theorem two_mul_tail_dissipation_le (hT : 0 < T) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    2 * κ * (∫ s in (0 : ℝ)..T,
      ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) ≤
      ∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2 :=
  (l2_tail_energy_and_horizon_bound hT hM hu hu_div hθ₀ hsol).2 hκ

/-! ### Stampacchia $L^\infty$ maximum principle -/

/-- Every weak advection-diffusion solution on $[0, T] \times \mathbb{T}^d$ with $T > 0$
automatically has `Integrable θ₀ volume` by testing against a smooth cutoff equal to $1$ at
$t = 0$. -/
lemma IsWeakAdvectionDiffusionSolution.integrable_initial (hT : 0 < T)
    (hwad : IsWeakAdvectionDiffusionSolution T κ u θ₀ θ) :
    Integrable θ₀ volume := by
  let ψ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t _ ↦ Real.smoothTransition (1 - 2 * t / T)
  have hψ : IsMacroTestFunction T ψ := by
    rw [isMacroTestFunction_iff]
    refine ⟨Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_fst).div_const T)),
      T / 2, by linarith, fun t ht _ ↦ Real.smoothTransition.zero_of_nonpos ?_⟩
    linarith [(one_le_div hT).mpr (by linarith : T ≤ 2 * t)]
  have hint := ((isWeakAdvectionDiffusionSolution_iff.mp hwad) ψ hψ).2.2.1
  have hψ0 : ∀ x : UnitAddTorus (Fin d), ψ 0 x = 1 := fun _ ↦ by
    dsimp [ψ]; rw [mul_zero, zero_div, sub_zero, Real.smoothTransition.one]
  simpa only [hψ0, mul_one] using hint

/-- Stampacchia $L^\infty$ maximum principle for weak energy advection-diffusion solutions on
$(0, T] \times \mathbb{T}^d$ with $\kappa \ge 0$ and bounded, almost-everywhere smooth
divergence-free drift: if $|\theta_0(x)| \le M$ almost everywhere ($M \ge 0$), then
$|\theta(t, x)| \le M$ for almost every $t \in (0, T]$ and almost every $x \in \mathbb{T}^d$. -/
theorem ae_abs_le_of_isWeakEnergy (hT : 0 < T) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    (hθ₀_bound : ∀ᵐ x : UnitAddTorus (Fin d), |θ₀ x| ≤ M) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ∀ᵐ x : UnitAddTorus (Fin d), |θ t x| ≤ M := by
  have hθ₀_int := IsWeakAdvectionDiffusionSolution.integrable_initial hT
    (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).1
  have hθ₀_lp : MemLp θ₀ 2 volume :=
    MemLp.of_bound hθ₀_int.aestronglyMeasurable M
      (hθ₀_bound.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hrhs_zero : (∫ x : UnitAddTorus (Fin d), (max (|θ₀ x| - M) 0) ^ 2) = 0 :=
    integral_eq_zero_of_ae (hθ₀_bound.mono fun x hx ↦ by
      change (max (|θ₀ x| - M) 0) ^ 2 = 0
      rw [max_eq_right (sub_nonpos.mpr hx), zero_pow two_ne_zero])
  obtain ⟨_, _, hae_memLp⟩ := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_memLp,
    ae_l2_tail_add_dissipation_le hT hM hu hu_div hθ₀_lp hsol] with t ht ⟨ht_lp, _⟩ htail
  rw [hrhs_zero] at htail
  have hdiss_nonneg : 0 ≤ 2 * κ * (∫ s in (0 : ℝ)..t,
      ∫ x in {x : UnitAddTorus (Fin d) | M < |θ s x|}, gradNormSq (θ s) x) :=
    mul_nonneg (mul_nonneg zero_le_two hκ)
      (intervalIntegral.integral_nonneg ht.1.le fun s _ ↦
        integral_nonneg fun x ↦ gradNormSq_nonneg (θ s) x)
  have htail_zero : (∫ x : UnitAddTorus (Fin d), (max (|θ t x| - M) 0) ^ 2) = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have htail_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ (max (|θ t x| - M) 0) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq ht_lp.aestronglyMeasurable).mp ht_lp).mono'
      ((((continuous_abs.sub continuous_const).max continuous_const).pow
        2).comp_aestronglyMeasurable ht_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact max_abs_sub_sq_le_sq hM (θ t x))
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    htail_int).mp htail_zero).mono fun _ hx ↦
    sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hx))

/-! ### Almost-everywhere constant initial data rigidity -/

private lemma cumulativeDissipation_mono_time {t₁ t₂ : ℝ} (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    cumulativeDissipation κ t₁ θ ≤ cumulativeDissipation κ t₂ θ := by
  have hdir_ivl := (hsol.ae_dirichletEnergy_integrable hT).2
  have h01 : IntervalIntegrable (fun s ↦ dirichletEnergy (θ s)) volume 0 t₁ :=
    hdir_ivl.mono_set (by
      rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right (ht₁₂.trans ht₂))
  have h12 : IntervalIntegrable (fun s ↦ dirichletEnergy (θ s)) volume t₁ t₂ :=
    hdir_ivl.mono_set (by
      rw [Set.uIcc_of_le ht₁₂, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc ht₁ ht₂)
  rw [cumulativeDissipation_def, cumulativeDissipation_def,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12, mul_add]
  have htail_nonneg : 0 ≤ κ * ∫ s in t₁..t₂, dirichletEnergy (θ s) :=
    mul_nonneg hκ (intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦ dirichletEnergy_nonneg (θ s))
  linarith

/-- Almost-everywhere constant initial data rigidity: if $0 \le \tau \le T$, $0 < T$,
$\kappa \ge 0$, `u` is bounded and almost everywhere smooth and divergence-free on $(0, T]$,
$\theta_0 = b$ almost everywhere on $\mathbb{T}^d$, and `θ` is a weak energy advection-diffusion
solution on $[0, T] \times \mathbb{T}^d$, then $\theta = b$ almost everywhere on
$(0, T] \times \mathbb{T}^d$ and the cumulative dissipation on $[0, \tau]$ vanishes. -/
theorem ae_eq_const_and_cumulativeDissipation_eq_zero_of_isWeakEnergy
    (hT : 0 < T) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hκ : 0 ≤ κ)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {b : ℝ} (hθ₀ : θ₀ =ᵐ[volume] fun _ ↦ b)
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (Function.uncurry θ =ᵐ[(volume.restrict (Set.Ioc 0 T)).prod volume] fun _ ↦ b) ∧
      cumulativeDissipation κ τ θ = 0 := by
  let θ₀' : UnitAddTorus (Fin d) → ℝ := fun x ↦ θ₀ x - b
  let θ' : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ θ t x - b
  have hθ₀'_zero : θ₀' =ᵐ[volume] 0 := hθ₀.mono fun _ hx ↦ sub_eq_zero.mpr hx
  have hθ₀'_lp : MemLp θ₀' 2 volume := (memLp_const (0 : ℝ)).ae_eq hθ₀'_zero.symm
  have hl2_θ₀' : l2NormSq θ₀' = 0 := by
    rw [l2NormSq_def]
    exact integral_eq_zero_of_ae (hθ₀'_zero.mono fun x hx ↦ by
      change θ₀' x = 0 at hx; change (θ₀' x) ^ 2 = 0; simp [hx])
  have hsol' := hsol.sub_const hT.le hu hu_div b
  have hcd_eq : ∀ t : ℝ, cumulativeDissipation κ t θ' = cumulativeDissipation κ t θ := fun t ↦ by
    have hdir : ∀ s : ℝ, dirichletEnergy (θ' s) = dirichletEnergy (θ s) := fun s ↦ by
      simp only [dirichletEnergy_def, gradNormSq_def]
      refine integral_congr_ae (Eventually.of_forall fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
      simp only [θ', coordPartialDeriv_def, deriv_sub_const]
    simp_rw [cumulativeDissipation_def, hdir]
  have hae_bal := ae_l2NormSq_add_two_mul_cumulativeDissipation_eq hT hu hu_div hθ₀'_lp hsol'
  have hae_l2_zero : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), l2NormSq (θ' t) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_bal] with t ht hbal
    rw [hl2_θ₀'] at hbal
    linarith [l2NormSq_nonneg (θ' t),
      mul_nonneg zero_le_two (cumulativeDissipation_nonneg hκ ht.1.le θ')]
  have hsq_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (θ' p.1 p.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) :=
    (memLp_two_iff_integrable_sq hsol'.memLp_two_spacetime.aestronglyMeasurable).mp
      hsol'.memLp_two_spacetime
  have hprod_zero :
      (∫ p, (θ' p.1 p.2) ^ 2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)) = 0 := by
    rw [integral_prod _ hsq_prod]; exact integral_eq_zero_of_ae hae_l2_zero
  have hae_θ_eq : Function.uncurry θ =ᵐ[(volume.restrict (Set.Ioc 0 T)).prod volume] fun _ ↦ b := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_prod).mp hprod_zero] with _ hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have hcd_T := two_mul_cumulativeDissipation_le hT hκ hu hu_div hθ₀'_lp hsol'
  rw [hl2_θ₀', hcd_eq T] at hcd_T
  have hcd_τ_le :=
    cumulativeDissipation_mono_time (t₁ := τ) (t₂ := T) hT.le hκ hτ hτT le_rfl hsol
  have hcd_τ_nn := cumulativeDissipation_nonneg hκ hτ θ
  exact ⟨hae_θ_eq, by linarith⟩

/-- Impossibility of anomalous dissipation on $[0, \tau]$ ($0 \le \tau \le T$, $0 < T$) for any
family of weak energy advection-diffusion solutions with almost-everywhere constant initial datum
$\theta_0 = b$ under bounded, almost-everywhere smooth divergence-free drift. -/
theorem not_hasAnomalousDissipation_of_ae_eq_const (hT : 0 < T) (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {b : ℝ} (hθ₀ : θ₀ =ᵐ[volume] fun _ ↦ b)
    (hsol : ∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ (θFam κ)) (c : ℝ) :
    ¬ HasAnomalousDissipation τ c θFam := by
  rw [hasAnomalousDissipation_iff]
  rintro ⟨hc, hano⟩
  have hzero := (ae_eq_const_and_cumulativeDissipation_eq_zero_of_isWeakEnergy hT hτ hτT
    zero_le_one hu hu_div hθ₀ (hsol 1 zero_lt_one)).2
  linarith [hano 1 zero_lt_one]

/-! ### Unconditional reflexive weak-$L^2$ vanishing-viscosity limits -/

/-- Spacetime-$L^2((0, T] \times \mathbb{T}^d)$ norm-squared bound $\int_0^T \|\theta(t)\|_{L^2}^2
\, dt \le T \, \|\theta_0\|_{L^2}^2$ for any weak energy advection-diffusion solution with
$\kappa \ge 0$. -/
lemma spacetime_l2_le_mul_l2NormSq (hT : 0 < T) (hκ : 0 ≤ κ) (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume) (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (∫ p, (θ p.1 p.2) ^ 2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)) ≤ T * l2NormSq θ₀ := by
  have hsq_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (θ p.1 p.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) :=
    (memLp_two_iff_integrable_sq hsol.memLp_two_spacetime.aestronglyMeasurable).mp
      hsol.memLp_two_spacetime
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤ l2NormSq θ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_l2NormSq_add_two_mul_cumulativeDissipation_le hT hu hu_div hθ₀ hsol] with t ht hbal
    rw [l2NormSq_def] at hbal
    linarith [mul_nonneg zero_le_two (cumulativeDissipation_nonneg hκ ht.1.le θ)]
  rw [integral_prod _ hsq_prod]
  refine (integral_mono_ae hsq_prod.integral_prod_left
    (integrableOn_const measure_Ioc_lt_top.ne) hae_le).trans ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]

/-- Unconditional reflexive weak-$L^2((0, T] \times \mathbb{T}^d)$ vanishing-viscosity transport
limit for a family of weak energy advection-diffusion solutions with bounded, almost-everywhere
smooth divergence-free velocity. -/
theorem exists_weakL2_vanishingViscosity_limit (hT : 0 < T) (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume)
    (hsol : ∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ (θFam κ)) :
    ∃ (κSeq : ℕ → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ),
      (∀ n : ℕ, 0 < κSeq n) ∧
      StrictAnti κSeq ∧
      Tendsto κSeq atTop (nhds 0) ∧
      MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
      (∀ w : ℝ → UnitAddTorus (Fin d) → ℝ,
        MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) →
        Tendsto (fun n : ℕ ↦
          ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))
          atTop
          (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)))) ∧
      IsWeakTransportSolution T u θ₀ θ :=
  exists_weakL2_vanishingViscosity_limit_of_l2_bound hT
    (mul_nonneg hT.le (l2NormSq_nonneg θ₀)) hu (hθ₀.integrable one_le_two)
    (fun κ hκ ↦ (isWeakEnergyAdvectionDiffusionSolution_iff.mp (hsol κ hκ)).1)
    (fun κ hκ ↦ ⟨(hsol κ hκ).memLp_two_spacetime,
      spacetime_l2_le_mul_l2NormSq hT hκ.le hu hu_div hθ₀ (hsol κ hκ)⟩)

/-- Quantitative energy depletion on $[\tau, T]$ ($0 \le \tau \le T$, $0 < T$) under anomalous
dissipation on $[0, \tau]$: $2 c \le \|\theta_0\|_{L^2}^2$, and for every $\kappa > 0$,
$\int_\tau^T \|\theta^\kappa(t)\|_{L^2}^2 \, dt \le (T - \tau) (\|\theta_0\|_{L^2}^2 - 2 c)$. -/
theorem integral_l2_le_of_hasAnomalousDissipation (hT : 0 < T) (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hθ₀ : MemLp θ₀ 2 volume)
    (hsol : ∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ (θFam κ))
    (hano : HasAnomalousDissipation τ c θFam) :
    2 * c ≤ l2NormSq θ₀ ∧
      ∀ κ > 0, (∫ t in τ..T, ∫ x : UnitAddTorus (Fin d), (θFam κ t x) ^ 2) ≤
        (T - τ) * (l2NormSq θ₀ - 2 * c) := by
  obtain ⟨_, hc_le⟩ := hasAnomalousDissipation_iff.mp hano
  have h2c : 2 * c ≤ l2NormSq θ₀ := by
    have hmono := cumulativeDissipation_mono_time (t₁ := τ) (t₂ := T) hT.le zero_le_one
      hτ hτT le_rfl (hsol 1 zero_lt_one)
    have hhor := two_mul_cumulativeDissipation_le hT zero_le_one hu hu_div hθ₀ (hsol 1 zero_lt_one)
    linarith [hc_le 1 zero_lt_one]
  refine ⟨h2c, fun κ hκ ↦ ?_⟩
  let μ_tail : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hle_μ : μ_tail ≤ volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left hτ) le_rfl
  have hsq_prod : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (θFam κ p.1 p.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) :=
    (memLp_two_iff_integrable_sq (hsol κ hκ).memLp_two_spacetime.aestronglyMeasurable).mp
      (hsol κ hκ).memLp_two_spacetime
  have hae_tail : ∀ᵐ t ∂μ_tail,
      (∫ x : UnitAddTorus (Fin d), (θFam κ t x) ^ 2) ≤ l2NormSq θ₀ - 2 * c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono hle_μ
        (ae_l2NormSq_add_two_mul_cumulativeDissipation_le hT hu hu_div hθ₀ (hsol κ hκ))]
      with t ht hbal
    have hmono := cumulativeDissipation_mono_time (t₁ := τ) (t₂ := t) hT.le hκ.le
      hτ ht.1.le ht.2 (hsol κ hκ)
    rw [l2NormSq_def] at hbal
    linarith [hc_le κ hκ]
  rw [intervalIntegral.integral_of_le hτT]
  refine (integral_mono_ae (hsq_prod.integral_prod_left.mono_measure hle_μ)
    (integrableOn_const measure_Ioc_lt_top.ne) hae_tail).trans ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hτT), smul_eq_mul]

end Consequences

end PaperLib.UnitAddTorus
