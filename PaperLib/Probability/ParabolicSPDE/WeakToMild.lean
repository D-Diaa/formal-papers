module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
import PaperLib.Probability.ParabolicSPDE.DeterministicMild
import PaperLib.Probability.ParabolicSPDE.StochasticMild
import PaperLib.Probability.ParabolicSPDE.StochTimeAvg
import PaperLib.Probability.ParabolicSPDE.DetTimeAvg
import PaperLib.Probability.ParabolicSPDE.DetTimeKernel
import PaperLib.Probability.ParabolicSPDE.WeakTimeAvg
import PaperLib.Probability.ParabolicSPDE.HeatTestCutoff
import PaperLib.Probability.ParabolicSPDE.BesselDuality
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Weak-to-Mild Identification and Analytic $L^p$ Regularity Assembly

Assembles the deterministic mild pairing (`DeterministicMild`), stochastic convolution `L^p`
regularity and `L²`-pairing limit (`StochasticMild`), stochastic time-averaging approximation
(`StochTimeAvg`), and deterministic time-averaging limit (`DetTimeAvg`) to identify any
polynomially tempered weak solution `v` of Krylov's linear parabolic SPDE on `⟦0, τ⟧` with the
order-`(1 - δ)` Bessel potential of an explicit jointly `StronglyMeasurable` field
`g = g_κ + g_f + g_σ₁ + g_σ₂ ∈ L^p(τ)`, yielding the sharp a priori `L^p` estimate.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian

section WeakToMildHelpers

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma stopped_field_lp_props {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P]
    {T : ℝ≥0} {τ : Ω → ℝ≥0} {p : ℝ} (hp : 0 < p)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    let F_stop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω y =>
      (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => F r ω y) r
    AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F_stop q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) ∧
    (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖F_stop r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P) ∧
    (∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 ω q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))).prod volume) ∧
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume < ⊤) := by
  intro F_stop
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
  have hS_meas : MeasurableSet
      {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | 0 < q.1 ∧ q.1 ≤ τ q.2.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ_m.comp (measurable_fst.comp measurable_snd)))
  have hF_stop_am : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F_stop q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) := by
    have hrew : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F_stop q.1 q.2.1 q.2.2) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | 0 < q.1 ∧ q.1 ≤ τ q.2.1}.indicator
          (fun q => F q.1 q.2.1 q.2.2) := by
      ext ⟨r, ω, y⟩
      by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
      · simp [F_stop, hr.1, hr.2]
      · simp only [F_stop, Set.indicator_of_notMem hr]
        rw [Set.indicator_of_notMem]
        simpa [Set.mem_Ioc] using hr
    rw [hrew]; exact hF_joint.indicator hS_meas
  have hI_eq : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖F_stop r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    refine lintegral_congr fun ω => ?_
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F_stop]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F_stop, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp, lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  have hae_slice : ∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 ω q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))).prod volume) ∧
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume < ⊤ := by
    let F' : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ := hF_joint.mk _
    have hF'_sm : StronglyMeasurable F' := hF_joint.stronglyMeasurable_mk
    have hF'_ae : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
        =ᵐ[nnvolume.prod (P.prod volume)] F' := hF_joint.ae_eq_mk
    have hmp : MeasurePreserving
        (fun p : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => (p.2.1, p.1, p.2.2))
        (P.prod (nnvolume.prod volume)) (nnvolume.prod (P.prod volume)) := by
      have h1 := (measurePreserving_prodAssoc (μa := P) (μb := nnvolume)
        (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).symm
      have h2 := (Measure.measurePreserving_swap (μ := P) (ν := nnvolume)).prod
        (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
      have h3 := measurePreserving_prodAssoc (μa := nnvolume) (μb := P)
        (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      exact h3.comp (h2.comp h1)
    have hae_ω : ∀ᵐ ω ∂P,
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 ω q.2)
          =ᵐ[nnvolume.prod volume] fun q => F' (q.1, ω, q.2) :=
      Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hF'_ae)
    have hm_int : AEMeasurable (fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume) P := by
      have hF'_int : Measurable (fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F' (r, ω, y)‖ₑ ^ p ∂volume ∂nnvolume) := by
        let G : ℝ≥0 → Ω → ℝ≥0∞ := fun r ω =>
          {q : ℝ≥0 × Ω | 0 < q.1 ∧ q.1 ≤ τ q.2}.indicator
            (fun q => ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F' (q.1, q.2, y)‖ₑ ^ p ∂volume) (r, ω)
        have hG_m : Measurable (Function.uncurry G) :=
          (((hF'_sm.comp_measurable
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
            ).lintegral_prod_right).indicator
            ((measurableSet_lt measurable_const measurable_fst).inter
              (measurableSet_le measurable_fst (hτ_m.comp measurable_snd)))
        have heq : (fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
            ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F' (r, ω, y)‖ₑ ^ p ∂volume ∂nnvolume) =
            fun ω => ∫⁻ r, G r ω ∂nnvolume := funext fun ω => by
          rw [← lintegral_indicator measurableSet_Ioc]; rfl
        rw [heq]; exact hG_m.lintegral_prod_left
      refine hF'_int.aemeasurable.congr ?_
      filter_upwards [hae_ω] with ω hω
      have hω_r := Measure.ae_ae_of_ae_prod hω
      refine lintegral_congr_ae (ae_mono Measure.restrict_le_self (hω_r.mono fun r hr => ?_))
      exact lintegral_congr_ae (hr.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
    have hae_fin : ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume < ⊤ :=
      ae_lt_top' hm_int hF_fin.ne
    filter_upwards [hae_ω, hae_fin] with ω hω hfin
    refine ⟨?_, hfin⟩
    have hsm : StronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F' (q.1, ω, q.2)) :=
      hF'_sm.comp_measurable (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact hsm.aestronglyMeasurable.congr
      (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hω.symm)
  exact ⟨hF_stop_am, hI_eq, hae_slice⟩

private lemma enorm_add_four_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b c e : ℝ) :
    ‖a + b + c + e‖ₑ ^ p ≤
      ENNReal.ofReal ((4 : ℝ) ^ p) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p + ‖c‖ₑ ^ p + ‖e‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have htwo (x y : ℝ) :
      ‖x + y‖ₑ ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) := by
    have hmax : ‖x + y‖ₑ ≤ 2 * max ‖x‖ₑ ‖y‖ₑ := by
      calc ‖x + y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := eNorm_add_le x y
        _ ≤ max ‖x‖ₑ ‖y‖ₑ + max ‖x‖ₑ ‖y‖ₑ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖x‖ₑ ‖y‖ₑ := (two_mul _).symm
    have hpow := ENNReal.rpow_le_rpow hmax hp0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, show (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by simp, ENNReal.ofReal_rpow_of_pos two_pos]]
      at hpow
    refine hpow.trans (mul_le_mul_right ?_ _)
    rcases le_total ‖x‖ₑ ‖y‖ₑ with hxy | hyx
    · rw [max_eq_right hxy]; exact le_add_left le_rfl
    · rw [max_eq_left hyx]; exact le_add_right le_rfl
  rw [show a + b + c + e = (a + b) + (c + e) by ring]
  calc ‖(a + b) + (c + e)‖ₑ ^ p
      ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (‖a + b‖ₑ ^ p + ‖c + e‖ₑ ^ p) := htwo (a + b) (c + e)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
        (ENNReal.ofReal ((2 : ℝ) ^ p) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) +
          ENNReal.ofReal ((2 : ℝ) ^ p) * (‖c‖ₑ ^ p + ‖e‖ₑ ^ p)) :=
        mul_le_mul_right (add_le_add (htwo a b) (htwo c e)) _
    _ = (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p)) *
        (‖a‖ₑ ^ p + ‖b‖ₑ ^ p + ‖c‖ₑ ^ p + ‖e‖ₑ ^ p) := by ring
    _ = ENNReal.ofReal ((4 : ℝ) ^ p) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p + ‖c‖ₑ ^ p + ‖e‖ₑ ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
        norm_num

private lemma lintegral_add_four_rpow_le {P : @Measure Ω mΩ} {T : ℝ≥0} {τ : Ω → ℝ≥0}
    {p : ℝ} (hp : 1 ≤ p) (hτT : ∀ ω, τ ω ≤ T)
    {g₁ g₂ g₃ g₄ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g₁ q.1 q.2.1 q.2.2))
    (h2 : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g₂ q.1 q.2.1 q.2.2))
    (h3 : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g₃ q.1 q.2.1 q.2.2)) :
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖g₁ t ω x + g₂ t ω x + g₃ t ω x + g₄ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((4 : ℝ) ^ p) *
        ((∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g₃ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g₄ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)) := by
  have hm_x {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      (hg : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2))
      (t : ℝ≥0) (ω : Ω) :
      Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖g t ω x‖ₑ ^ p) :=
    (hg.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      ).eNorm.pow_const p
  have hm_t {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      (hg : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2))
      (ω : Ω) :
      Measurable (fun t : ℝ≥0 => ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume) :=
    ((hg.comp_measurable
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).eNorm.pow_const p
      ).lintegral_prod_right
  have hm_ω {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      (hg : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2)) :
      Measurable (fun ω => ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume) :=
    (((hg.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
      ).lintegral_prod_right).lintegral_prod_left
  calc ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖g₁ t ω x + g₂ t ω x + g₃ t ω x + g₄ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((4 : ℝ) ^ p) *
            (‖g₁ t ω x‖ₑ ^ p + ‖g₂ t ω x‖ₑ ^ p + ‖g₃ t ω x‖ₑ ^ p + ‖g₄ t ω x‖ₑ ^ p)
          ∂volume ∂nnvolume ∂P :=
        lintegral_mono fun ω => (lintegral_mono_set (Set.Ioc_subset_Ioc_right (hτT ω))).trans
          (lintegral_mono fun t => lintegral_mono fun x => enorm_add_four_rpow_le hp _ _ _ _)
    _ = ENNReal.ofReal ((4 : ℝ) ^ p) *
          ((∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
           (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
           (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g₃ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
           (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g₄ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hstep (ω : Ω) (t : ℝ≥0) :
            (∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g₁ t ω x‖ₑ ^ p + ‖g₂ t ω x‖ₑ ^ p + ‖g₃ t ω x‖ₑ ^ p + ‖g₄ t ω x‖ₑ ^ p ∂volume) =
            (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume) +
            (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume) +
            (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₃ t ω x‖ₑ ^ p ∂volume) +
            (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₄ t ω x‖ₑ ^ p ∂volume) := by
          have hm12 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
              ‖g₁ t ω x‖ₑ ^ p + ‖g₂ t ω x‖ₑ ^ p) := (hm_x h1 t ω).add (hm_x h2 t ω)
          have hm123 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
              ‖g₁ t ω x‖ₑ ^ p + ‖g₂ t ω x‖ₑ ^ p + ‖g₃ t ω x‖ₑ ^ p) := hm12.add (hm_x h3 t ω)
          rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left (hm_x h1 t ω)]
        simp_rw [hstep]
        have hstep2 (ω : Ω) :
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ((∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume) +
               (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume) +
               (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₃ t ω x‖ₑ ^ p ∂volume) +
               (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₄ t ω x‖ₑ ^ p ∂volume)) ∂nnvolume) =
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₃ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₄ t ω x‖ₑ ^ p ∂volume ∂nnvolume) := by
          have hm12 : Measurable (fun t : ℝ≥0 =>
              (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume) +
              (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume)) :=
            (hm_t h1 ω).add (hm_t h2 ω)
          have hm123 : Measurable (fun t : ℝ≥0 =>
              (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume) +
              (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume) +
              (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₃ t ω x‖ₑ ^ p ∂volume)) :=
            hm12.add (hm_t h3 ω)
          rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left (hm_t h1 ω)]
        simp_rw [hstep2]
        have hmω12 : Measurable (fun ω =>
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume)) :=
          (hm_ω h1).add (hm_ω h2)
        have hmω123 : Measurable (fun ω =>
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume) +
            (∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g₃ t ω x‖ₑ ^ p ∂volume ∂nnvolume)) :=
          hmω12.add (hm_ω h3)
        rw [lintegral_add_left hmω123, lintegral_add_left hmω12, lintegral_add_left (hm_ω h1)]

private lemma aestronglyMeasurable_weakTimeAvgOp_restrict
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (htT : t ≤ T) (M : ℕ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    {β : ℕ → ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hI : ∀ j ≤ M + 1,
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ s ω k x * φ j x) (I (φ j))) :
    AEStronglyMeasurable
      (fun ω => weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω))
      (P.restrict {ω | t ≤ τ ω}) := by
  have hS_meas : MeasurableSet {ω | t ≤ τ ω} :=
    measurableSet_le measurable_const (measurable_of_isStoppingTime hτ)
  let unstopped : Ω → ℝ := fun ω => weakTimeAvgOp t M (fun j r => I (φ j) r ω)
  have hcongr : (fun ω => weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω))
      =ᵐ[P.restrict {ω | t ≤ τ ω}] unstopped := by
    filter_upwards [ae_restrict_mem hS_meas] with ω hω
    dsimp only [unstopped]
    rw [weakTimeAvgOp_def, weakTimeAvgOp_def, min_eq_left hω]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [min_eq_left ((hr.2.trans (weakTimeGrid_le t M hj1)).trans hω)]
  have hun_am : AEStronglyMeasurable unstopped P := by
    have hrew : unstopped = fun ω => I (φ (M + 1)) t ω -
        ∑ j ∈ range (M + 1), (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            (I (φ (j + 1)) r ω - I (φ j) r ω) ∂nnvolume := funext fun ω =>
      weakTimeAvgOp_def t M (fun j r => I (φ j) r ω)
    rw [hrew]
    refine (((hI (M + 1) le_rfl).stronglyMeasurable htT).mono (ℱ.le t)).aestronglyMeasurable.sub ?_
    refine Finset.aestronglyMeasurable_fun_sum (range (M + 1)) fun j hj => ?_
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hjoint (l : ℕ) (hl : l ≤ M + 1) :
        AEStronglyMeasurable (fun q : ℝ≥0 × Ω => I (φ l) q.1 q.2)
          ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P) :=
      aestronglyMeasurable_uncurry_of_ae_continuousOn
        (fun r hr => (((hI l hl).stronglyMeasurable hr).mono (ℱ.le r)).aestronglyMeasurable)
        (hI l hl).ae_continuousOn
    have hsub : Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc zero_le ((weakTimeGrid_le t M hj1).trans htT)
    have hdiff_am : AEStronglyMeasurable
        (fun q : ℝ≥0 × Ω => I (φ (j + 1)) q.1 q.2 - I (φ j) q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)))).prod P) :=
      ((hjoint (j + 1) hj1).sub (hjoint j hj0)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hswap_ae := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P)
        (ν := nnvolume.restrict (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))))
        ).quasiMeasurePreserving.ae hdiff_am.ae_eq_mk)
    exact aestronglyMeasurable_const.mul
      (hdiff_am.stronglyMeasurable_mk.integral_prod_left'.aestronglyMeasurable.congr
        (hswap_ae.mono fun ω hω => integral_congr_ae (hω.mono fun r hr => hr.symm)))
  exact (hun_am.mono_measure Measure.restrict_le_self).congr hcongr.symm

private lemma ae_tendsto_of_lintegral_sq_lt_pow {μ : @Measure Ω mΩ}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hXY_am : ∀ k, AEStronglyMeasurable (fun ω => X k ω - Y ω) μ)
    (hbd : ∀ k, ∫⁻ ω, ‖X k ω - Y ω‖ₑ ^ (2 : ℝ) ∂μ < ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)) := by
  have hsum_lt : ∫⁻ ω, ∑' k : ℕ, ‖X k ω - Y ω‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun k => (hXY_am k).eNorm.pow_const (2 : ℝ))]
    calc ∑' k : ℕ, ∫⁻ ω, ‖X k ω - Y ω‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := tsum_le_tsum fun k => (hbd k).le
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂μ, ∑' k : ℕ, ‖X k ω - Y ω‖ₑ ^ (2 : ℝ) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k => (hXY_am k).eNorm.pow_const (2 : ℝ)) hsum_lt.ne
  filter_upwards [hae_fin] with ω hω
  have hsq0 : Tendsto (fun k => ‖X k ω - Y ω‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hen0 : Tendsto (fun k => ‖X k ω - Y ω‖ₑ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hsq0
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    exact h.congr fun k => by
      dsimp only [Function.comp_apply]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hnorm0 : Tendsto (fun k => ‖X k ω - Y ω‖) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen0
    simpa [Function.comp_def, toReal_eNorm] using h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

private lemma integral_besselPotentialOp_mul_eq_of_memLp {s p C α : ℝ}
    (hs : 0 < s) (hp : 2 ≤ p) (hC : 0 < C) (hα : 0 < α)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_am : AEStronglyMeasurable g volume)
    (hg_fin : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g x‖ₑ ^ p ∂volume < ⊤)
    (hh_cont : Continuous h)
    (hh_bd : ∀ x : EuclideanSpace ℝ (Fin d), |h x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) :
    ∫ x : EuclideanSpace ℝ (Fin d), g x * (besselKernel s ⋆ h) x =
      ∫ x : EuclideanSpace ℝ (Fin d), besselPotentialOp s g x * h x := by
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [hp_ne, hp1_ne]; ring
  have hq1 : 1 < q := hpq.symm.lt
  have hB_int : Integrable (besselKernel (E := EuclideanSpace ℝ (Fin d)) s) volume :=
    integrable_besselKernel hs
  have hB_mass : ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖besselKernel s z‖ₑ ∂volume = 1 := by
    have h1 := integral_besselKernel (E := EuclideanSpace ℝ (Fin d)) hs
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hB_int]
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), ‖besselKernel s z‖ = besselKernel s z :=
      fun z => Real.norm_of_nonneg (besselKernel_nonneg hs z)
    simp_rw [hnorm, h1, ENNReal.ofReal_one]
  have hh_int : Integrable h volume :=
    ((integrable_one_add_norm_sq_pow_mul_exp_neg (E := EuclideanSpace ℝ (Fin d)) hα 0
      ).const_mul C).mono' hh_cont.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [pow_zero, one_mul, Real.norm_eq_abs] using hh_bd x)
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      g q.1 * (besselKernel s (q.1 - q.2) * h q.2)) (volume.prod volume) := by
    have hprod_am : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          g q.1 * (besselKernel s (q.1 - q.2) * h q.2)) (volume.prod volume) :=
      hg_am.comp_fst.mul
        ((((measurable_besselKernel₁ s).comp (measurable_fst.sub measurable_snd)
          ).aestronglyMeasurable).mul hh_cont.aestronglyMeasurable.comp_snd)
    refine ⟨hprod_am, ?_⟩
    rw [HasFiniteIntegral]
    let H (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖besselKernel s (x - y)‖ₑ * ‖h y‖ₑ ∂volume
    have hH_meas : Measurable H :=
      (((measurable_besselKernel₁ s).comp (measurable_fst.sub measurable_snd)).eNorm.mul
        (hh_cont.measurable.comp measurable_snd).eNorm).lintegral_prod_right
    have hH_linf (x : EuclideanSpace ℝ (Fin d)) : H x ≤ ENNReal.ofReal C := by
      have hle : H x ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖besselKernel s (x - y)‖ₑ * ENNReal.ofReal C ∂volume :=
        lintegral_mono fun y => mul_le_mul_right (by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hh_bd y).trans
            ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖]))
              hC.le).trans_eq (mul_one C)))) _
      refine hle.trans_eq ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_left_eq_self (fun z => ‖besselKernel s z‖ₑ) x, hB_mass, one_mul]
    have hH_l1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), H x ∂volume < ⊤ := by
      have hswap : ∫⁻ x : EuclideanSpace ℝ (Fin d), H x ∂volume =
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖besselKernel s (x - y)‖ₑ * ‖h y‖ₑ ∂volume ∂volume :=
        lintegral_lintegral_swap
          (((measurable_besselKernel₁ s).comp (measurable_fst.sub measurable_snd)).eNorm.mul
            (hh_cont.measurable.comp measurable_snd).eNorm).aemeasurable
      rw [hswap]
      have hinner (y : EuclideanSpace ℝ (Fin d)) :
          (∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖besselKernel s (x - y)‖ₑ * ‖h y‖ₑ ∂volume) = ‖h y‖ₑ := by
        rw [lintegral_mul_const' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun z => ‖besselKernel s z‖ₑ) y, hB_mass, one_mul]
      simp_rw [hinner]
      exact hh_int.2
    have hHq_fin : ∫⁻ x : EuclideanSpace ℝ (Fin d), H x ^ q ∂volume < ⊤ := by
      have hpt (x : EuclideanSpace ℝ (Fin d)) : H x ^ q ≤ ENNReal.ofReal C ^ (q - 1) * H x := by
        have h1 : H x ^ q = H x ^ (q - 1) * H x := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith) zero_le_one, ENNReal.rpow_one]
        rw [h1]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (hH_linf x) (by linarith)) _
      exact (lintegral_mono hpt).trans_lt (by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofReal_ne_top)]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          hH_l1)
    rw [lintegral_prod _ hprod_am.eNorm]
    have hrew_x (x : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖g x * (besselKernel s (x - y) * h y)‖ₑ ∂volume) = ‖g x‖ₑ * H x := by
      simp_rw [eNorm_mul]
      exact lintegral_const_mul _ (((measurable_besselKernel₁ s).comp
        (measurable_const.sub measurable_id)).eNorm.mul hh_cont.measurable.eNorm)
    simp_rw [hrew_x]
    exact (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hg_am.eNorm hH_meas.aemeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hHq_fin.ne))
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin d), g x * (besselKernel s ⋆ h) x =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
        g x * (besselKernel s (x - y) * h y) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hconv : (besselKernel s ⋆ h) x =
        ∫ y : EuclideanSpace ℝ (Fin d), besselKernel s (x - y) * h y := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact (integral_sub_left_eq_self (fun z => besselKernel s z * h (x - z)) volume x).symm.trans
        (integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [sub_sub_cancel]))
    dsimp only; rw [hconv, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only; rw [besselPotentialOp_def, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [← besselKernel_neg s (y - x), neg_sub]; ring

private lemma ae_eq_of_forall_heatConv_pairing_eq {p : ℝ} (hp : 2 ≤ p)
    {Ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ_test : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Ψ n) ∧ HasCompactSupport (Ψ n))
    (hΨ_sep : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, LocallyIntegrable h volume →
      (∀ n : ℕ, ∫ x : EuclideanSpace ℝ (Fin d), h x * Ψ n x = 0) → h =ᵐ[volume] 0)
    {v_t u_t : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_am : AEStronglyMeasurable v_t volume)
    (hv_temp : ∃ N : ℕ, ∃ C_v : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      |v_t x| ≤ C_v * (1 + ‖x‖ ^ 2) ^ N)
    (hu_am : AEStronglyMeasurable u_t volume)
    (hu_fin : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖u_t x‖ₑ ^ p ∂volume < ⊤)
    (hpair : ∀ n m : ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d), v_t x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x =
      ∫ x : EuclideanSpace ℝ (Fin d), u_t x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x) :
    v_t =ᵐ[volume] u_t := by
  obtain ⟨N, C_v, hv_bd⟩ := hv_temp
  have hv_loc : LocallyIntegrable v_t volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hdom_K : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) => |C_v| * (1 + ‖x‖ ^ 2) ^ N) K volume :=
      (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow N)
        ).continuousOn.integrableOn_compact hK
    refine hdom_K.mono' hv_am.restrict (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hv_bd x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
  have hu_loc : LocallyIntegrable u_t volume := by
    have hmem : MemLp u_t (ENNReal.ofReal p) volume := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top hu_am, ENNReal.toReal_ofReal (by linarith)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_fin.ne
    exact hmem.locallyIntegrable (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hzero : (fun x => v_t x - u_t x) =ᵐ[volume] 0 := by
    refine hΨ_sep (fun x => v_t x - u_t x) (hv_loc.sub hu_loc) fun n => ?_
    obtain ⟨C, hC, α, hα, hG⟩ := exists_abs_heatKernel_conv_le_gaussian_Ioc
      (hΨ_test n).1.continuous (hΨ_test n).2 zero_lt_one
    obtain ⟨M₀, hM₀⟩ := (hΨ_test n).1.continuous.bounded_above_of_compact_support (hΨ_test n).2
    let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
    have hε_mem (m : ℕ) : ε m ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    have hB_v : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (|C_v| * (1 + ‖x‖ ^ 2) ^ N) * (C * Real.exp (-α * ‖x‖ ^ 2))) volume := by
      have h1 := (integrable_one_add_norm_sq_pow_mul_exp_neg
        (E := EuclideanSpace ℝ (Fin d)) hα N).const_mul (|C_v| * C)
      refine h1.congr (ae_of_all _ fun x => ?_); ring
    have hB_u : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        |u_t x| * (C * Real.exp (-α * ‖x‖ ^ 2))) volume := by
      have hG_c : Continuous (fun x : EuclideanSpace ℝ (Fin d) => C * Real.exp (-α * ‖x‖ ^ 2)) :=
        continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
      have hG_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
          C * Real.exp (-α * ‖x‖ ^ 2)) volume := by
        have h1 := (integrable_one_add_norm_sq_pow_mul_exp_neg
          (E := EuclideanSpace ℝ (Fin d)) hα 0).const_mul C
        exact h1.congr (ae_of_all _ fun x => by simp)
      refine ⟨(continuous_abs.comp_aestronglyMeasurable hu_am).mul hG_c.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hrew : (fun x : EuclideanSpace ℝ (Fin d) =>
          ‖|u_t x| * (C * Real.exp (-α * ‖x‖ ^ 2))‖ₑ) =
          fun x => ‖u_t x * (C * Real.exp (-α * ‖x‖ ^ 2))‖ₑ := funext fun x => by
        simp only [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [hrew]
      have hIG_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), C * Real.exp (-α * ‖z‖ ^ 2) :=
        integral_nonneg fun _ => by positivity
      have hL1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖C * Real.exp (-α * ‖x‖ ^ 2)‖ₑ ∂volume ≤
          ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d), C * Real.exp (-α * ‖z‖ ^ 2)) := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hG_int]
        exact ENNReal.ofReal_le_ofReal (integral_mono hG_int.norm hG_int fun z => by
          rw [Real.norm_of_nonneg (by positivity)])
      have hLinf : ∀ x : EuclideanSpace ℝ (Fin d), |C * Real.exp (-α * ‖x‖ ^ 2)| ≤ C := fun x => by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
          hC.le).trans_eq (mul_one C)
      have hle := lintegral_enorm_mul_le_of_l1_linf hp hIG_nn hC.le hu_am
        hG_c.aestronglyMeasurable hL1 hLinf
      have hp1' : 0 < p - 1 := by linarith
      have hq_gt : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1']; linarith
      exact hle.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith))
          (ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_lt_top).ne))
    have hK_cont (m : ℕ) : Continuous (heatKernel (ε m) ⋆ Ψ n) :=
      ((hΨ_test n).2.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel (hε_mem m).1).locallyIntegrable (hΨ_test n).1.continuous)
    have hdom_v (m : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        v_t x * (heatKernel (ε m) ⋆ Ψ n) x) volume :=
      hB_v.mono' (hv_am.mul (hK_cont m).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          ((hv_bd x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity)))
          (hG (ε m) (hε_mem m) x) (abs_nonneg _) (by positivity))
    have hdom_u (m : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        u_t x * (heatKernel (ε m) ⋆ Ψ n) x) volume :=
      hB_u.mono' (hu_am.mul (hK_cont m).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hG (ε m) (hε_mem m) x) (abs_nonneg _))
    have htend : Tendsto (fun m => ∫ x : EuclideanSpace ℝ (Fin d),
        (v_t x - u_t x) * (heatKernel (ε m) ⋆ Ψ n) x) atTop
        (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), (v_t x - u_t x) * Ψ n x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x =>
          (|C_v| * (1 + ‖x‖ ^ 2) ^ N) * (C * Real.exp (-α * ‖x‖ ^ 2)) +
          |u_t x| * (C * Real.exp (-α * ‖x‖ ^ 2)))
        (fun m => (hv_am.sub hu_am).mul (hK_cont m).aestronglyMeasurable)
        (hB_v.add hB_u) (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        calc |v_t x - u_t x| * |(heatKernel (ε m) ⋆ Ψ n) x|
            ≤ (|v_t x| + |u_t x|) * (C * Real.exp (-α * ‖x‖ ^ 2)) :=
              mul_le_mul (abs_sub _ _) (hG (ε m) (hε_mem m) x) (abs_nonneg _) (by positivity)
          _ ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N + |u_t x|) * (C * Real.exp (-α * ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (add_le_add ((hv_bd x).trans
                (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))) le_rfl)
                (by positivity)
          _ = _ := by ring
      · have hε0 : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun m => (hε_mem m).1)
        have hconv := (tendsto_heatKernel_convolution (hΨ_test n).1.continuous.aestronglyMeasurable
          (ae_of_all _ hM₀) (hΨ_test n).1.continuous.continuousAt (x₀ := x)).comp
          (hε0.prodMk tendsto_const_nhds)
        exact tendsto_const_nhds.mul hconv
    have hconst0 : (fun m => ∫ x : EuclideanSpace ℝ (Fin d),
        (v_t x - u_t x) * (heatKernel (ε m) ⋆ Ψ n) x) = fun _ => (0 : ℝ) := funext fun m => by
      have hrew : (fun x : EuclideanSpace ℝ (Fin d) =>
          (v_t x - u_t x) * (heatKernel (ε m) ⋆ Ψ n) x) =
          fun x => v_t x * (heatKernel (ε m) ⋆ Ψ n) x - u_t x * (heatKernel (ε m) ⋆ Ψ n) x :=
        funext fun x => sub_mul _ _ _
      rw [hrew, integral_sub (hdom_v m) (hdom_u m), hpair n m, sub_self]
    rw [hconst0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  exact hzero.mono fun x hx => sub_eq_zero.mp hx

end WeakToMildHelpers

section WeakToMildMain

/-- **Krylov weak-to-mild Bessel-potential lift and analytic $L^p$ a priori bound**: for every
dimension `d`, integrability exponent `p ≥ 2`, fractional shift `δ ∈ (0, 1]`, and horizon `T > 0`,
there exists a deterministic constant `C > 0` such that any polynomially tempered weak parabolic
SPDE solution `v` on `⟦0, τ⟧` with integrable lifted Bessel potentials `(J_{1+δ} κ, ∇J_{1+δ} f,
J_δ σ₁, J_δ σ₂)` admits a jointly `StronglyMeasurable` field `g` with `L^p(τ)` norm controlled by
`C` times the total lifted RHS norm and satisfying `v = G_{1-δ} * g` a.e. on `(0, τ] × ℝ^d` when
`0 < 1 - δ` (or `v = g` a.e. when `δ = 1`). -/
theorem exists_krylov_bessel_lift_and_lp_bound
    (d : ℕ) {p δ : ℝ} {T : ℝ≥0}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T) :
    ∃ C : ℝ≥0, (0 : ℝ≥0) < C ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
        [IsProbabilityMeasure P]
        {τ : Ω → ℝ≥0} {β w : ℕ → ℝ≥0 → Ω → ℝ}
        {κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
        {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
        {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
        {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ},
        IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
        IsCylindricalPreBrownian ℱ β P → IsCylindricalPreBrownian ℱ w P →
        (∀ k ω, Continuous (fun t => β k t ω) ∧ Continuous (fun t => w k t ω)) →
        StronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => v q.1 q.2.1 q.2.2) →
        (∀ᵐ ω ∂P, ∃ N : ℕ, ∃ C_v : ℝ, ∀ t ≤ τ ω, ∀ x : EuclideanSpace ℝ (Fin d),
          |v t ω x| ≤ C_v * (1 + ‖x‖ ^ 2) ^ N) →
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ₁ s ω k x * φ x) (I₁ φ) ∧
          IsCylindricalWienerIntegral ℱ P T w (fun s ω k => ∫ x, σ₂ s ω k x * φ x) (I₂ φ) ∧
          (∀ s ≤ T, ∀ ω,
            (∀ k : ℕ, Integrable (fun x => σ₁ s ω k x * φ x) volume ∧
              Integrable (fun x => σ₂ s ω k x * φ x) volume) ∧
            Integrable (fun x => κ s ω x * φ x) volume ∧
            Integrable (fun x => fderiv ℝ φ x (f s ω x)) volume) ∧
          ∀ t ≤ T, ∀ᵐ ω ∂P,
            IntegrableOn (fun s => (∫ x, v s ω x * Δ φ x) +
              (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x)))
              (Set.Ioc (0 : ℝ≥0) (min t (τ ω))) nnvolume ∧
            (∫ x, v (min t (τ ω)) ω x * φ x) =
              (∫ s in Set.Ioc (0 : ℝ≥0) (min t (τ ω)), ((∫ x, v s ω x * Δ φ x) +
                (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x))) ∂nnvolume) +
                I₁ φ (min t (τ ω)) ω + I₂ φ (min t (τ ω)) ω) →
        AEStronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
            besselPotentialOp (1 + δ) (κ q.1 q.2.1) q.2.2)
          (nnvolume.prod (P.prod volume)) →
        (∀ s ω, AEStronglyMeasurable (besselPotentialOp (1 + δ) (κ s ω)) volume) →
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖besselPotentialOp (1 + δ) (κ s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) →
        AEStronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
            besselGradPotentialOp (1 + δ) (f q.1 q.2.1) q.2.2)
          (nnvolume.prod (P.prod volume)) →
        (∀ s ω, AEStronglyMeasurable (besselGradPotentialOp (1 + δ) (f s ω)) volume) →
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖besselGradPotentialOp (1 + δ) (f s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) →
        (∀ k, AEStronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
            besselPotentialOp δ (σ₁ q.1 q.2.1 k) q.2.2)
          (nnvolume.prod (P.prod volume))) →
        (∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ₁ s ω k)) volume) →
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖besselPotentialOp δ (σ₁ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂nnvolume ∂P < ⊤) →
        (∀ k, AEStronglyMeasurable
          (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
            besselPotentialOp δ (σ₂ q.1 q.2.1 k) q.2.2)
          (nnvolume.prod (P.prod volume))) →
        (∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ₂ s ω k)) volume) →
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖besselPotentialOp δ (σ₂ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂nnvolume ∂P < ⊤) →
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
          ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
            Integrable (fun y => besselKernel (1 + δ) (x - y) * κ s ω y) volume ∧
            Integrable (fun y => fderiv ℝ (besselKernel (1 + δ)) (x - y) (f s ω y)) volume ∧
            (∀ k : ℕ, Integrable (fun y => besselKernel δ (x - y) * σ₁ s ω k y) volume) ∧
            (∀ k : ℕ, Integrable (fun y => besselKernel δ (x - y) * σ₂ s ω k y) volume)) →
        ∃ g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ,
          StronglyMeasurable
            (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2) ∧
          (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
            (C : ℝ≥0∞) *
              ((∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                  ‖besselPotentialOp (1 + δ) (κ s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
               (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                  ‖besselGradPotentialOp (1 + δ) (f s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
               (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                  (∑' k : ℕ, ‖besselPotentialOp δ (σ₁ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                    ∂volume ∂nnvolume ∂P) +
               (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                  (∑' k : ℕ, ‖besselPotentialOp δ (σ₂ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                    ∂volume ∂nnvolume ∂P))) ∧
          (if 0 < 1 - δ then
            ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
              ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
                v t ω x = besselPotentialOp (1 - δ) (g t ω) x
          else
            ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
              ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = g t ω x) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨C_det, hCdet_pos, hdet⟩ := exists_deterministicMild_lp_and_pairing d hT hp hδ0
  obtain ⟨C_st, hCst_pos, hst⟩ := exists_stochasticConvol_lp_and_pairing d hT hp hδ0 hδ1
  set C_r : ℝ := (4 : ℝ) ^ p * max C_det C_st
  have hCr_pos : 0 < C_r := mul_pos (by positivity) (lt_of_lt_of_le hCdet_pos (le_max_left _ _))
  let C_nn : ℝ≥0 := ⟨C_r, hCr_pos.le⟩
  refine ⟨C_nn, NNReal.coe_pos.mp hCr_pos, ?_⟩
  intro Ω mΩ ℱ P _ τ β w κ f σ₁ σ₂ I₁ I₂ v hτ hτT hβ hw hβw_cont hv_sm hv_temp hweak_all
    hκ_j hκ_s hκ_fin hf_j hf_s hf_fin hσ₁_j hσ₁_s hσ₁_fin hσ₂_j hσ₂_s hσ₂_fin hae_bessel
  have hκ_stop := stopped_field_lp_props hp0 hτ hτT hκ_j hκ_fin
  have hf_stop := stopped_field_lp_props hp0 hτ hτT hf_j hf_fin
  let κ_stop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω y =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp (1 + δ) (κ r ω) y) r
  let f_stop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω y =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselGradPotentialOp (1 + δ) (f r ω) y) r
  obtain ⟨g_κ, hgκ_sm, hgκ_lp, hgκ_pair⟩ := hdet hκ_stop.1 (hκ_stop.2.1.trans_lt hκ_fin)
  obtain ⟨g_f, hgf_sm, hgf_lp, hgf_pair⟩ := hdet hf_stop.1 (hf_stop.2.1.trans_lt hf_fin)
  rw [hκ_stop.2.1] at hgκ_lp
  rw [hf_stop.2.1] at hgf_lp
  have hI₁_all : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ₁ s ω k x * φ x) (I₁ φ) :=
    fun φ h1 h2 => (hweak_all φ h1 h2).1
  have hI₂_all : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T w (fun s ω k => ∫ x, σ₂ s ω k x * φ x) (I₂ φ) :=
    fun φ h1 h2 => (hweak_all φ h1 h2).2.1
  have hσ₁_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ₁ s ω k x * φ x) volume :=
    fun φ h1 h2 s hs ω k => ((hweak_all φ h1 h2).2.2.1 s hs ω).1 k |>.1
  have hσ₂_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ₂ s ω k x * φ x) volume :=
    fun φ h1 h2 s hs ω k => ((hweak_all φ h1 h2).2.2.1 s hs ω).1 k |>.2
  have hσ₁_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ₁ s ω k y) volume :=
    hae_bessel.mono fun ω hω => hω.mono fun s hs => hs.mono fun x hx => hx.2.2.1
  have hσ₂_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ₂ s ω k y) volume :=
    hae_bessel.mono fun ω hω => hω.mono fun s hs => hs.mono fun x hx => hx.2.2.2
  obtain ⟨g_σ₁, m₁, K₁, h₁, S₁, a₁, hgσ₁_sm, hgσ₁_lp,
      hh₁, ha₁_sm, ha₁_bdd, hmesh₁, happ₁, hpair₁⟩ :=
    hst hτ hτT hβ (fun k ω => (hβw_cont k ω).1) hI₁_all hσ₁_loc hσ₁_j hσ₁_s hσ₁_fin hσ₁_ae
  obtain ⟨g_σ₂, m₂, K₂, h₂, S₂, a₂, hgσ₂_sm, hgσ₂_lp,
      hh₂, ha₂_sm, ha₂_bdd, hmesh₂, happ₂, hpair₂⟩ :=
    hst hτ hτT hw (fun k ω => (hβw_cont k ω).2) hI₂_all hσ₂_loc hσ₂_j hσ₂_s hσ₂_fin hσ₂_ae
  let g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ω x => g_κ t ω x + g_f t ω x + g_σ₁ t ω x + g_σ₂ t ω x
  have hg_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2) :=
    ((hgκ_sm.add hgf_sm).add hgσ₁_sm).add hgσ₂_sm
  have hg_bound : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖g s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      (C_nn : ℝ≥0∞) *
        ((∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖besselPotentialOp (1 + δ) (κ s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖besselGradPotentialOp (1 + δ) (f s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            (∑' k : ℕ, ‖besselPotentialOp δ (σ₁ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
              ∂volume ∂nnvolume ∂P) +
         (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            (∑' k : ℕ, ‖besselPotentialOp δ (σ₂ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
              ∂volume ∂nnvolume ∂P)) := by
    set M_C : ℝ≥0∞ := ENNReal.ofReal (max C_det C_st)
    have hdet_le : ENNReal.ofReal C_det ≤ M_C := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hst_le : ENNReal.ofReal C_st ≤ M_C := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hC_eq : (C_nn : ℝ≥0∞) = ENNReal.ofReal ((4 : ℝ) ^ p) * M_C := by
      rw [show (C_nn : ℝ≥0∞) = ENNReal.ofReal C_r from
        (ENNReal.ofReal_eq_coe_nnreal hCr_pos.le).symm]
      exact ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P
        ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
            ((∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖g_κ s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖g_f s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖g_σ₁ s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖g_σ₂ s ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)) :=
          lintegral_add_four_rpow_le hp1 hτT hgκ_sm hgf_sm hgσ₁_sm
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
            (M_C * (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖besselPotentialOp (1 + δ) (κ s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             M_C * (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖besselGradPotentialOp (1 + δ) (f s ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P) +
             M_C * (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                (∑' k : ℕ, ‖besselPotentialOp δ (σ₁ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P) +
             M_C * (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                (∑' k : ℕ, ‖besselPotentialOp δ (σ₂ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P)) := by
          gcongr
          · exact hgκ_lp.trans (mul_le_mul_left hdet_le _)
          · exact hgf_lp.trans (mul_le_mul_left hdet_le _)
          · exact hgσ₁_lp.trans (mul_le_mul_left hst_le _)
          · exact hgσ₂_lp.trans (mul_le_mul_left hst_le _)
      _ = (C_nn : ℝ≥0∞) * _ := by rw [hC_eq]; ring
  -- Define the candidate lifted field `u` and show it is jointly `StronglyMeasurable`.
  let u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun t ω x =>
    if δ < 1 then besselPotentialOp (1 - δ) (g t ω) x else g t ω x
  have hu_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => u q.1 q.2.1 q.2.2) := by
    by_cases hδlt : δ < 1
    · have hrew : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => u q.1 q.2.1 q.2.2) =
          fun q => ∫ y : EuclideanSpace ℝ (Fin d),
            besselKernel (1 - δ) (q.2.2 - y) * g q.1 q.2.1 y := funext fun q => by
        dsimp only [u]; rw [ite_eq_left hδlt, besselPotentialOp_def]
      rw [hrew]
      have hker : StronglyMeasurable
          (fun p : (ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
            besselKernel (1 - δ) (p.1.2.2 - p.2) * g p.1.1 p.1.2.1 p.2) :=
        (((measurable_besselKernel₁ (1 - δ)).comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)
          ).stronglyMeasurable).mul
          (hg_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
      exact hker.integral_prod_right'
    · have hrew : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => u q.1 q.2.1 q.2.2) =
          fun q => g q.1 q.2.1 q.2.2 := funext fun q => by dsimp only [u]; rw [ite_eq_right hδlt]
      rw [hrew]; exact hg_sm
  -- Helper: finite `L^p(volume)` norm for a.e. `(t, ω)` from finite `L^p(P × (0, T])`.
  have hae_fin_tω {h : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      (hh_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => h q.1 q.2.1 q.2.2))
      (hh_fin : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖h t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
      ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
        ∀ᵐ ω ∂P, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖h t ω x‖ₑ ^ p ∂volume < ⊤ := by
    have hm_tω : Measurable (fun q : ℝ≥0 × Ω =>
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖h q.1 q.2 x‖ₑ ^ p ∂volume) :=
      ((hh_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
        ).lintegral_prod_right
    have hprod_fin : ∫⁻ q : ℝ≥0 × Ω,
        (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖h q.1 q.2 x‖ₑ ^ p ∂volume)
        ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P) < ⊤ := by
      rw [lintegral_prod_symm _ hm_tω.aemeasurable]; exact hh_fin
    exact Measure.ae_ae_of_ae_prod (ae_lt_top' hm_tω.aemeasurable hprod_fin.ne)
  have hgκ_fin : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖g_κ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    hgκ_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ_fin)
  have hgf_fin : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖g_f t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    hgf_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)
  have hgσ₁_fin : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖g_σ₁ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    hgσ₁_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ₁_fin)
  have hgσ₂_fin : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖g_σ₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    hgσ₂_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ₂_fin)
  -- Separable test family `Ψ`.
  obtain ⟨Ψ, hΨ_test, hΨ_sep⟩ :=
    exists_countable_compactSmooth_separating (E := EuclideanSpace ℝ (Fin d))
  -- For a.e. `t ∈ (0, T]`, show `∀ᵐ ω ∂P, t ≤ τ ω → v t ω =ᵐ[volume] u t ω`.
  have hae_t_eq : ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
      ∀ᵐ ω ∂P, t ≤ τ ω → ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = u t ω x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hgκ_pair, hgf_pair, hpair₁, hpair₂,
      hae_fin_tω hgκ_sm hgκ_fin, hae_fin_tω hgf_sm hgf_fin,
      hae_fin_tω hgσ₁_sm hgσ₁_fin, hae_fin_tω hgσ₂_sm hgσ₂_fin]
      with t ht ht_κ ht_f ht_σ₁ ht_σ₂ ht_κfin ht_ffin ht_σ₁fin ht_σ₂fin
    have ht0 : 0 < t := ht.1
    have htT : t ≤ T := ht.2
    have hS_meas : MeasurableSet {ω | t ≤ τ ω} :=
      measurableSet_le measurable_const (measurable_of_isStoppingTime hτ)
    -- Step A: for every `(n, m)`, `v_t` and `u_t` pair equally against `K_{ε_m} ⋆ Ψ_n`.
    have hpair_nm (n m : ℕ) : ∀ᵐ ω ∂P, t ≤ τ ω →
        ∫ x : EuclideanSpace ℝ (Fin d), v t ω x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x =
        ∫ x : EuclideanSpace ℝ (Fin d), u t ω x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x := by
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hψ := (hΨ_test n).1
      have hcψ := (hΨ_test n).2
      obtain ⟨χ, C_χ, α_χ, hχ⟩ := exists_heatCutoff_timeDeriv_bounds hψ hcψ (half_pos hε)
        (T_max := (T : ℝ) + 2 * ε) (by linarith [NNReal.coe_nonneg T])
      let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
        if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ Ψ n) else heatKernel ε ⋆ Ψ n
      have hΦ_cont : Continuous Φ := by
        obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
        have hM₀' : ∀ x : EuclideanSpace ℝ (Fin d), |Ψ n x| ≤ M₀ := fun x => by
          simpa [Real.norm_eq_abs] using hM₀ x
        have hK_c : Continuous (heatKernel ε ⋆ Ψ n) :=
          hcψ.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
            (integrable_heatKernel hε).locallyIntegrable hψ.continuous
        by_cases hδlt : δ < 1
        · dsimp only [Φ]; rw [ite_eq_left hδlt]
          exact continuous_convolution_of_integrable_of_bdd_continuous
            (integrable_besselKernel (sub_pos.mpr hδlt)) hK_c _
            (abs_convolution_le_of_bdd (integrable_heatKernel hε) hψ.continuous hM₀')
        · dsimp only [Φ]; rw [ite_eq_right hδlt]; exact hK_c
      have hΦ_bounds : ∃ C_Φ > 0, (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖Φ x‖ₑ ∂volume ≤
          ENNReal.ofReal C_Φ) ∧ ∀ x : EuclideanSpace ℝ (Fin d), |Φ x| ≤ C_Φ := by
        have hu_mem : ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
          ⟨by linarith, by linarith [NNReal.coe_nonneg T]⟩
        have hK_bd := (hχ.2.2.2 0 ε hu_mem).2.2.1
        have hG_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
            C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) volume := by
          have h1 := (integrable_one_add_norm_sq_pow_mul_exp_neg
            (E := EuclideanSpace ℝ (Fin d)) hχ.2.1 0).const_mul C_χ
          exact h1.congr (ae_of_all _ fun x => by simp)
        set I_G : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)
        have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => mul_nonneg hχ.1.le (Real.exp_pos _).le
        set C_Φ : ℝ := max C_χ I_G + 1
        refine ⟨C_Φ, by positivity, ?_, ?_⟩
        · by_cases hδlt : δ < 1
          · dsimp only [Φ]; rw [ite_eq_left hδlt]
            have hK_l1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖(heatKernel ε ⋆ Ψ n) x‖ₑ ∂volume ≤
                ENNReal.ofReal I_G := by
              calc ∫⁻ x, ‖(heatKernel ε ⋆ Ψ n) x‖ₑ ∂volume
                  ≤ ∫⁻ x, ‖C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)‖ₑ ∂volume := lintegral_mono fun x => by
                    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                      abs_of_nonneg (mul_nonneg hχ.1.le (Real.exp_pos _).le)]
                    exact ENNReal.ofReal_le_ofReal (hK_bd x)
                _ = ENNReal.ofReal (∫ x, ‖C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)‖) :=
                    (ofReal_integral_norm_eq_lintegral_eNorm hG_int).symm
                _ = ENNReal.ofReal I_G := by
                    congr 1; exact integral_congr_ae (ae_of_all _ fun x =>
                      Real.norm_of_nonneg (mul_nonneg hχ.1.le (Real.exp_pos _).le))
            have hB_mass : ∫⁻ z : EuclideanSpace ℝ (Fin d),
                ‖besselKernel (1 - δ) z‖ₑ ∂volume = 1 := by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm
                (integrable_besselKernel (sub_pos.mpr hδlt))]
              have h1 := integral_besselKernel (E := EuclideanSpace ℝ (Fin d)) (sub_pos.mpr hδlt)
              have hn : ∀ z : EuclideanSpace ℝ (Fin d),
                  ‖besselKernel (1 - δ) z‖ = besselKernel (1 - δ) z :=
                fun z => Real.norm_of_nonneg (besselKernel_nonneg (sub_pos.mpr hδlt) z)
              simp_rw [hn, h1, ENNReal.ofReal_one]
            have hconv_le : ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖(besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ Ψ n)) x‖ₑ ∂volume ≤
                (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖besselKernel (1 - δ) z‖ₑ ∂volume) *
                  (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(heatKernel ε ⋆ Ψ n) y‖ₑ ∂volume) := by
              calc ∫⁻ x, ‖(besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ Ψ n)) x‖ₑ ∂volume
                  ≤ ∫⁻ x, ∫⁻ z, ‖besselKernel (1 - δ) z‖ₑ * ‖(heatKernel ε ⋆ Ψ n) (x - z)‖ₑ
                      ∂volume ∂volume := lintegral_mono fun x => by
                    rw [convolution_def]
                    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
                    simp [eNorm_mul]
                _ = ∫⁻ z, ∫⁻ x, ‖besselKernel (1 - δ) z‖ₑ * ‖(heatKernel ε ⋆ Ψ n) (x - z)‖ₑ
                      ∂volume ∂volume := lintegral_lintegral_swap (by
                    have hKc : Continuous (heatKernel ε ⋆ Ψ n) :=
                      hcψ.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
                        (integrable_heatKernel hε).locallyIntegrable hψ.continuous
                    exact (((measurable_besselKernel₁ (1 - δ)).comp measurable_snd).eNorm.mul
                      (hKc.measurable.comp (measurable_fst.sub measurable_snd)).eNorm).aemeasurable)
                _ = (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖besselKernel (1 - δ) z‖ₑ ∂volume) *
                      (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(heatKernel ε ⋆ Ψ n) y‖ₑ ∂volume) := by
                    simp_rw [lintegral_const_mul' _ _ eNorm_ne_top,
                      lintegral_sub_right_eq_self (fun y => ‖(heatKernel ε ⋆ Ψ n) y‖ₑ)]
                    exact lintegral_mul_const _ (measurable_besselKernel₁ (1 - δ)).eNorm
            rw [hB_mass, one_mul] at hconv_le
            exact hconv_le.trans (hK_l1.trans (ENNReal.ofReal_le_ofReal (by
              dsimp only [C_Φ]; linarith [le_max_right C_χ I_G])))
          · dsimp only [Φ]; rw [ite_eq_right hδlt]
            calc ∫⁻ x, ‖(heatKernel ε ⋆ Ψ n) x‖ₑ ∂volume
                ≤ ∫⁻ x, ‖C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)‖ₑ ∂volume := lintegral_mono fun x => by
                  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                    abs_of_nonneg (mul_nonneg hχ.1.le (Real.exp_pos _).le)]
                  exact ENNReal.ofReal_le_ofReal (hK_bd x)
              _ = ENNReal.ofReal I_G := by
                  rw [← ofReal_integral_norm_eq_lintegral_eNorm hG_int]
                  congr 1; exact integral_congr_ae (ae_of_all _ fun x =>
                    Real.norm_of_nonneg (mul_nonneg hχ.1.le (Real.exp_pos _).le))
              _ ≤ ENNReal.ofReal C_Φ := ENNReal.ofReal_le_ofReal (by
                  dsimp only [C_Φ]; linarith [le_max_right C_χ I_G])
        · intro x
          have hK_C (z : EuclideanSpace ℝ (Fin d)) : |(heatKernel ε ⋆ Ψ n) z| ≤ C_χ :=
            (hK_bd z).trans ((mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖, hχ.2.1])) hχ.1.le).trans_eq
              (mul_one C_χ))
          by_cases hδlt : δ < 1
          · dsimp only [Φ]; rw [ite_eq_left hδlt]
            have hKc : Continuous (heatKernel ε ⋆ Ψ n) :=
              hcψ.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
                (integrable_heatKernel hε).locallyIntegrable hψ.continuous
            have hbd := abs_convolution_le_of_bdd (integrable_besselKernel (sub_pos.mpr hδlt))
              hKc hK_C x
            have hB1 : ∫ z : EuclideanSpace ℝ (Fin d), |besselKernel (1 - δ) z| = 1 := by
              have h1 := integral_besselKernel (E := EuclideanSpace ℝ (Fin d)) (sub_pos.mpr hδlt)
              have habs : ∀ z : EuclideanSpace ℝ (Fin d),
                  |besselKernel (1 - δ) z| = besselKernel (1 - δ) z :=
                fun z => abs_of_nonneg (besselKernel_nonneg (sub_pos.mpr hδlt) z)
              simp_rw [habs]; exact h1
            rw [hB1, mul_one] at hbd
            exact hbd.trans (by dsimp only [C_Φ]; linarith [le_max_left C_χ I_G])
          · dsimp only [Φ]; rw [ite_eq_right hδlt]
            exact (hK_C x).trans (by dsimp only [C_Φ]; linarith [le_max_left C_χ I_G])
      -- Choose sequences `r_seq, M_seq → ∞` making stochastic `L²` errors `< (1/4)^k`.
      have hex₁ (k : ℕ) := exists_weakTimeAvg_stoch_l2_close ht0 htT hp hδ0 hδ1 hε hψ hcψ hχ
        hτ hτT hβ (fun k ω => (hβw_cont k ω).1) hI₁_all hσ₁_loc hσ₁_j hσ₁_s hσ₁_fin hσ₁_ae
        hgσ₁_sm hh₁ ha₁_sm ha₁_bdd hmesh₁ happ₁ (ht_σ₁ hε (hψ.of_le (by simp)) hcψ)
        (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ k)
      have hex₂ (k : ℕ) := exists_weakTimeAvg_stoch_l2_close ht0 htT hp hδ0 hδ1 hε hψ hcψ hχ
        hτ hτT hw (fun k ω => (hβw_cont k ω).2) hI₂_all hσ₂_loc hσ₂_j hσ₂_s hσ₂_fin hσ₂_ae
        hgσ₂_sm hh₂ ha₂_sm ha₂_bdd hmesh₂ happ₂ (ht_σ₂ hε (hψ.of_le (by simp)) hcψ)
        (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ k)
      choose R₁ M₁ hRM₁ using hex₁
      choose R₂ M₂ hRM₂ using hex₂
      let r_seq (k : ℕ) : ℕ := max k (max (R₁ k) (R₂ k))
      let M_seq (k : ℕ) : ℕ := max k (max (M₁ k) (M₂ k))
      have hr_seq : Tendsto r_seq atTop atTop :=
        tendsto_atTop_mono (fun k => le_max_left k _) tendsto_id
      have hM_seq : Tendsto M_seq atTop atTop :=
        tendsto_atTop_mono (fun k => le_max_left k _) tendsto_id
      let φ (k j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
        cutPhi (χ (r_seq k)) (Ψ n) ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
      have hφ_test (k j : ℕ) (hj : j ≤ M_seq k + 1) :
          ContDiff ℝ (⊤ : ℕ∞) (φ k j) ∧ HasCompactSupport (φ k j) := by
        have hu : (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε ∈
            Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
          ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t (M_seq k) hj)],
            by linarith [NNReal.coe_nonneg (weakTimeGrid t (M_seq k) j), NNReal.coe_le_coe.mpr htT]⟩
        exact ⟨(hχ.2.2.2 (r_seq k) _ hu).1, (hχ.2.2.2 (r_seq k) _ hu).2.1⟩
      -- Borel–Cantelli a.s. convergence of the two stochastic time averages on `{t ≤ τ}`.
      have hI₁_lim : ∀ᵐ ω ∂P, t ≤ τ ω →
          Tendsto (fun k => weakTimeAvgOp t (M_seq k) (fun j r => I₁ (φ k j) (min r (τ ω)) ω))
            atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), g_σ₁ t ω x * Φ x)) := by
        refine (ae_restrict_iff' hS_meas).mp ?_
        refine ae_tendsto_of_lintegral_sq_lt_pow (fun k => ?_) (fun k => ?_)
        · have hA0 := aestronglyMeasurable_weakTimeAvgOp_restrict htT (M_seq k) hτ
            (fun j hj => hI₁_all (φ k j) (hφ_test k j hj).1 (hφ_test k j hj).2)
          have hA5 : StronglyMeasurable (fun ω => ∫ x : EuclideanSpace ℝ (Fin d),
              g_σ₁ t ω x * Φ x) :=
            ((hgσ₁_sm.comp_measurable (measurable_const.prodMk measurable_id)).mul
              (hΦ_cont.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
          exact hA0.sub hA5.aestronglyMeasurable
        · exact hRM₁ k (r_seq k) ((le_max_left _ _).trans (le_max_right _ _))
            (M_seq k) ((le_max_left _ _).trans (le_max_right _ _))
      have hI₂_lim : ∀ᵐ ω ∂P, t ≤ τ ω →
          Tendsto (fun k => weakTimeAvgOp t (M_seq k) (fun j r => I₂ (φ k j) (min r (τ ω)) ω))
            atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), g_σ₂ t ω x * Φ x)) := by
        refine (ae_restrict_iff' hS_meas).mp ?_
        refine ae_tendsto_of_lintegral_sq_lt_pow (fun k => ?_) (fun k => ?_)
        · have hA0 := aestronglyMeasurable_weakTimeAvgOp_restrict htT (M_seq k) hτ
            (fun j hj => hI₂_all (φ k j) (hφ_test k j hj).1 (hφ_test k j hj).2)
          have hA5 : StronglyMeasurable (fun ω => ∫ x : EuclideanSpace ℝ (Fin d),
              g_σ₂ t ω x * Φ x) :=
            ((hgσ₂_sm.comp_measurable (measurable_const.prodMk measurable_id)).mul
              (hΦ_cont.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
          exact hA0.sub hA5.aestronglyMeasurable
        · exact hRM₂ k (r_seq k) ((le_max_right _ _).trans (le_max_right _ _))
            (M_seq k) ((le_max_right _ _).trans (le_max_right _ _))
      -- Weak time-averaged identity for every `k : ℕ`.
      have hweak_k : ∀ᵐ ω ∂P, ∀ k : ℕ, t ≤ τ ω →
          (∫ x, v t ω x * φ k (M_seq k + 1) x) =
            (∑ j ∈ range (M_seq k + 1), (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)) *
              ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                ((∫ x, v r ω x * φ k (j + 1) x) - (∫ x, v r ω x * φ k j x)) ∂nnvolume) +
            (∑ j ∈ range (M_seq k + 1),
              ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) *
                    (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))) *
                    ((∫ x, v r ω x * Δ (φ k j) x) + (∫ x, κ r ω x * φ k j x) -
                      (∫ x, fderiv ℝ (φ k j) x (f r ω x))) +
                  (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
                    (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))) *
                    ((∫ x, v r ω x * Δ (φ k (j + 1)) x) + (∫ x, κ r ω x * φ k (j + 1) x) -
                      (∫ x, fderiv ℝ (φ k (j + 1)) x (f r ω x)))) ∂nnvolume) +
            weakTimeAvgOp t (M_seq k) (fun j r => I₁ (φ k j) (min r (τ ω)) ω) +
            weakTimeAvgOp t (M_seq k) (fun j r => I₂ (φ k j) (min r (τ ω)) ω) :=
        ae_all_iff.mpr fun k =>
          (ae_weakTimeAvg_identity ht0 htT (M_seq k) hτ hv_sm (hφ_test k)
            (fun j hj => hI₁_all (φ k j) (hφ_test k j hj).1 (hφ_test k j hj).2)
            (fun j hj => hI₂_all (φ k j) (hφ_test k j hj).1 (hφ_test k j hj).2)
            (fun j hj s hs => (hweak_all (φ k j) (hφ_test k j hj).1 (hφ_test k j hj).2).2.2.2 s hs)
          ).mono fun ω hω htτ => (hω htτ).2
      -- Combine deterministic + stochastic limits for a.e. `ω`.
      filter_upwards [hv_temp, hκ_stop.2.2, hf_stop.2.2, hae_bessel,
        ht_κ hε (hψ.of_le (by simp)) hcψ, ht_f hε (hψ.of_le (by simp)) hcψ,
        hI₁_lim, hI₂_lim, hweak_k, ht_κfin, ht_ffin, ht_σ₁fin, ht_σ₂fin]
        with ω hvt ⟨hκ_amω, hκ_finω⟩ ⟨hf_amω, hf_finω⟩ hbesω hκp hfp hI1ω hI2ω hwk
          hκf hff hσ1f hσ2f htτ
      have hsub_tτ : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) (τ ω) :=
        Set.Ioc_subset_Ioc_right htτ
      have hdet_lim := tendsto_detTimeAvg_limits ht0 htT hp hδ0 hδ1 hε hψ hcψ hχ hr_seq hM_seq
        (hv_sm.comp_measurable (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
        (let ⟨N_v, C_v, h⟩ := hvt; ⟨N_v, C_v, fun r hr => h r (hr.trans htτ)⟩)
        (fun φ' h1 h2 r hr => ((hweak_all φ' h1 h2).2.2.1 r (hr.trans htT) ω).2.1)
        (fun φ' h1 h2 r hr => ((hweak_all φ' h1 h2).2.2.1 r (hr.trans htT) ω).2.2)
        (ae_mono (Measure.restrict_mono hsub_tτ le_rfl)
          (hbesω.mono fun r hr => hr.mono fun x hx => hx.1))
        (ae_mono (Measure.restrict_mono hsub_tτ le_rfl)
          (hbesω.mono fun r hr => hr.mono fun x hx => hx.2.1))
        (hκ_amω.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_tτ le_rfl) le_rfl))
        (fun r => hκ_s r ω) ((lintegral_mono_set hsub_tτ).trans_lt hκ_finω)
        (hf_amω.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_tτ le_rfl) le_rfl))
        (fun r => hf_s r ω) ((lintegral_mono_set hsub_tτ).trans_lt hf_finω)
      have hκ_eq : ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : EuclideanSpace ℝ (Fin d),
            besselPotentialOp (1 + δ) (κ r ω) y *
              (if δ < 1 then besselDualityKernel (1 + δ) ⋆
                (heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => 2 * Ψ n z - Δ (Ψ n) z)
              else heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => Ψ n z - Δ (Ψ n) z) y) ∂nnvolume =
          ∫ x : EuclideanSpace ℝ (Fin d), g_κ t ω x * Φ x := by
        rw [hκp]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [κ_stop]; rw [Set.indicator_of_mem (hsub_tτ hr)]
      have hf_eq : ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : EuclideanSpace ℝ (Fin d),
            besselGradPotentialOp (1 + δ) (f r ω) y *
              (if δ < 1 then besselDualityKernel (1 + δ) ⋆
                (heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => 2 * Ψ n z - Δ (Ψ n) z)
              else heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ fun z => Ψ n z - Δ (Ψ n) z) y) ∂nnvolume =
          ∫ x : EuclideanSpace ℝ (Fin d), g_f t ω x * Φ x := by
        rw [hfp]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [f_stop]; rw [Set.indicator_of_mem (hsub_tτ hr)]
      have hrhs_lim : Tendsto (fun k => ∫ x : EuclideanSpace ℝ (Fin d),
            v t ω x * φ k (M_seq k + 1) x) atTop
          (𝓝 ((∫ x, g_κ t ω x * Φ x) + (∫ x, g_f t ω x * Φ x) +
            (∫ x, g_σ₁ t ω x * Φ x) + (∫ x, g_σ₂ t ω x * Φ x))) := by
        have hlim := ((hdet_lim.2.add (hI1ω htτ)).add (hI2ω htτ))
        rw [hκ_eq, hf_eq] at hlim
        exact hlim.congr fun k => (hwk k htτ).symm
      have hv_eq_sum : ∫ x : EuclideanSpace ℝ (Fin d), v t ω x * (heatKernel ε ⋆ Ψ n) x =
          (∫ x, g_κ t ω x * Φ x) + (∫ x, g_f t ω x * Φ x) +
          (∫ x, g_σ₁ t ω x * Φ x) + (∫ x, g_σ₂ t ω x * Φ x) :=
        tendsto_nhds_unique hdet_lim.1 hrhs_lim
      -- Combine the four integrals `∫ g_i t ω * Φ = ∫ g t ω * Φ`.
      obtain ⟨C_Φ, hCΦ_pos, hΦ_l1, hΦ_linf⟩ := hΦ_bounds
      have hint_gΦ {h_i : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
          (hh_sm : StronglyMeasurable
            (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => h_i q.1 q.2.1 q.2.2))
          (hh_f : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖h_i t ω x‖ₑ ^ p ∂volume < ⊤) :
          Integrable (fun x : EuclideanSpace ℝ (Fin d) => h_i t ω x * Φ x) volume := by
        have hsec : AEStronglyMeasurable (h_i t ω) volume :=
          (hh_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            ).aestronglyMeasurable
        refine ⟨hsec.mul hΦ_cont.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hp1' : 0 < p - 1 := by linarith
        have hq_gt : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1']; linarith
        exact (lintegral_enorm_mul_le_of_l1_linf hp hCΦ_pos.le hCΦ_pos.le hsec
          hΦ_cont.aestronglyMeasurable hΦ_l1 hΦ_linf).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hh_f.ne)
            (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith))
              (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith)
                ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top).ne))
      have hi1 := hint_gΦ hgκ_sm hκf
      have hi2 := hint_gΦ hgf_sm hff
      have hi3 := hint_gΦ hgσ₁_sm hσ1f
      have hi4 := hint_gΦ hgσ₂_sm hσ2f
      have hsum_int : (∫ x, g_κ t ω x * Φ x) + (∫ x, g_f t ω x * Φ x) +
          (∫ x, g_σ₁ t ω x * Φ x) + (∫ x, g_σ₂ t ω x * Φ x) =
          ∫ x : EuclideanSpace ℝ (Fin d), g t ω x * Φ x := by
        have hi12 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
            g_κ t ω x * Φ x + g_f t ω x * Φ x) volume := hi1.add hi2
        have hi123 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
            g_κ t ω x * Φ x + g_f t ω x * Φ x + g_σ₁ t ω x * Φ x) volume := hi12.add hi3
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
        refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [g]; ring
      rw [hsum_int] at hv_eq_sum
      rw [hv_eq_sum]
      by_cases hδlt : δ < 1
      · have hΦ_eq : Φ = besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ Ψ n) := by
          dsimp only [Φ]; rw [ite_eq_left hδlt]
        have hu_eq : u t ω = besselPotentialOp (1 - δ) (g t ω) := funext fun x => by
          dsimp only [u]; rw [ite_eq_left hδlt]
        rw [hΦ_eq, hu_eq]
        have hg_finω : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume < ⊤ := by
          have hle : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ≤
              ENNReal.ofReal ((4 : ℝ) ^ p) *
                ((∫⁻ x, ‖g_κ t ω x‖ₑ ^ p ∂volume) + (∫⁻ x, ‖g_f t ω x‖ₑ ^ p ∂volume) +
                 (∫⁻ x, ‖g_σ₁ t ω x‖ₑ ^ p ∂volume) + (∫⁻ x, ‖g_σ₂ t ω x‖ₑ ^ p ∂volume)) := by
            have hmx {h_i : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
                (hh_sm : StronglyMeasurable
                  (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => h_i q.1 q.2.1 q.2.2)) :
                Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖h_i t ω x‖ₑ ^ p) :=
              (hh_sm.comp_measurable
                (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm.pow_const p
            have hm12 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
                ‖g_κ t ω x‖ₑ ^ p + ‖g_f t ω x‖ₑ ^ p) := (hmx hgκ_sm).add (hmx hgf_sm)
            have hm123 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
                ‖g_κ t ω x‖ₑ ^ p + ‖g_f t ω x‖ₑ ^ p + ‖g_σ₁ t ω x‖ₑ ^ p) :=
              hm12.add (hmx hgσ₁_sm)
            calc ∫⁻ x, ‖g t ω x‖ₑ ^ p ∂volume
                ≤ ∫⁻ x, ENNReal.ofReal ((4 : ℝ) ^ p) *
                    (‖g_κ t ω x‖ₑ ^ p + ‖g_f t ω x‖ₑ ^ p + ‖g_σ₁ t ω x‖ₑ ^ p +
                      ‖g_σ₂ t ω x‖ₑ ^ p) ∂volume :=
                  lintegral_mono fun x => enorm_add_four_rpow_le hp1 _ _ _ _
              _ = _ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    lintegral_add_left hm123, lintegral_add_left hm12,
                    lintegral_add_left (hmx hgκ_sm)]
          exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hκf, hff⟩,
              hσ1f⟩, hσ2f⟩))
        have hu_mem : ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
          ⟨by linarith, by linarith [NNReal.coe_nonneg T]⟩
        exact integral_besselPotentialOp_mul_eq_of_memLp (sub_pos.mpr hδlt) hp hχ.1 hχ.2.1
          (hg_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            ).aestronglyMeasurable hg_finω
          (hcψ.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
            (integrable_heatKernel hε).locallyIntegrable hψ.continuous)
          (hχ.2.2.2 0 ε hu_mem).2.2.1
      · simp only [Φ, u, ite_eq_right hδlt]
    -- Step B: intersect over countable `(n, m)` and apply `ae_eq_of_forall_heatConv_pairing_eq`.
    have hpair_all : ∀ᵐ ω ∂P, ∀ n m : ℕ, t ≤ τ ω →
        ∫ x : EuclideanSpace ℝ (Fin d), v t ω x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x =
        ∫ x : EuclideanSpace ℝ (Fin d), u t ω x * (heatKernel (1 / ((m : ℝ) + 1)) ⋆ Ψ n) x :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => hpair_nm n m
    filter_upwards [hv_temp, hpair_all, ht_κfin, ht_ffin, ht_σ₁fin, ht_σ₂fin]
      with ω hvt hpall hκf hff hσ1f hσ2f htτ
    have hg_finω : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume < ⊤ := by
      have hmx {h_i : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
          (hh_sm : StronglyMeasurable
            (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => h_i q.1 q.2.1 q.2.2)) :
          Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖h_i t ω x‖ₑ ^ p) :=
        (hh_sm.comp_measurable
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm.pow_const p
      have hm12 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
          ‖g_κ t ω x‖ₑ ^ p + ‖g_f t ω x‖ₑ ^ p) := (hmx hgκ_sm).add (hmx hgf_sm)
      have hm123 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
          ‖g_κ t ω x‖ₑ ^ p + ‖g_f t ω x‖ₑ ^ p + ‖g_σ₁ t ω x‖ₑ ^ p) :=
        hm12.add (hmx hgσ₁_sm)
      have hle : ∫⁻ x, ‖g t ω x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
          ((∫⁻ x, ‖g_κ t ω x‖ₑ ^ p ∂volume) + (∫⁻ x, ‖g_f t ω x‖ₑ ^ p ∂volume) +
           (∫⁻ x, ‖g_σ₁ t ω x‖ₑ ^ p ∂volume) + (∫⁻ x, ‖g_σ₂ t ω x‖ₑ ^ p ∂volume)) :=
        (lintegral_mono fun x => enorm_add_four_rpow_le hp1 _ _ _ _).trans_eq (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left (hmx hgκ_sm)])
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hκf, hff⟩,
          hσ1f⟩, hσ2f⟩))
    have hu_finω : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖u t ω x‖ₑ ^ p ∂volume < ⊤ := by
      by_cases hδlt : δ < 1
      · have heq : u t ω = besselPotentialOp (1 - δ) (g t ω) := funext fun x => by
          dsimp only [u]; rw [ite_eq_left hδlt]
        rw [heq]
        exact (lintegral_enorm_besselPotentialOp_rpow_le (sub_pos.mpr hδlt) hp1
          (hg_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            ).aestronglyMeasurable).trans_lt hg_finω
      · have heq : u t ω = g t ω := funext fun x => by dsimp only [u]; rw [ite_eq_right hδlt]
        rw [heq]; exact hg_finω
    exact ae_eq_of_forall_heatConv_pairing_eq hp hΨ_test hΨ_sep
      (hv_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        ).aestronglyMeasurable
      (let ⟨N_v, C_v, h⟩ := hvt; ⟨N_v, C_v, h t htτ⟩)
      (hu_sm.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        ).aestronglyMeasurable
      hu_finω (fun n m => hpall n m htτ)
  -- Swap `(t, ω)` via Tonelli (`lintegral_lintegral_swap`) to conclude `v = u` a.e. on `(0, τ]`.
  have hae_ωtx : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = u t ω x := by
    have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
    have hset_m : MeasurableSet {q : ℝ≥0 × Ω | q.1 ≤ τ q.2} :=
      measurableSet_le measurable_fst (hτ_m.comp measurable_snd)
    let D (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
      {q : ℝ≥0 × Ω | q.1 ≤ τ q.2}.indicator
        (fun q => ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v q.1 q.2 x - u q.1 q.2 x‖ₑ ∂volume) (t, ω)
    have hD_meas : Measurable (Function.uncurry D) :=
      (((hv_sm.sub hu_sm).comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.lintegral_prod_right
        ).indicator hset_m
    have hDt_m (t : ℝ≥0) : Measurable (fun ω => D t ω) :=
      hD_meas.comp (measurable_const.prodMk measurable_id)
    have hDω_m (ω : Ω) : Measurable (fun t => D t ω) :=
      hD_meas.comp (measurable_id.prodMk measurable_const)
    have hvu_m (t : ℝ≥0) (ω : Ω) :
        Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖v t ω x - u t ω x‖ₑ) :=
      ((hv_sm.sub hu_sm).comp_measurable
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm
    have hD_zero : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, D t ω ∂nnvolume ∂P = 0 := by
      rw [lintegral_lintegral_swap (f := fun ω t => D t ω)
        (hD_meas.comp measurable_swap).aemeasurable]
      refine (lintegral_eq_zero_iff (hD_meas.lintegral_prod_right)).mpr ?_
      filter_upwards [hae_t_eq] with t ht
      refine (lintegral_eq_zero_iff (hDt_m t)).mpr ?_
      filter_upwards [ht] with ω hω
      by_cases htτ : t ≤ τ ω
      · simp only [D, Set.indicator_of_mem (show (t, ω) ∈ {q : ℝ≥0 × Ω | q.1 ≤ τ q.2} from htτ),
          Pi.zero_apply]
        refine (lintegral_eq_zero_iff (hvu_m t ω)).mpr ?_
        exact (hω htτ).mono fun x hx => by simp [hx]
      · simp only [D, Set.indicator_of_notMem (show (t, ω) ∉ {q : ℝ≥0 × Ω | q.1 ≤ τ q.2} from htτ),
          Pi.zero_apply]
    have hae_ωT : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)), D t ω = 0 := by
      have h1 := (lintegral_eq_zero_iff hD_meas.lintegral_prod_left).mp hD_zero
      filter_upwards [h1] with ω hω
      exact (lintegral_eq_zero_iff (hDω_m ω)).mp hω
    filter_upwards [hae_ωT] with ω hω
    have hω_τ := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hτT ω)) le_rfl) hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_τ] with t ht hDt
    simp only [D, Set.indicator_of_mem (show (t, ω) ∈ {q : ℝ≥0 × Ω | q.1 ≤ τ q.2} from ht.2)] at hDt
    have h0 := (lintegral_eq_zero_iff (hvu_m t ω)).mp hDt
    exact h0.mono fun x hx => sub_eq_zero.mp (eNorm_eq_zero.mp hx)
  refine ⟨g, hg_sm, hg_bound, ?_⟩
  by_cases hδlt : δ < 1
  · rw [ite_eq_left (sub_pos.mpr hδlt)]
    exact hae_ωtx.mono fun ω hω => hω.mono fun t ht => ht.mono fun x hx => by
      simpa only [u, ite_eq_left hδlt] using hx
  · rw [ite_eq_right (not_lt.mpr (sub_nonpos.mpr (not_lt.mp hδlt)))]
    exact hae_ωtx.mono fun ω hω => hω.mono fun t ht => ht.mono fun x hx => by
      simpa only [u, ite_eq_right hδlt] using hx

end WeakToMildMain

end ProbabilityTheory
