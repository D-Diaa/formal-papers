module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaosBounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Shifted Covariance, Head Noise Kernel, and Temporal Chaos Bounds (Terms 1–2)

This module provides the path-splitting infrastructure and the first two terms of the
$\varepsilon$-uniform temporal $L^2(\Delta_n)$ chaos increment estimate for the renormalized
mollified 1D multiplicative stochastic heat equation on $[0, T] \times \mathbb{T}^1$:

* `integral_abs_shiftedPairCov_pow_le`: uniform moment bound for `pairCov` on shifted Brownian
  paths with random initial shift $X_\delta^1 - X_\delta^2$.
* `headNoiseKernel`, `pathNoiseKernel_split`, `integral_headNoiseKernel_mul`: decomposition of
  `pathNoiseKernel` into head noise on $(0, \delta]$ and shifted tail noise on $(\delta, t_2]$.
* `brownianProd`, `memLp_brownianProd`, `integral_brownianProd_mul_eq`: generic $L^2(\Delta_n)$
  Fubini identity for Brownian-weighted $n$-fold kernel products.
* `norm_toLp_time_term1_le` and `norm_toLp_time_term2_le`: the Markov-shift and
  renormalization-shift contributions to the temporal chaos increment bound.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section ShiftedCovarianceAndHeadKernel

/-- Moment bound for `pairCov` evaluated on shifted Brownian paths with random shift
$X_\delta^1 - X_\delta^2$: conditioning on `truncPath δ` reduces the expectation to
`integral_abs_rectPairCov_pow_le`. -/
public lemma integral_abs_shiftedPairCov_pow_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T ε : ℝ} (hε : 0 < ε) {t₁ δ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (x : UnitAddTorus (Fin 1)) (m : ℕ) :
    let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
    Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ m) kpzBM2Measure ∧
      ∫ p, |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ m ∂kpzBM2Measure ≤
        Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m *
          t₁ ^ ((m : ℝ) / 2) := by
  intro L
  obtain ⟨K_pc, hK_nn, hK_pc⟩ := abs_rectPairCov_le_const hρ ε ht₁ ht₁
  have hcov_c : Continuous (torusPeriodizedKernel 1 (mollCov ρ) ε) :=
    continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
  obtain ⟨C_k, hCk_nn, hC_k⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  let Φ : (UnitAddTorus (Fin 1)) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) → ℝ := fun q ↦
    |rectPairCov ρ ε t₁ t₁ q.1 q.2.1 q.2.2| ^ m
  have hΦ_c : Continuous Φ := by
    have hrc_c : Continuous fun q : UnitAddTorus (Fin 1) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) ↦
        rectPairCov ρ ε t₁ t₁ q.1 q.2.1 q.2.2 := by
      have hinner_c : Continuous fun p :
            (UnitAddTorus (Fin 1) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) × ℝ ↦
          ∫ v in Ioc (0 : ℝ) t₁, torusPeriodizedKernel 1 (mollCov ρ) ε
            (p.2 - v, p.1.1 + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * (p.1.2.1 p.2.toNNReal - p.1.2.2 v.toNNReal)) :=
        continuous_of_dominated (bound := fun _ ↦ C_k)
          (fun p ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
            (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul (continuous_const.sub
                (p.1.2.2.continuous.comp continuous_real_toNNReal))))))).aestronglyMeasurable)
          (fun _ ↦ .of_forall fun _ ↦ hC_k _)
          (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun v ↦ hcov_c.comp ((continuous_snd.sub continuous_const).prodMk
            ((continuous_fst.comp continuous_fst).add
              ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                (continuous_pi fun _ ↦ continuous_const.mul
                  ((continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
                    continuous_fst)).prodMk (continuous_real_toNNReal.comp continuous_snd))).sub
                    ((continuous_eval_const v.toNNReal).comp
                      (continuous_snd.comp (continuous_snd.comp continuous_fst)))))))))
      have houter_c : Continuous fun q : UnitAddTorus (Fin 1) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) ↦
          ∫ u in Ioc (0 : ℝ) t₁, ∫ v in Ioc (0 : ℝ) t₁, torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, q.1 + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * (q.2.1 u.toNNReal - q.2.2 v.toNNReal)) :=
        continuous_of_dominated (bound := fun _ ↦ t₁ * C_k)
          (fun q ↦ (hinner_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun q ↦ .of_forall fun u ↦ by
            refine (norm_integral_le_integral_norm _).trans ?_
            calc ∫ v in Ioc (0 : ℝ) t₁, ‖torusPeriodizedKernel 1 (mollCov ρ) ε
                    (u - v, q.1 + torusQuotient 1 fun _ ↦
                      Real.sqrt 2 * (q.2.1 u.toNNReal - q.2.2 v.toNNReal))‖
                ≤ ∫ _ in Ioc (0 : ℝ) t₁, C_k := setIntegral_mono_on
                  ((hcov_c.comp ((continuous_const.sub continuous_id).prodMk
                    (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                      (continuous_pi fun _ ↦ continuous_const.mul (continuous_const.sub
                        (q.2.2.continuous.comp
                          continuous_real_toNNReal))))))).norm.integrableOn_Ioc)
                  (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
                  measurableSet_Ioc fun _ _ ↦ hC_k _
              _ = t₁ * C_k := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal ht₁])
          (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun u ↦ hinner_c.comp (continuous_id.prodMk continuous_const))
      have heq : (fun q : UnitAddTorus (Fin 1) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) ↦
            rectPairCov ρ ε t₁ t₁ q.1 q.2.1 q.2.2) = _ :=
        funext fun q ↦ rectPairCov_apply ρ ε t₁ t₁ q.1 q.2.1 q.2.2
      rwa [heq]
    exact hrc_c.abs.pow m
  have hΦ_bd : ∀ q, ‖Φ q‖ ≤ K_pc ^ m := fun q ↦ by
    dsimp only [Φ]
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK_pc q.1 q.2.1 q.2.2) m
  let hdiff : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) → UnitAddTorus (Fin 1) := fun γ₁ γ₂ ↦
    (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ δ.toNNReal) -
      (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ δ.toNNReal)
  have hhdiff_c : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ hdiff p.1 p.2 :=
    (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul
        ((continuous_eval_const δ.toNNReal).comp continuous_fst)))).sub
    (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul
        ((continuous_eval_const δ.toNNReal).comp continuous_snd))))
  have hbm_trunc : ∀ om, x + torusQuotient 1 (fun _ ↦ Real.sqrt 2 *
      truncPath δ.toNNReal (gluedWienerPath om) δ.toNNReal) = torusBM x δ om := fun om ↦ by
    rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
  have hfn_eq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ m) =
      fun p ↦ Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath p.1))
        (truncPath δ.toNNReal (gluedWienerPath p.2)),
        (shiftPath δ.toNNReal (gluedWienerPath p.1),
          shiftPath δ.toNNReal (gluedWienerPath p.2))) := funext fun p ↦ by
    dsimp only [Φ, hdiff]
    rw [pairCov_apply, hbm_trunc, hbm_trunc]
  have hint : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ m) kpzBM2Measure := by
    rw [hfn_eq]
    refine Integrable.of_bound ?_ (K_pc ^ m) (.of_forall fun p ↦ hΦ_bd _)
    exact (hΦ_c.measurable.comp
      ((hhdiff_c.measurable.comp
        (((measurable_truncPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          ((measurable_truncPath δ.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_snd)))).prodMk
        (((measurable_shiftPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          ((measurable_shiftPath δ.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_snd))))).aestronglyMeasurable
  refine ⟨hint, ?_⟩
  rw [hfn_eq] at hint ⊢
  rw [kpzBM2Measure_def] at hint ⊢
  rw [integral_prod _ hint]
  -- Step 1: separate `truncPath` and `shiftPath` in `p.2` for each fixed `om₁`
  have hstep1 : ∀ om₁ : ℕ → C(unitInterval, ℝ),
      ∫ om₂, Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath om₁))
        (truncPath δ.toNNReal (gluedWienerPath om₂)),
        (shiftPath δ.toNNReal (gluedWienerPath om₁),
          shiftPath δ.toNNReal (gluedWienerPath om₂))) ∂stdWienerInfinitePi =
      ∫ q₂ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
        Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath om₁))
          (truncPath δ.toNNReal (gluedWienerPath q₂.1)),
          (shiftPath δ.toNNReal (gluedWienerPath om₁), gluedWienerPath q₂.2))
        ∂(stdWienerInfinitePi.prod stdWienerInfinitePi) := fun om₁ ↦ by
    let H₂ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun r ↦
      Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath om₁)) r.1,
        (shiftPath δ.toNNReal (gluedWienerPath om₁), r.2))
    have hH₂_c : Continuous H₂ :=
      hΦ_c.comp ((hhdiff_c.comp (continuous_const.prodMk continuous_fst)).prodMk
        (continuous_const.prodMk continuous_snd))
    have hH₂_int : Integrable (fun q₂ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        H₂ (truncPath δ.toNNReal (gluedWienerPath q₂.1), gluedWienerPath q₂.2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      Integrable.of_bound
        (hH₂_c.measurable.comp (((measurable_truncPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
        (K_pc ^ m) (.of_forall fun _ ↦ hΦ_bd _)
    rw [integral_prod _ hH₂_int]
    exact integral_truncPath_shiftPath δ.toNNReal hH₂_c.measurable hH₂_int
  simp_rw [hstep1]
  -- Step 2: swap `om₁` with `q₂`, then separate `truncPath` and `shiftPath` in `om₁`
  let Ψ : (ℕ → C(unitInterval, ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun z ↦
    Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath z.1))
      (truncPath δ.toNNReal (gluedWienerPath z.2.1)),
      (shiftPath δ.toNNReal (gluedWienerPath z.1), gluedWienerPath z.2.2))
  have hΨ_int : Integrable Ψ
      (stdWienerInfinitePi.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)) :=
    Integrable.of_bound
      (hΦ_c.measurable.comp
        ((hhdiff_c.measurable.comp
          (((measurable_truncPath δ.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_fst)).prodMk
            ((measurable_truncPath δ.toNNReal).comp
              (measurable_gluedWienerPath.comp (measurable_fst.comp measurable_snd))))).prodMk
          (((measurable_shiftPath δ.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_fst)).prodMk
            (measurable_gluedWienerPath.comp
              (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
      (K_pc ^ m) (.of_forall fun _ ↦ hΦ_bd _)
  rw [integral_integral_swap hΨ_int]
  have hstep2 : ∀ q₂ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      ∫ om₁, Ψ (om₁, q₂) ∂stdWienerInfinitePi =
      ∫ q₁ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
        Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath q₁.1))
          (truncPath δ.toNNReal (gluedWienerPath q₂.1)),
          (gluedWienerPath q₁.2, gluedWienerPath q₂.2))
        ∂(stdWienerInfinitePi.prod stdWienerInfinitePi) := fun q₂ ↦ by
    let H₁ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun r ↦
      Φ (hdiff r.1 (truncPath δ.toNNReal (gluedWienerPath q₂.1)),
        (r.2, gluedWienerPath q₂.2))
    have hH₁_c : Continuous H₁ :=
      hΦ_c.comp ((hhdiff_c.comp (continuous_fst.prodMk continuous_const)).prodMk
        (continuous_snd.prodMk continuous_const))
    have hH₁_int : Integrable (fun q₁ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        H₁ (truncPath δ.toNNReal (gluedWienerPath q₁.1), gluedWienerPath q₁.2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      Integrable.of_bound
        (hH₁_c.measurable.comp (((measurable_truncPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
        (K_pc ^ m) (.of_forall fun _ ↦ hΦ_bd _)
    rw [integral_prod _ hH₁_int]
    exact integral_truncPath_shiftPath δ.toNNReal hH₁_c.measurable hH₁_int
  dsimp only [Ψ] at hstep2
  simp_rw [hstep2]
  -- Step 3: reorganize the 4-fold integral so `(q₁.1, q₂.1)` are outside and `(q₁.2, q₂.2)` inside
  let G : ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun ab ↦
    Φ (hdiff (truncPath δ.toNNReal (gluedWienerPath ab.1.1))
      (truncPath δ.toNNReal (gluedWienerPath ab.1.2)),
      (gluedWienerPath ab.2.1, gluedWienerPath ab.2.2))
  have hG_m : Measurable G :=
    hΦ_c.measurable.comp
      ((hhdiff_c.measurable.comp
        (((measurable_truncPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_truncPath δ.toNNReal).comp
            (measurable_gluedWienerPath.comp (measurable_snd.comp measurable_fst))))).prodMk
        ((measurable_gluedWienerPath.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_gluedWienerPath.comp (measurable_snd.comp measurable_snd))))
  let ν₂ := stdWienerInfinitePi.prod stdWienerInfinitePi
  have hG_int : Integrable G (ν₂.prod ν₂) :=
    Integrable.of_bound hG_m.aestronglyMeasurable (K_pc ^ m) (.of_forall fun _ ↦ hΦ_bd _)
  let e : ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ≃ᵐ
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) :=
    { toFun := fun q ↦ ((q.2.1, q.1.1), (q.2.2, q.1.2))
      invFun := fun ab ↦ ((ab.1.2, ab.2.2), (ab.1.1, ab.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun :=
        (((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
      measurable_invFun :=
        (((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))) }
  have he_mp : MeasurePreserving e (ν₂.prod ν₂) (ν₂.prod ν₂) := by
    let μ := stdWienerInfinitePi
    have h1 : MeasurePreserving Prod.swap (ν₂.prod ν₂) (ν₂.prod ν₂) :=
      Measure.measurePreserving_swap
    have h2 := MeasureTheory.measurePreserving_prodAssoc μ μ ν₂
    have h3 := (MeasurePreserving.id μ).prod
      ((MeasureTheory.measurePreserving_prodAssoc μ μ μ).symm)
    have h4 := (MeasurePreserving.id μ).prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ))
    have h5 := (MeasurePreserving.id μ).prod (MeasureTheory.measurePreserving_prodAssoc μ μ μ)
    have h6 := (MeasureTheory.measurePreserving_prodAssoc μ μ ν₂).symm
    exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
  have hreorg : ∫ q₂, (∫ q₁, G ((q₁.1, q₂.1), (q₁.2, q₂.2)) ∂ν₂) ∂ν₂ =
      ∫ a, (∫ b, G (a, b) ∂ν₂) ∂ν₂ := by
    have heq : (∫ q₂, (∫ q₁, G ((q₁.1, q₂.1), (q₁.2, q₂.2)) ∂ν₂) ∂ν₂) =
        ∫ q₂, (∫ q₁, G (e (q₂, q₁)) ∂ν₂) ∂ν₂ := rfl
    rw [heq, ← integral_prod (fun q ↦ G (e q)) (he_mp.integrable_comp_of_integrable hG_int),
      he_mp.integral_comp' G, integral_prod G hG_int]
  rw [hreorg]
  have hinner_le : ∀ a : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      ∫ b, G (a, b) ∂ν₂ ≤
        Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m * t₁ ^ ((m : ℝ) / 2) :=
    fun a ↦ by
      have heq : (∫ b, G (a, b) ∂ν₂) =
          ∫ p, |rectPairCov ρ ε t₁ t₁
            (hdiff (truncPath δ.toNNReal (gluedWienerPath a.1))
              (truncPath δ.toNNReal (gluedWienerPath a.2)))
            (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ m ∂kpzBM2Measure := by
        rw [kpzBM2Measure_def]
      rw [heq]
      exact integral_abs_rectPairCov_pow_le hρ hε ht₁ ht₁T ht₁ _ m
  calc ∫ a, (∫ b, G (a, b) ∂ν₂) ∂ν₂
      ≤ ∫ _a, Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m *
          t₁ ^ ((m : ℝ) / 2) ∂ν₂ :=
        integral_mono hG_int.integral_prod_left (integrable_const _) hinner_le
    _ = Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m * t₁ ^ ((m : ℝ) / 2) := by
        rw [integral_const, probReal_univ, one_smul]

/-- Truncated path noise kernel integrating over $u \in (0, s]$ while centered at terminal time
$t_2$: at $s = t_2$ this coincides with `pathNoiseKernel`, and for $s = \delta = t_2 - t_1$ it is
the head contribution in the path-splitting identity. -/
public noncomputable def headNoiseKernel (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε s t₂ : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ u in Ioc (0 : ℝ) s,
    torusPeriodizedKernel 1 ρ ε
      (t₂ - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2)

/-- At $s = t_2$, `headNoiseKernel` coincides with `pathNoiseKernel`. -/
@[simp] public lemma headNoiseKernel_self (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t₂ : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    headNoiseKernel ρ ε t₂ t₂ x γ sy = pathNoiseKernel ρ ε t₂ x γ sy := by
  rw [headNoiseKernel, pathNoiseKernel_apply]

/-- Path-splitting identity for `pathNoiseKernel`: splitting $u \in (0, t_2]$ at
$\delta = t_2 - t_1$ decomposes `pathNoiseKernel ρ ε t₂ x γ` into `headNoiseKernel` plus a shifted
`pathNoiseKernel`. -/
public lemma pathNoiseKernel_split {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    (ε : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (x : UnitAddTorus (Fin 1))
    (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    let δ : ℝ := t₂ - t₁
    let xδ : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ δ.toNNReal
    pathNoiseKernel ρ ε t₂ x γ sy =
      headNoiseKernel ρ ε δ t₂ x γ sy +
        pathNoiseKernel ρ ε t₁ xδ (shiftPath δ.toNNReal γ) sy := by
  intro δ xδ
  have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  let f : ℝ → ℝ := fun u ↦ torusPeriodizedKernel 1 ρ ε
    (t₂ - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2)
  have hf_c : Continuous f :=
    hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          (γ.continuous.comp continuous_real_toNNReal)))).sub continuous_const))
  have hunion : Ioc (0 : ℝ) t₂ = Ioc 0 δ ∪ Ioc δ t₂ :=
    (Ioc_union_Ioc_eq_Ioc hδ (by linarith : δ ≤ t₂)).symm
  rw [pathNoiseKernel_apply, headNoiseKernel, pathNoiseKernel_apply]
  change ∫ u in Ioc (0 : ℝ) t₂, f u = (∫ u in Ioc (0 : ℝ) δ, f u) + _
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hf_c.integrableOn_Ioc hf_c.integrableOn_Ioc]
  congr 1
  have hshift_eq : ∫ u in Ioc δ t₂, f u = ∫ v in Ioc (0 : ℝ) t₁, f (v + δ) := by
    have h1 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ ↦ (Ioc δ t₂).indicator f v) δ
    rw [← integral_indicator measurableSet_Ioc, ← h1, ← integral_indicator measurableSet_Ioc]
    congr 1; funext v
    by_cases hv : v ∈ Ioc (0 : ℝ) t₁
    · have hv' : v + δ ∈ Ioc δ t₂ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
    · have hv' : v + δ ∉ Ioc δ t₂ := fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  rw [hshift_eq]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
  dsimp only [f]; congr 1; apply Prod.ext
  · dsimp only [δ]; ring
  · dsimp only [xδ]
    rw [shiftPath_apply]
    have hnn : (v + δ).toNNReal = δ.toNNReal + v.toNNReal := by
      ext; simp [max_eq_left hδ, max_eq_left hv.1.le, max_eq_left (add_nonneg hv.1.le hδ), add_comm]
    rw [hnn]
    congr 1; ext i; simp only [torusQuotient_apply, Pi.add_apply]
    have hmul : Real.sqrt 2 * γ (δ.toNNReal + v.toNNReal) =
        Real.sqrt 2 * γ δ.toNNReal +
          Real.sqrt 2 * (γ (δ.toNNReal + v.toNNReal) - γ δ.toNNReal) := by ring
    rw [hmul, QuotientAddGroup.mk_add]; abel

/-- $L^2(\mathbb{R} \times \mathbb{T}^1)$ membership of `headNoiseKernel`. -/
public lemma headNoiseKernel_memLp_two {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {s t₂ : ℝ} (hs : 0 ≤ s)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) :
    MemLp (headNoiseKernel ρ ε s t₂ x γ) 2 (torusSpaceTimeMeasure 1) := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_torusPeriodizedKernel hρ.1.continuous hρ.2.1 ε
  obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.2.1 ε
  have hcont : Continuous (headNoiseKernel ρ ε s t₂ x γ) :=
    continuous_of_dominated (bound := fun _ ↦ C)
      (fun sy ↦ (hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
        ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            (γ.continuous.comp continuous_real_toNNReal)))).sub
          continuous_const))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _)
      (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun u ↦ hper_c.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)))
  let A : ℝ := |t₂| + s + R + 1
  let box : Set (ℝ × UnitAddTorus (Fin 1)) := Icc (-A) A ×ˢ univ
  have hbox_m : MeasurableSet box := measurableSet_Icc.prod MeasurableSet.univ
  have hbox_fin : torusSpaceTimeMeasure 1 box < ⊤ := by
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) box < ⊤
    rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  refine (memLp_two_iff_integrable_sq hcont.measurable.aestronglyMeasurable).mpr ?_
  have hind : Integrable (box.indicator fun _ ↦ (s * C) ^ 2) (torusSpaceTimeMeasure 1) :=
    (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
  refine hind.mono' (hcont.measurable.pow_const 2).aestronglyMeasurable (.of_forall fun sy ↦ ?_)
  by_cases hmem : sy ∈ box
  · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [headNoiseKernel, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u in Ioc (0 : ℝ) s, ‖torusPeriodizedKernel 1 ρ ε
            (t₂ - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2)‖
        ≤ ∫ _ in Ioc (0 : ℝ) s, C := setIntegral_mono_on
          ((hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
            ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                (γ.continuous.comp continuous_real_toNNReal)))).sub
              continuous_const))).norm.integrableOn_Ioc)
          (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun _ _ ↦ hC _
      _ = s * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hs]
  · rw [Set.indicator_of_notMem hmem]
    have hgt : A < |sy.1| := by
      dsimp only [box] at hmem
      simp only [mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hmem
      rcases hmem with h1 | h2
      · rw [abs_of_neg (by dsimp only [A] at h1; linarith [abs_nonneg t₂])]; exact by linarith
      · rw [abs_of_pos (by dsimp only [A] at h2; linarith [abs_nonneg t₂])]; exact h2
    have h0 : headNoiseKernel ρ ε s t₂ x γ sy = 0 := by
      rw [headNoiseKernel]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hR_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub sy.1 (t₂ - u)
      have htu : |t₂ - u| ≤ |t₂| + s := by
        calc |t₂ - u| ≤ |t₂| + |u| := abs_sub _ _
          _ ≤ |t₂| + s := by rw [abs_of_pos hu.1]; linarith [hu.2]
      rw [abs_sub_comm sy.1 (t₂ - u)] at htri
      dsimp only [A] at hgt; linarith
    rw [h0, zero_pow (by norm_num), norm_zero]

/-- $L^2(\mathbb{R} \times \mathbb{T}^1)$ inner product of two `headNoiseKernel` functions at the
same base point $(t_2, x)$ equals `rectPairCov ρ ε s₁ s₂ 0 γ₁ γ₂`. -/
public lemma integral_headNoiseKernel_mul {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {s₁ s₂ t₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (x : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    ∫ sy, headNoiseKernel ρ ε s₁ t₂ x γ₁ sy * headNoiseKernel ρ ε s₂ t₂ x γ₂ sy
        ∂torusSpaceTimeMeasure 1 =
      rectPairCov ρ ε s₁ s₂ 0 γ₁ γ₂ := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.1.continuous hρ.1.2.1 ε
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_torusPeriodizedKernel hρ.1.1.continuous hρ.1.2.1 ε
  obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  let μ₁ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) s₁)
  let μ₂ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) s₂)
  have : IsFiniteMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let Φ : (ℝ × UnitAddTorus (Fin 1)) × (ℝ × ℝ) → ℝ := fun q ↦
    torusPeriodizedKernel 1 ρ ε
      (t₂ - q.2.1 - q.1.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ q.2.1.toNNReal) - q.1.2) *
    torusPeriodizedKernel 1 ρ ε
      (t₂ - q.2.2 - q.1.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ q.2.2.toNNReal) - q.1.2)
  have hΦ_c : Continuous Φ :=
    (hper_c.comp (((continuous_const.sub (continuous_fst.comp continuous_snd)).sub
      (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          (γ₁.continuous.comp (continuous_real_toNNReal.comp
            (continuous_fst.comp continuous_snd)))))).sub
        (continuous_snd.comp continuous_fst)))).mul
    (hper_c.comp (((continuous_const.sub (continuous_snd.comp continuous_snd)).sub
      (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          (γ₂.continuous.comp (continuous_real_toNNReal.comp
            (continuous_snd.comp continuous_snd)))))).sub
        (continuous_snd.comp continuous_fst))))
  let A : ℝ := |t₂| + s₁ + R + 1
  let box : Set (ℝ × UnitAddTorus (Fin 1)) := Icc (-A) A ×ˢ univ
  have hbox_m : MeasurableSet box := measurableSet_Icc.prod MeasurableSet.univ
  have hbox_fin : torusSpaceTimeMeasure 1 box < ⊤ := by
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) box < ⊤
    rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hΦ_int : Integrable Φ ((torusSpaceTimeMeasure 1).prod (μ₁.prod μ₂)) := by
    have hind : Integrable (fun q : (ℝ × UnitAddTorus (Fin 1)) × (ℝ × ℝ) ↦
        (box ×ˢ (univ : Set (ℝ × ℝ))).indicator (fun _ ↦ C ^ 2) q)
        ((torusSpaceTimeMeasure 1).prod (μ₁.prod μ₂)) := by
      refine (integrable_indicator_iff (hbox_m.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := ?_))
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hbox_fin.ne (measure_ne_top _ _)
    refine hind.mono' hΦ_c.measurable.aestronglyMeasurable ?_
    have hae_u : ∀ᵐ q ∂((torusSpaceTimeMeasure 1).prod (μ₁.prod μ₂)), q.2.1 ∈ Ioc (0 : ℝ) s₁ := by
      have h1 : ∀ᵐ u ∂μ₁, u ∈ Ioc (0 : ℝ) s₁ := ae_restrict_mem measurableSet_Ioc
      have h2 : ∀ᵐ uv ∂(μ₁.prod μ₂), uv.1 ∈ Ioc (0 : ℝ) s₁ :=
        Measure.quasiMeasurePreserving_fst.ae h1
      exact Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [hae_u] with q hqu
    by_cases hmem : q.1 ∈ box
    · rw [Set.indicator_of_mem (s := box ×ˢ univ) ⟨hmem, mem_univ _⟩]
      dsimp only [Φ]; rw [norm_mul, sq]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC_nn
    · rw [Set.indicator_of_notMem (s := box ×ˢ univ) (fun h ↦ hmem h.1)]
      have hgt : A < |q.1.1| := by
        dsimp only [box] at hmem
        simp only [mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by dsimp only [A] at h1; linarith [abs_nonneg t₂])]; linarith
        · rw [abs_of_pos (by dsimp only [A] at h2; linarith [abs_nonneg t₂])]; exact h2
      have h0 : torusPeriodizedKernel 1 ρ ε
          (t₂ - q.2.1 - q.1.1,
            (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ q.2.1.toNNReal) - q.1.2) = 0 := by
        refine hR_zero _ ?_ _
        have htri := abs_sub_abs_le_abs_sub q.1.1 (t₂ - q.2.1)
        have htu : |t₂ - q.2.1| ≤ |t₂| + s₁ := by
          calc |t₂ - q.2.1| ≤ |t₂| + |q.2.1| := abs_sub _ _
            _ ≤ |t₂| + s₁ := by rw [abs_of_pos hqu.1]; linarith [hqu.2]
        rw [abs_sub_comm q.1.1 (t₂ - q.2.1)] at htri
        dsimp only [A] at hgt; linarith
      dsimp only [Φ]; rw [h0, zero_mul, norm_zero]
  have hlhs : ∫ sy, headNoiseKernel ρ ε s₁ t₂ x γ₁ sy * headNoiseKernel ρ ε s₂ t₂ x γ₂ sy
        ∂torusSpaceTimeMeasure 1 =
      ∫ sy, (∫ uv, Φ (sy, uv) ∂(μ₁.prod μ₂)) ∂torusSpaceTimeMeasure 1 := by
    refine integral_congr_ae (.of_forall fun sy ↦ ?_)
    dsimp only [headNoiseKernel, Φ, μ₁, μ₂]
    exact (integral_prod_mul _ _).symm
  rw [hlhs, integral_integral_swap hΦ_int, integral_prod _ hΦ_int.integral_prod_right]
  rw [rectPairCov_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  have h1 := integral_torusPeriodizedKernel_mul hρ hε t₂ u v
    (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ u.toNNReal)
    (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)
  refine h1.trans ?_
  refine congrArg (torusPeriodizedKernel 1 (mollCov ρ) ε) (Prod.ext rfl ?_)
  ext i; simp only [torusQuotient_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  have hmul : Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal) =
      Real.sqrt 2 * γ₁ u.toNNReal - Real.sqrt 2 * γ₂ v.toNNReal := by ring
  rw [hmul, QuotientAddGroup.mk_sub]; abel

end ShiftedCovarianceAndHeadKernel

section TemporalAndSpaceTimeBounds

/-- Symmetric time-cylinder box `[-A, A]^n × (𝕋¹)^n` has finite simplex measure. -/
private lemma orderedSimplexMeasure_box_lt_top (n : ℕ) (A : ℝ) :
    let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
      Set.univ.pi fun _ : Fin n ↦ Icc (-A) A ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    MeasurableSet box ∧ orderedSimplexMeasure n box < ⊤ := by
  intro box
  refine ⟨MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod MeasurableSet.univ, ?_⟩
  have hle : orderedSimplexMeasure n box ≤
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) box :=
    Measure.restrict_apply_le _ _
  refine lt_of_le_of_lt hle ?_
  rw [Measure.pi_pi]
  refine ENNReal.prod_lt_top fun _ _ ↦ ?_
  change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
    (Icc (-A) A ×ˢ univ) < ⊤
  rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- Translation equivariance of `pathNoiseKernel`: shifting the base point $x$ shifts the spatial
argument `sy.2` by $-x$. -/
public lemma pathNoiseKernel_translate (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    pathNoiseKernel ρ ε t x γ sy = pathNoiseKernel ρ ε t 0 γ (sy.1, sy.2 - x) := by
  rw [pathNoiseKernel_apply, pathNoiseKernel_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  refine congrArg (torusPeriodizedKernel 1 ρ ε) (Prod.ext rfl ?_)
  dsimp only; abel

/-- Generic Brownian expectation of a weighted $n$-fold kernel product on $\Delta_n$. -/
public noncomputable def brownianProd (W : (ℕ → C(unitInterval, ℝ)) → ℝ)
    (K : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (n : ℕ) (z : Fin n → ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ om, W om * ∏ j : Fin n, K om (z j) ∂stdWienerInfinitePi

/-- Unfolding identity for `brownianProd`. -/
public lemma brownianProd_apply (W : (ℕ → C(unitInterval, ℝ)) → ℝ)
    (K : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (n : ℕ) (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    brownianProd W K n z = ∫ om, W om * ∏ j : Fin n, K om (z j) ∂stdWienerInfinitePi := by rfl

/-- $L^2(\Delta_n)$ membership of `brownianProd` for bounded measurable weight and bounded
time-supported measurable kernel. -/
public lemma memLp_brownianProd {W : (ℕ → C(unitInterval, ℝ)) → ℝ}
    {K : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ}
    {Mw Ck A : ℝ} (hMw : 0 ≤ Mw) (hA : 0 ≤ A)
    (hW_m : Measurable W) (hW_bd : ∀ om, |W om| ≤ Mw)
    (hK_m : Measurable (Function.uncurry K)) (hK_bd : ∀ om sy, |K om sy| ≤ Ck)
    (hK_supp : ∀ om sy, A < |sy.1| → K om sy = 0) (n : ℕ) :
    MemLp (brownianProd W K n) 2 (orderedSimplexMeasure n) := by
  have hjoint_m : Measurable fun q : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
      (ℕ → C(unitInterval, ℝ)) ↦ W q.2 * ∏ j : Fin n, K q.2 (q.1 j) :=
    (hW_m.comp measurable_snd).mul
      (Finset.measurable_prod _ fun j _ ↦ hK_m.comp
        (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))
  have hbp_m : Measurable (brownianProd W K n) :=
    hjoint_m.stronglyMeasurable.integral_prod_right.measurable
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-(A + 1)) (A + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n (A + 1)
  refine (memLp_two_iff_integrable_sq hbp_m.aestronglyMeasurable).mpr ?_
  have hind : Integrable (box.indicator fun _ ↦ (Mw * Ck ^ n) ^ 2) (orderedSimplexMeasure n) :=
    (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
  refine hind.mono' (hbp_m.pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ box
  · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [brownianProd, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_bd : Integrable (fun om ↦ ‖W om * ∏ j : Fin n, K om (z j)‖) stdWienerInfinitePi :=
      Integrable.of_bound
        ((hW_m.mul (Finset.measurable_prod _ fun j _ ↦
          hK_m.comp (measurable_id.prodMk measurable_const))).norm.aestronglyMeasurable)
        (Mw * Ck ^ n) (.of_forall fun om ↦ by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          have hpr : ∏ j : Fin n, |K om (z j)| ≤ Ck ^ n := by
            calc ∏ j : Fin n, |K om (z j)| ≤ ∏ _j : Fin n, Ck :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hK_bd om (z j)
              _ = Ck ^ n := by simp
          exact mul_le_mul (hW_bd om) hpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw)
    calc ∫ om, ‖W om * ∏ j : Fin n, K om (z j)‖ ∂stdWienerInfinitePi
        ≤ ∫ _om, Mw * Ck ^ n ∂stdWienerInfinitePi :=
          integral_mono hint_bd (integrable_const _) fun om ↦ by
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            have hpr : ∏ j : Fin n, |K om (z j)| ≤ Ck ^ n := by
              calc ∏ j : Fin n, |K om (z j)| ≤ ∏ _j : Fin n, Ck :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hK_bd om (z j)
                _ = Ck ^ n := by simp
            exact mul_le_mul (hW_bd om) hpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw
      _ = Mw * Ck ^ n := by rw [integral_const, probReal_univ, one_smul]
  · rw [Set.indicator_of_notMem hz]
    have hex : ∃ j : Fin n, A < |(z j).1| := by
      dsimp only [box] at hz
      simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
        not_le] at hz
      obtain ⟨j, h1 | h2⟩ := hz
      · exact ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
    obtain ⟨j, hj⟩ := hex
    have h0 : brownianProd W K n z = 0 := by
      rw [brownianProd]
      refine integral_eq_zero_of_ae (.of_forall fun om ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hK_supp om (z j) hj), mul_zero]
    rw [h0, zero_pow (by norm_num), norm_zero]

/-- Two-path covariance identity for `brownianProd`: the $L^2(\Delta_n)$ inner product of two
`brownianProd` kernels equals $(n!)^{-1}$ times the two-path Brownian expectation of
$W_1(B^1) W_2(B^2) \langle K_1(B^1), K_2(B^2) \rangle^n$. -/
public lemma integral_brownianProd_mul_eq
    {W₁ W₂ : (ℕ → C(unitInterval, ℝ)) → ℝ}
    {K₁ K₂ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ}
    {M₁ M₂ C₁ C₂ A : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (hW₁_m : Measurable W₁) (hW₁_bd : ∀ om, |W₁ om| ≤ M₁)
    (hW₂_m : Measurable W₂) (hW₂_bd : ∀ om, |W₂ om| ≤ M₂)
    (hK₁_m : Measurable (Function.uncurry K₁)) (hK₁_bd : ∀ om sy, |K₁ om sy| ≤ C₁)
    (hK₁_supp : ∀ om sy, A < |sy.1| → K₁ om sy = 0)
    (hK₂_m : Measurable (Function.uncurry K₂)) (hK₂_bd : ∀ om sy, |K₂ om sy| ≤ C₂) (n : ℕ) :
    ∫ z, brownianProd W₁ K₁ n z * brownianProd W₂ K₂ n z ∂orderedSimplexMeasure n =
      ((n.factorial : ℝ)⁻¹) * ∫ p,
        W₁ p.1 * W₂ p.2 *
          (∫ sy, K₁ p.1 sy * K₂ p.2 sy ∂torusSpaceTimeMeasure 1) ^ n ∂kpzBM2Measure := by
  have : SigmaFinite (orderedSimplexMeasure n) :=
    inferInstanceAs (SigmaFinite
      ((Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict (orderedSimplex n)))
  let Φ : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun zp ↦
    (W₁ zp.2.1 * ∏ j : Fin n, K₁ zp.2.1 (zp.1 j)) *
      (W₂ zp.2.2 * ∏ j : Fin n, K₂ zp.2.2 (zp.1 j))
  have hΦ_m : Measurable Φ :=
    ((hW₁_m.comp (measurable_fst.comp measurable_snd)).mul
      (Finset.measurable_prod _ fun j _ ↦ hK₁_m.comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_fst)))).mul
    ((hW₂_m.comp (measurable_snd.comp measurable_snd)).mul
      (Finset.measurable_prod _ fun j _ ↦ hK₂_m.comp
        ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_fst))))
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-(A + 1)) (A + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n (A + 1)
  have hΦ_int : Integrable Φ ((orderedSimplexMeasure n).prod kpzBM2Measure) := by
    have hind : Integrable (fun zp : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
          ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
        (box ×ˢ (univ : Set ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))))).indicator
          (fun _ ↦ (M₁ * C₁ ^ n) * (M₂ * C₂ ^ n)) zp)
        ((orderedSimplexMeasure n).prod kpzBM2Measure) := by
      refine (integrable_indicator_iff (hbox_m.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := ?_))
      rw [Measure.prod_prod, measure_univ, mul_one]; exact hbox_fin.ne
    refine hind.mono' hΦ_m.aestronglyMeasurable (.of_forall fun zp ↦ ?_)
    by_cases hmem : zp.1 ∈ box
    · rw [Set.indicator_of_mem (s := box ×ˢ univ) ⟨hmem, mem_univ _⟩]
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hp1 : ∏ j : Fin n, |K₁ zp.2.1 (zp.1 j)| ≤ C₁ ^ n := by
        calc ∏ j : Fin n, |K₁ zp.2.1 (zp.1 j)| ≤ ∏ _j : Fin n, C₁ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hK₁_bd _ _
          _ = C₁ ^ n := by simp
      have hp2 : ∏ j : Fin n, |K₂ zp.2.2 (zp.1 j)| ≤ C₂ ^ n := by
        calc ∏ j : Fin n, |K₂ zp.2.2 (zp.1 j)| ≤ ∏ _j : Fin n, C₂ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hK₂_bd _ _
          _ = C₂ ^ n := by simp
      exact mul_le_mul
        (mul_le_mul (hW₁_bd _) hp1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM₁)
        (mul_le_mul (hW₂_bd _) hp2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM₂)
        (by positivity) (by positivity)
    · rw [Set.indicator_of_notMem (s := box ×ˢ univ) (fun h ↦ hmem h.1)]
      have hex : ∃ j : Fin n, A < |(zp.1 j).1| := by
        dsimp only [box] at hmem
        simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
          not_le] at hmem
        obtain ⟨j, h1 | h2⟩ := hmem
        · exact ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
        · exact ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
      obtain ⟨j, hj⟩ := hex
      dsimp only [Φ]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hK₁_supp zp.2.1 (zp.1 j) hj),
        mul_zero, zero_mul, norm_zero]
  have hlhs : ∫ z, brownianProd W₁ K₁ n z * brownianProd W₂ K₂ n z ∂orderedSimplexMeasure n =
      ∫ z, (∫ p, Φ (z, p) ∂kpzBM2Measure) ∂orderedSimplexMeasure n := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [brownianProd, Φ]
    rw [kpzBM2Measure_def,
      integral_prod_mul (f := fun om ↦ W₁ om * ∏ j : Fin n, K₁ om (z j))
        (g := fun om ↦ W₂ om * ∏ j : Fin n, K₂ om (z j))]
  rw [hlhs, integral_integral_swap hΦ_int, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hpull : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ Φ (z, p)) =
      fun z ↦ (W₁ p.1 * W₂ p.2) * ∏ j : Fin n, (K₁ p.1 (z j) * K₂ p.2 (z j)) :=
    funext fun z ↦ by dsimp only [Φ]; rw [Finset.prod_mul_distrib]; ring
  dsimp only
  rw [hpull, integral_const_mul]
  have h1_int : Integrable (fun sy ↦ K₁ p.1 sy * K₂ p.2 sy) (torusSpaceTimeMeasure 1) := by
    let box1 : Set (ℝ × UnitAddTorus (Fin 1)) := Icc (-(A + 1)) (A + 1) ×ˢ univ
    have hbox1_m : MeasurableSet box1 := measurableSet_Icc.prod MeasurableSet.univ
    have hbox1_fin : torusSpaceTimeMeasure 1 box1 < ⊤ := by
      change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) box1 < ⊤
      rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hind1 : Integrable (box1.indicator fun _ ↦ C₁ * C₂) (torusSpaceTimeMeasure 1) :=
      (integrable_indicator_iff hbox1_m).mpr (integrableOn_const (hs := hbox1_fin.ne))
    refine hind1.mono'
      (((hK₁_m.comp (measurable_const.prodMk measurable_id)).mul
        (hK₂_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (.of_forall fun sy ↦ ?_)
    by_cases hs : sy ∈ box1
    · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK₁_bd _ _) (hK₂_bd _ _) (abs_nonneg _) hC₁
    · rw [Set.indicator_of_notMem hs]
      have hgt : A < |sy.1| := by
        dsimp only [box1] at hs
        simp only [mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hs
        rcases hs with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hK₁_supp p.1 sy hgt, zero_mul, norm_zero]
  rw [integral_orderedSimplex_prod_eq_div_factorial n h1_int, div_eq_inv_mul]; ring

/-- Term 1 (Markov shift) of the temporal chaos increment bound: for $0 \le t_1 \le t_2 \le T$
and $\delta = t_2 - t_1$, the intermediate kernel `brownianProd W_C K₁ n` differs from
`sheApproxChaosKernel ρ ε w₀ n t₁ x` in $L^2(\Delta_n)$ by at most the spatial increment
averaged over the Brownian displacement $\sqrt{2} B_\delta$. -/
public lemma norm_toLp_time_term1_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (x : UnitAddTorus (Fin 1)) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M L₀ C₁_sp C₂_sp R_sp : ℝ} (hM_nn : 0 ≤ M) (hL₀_nn : 0 ≤ L₀)
    (hC₁_sp : 0 ≤ C₁_sp) (hC₂_sp : 0 ≤ C₂_sp) (hR_sp : 0 ≤ R_sp)
    (hsp : ∀ r : ℝ, ∀ n : ℕ,
      let h : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
      ‖(memLp_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ (x + h) n).toLp
          (sheApproxChaosKernel ρ ε w₀ n t₁ (x + h)) -
        (memLp_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ x n).toLp
          (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
        (L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) * R_sp ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ))
    (n : ℕ) :
    let δ : ℝ := t₂ - t₁
    let W_C : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))
    let K₁ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      pathNoiseKernel ρ ε t₁ (torusBM x δ om) (shiftPath δ.toNNReal (gluedWienerPath om)) sy
    ∀ (hgC : MemLp (brownianProd W_C K₁ n) 2 (orderedSimplexMeasure n)),
      ‖hgC.toLp (brownianProd W_C K₁ n) -
        (memLp_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ x n).toLp
          (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ≤
        (2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) * R_sp ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  intro δ W_C K₁ hgC
  have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  let hg1 := memLp_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ x n
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  obtain ⟨E_r, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht₁
  obtain ⟨K_p, hKp_nn, hKp⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht₁
  obtain ⟨R_t, hRt_nn, hRt_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  have hphi_c := continuous_renormFactor hρ.1 ε ht₁
  have hk0_c := continuous_pathNoiseKernel_joint hρ.1 ε t₁ 0
  -- Step 1: Markov identity `brownianProd W_C K₁ n z = ∫ om₁, g₁(X_δ om₁) z`
  have hmarkov : ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
      brownianProd W_C K₁ n z =
        ∫ om₁, sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ om₁) z ∂stdWienerInfinitePi := by
    intro z
    let H : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun q ↦
      let y : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 δ.toNNReal
      w₀ (y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 t₁.toNNReal) *
        renormFactor ρ ε t₁ q.2 *
        ∏ j : Fin n, pathNoiseKernel ρ ε t₁ 0 q.2 ((z j).1, (z j).2 - y)
    have hy_c : Continuous fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
        x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 δ.toNNReal :=
      continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          ((continuous_eval_const δ.toNNReal).comp continuous_fst)))
    have hH_c : Continuous H :=
      ((hw₀.comp (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          ((continuous_eval_const t₁.toNNReal).comp continuous_snd))))).mul
        (hphi_c.comp continuous_snd)).mul
      (continuous_finsetProd _ fun j _ ↦ hk0_c.comp
        (continuous_snd.prodMk (continuous_const.prodMk (continuous_const.sub hy_c))))
    have hH_bd : ∀ q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), ‖H q‖ ≤ max 0 Mw * E_r * K_p ^ n := fun q ↦ by
      dsimp only [H]
      let y : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 δ.toNNReal
      have hp : 0 < renormFactor ρ ε t₁ q.2 := by rw [renormFactor_apply]; exact Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
      have hpr : ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ 0 q.2 ((z j).1, (z j).2 - y)| ≤ K_p ^ n := by
        calc ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ 0 q.2 ((z j).1, (z j).2 - y)|
            ≤ ∏ _j : Fin n, K_p :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hKp 0 q.2 _
          _ = K_p ^ n := by simp
      exact mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans
        (le_max_right 0 Mw)) (hEr q.2) hp.le (le_max_left 0 Mw)) hpr
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have hH_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        H (truncPath δ.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      Integrable.of_bound
        (hH_c.measurable.comp (((measurable_truncPath δ.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
        (max 0 Mw * E_r * K_p ^ n) (.of_forall fun _ ↦ hH_bd _)
    have hpt1 : ∀ om : ℕ → C(unitInterval, ℝ),
        W_C om * ∏ j : Fin n, K₁ om (z j) =
          H (truncPath δ.toNNReal (gluedWienerPath om),
            shiftPath δ.toNNReal (gluedWienerPath om)) := fun om ↦ by
      dsimp only [W_C, K₁, H]
      have hy_eq : x + torusQuotient 1 (fun _ ↦ Real.sqrt 2 *
          truncPath δ.toNNReal (gluedWienerPath om) δ.toNNReal) = torusBM x δ om := by
        rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
      have hbm2 : torusBM x t₂ om =
          torusBM x δ om + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * shiftPath δ.toNNReal (gluedWienerPath om) t₁.toNNReal := by
        rw [torusBM_apply, torusBM_apply, shiftPath_apply]
        have hnn : δ.toNNReal + t₁.toNNReal = t₂.toNNReal := by
          ext; simp [max_eq_left hδ, max_eq_left ht₁, max_eq_left (ht₁.trans ht₁₂), δ]
        rw [hnn, gluedWienerPath_apply, gluedWienerPath_apply, add_assoc]
        congr 1; ext i; simp only [torusQuotient_apply, Pi.add_apply]
        have hring : Real.sqrt 2 * gluedWienerProcess t₂.toNNReal om =
            Real.sqrt 2 * gluedWienerProcess δ.toNNReal om +
              Real.sqrt 2 * (gluedWienerProcess t₂.toNNReal om -
                gluedWienerProcess δ.toNNReal om) := by ring
        rw [hring, QuotientAddGroup.mk_add]
      rw [hy_eq, hbm2]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact pathNoiseKernel_translate ρ ε t₁ (torusBM x δ om) _ (z j)
    rw [brownianProd, integral_congr_ae (.of_forall hpt1),
      integral_truncPath_shiftPath δ.toNNReal hH_c.measurable hH_int]
    refine integral_congr_ae (.of_forall fun om₁ ↦ ?_)
    dsimp only
    rw [sheApproxChaosKernel_apply]
    refine integral_congr_ae (.of_forall fun om₂ ↦ ?_)
    dsimp only [H]
    have hy_eq : x + torusQuotient 1 (fun _ ↦ Real.sqrt 2 *
        truncPath δ.toNNReal (gluedWienerPath om₁) δ.toNNReal) = torusBM x δ om₁ := by
      rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
    have hbm1 : torusBM (torusBM x δ om₁) t₁ om₂ =
        torusBM x δ om₁ + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * gluedWienerPath om₂ t₁.toNNReal := by
      rw [torusBM_apply, gluedWienerPath_apply]
    rw [hy_eq, hbm1]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (pathNoiseKernel_translate ρ ε t₁ (torusBM x δ om₁) _ (z j)).symm
  -- Step 2: joint integrability of `(z, om₁) ↦ (g₁(X_δ om₁) z - g₁(x) z) ^ 2`
  let D : (Fin n → ℝ × UnitAddTorus (Fin 1)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ p.2) p.1 -
      sheApproxChaosKernel ρ ε w₀ n t₁ x p.1
  have hD_m : Measurable D := by
    have hshift_m : Measurable fun p : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
        (ℕ → C(unitInterval, ℝ)) ↦ sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ p.2) p.1 := by
      let J : ((Fin n → ℝ × UnitAddTorus (Fin 1)) × (ℕ → C(unitInterval, ℝ))) ×
          (ℕ → C(unitInterval, ℝ)) → ℝ := fun q ↦
        w₀ (torusBM x δ q.1.2 + torusBM 0 t₁ q.2) *
          renormFactor ρ ε t₁ (gluedWienerPath q.2) *
          ∏ j : Fin n, pathNoiseKernel ρ ε t₁ 0 (gluedWienerPath q.2)
            ((q.1.1 j).1, (q.1.1 j).2 - torusBM x δ q.1.2)
      have hJ_m : Measurable J :=
        ((hw₀.measurable.comp
          (((measurable_torusBM x δ).comp (measurable_snd.comp measurable_fst)).add
            ((measurable_torusBM 0 t₁).comp measurable_snd))).mul
          (hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_snd))).mul
        (Finset.measurable_prod _ fun j _ ↦ hk0_c.measurable.comp
          ((measurable_gluedWienerPath.comp measurable_snd).prodMk
            ((measurable_fst.comp ((measurable_pi_apply j).comp
              (measurable_fst.comp measurable_fst))).prodMk
              ((measurable_snd.comp ((measurable_pi_apply j).comp
                (measurable_fst.comp measurable_fst))).sub
                ((measurable_torusBM x δ).comp (measurable_snd.comp measurable_fst))))))
      have heq : (fun p : (Fin n → ℝ × UnitAddTorus (Fin 1)) × (ℕ → C(unitInterval, ℝ)) ↦
          sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ p.2) p.1) =
          fun p ↦ ∫ om₂, J (p, om₂) ∂stdWienerInfinitePi := funext fun p ↦ by
        rw [sheApproxChaosKernel_apply]
        refine integral_congr_ae (.of_forall fun om₂ ↦ ?_)
        dsimp only [J]
        have hbm : torusBM (torusBM x δ p.2) t₁ om₂ = torusBM x δ p.2 + torusBM 0 t₁ om₂ := by
          rw [torusBM_apply (torusBM x δ p.2), torusBM_apply 0, zero_add]
        rw [hbm]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact pathNoiseKernel_translate ρ ε t₁ (torusBM x δ p.2) _ (p.1 j)
      rw [heq]; exact hJ_m.stronglyMeasurable.integral_prod_right.measurable
    exact hshift_m.sub
      ((continuous_and_support_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ x n).1.measurable.comp
        measurable_fst)
  let A_b : ℝ := t₁ + R_t + 1
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-(A_b + 1)) (A_b + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n (A_b + 1)
  have hzero_out : ∀ (y : UnitAddTorus (Fin 1)) (z : Fin n → ℝ × UnitAddTorus (Fin 1)),
      z ∉ box → sheApproxChaosKernel ρ ε w₀ n t₁ y z = 0 := fun y z hz ↦ by
    have hex : ∃ j : Fin n, A_b < |(z j).1| := by
      dsimp only [box] at hz
      simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
        not_le] at hz
      obtain ⟨j, h1 | h2⟩ := hz
      · exact ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
    obtain ⟨j, hj⟩ := hex
    rw [sheApproxChaosKernel_apply]
    refine integral_eq_zero_of_ae (.of_forall fun om₂ ↦ ?_)
    have hkj : pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j) = 0 := by
      rw [pathNoiseKernel_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub (z j).1 (t₁ - u)
      have htu : |t₁ - u| ≤ t₁ := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm (z j).1 (t₁ - u)] at htri
      dsimp only [A_b] at hj; linarith
    dsimp only [Pi.zero_apply]; rw [Finset.prod_eq_zero (Finset.mem_univ j) hkj, mul_zero]
  have hval_bd : ∀ (y : UnitAddTorus (Fin 1)) (z : Fin n → ℝ × UnitAddTorus (Fin 1)),
      |sheApproxChaosKernel ρ ε w₀ n t₁ y z| ≤ max 0 Mw * E_r * K_p ^ n := fun y z ↦ by
    rw [sheApproxChaosKernel_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : Integrable (fun om₂ ↦ ‖w₀ (torusBM y t₁ om₂) *
        renormFactor ρ ε t₁ (gluedWienerPath om₂) *
        ∏ j : Fin n, pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)‖)
        stdWienerInfinitePi :=
      Integrable.of_bound
        ((((hw₀.measurable.comp (measurable_torusBM y t₁)).mul
          (hphi_c.measurable.comp measurable_gluedWienerPath)).mul
          (Finset.measurable_prod _ fun j _ ↦
            (continuous_pathNoiseKernel_joint hρ.1 ε t₁ y).measurable.comp
              (measurable_gluedWienerPath.prodMk measurable_const))).norm.aestronglyMeasurable)
        (max 0 Mw * E_r * K_p ^ n) (.of_forall fun om₂ ↦ by
          have hp : 0 < renormFactor ρ ε t₁ (gluedWienerPath om₂) := by
            rw [renormFactor_apply]; exact Real.exp_pos _
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
          have hpr : ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)| ≤
              K_p ^ n := by
            calc ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)|
                ≤ ∏ _j : Fin n, K_p :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hKp y _ (z j)
              _ = K_p ^ n := by simp
          exact mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans
            (le_max_right 0 Mw)) (hEr _) hp.le (le_max_left 0 Mw)) hpr
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
    calc ∫ om₂, ‖w₀ (torusBM y t₁ om₂) * renormFactor ρ ε t₁ (gluedWienerPath om₂) *
            ∏ j : Fin n, pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)‖
            ∂stdWienerInfinitePi
        ≤ ∫ _om₂, max 0 Mw * E_r * K_p ^ n ∂stdWienerInfinitePi :=
          integral_mono hint (integrable_const _) fun om₂ ↦ by
            have hp : 0 < renormFactor ρ ε t₁ (gluedWienerPath om₂) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
            have hpr : ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)| ≤
                K_p ^ n := by
              calc ∏ j : Fin n, |pathNoiseKernel ρ ε t₁ y (gluedWienerPath om₂) (z j)|
                  ≤ ∏ _j : Fin n, K_p :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hKp y _ (z j)
                _ = K_p ^ n := by simp
            exact mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans
              (le_max_right 0 Mw)) (hEr _) hp.le (le_max_left 0 Mw)) hpr
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = max 0 Mw * E_r * K_p ^ n := by rw [integral_const, probReal_univ, one_smul]
  have hD2_int : Integrable (fun p ↦ D p ^ 2)
      ((orderedSimplexMeasure n).prod stdWienerInfinitePi) := by
    have hind : Integrable (fun p : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
          (ℕ → C(unitInterval, ℝ)) ↦
        (box ×ˢ (univ : Set (ℕ → C(unitInterval, ℝ)))).indicator
          (fun _ ↦ (2 * (max 0 Mw * E_r * K_p ^ n)) ^ 2) p)
        ((orderedSimplexMeasure n).prod stdWienerInfinitePi) := by
      refine (integrable_indicator_iff (hbox_m.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := ?_))
      rw [Measure.prod_prod, measure_univ, mul_one]; exact hbox_fin.ne
    refine hind.mono' (hD_m.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    by_cases hz : p.1 ∈ box
    · rw [Set.indicator_of_mem (s := box ×ˢ univ) ⟨hz, mem_univ _⟩,
        Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |D p| ≤ |sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ p.2) p.1| +
              |sheApproxChaosKernel ρ ε w₀ n t₁ x p.1| := abs_sub _ _
        _ ≤ max 0 Mw * E_r * K_p ^ n + max 0 Mw * E_r * K_p ^ n :=
            add_le_add (hval_bd _ _) (hval_bd _ _)
        _ = 2 * (max 0 Mw * E_r * K_p ^ n) := by ring
    · rw [Set.indicator_of_notMem (s := box ×ˢ univ) (fun h ↦ hz h.1)]
      dsimp only [D]; rw [hzero_out _ _ hz, hzero_out _ _ hz, sub_self, zero_pow (by norm_num),
        norm_zero]
  -- Step 3: Jensen on `om₁`, Fubini swap, spatial bound, and Brownian moments
  have : SigmaFinite (orderedSimplexMeasure n) :=
    inferInstanceAs (SigmaFinite
      ((Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict (orderedSimplex n)))
  have hjensen : ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
      (brownianProd W_C K₁ n z - sheApproxChaosKernel ρ ε w₀ n t₁ x z) ^ 2 ≤
        ∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi := fun z ↦ by
    have hdiff_eq : brownianProd W_C K₁ n z - sheApproxChaosKernel ρ ε w₀ n t₁ x z =
        ∫ om₁, D (z, om₁) ∂stdWienerInfinitePi := by
      rw [hmarkov z]
      have hsm1 : Measurable (fun om₁ ↦ sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ om₁) z) := by
        have heq : (fun om₁ ↦ sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ om₁) z) =
            fun om₁ ↦ D (z, om₁) + sheApproxChaosKernel ρ ε w₀ n t₁ x z :=
          funext fun _ ↦ by dsimp only [D]; ring
        rw [heq]; exact (hD_m.comp (measurable_const.prodMk measurable_id)).add measurable_const
      have hint1 : Integrable (fun om₁ ↦ sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ om₁) z)
          stdWienerInfinitePi :=
        Integrable.of_bound hsm1.aestronglyMeasurable (max 0 Mw * E_r * K_p ^ n)
          (.of_forall fun om₁ ↦ by rw [Real.norm_eq_abs]; exact hval_bd _ _)
      dsimp only [D]
      rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hdiff_eq]
    have hD_lp : MemLp (fun om₁ ↦ |D (z, om₁)|) 2 stdWienerInfinitePi :=
      MemLp.of_bound (continuous_abs.measurable.comp
        (hD_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (2 * (max 0 Mw * E_r * K_p ^ n)) (.of_forall fun om₁ ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          calc |D (z, om₁)| ≤ |sheApproxChaosKernel ρ ε w₀ n t₁ (torusBM x δ om₁) z| +
                |sheApproxChaosKernel ρ ε w₀ n t₁ x z| := abs_sub _ _
            _ ≤ max 0 Mw * E_r * K_p ^ n + max 0 Mw * E_r * K_p ^ n :=
                add_le_add (hval_bd _ _) (hval_bd _ _)
            _ = 2 * (max 0 Mw * E_r * K_p ^ n) := by ring)
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun om₁ ↦ abs_nonneg (D (z, om₁)))
      (fun _ ↦ zero_le_one) hD_lp (memLp_const 1)
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one]
      at hcs
    have habs : |∫ om₁, D (z, om₁) ∂stdWienerInfinitePi| ≤
        Real.sqrt (∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi) := by
      calc |∫ om₁, D (z, om₁) ∂stdWienerInfinitePi|
          ≤ ∫ om₁, |D (z, om₁)| ∂stdWienerInfinitePi := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun om₁ ↦ D (z, om₁))
        _ ≤ Real.sqrt (∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi) := hcs
    calc (∫ om₁, D (z, om₁) ∂stdWienerInfinitePi) ^ 2
        = |∫ om₁, D (z, om₁) ∂stdWienerInfinitePi| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_le : ‖hgC.toLp (brownianProd W_C K₁ n) - hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ^
      2 ≤ ((2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) * R_sp ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← MemLp.toLp_sub hgC hg1, norm_sq_toLp_eq_integral_sq (hgC.sub hg1)]
    have hlhs_int : Integrable (fun z ↦ (brownianProd W_C K₁ n z -
        sheApproxChaosKernel ρ ε w₀ n t₁ x z) ^ 2) (orderedSimplexMeasure n) :=
      (memLp_two_iff_integrable_sq (hgC.sub hg1).aestronglyMeasurable).mp (hgC.sub hg1)
    have hswap : ∫ z, (brownianProd W_C K₁ n z - sheApproxChaosKernel ρ ε w₀ n t₁ x z) ^ 2
          ∂orderedSimplexMeasure n ≤
        ∫ om₁, (∫ z, D (z, om₁) ^ 2 ∂orderedSimplexMeasure n) ∂stdWienerInfinitePi := by
      calc ∫ z, (brownianProd W_C K₁ n z - sheApproxChaosKernel ρ ε w₀ n t₁ x z) ^ 2
              ∂orderedSimplexMeasure n
          ≤ ∫ z, (∫ om₁, D (z, om₁) ^ 2 ∂stdWienerInfinitePi) ∂orderedSimplexMeasure n :=
            integral_mono hlhs_int hD2_int.integral_prod_left hjensen
        _ = ∫ om₁, (∫ z, D (z, om₁) ^ 2 ∂orderedSimplexMeasure n) ∂stdWienerInfinitePi :=
            integral_integral_swap hD2_int
    let S : ℝ := R_sp ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)
    have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
    obtain ⟨hX2_i, hX2_eq, hXq_i, hXq_le⟩ := integral_gluedWienerProcess_rpow_quarter_le hδ
    have hinner : ∀ om₁ : ℕ → C(unitInterval, ℝ),
        ∫ z, D (z, om₁) ^ 2 ∂orderedSimplexMeasure n ≤
          (2 * (L₀ * C₁_sp) ^ 2 * (Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁) ^ 2 +
            2 * (M * C₂_sp) ^ 2 * |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁| ^ (1 / 4 : ℝ)) *
            S ^ 2 := fun om₁ ↦ by
      let r : ℝ := Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁
      have hbm : torusBM x δ om₁ = x + torusQuotient 1 fun _ ↦ r := by
        rw [torusBM_apply]
      let hsh := memLp_sheApproxChaosKernel hρ.1 ε ht₁ hw₀ (x + torusQuotient 1 fun _ ↦ r) n
      have heq_norm : ∫ z, D (z, om₁) ^ 2 ∂orderedSimplexMeasure n =
          ‖hsh.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ (x + torusQuotient 1 fun _ ↦ r)) -
            hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)‖ ^ 2 := by
        rw [← MemLp.toLp_sub hsh hg1, norm_sq_toLp_eq_integral_sq (hsh.sub hg1)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [D, Pi.sub_apply]; rw [hbm]
      rw [heq_norm]
      have hb := hsp r n
      have hsq1 : (L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2 ≤
          2 * (L₀ * C₁_sp) ^ 2 * r ^ 2 + 2 * (M * C₂_sp) ^ 2 * |r| ^ (1 / 4 : ℝ) := by
        have h1 : (L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2 ≤
            2 * (L₀ * C₁_sp * |r|) ^ 2 + 2 * (M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (L₀ * C₁_sp * |r| - M * C₂_sp * |r| ^ (1 / 8 : ℝ))]
        have hq : (|r| ^ (1 / 8 : ℝ)) ^ 2 = |r| ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (_ ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
        calc (L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2
            ≤ 2 * (L₀ * C₁_sp * |r|) ^ 2 + 2 * (M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2 := h1
          _ = 2 * (L₀ * C₁_sp) ^ 2 * r ^ 2 + 2 * (M * C₂_sp) ^ 2 * |r| ^ (1 / 4 : ℝ) := by
              rw [mul_pow (L₀ * C₁_sp), mul_pow (M * C₂_sp), sq_abs, hq]; ring
      calc ‖hsh.toLp _ - hg1.toLp _‖ ^ 2
          ≤ ((L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) * S) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by simpa only [S, mul_div_assoc] using hb) 2
        _ = (L₀ * C₁_sp * |r| + M * C₂_sp * |r| ^ (1 / 8 : ℝ)) ^ 2 * S ^ 2 := mul_pow _ _ 2
        _ ≤ (2 * (L₀ * C₁_sp) ^ 2 * r ^ 2 + 2 * (M * C₂_sp) ^ 2 * |r| ^ (1 / 4 : ℝ)) * S ^ 2 :=
            mul_le_mul_of_nonneg_right hsq1 (sq_nonneg S)
    have hupper_int : Integrable (fun om₁ ↦
        (2 * (L₀ * C₁_sp) ^ 2 * (Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁) ^ 2 +
          2 * (M * C₂_sp) ^ 2 * |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁| ^ (1 / 4 : ℝ)) *
          S ^ 2) stdWienerInfinitePi :=
      ((hX2_i.const_mul _).add (hXq_i.const_mul _)).mul_const (S ^ 2)
    refine hswap.trans ((integral_mono hD2_int.integral_prod_right hupper_int hinner).trans ?_)
    rw [integral_mul_const, integral_add (hX2_i.const_mul _) (hXq_i.const_mul _),
      integral_const_mul, integral_const_mul, hX2_eq]
    have h28 : (2 * δ) ^ (1 / 8 : ℝ) ≤ 2 * δ ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hδ]
      have h2le : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hδ _)
    have hq_bd : ∫ om₁, |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁| ^ (1 / 4 : ℝ)
        ∂stdWienerInfinitePi ≤ 2 * δ ^ (1 / 8 : ℝ) := hXq_le.trans h28
    have hcomb : (2 * (L₀ * C₁_sp) ^ 2 * (2 * δ) +
        2 * (M * C₂_sp) ^ 2 * (2 * δ ^ (1 / 8 : ℝ))) ≤
        (2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) ^ 2 := by
      have hd1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
      have hd2 : (δ ^ (1 / 16 : ℝ)) ^ 2 = δ ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast (_ ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hδ]; norm_num
      have hcross : 0 ≤ 2 * (2 * L₀ * C₁_sp * Real.sqrt δ) *
          (2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) := by positivity
      nlinarith [hd1, hd2, hcross]
    have hstep : (2 * (L₀ * C₁_sp) ^ 2 * (2 * δ) +
        2 * (M * C₂_sp) ^ 2 *
          ∫ om₁, |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁| ^ (1 / 4 : ℝ)
            ∂stdWienerInfinitePi) * S ^ 2 ≤
        (2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) ^ 2 * S ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
      have hq_mul : 2 * (M * C₂_sp) ^ 2 *
          ∫ om₁, |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om₁| ^ (1 / 4 : ℝ)
            ∂stdWienerInfinitePi ≤ 2 * (M * C₂_sp) ^ 2 * (2 * δ ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_bd (by positivity)
      linarith [hcomb]
    refine hstep.trans_eq ?_
    dsimp only [S]; rw [← mul_pow, mul_div_assoc]
  have hrhs_nn : 0 ≤ (2 * L₀ * C₁_sp * Real.sqrt δ + 2 * M * C₂_sp * δ ^ (1 / 16 : ℝ)) * R_sp ^ n /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
  nlinarith [norm_nonneg (hgC.toLp (brownianProd W_C K₁ n) -
    hg1.toLp (sheApproxChaosKernel ρ ε w₀ n t₁ x)), hsq_le, hrhs_nn]

/-- Term 2 (renormalization shift) of the temporal chaos increment bound: bounds
`‖brownianProd W_B K₁ n - brownianProd W_C K₁ n‖` in $L^2(\Delta_n)$ using
`exists_renormFactor_shift_sq_le` and `integral_abs_shiftedPairCov_pow_le`. -/
public lemma norm_toLp_time_term2_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T ε t₁ t₂ : ℝ} (hT : 0 ≤ T)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (x : UnitAddTorus (Fin 1)) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M C_sh : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M) (hC_sh : 0 ≤ C_sh)
    (hshift_int : Integrable (fun om ↦
      (renormFactor ρ ε t₂ (gluedWienerPath om) -
        renormFactor ρ ε t₁ (shiftPath (t₂ - t₁).toNNReal (gluedWienerPath om))) ^ 2)
      stdWienerInfinitePi)
    (hshift_bd : ∫ om, (renormFactor ρ ε t₂ (gluedWienerPath om) -
        renormFactor ρ ε t₁ (shiftPath (t₂ - t₁).toNNReal (gluedWienerPath om))) ^ 2
        ∂stdWienerInfinitePi ≤ C_sh * (t₂ - t₁))
    (n : ℕ) :
    let δ : ℝ := t₂ - t₁
    let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
    let R₀ : ℝ := 4 * (Real.sqrt T + 1) * L * Real.sqrt T
    let W_B : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₂ (gluedWienerPath om)
    let W_C : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t₂ om) * renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))
    let K₁ : (ℕ → C(unitInterval, ℝ)) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om sy ↦
      pathNoiseKernel ρ ε t₁ (torusBM x δ om) (shiftPath δ.toNNReal (gluedWienerPath om)) sy
    ∀ (hgB : MemLp (brownianProd W_B K₁ n) 2 (orderedSimplexMeasure n))
      (hgC : MemLp (brownianProd W_C K₁ n) 2 (orderedSimplexMeasure n)),
      ‖hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)‖ ≤
        M * Real.sqrt C_sh * Real.sqrt δ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  intro δ L R₀ W_B W_C K₁ hgB hgC
  have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have ht₁T : t₁ ≤ T := ht₁₂.trans ht₂T
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀, L]; positivity
  obtain ⟨E₁, hE₁_nn, hE₁⟩ := exists_bound_renormFactor hρ.1 ε ht₁
  obtain ⟨E₂, hE₂_nn, hE₂⟩ := exists_bound_renormFactor hρ.1 ε ht₂
  obtain ⟨K_p, hKp_nn, hKp⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht₁
  obtain ⟨R_t, hRt_nn, hRt_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  let W_d : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦ W_B om - W_C om
  have hW_B_m : Measurable W_B :=
    (hw₀.measurable.comp (measurable_torusBM x t₂)).mul
      ((continuous_renormFactor hρ.1 ε ht₂).measurable.comp measurable_gluedWienerPath)
  have hW_C_m : Measurable W_C :=
    (hw₀.measurable.comp (measurable_torusBM x t₂)).mul
      ((continuous_renormFactor hρ.1 ε ht₁).measurable.comp
        ((measurable_shiftPath δ.toNNReal).comp measurable_gluedWienerPath))
  have hWd_m : Measurable W_d := hW_B_m.sub hW_C_m
  have hWd_bd : ∀ om, |W_d om| ≤ M * (E₂ + E₁) := fun om ↦ by
    dsimp only [W_d, W_B, W_C]
    have hp1 : 0 < renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om)) := by
      rw [renormFactor_apply]; exact Real.exp_pos _
    have hp2 : 0 < renormFactor ρ ε t₂ (gluedWienerPath om) := by
      rw [renormFactor_apply]; exact Real.exp_pos _
    calc |w₀ (torusBM x t₂ om) * renormFactor ρ ε t₂ (gluedWienerPath om) -
            w₀ (torusBM x t₂ om) * renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))|
        ≤ |w₀ (torusBM x t₂ om) * renormFactor ρ ε t₂ (gluedWienerPath om)| +
          |w₀ (torusBM x t₂ om) *
            renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))| := abs_sub _ _
      _ = |w₀ (torusBM x t₂ om)| * renormFactor ρ ε t₂ (gluedWienerPath om) +
          |w₀ (torusBM x t₂ om)| *
            renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om)) := by
            rw [abs_mul, abs_mul, abs_of_pos hp2, abs_of_pos hp1]
      _ ≤ M * E₂ + M * E₁ := add_le_add
            (mul_le_mul (hM _) (hE₂ _) hp2.le hM_nn) (mul_le_mul (hM _) (hE₁ _) hp1.le hM_nn)
      _ = M * (E₂ + E₁) := by ring
  have hK₁_m : Measurable (Function.uncurry K₁) := by
    have heq : Function.uncurry K₁ = fun q : (ℕ → C(unitInterval, ℝ)) ×
        (ℝ × UnitAddTorus (Fin 1)) ↦
        pathNoiseKernel ρ ε t₁ 0 (shiftPath δ.toNNReal (gluedWienerPath q.1))
          (q.2.1, q.2.2 - torusBM x δ q.1) :=
      funext fun q ↦ pathNoiseKernel_translate ρ ε t₁ (torusBM x δ q.1) _ q.2
    rw [heq]
    exact (continuous_pathNoiseKernel_joint hρ.1 ε t₁ 0).measurable.comp
      (((measurable_shiftPath δ.toNNReal).comp
        (measurable_gluedWienerPath.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).sub
            ((measurable_torusBM x δ).comp measurable_fst))))
  have hK₁_bd : ∀ om sy, |K₁ om sy| ≤ K_p := fun om sy ↦ hKp (torusBM x δ om) _ sy
  have hK₁_supp : ∀ om sy, t₁ + R_t + 1 < |sy.1| → K₁ om sy = 0 := fun om sy hgt ↦ by
    dsimp only [K₁]; rw [pathNoiseKernel_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
    have htri := abs_sub_abs_le_abs_sub sy.1 (t₁ - u)
    have htu : |t₁ - u| ≤ t₁ := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    rw [abs_sub_comm sy.1 (t₁ - u)] at htri; linarith
  have hdiff_pt : ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
      brownianProd W_B K₁ n z - brownianProd W_C K₁ n z = brownianProd W_d K₁ n z := fun z ↦ by
    have hint_W : ∀ (W : (ℕ → C(unitInterval, ℝ)) → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable W →
        (∀ om, |W om| ≤ Mw) → Integrable (fun om ↦ W om * ∏ j : Fin n, K₁ om (z j))
          stdWienerInfinitePi := fun W Mw hMw hWm hWb ↦
      Integrable.of_bound
        ((hWm.mul (Finset.measurable_prod _ fun j _ ↦
          hK₁_m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
        (Mw * K_p ^ n) (.of_forall fun om ↦ by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          have hpr : ∏ j : Fin n, |K₁ om (z j)| ≤ K_p ^ n := by
            calc ∏ j : Fin n, |K₁ om (z j)| ≤ ∏ _j : Fin n, K_p :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hK₁_bd om (z j)
              _ = K_p ^ n := by simp
          exact mul_le_mul (hWb om) hpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw)
    dsimp only [brownianProd]
    rw [← integral_sub (hint_W W_B (M * E₂) (by positivity) hW_B_m fun om ↦ by
        dsimp only [W_B]
        have hp : 0 < renormFactor ρ ε t₂ (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [abs_mul, abs_of_pos hp]
        exact mul_le_mul (hM _) (hE₂ _) hp.le hM_nn)
      (hint_W W_C (M * E₁) (by positivity) hW_C_m fun om ↦ by
        dsimp only [W_C]
        have hp : 0 < renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om)) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [abs_mul, abs_of_pos hp]
        exact mul_le_mul (hM _) (hE₁ _) hp.le hM_nn)]
    refine integral_congr_ae (.of_forall fun om ↦ ?_); dsimp only [W_d]; ring
  have hsq : ‖hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)‖ ^ 2 =
      ((n.factorial : ℝ)⁻¹) * ∫ p, W_d p.1 * W_d p.2 *
        pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2)) ^ n ∂kpzBM2Measure := by
    rw [← MemLp.toLp_sub hgB hgC, norm_sq_toLp_eq_integral_sq (hgB.sub hgC)]
    have hsq_eq : (fun z ↦ (brownianProd W_B K₁ n z - brownianProd W_C K₁ n z) ^ 2) =
        fun z ↦ brownianProd W_d K₁ n z * brownianProd W_d K₁ n z :=
      funext fun z ↦ by rw [hdiff_pt z, sq]
    dsimp only [Pi.sub_apply]
    rw [hsq_eq, integral_brownianProd_mul_eq (by positivity) (by positivity) hKp_nn
      (by positivity) hWd_m hWd_bd hWd_m hWd_bd hK₁_m hK₁_bd hK₁_supp hK₁_m hK₁_bd n]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; congr 2
    exact integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht₁
      (torusBM x δ p.1) (torusBM x δ p.2) _ _
  let A : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    |renormFactor ρ ε t₂ (gluedWienerPath p.1) -
        renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.1))| *
      |renormFactor ρ ε t₂ (gluedWienerPath p.2) -
        renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.2))|
  let B : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
      (shiftPath δ.toNNReal (gluedWienerPath p.1))
      (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ n
  have hA_m : Measurable A := by
    have hd_m : Measurable fun om : ℕ → C(unitInterval, ℝ) ↦
        |renormFactor ρ ε t₂ (gluedWienerPath om) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))| :=
      continuous_abs.measurable.comp
        (((continuous_renormFactor hρ.1 ε ht₂).measurable.comp measurable_gluedWienerPath).sub
          ((continuous_renormFactor hρ.1 ε ht₁).measurable.comp
            ((measurable_shiftPath δ.toNNReal).comp measurable_gluedWienerPath)))
    exact (hd_m.comp measurable_fst).mul (hd_m.comp measurable_snd)
  obtain ⟨hB2_int, hB2_mom⟩ := integral_abs_shiftedPairCov_pow_le hρ.1 hε.1 ht₁ ht₁T x (2 * n)
  have hB2_eq : (fun p ↦ B p ^ 2) = fun p ↦
      |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ (2 * n) :=
    funext fun p ↦ by dsimp only [B]; rw [← pow_mul, mul_comm]
  have hA2_int : Integrable (fun p ↦ A p ^ 2) kpzBM2Measure := by
    have heq : (fun p ↦ A p ^ 2) = fun p ↦
        (renormFactor ρ ε t₂ (gluedWienerPath p.1) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.1))) ^ 2 *
        (renormFactor ρ ε t₂ (gluedWienerPath p.2) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.2))) ^ 2 :=
      funext fun p ↦ by dsimp only [A]; rw [mul_pow, sq_abs, sq_abs]
    rw [heq, kpzBM2Measure_def]; exact hshift_int.mul_prod hshift_int
  have hA2_bd : ∫ p, A p ^ 2 ∂kpzBM2Measure ≤ (C_sh * δ) ^ 2 := by
    have heq : (fun p ↦ A p ^ 2) = fun p ↦
        (renormFactor ρ ε t₂ (gluedWienerPath p.1) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.1))) ^ 2 *
        (renormFactor ρ ε t₂ (gluedWienerPath p.2) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.2))) ^ 2 :=
      funext fun p ↦ by dsimp only [A]; rw [mul_pow, sq_abs, sq_abs]
    rw [heq, kpzBM2Measure_def,
      integral_prod_mul
        (f := fun om ↦ (renormFactor ρ ε t₂ (gluedWienerPath om) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))) ^ 2)
        (g := fun om ↦ (renormFactor ρ ε t₂ (gluedWienerPath om) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))) ^ 2)]
    have hnn : 0 ≤ ∫ om, (renormFactor ρ ε t₂ (gluedWienerPath om) -
        renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))) ^ 2
        ∂stdWienerInfinitePi := integral_nonneg fun _ ↦ sq_nonneg _
    rw [sq]; exact mul_le_mul hshift_bd hshift_bd hnn (by positivity)
  have hpc_m : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2)) := by
    have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2))) =
        fun p ↦ ∫ sy, K₁ p.1 sy * K₁ p.2 sy ∂torusSpaceTimeMeasure 1 :=
      funext fun p ↦ (integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht₁ _ _ _ _).symm
    rw [heq]
    exact ((hK₁_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hK₁_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      |>.stronglyMeasurable.integral_prod_right.measurable
  have hB_m : Measurable B := (continuous_abs.measurable.comp hpc_m).pow_const n
  have hA_lp : MemLp A 2 kpzBM2Measure :=
    (memLp_two_iff_integrable_sq hA_m.aestronglyMeasurable).mpr hA2_int
  have hB_lp : MemLp B 2 kpzBM2Measure :=
    (memLp_two_iff_integrable_sq hB_m.aestronglyMeasurable).mpr (by rwa [hB2_eq])
  have hAB_int : Integrable (fun p ↦ A p * B p) kpzBM2Measure := hA_lp.integrable_mul hB_lp
  have hpt_abs : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      |W_d p.1 * W_d p.2 * pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2)) ^ n| ≤ M ^ 2 * (A p * B p) := fun p ↦ by
    have hfac1 : W_d p.1 = w₀ (torusBM x t₂ p.1) *
        (renormFactor ρ ε t₂ (gluedWienerPath p.1) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.1))) := by
      dsimp only [W_d, W_B, W_C]; ring
    have hfac2 : W_d p.2 = w₀ (torusBM x t₂ p.2) *
        (renormFactor ρ ε t₂ (gluedWienerPath p.2) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.2))) := by
      dsimp only [W_d, W_B, W_C]; ring
    rw [hfac1, hfac2, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
    have hw : |w₀ (torusBM x t₂ p.1)| * |w₀ (torusBM x t₂ p.2)| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM_nn
    have hre : |w₀ (torusBM x t₂ p.1)| * |renormFactor ρ ε t₂ (gluedWienerPath p.1) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.1))| *
        (|w₀ (torusBM x t₂ p.2)| * |renormFactor ρ ε t₂ (gluedWienerPath p.2) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath p.2))|) *
        |pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2))| ^ n =
        (|w₀ (torusBM x t₂ p.1)| * |w₀ (torusBM x t₂ p.2)|) * (A p * B p) := by
      dsimp only [A, B]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (pow_nonneg (abs_nonneg _) n))
  have hlhs_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      W_d p.1 * W_d p.2 * pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
        (shiftPath δ.toNNReal (gluedWienerPath p.1))
        (shiftPath δ.toNNReal (gluedWienerPath p.2)) ^ n) kpzBM2Measure :=
    (hAB_int.const_mul (M ^ 2)).mono'
      (((hWd_m.comp measurable_fst).mul (hWd_m.comp measurable_snd)).mul
        (hpc_m.pow_const n)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hpt_abs p)
  have hsqrtA : Real.sqrt (∫ p, A p ^ 2 ∂kpzBM2Measure) ≤ C_sh * δ := by
    calc Real.sqrt (∫ p, A p ^ 2 ∂kpzBM2Measure) ≤ Real.sqrt ((C_sh * δ) ^ 2) :=
          Real.sqrt_le_sqrt hA2_bd
      _ = C_sh * δ := Real.sqrt_sq (by positivity)
  have hB2_bd : ∫ p, B p ^ 2 ∂kpzBM2Measure ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n) := by
    rw [hB2_eq]
    have ht_pow : t₁ ^ (((2 * n : ℕ) : ℝ) / 2) ≤ (Real.sqrt T) ^ (2 * n) := by
      have hexp : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul, Real.sq_sqrt hT]
      exact pow_le_pow_left₀ ht₁ ht₁T n
    have hfac : Real.sqrt ((2 * n).factorial : ℝ) ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) := by
      calc Real.sqrt ((2 * n).factorial : ℝ)
          ≤ Real.sqrt ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (factorial_two_mul_le n)
        _ = Real.sqrt ((2 : ℝ) ^ (2 * n)) * Real.sqrt ((n.factorial : ℝ) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), pow_mul]; norm_num
        _ = (2 : ℝ) ^ n * (n.factorial : ℝ) := by
            rw [pow_mul', Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    refine hB2_mom.trans ?_
    calc Real.sqrt ((2 * n).factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ (2 * n) *
          t₁ ^ (((2 * n : ℕ) : ℝ) / 2)
        ≤ ((2 : ℝ) ^ n * (n.factorial : ℝ)) * (4 * (Real.sqrt T + 1) * L) ^ (2 * n) *
            (Real.sqrt T) ^ (2 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac (by dsimp only [L]; positivity))
            ht_pow (Real.rpow_nonneg ht₁ _) (by dsimp only [L]; positivity)
      _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n) := by
          dsimp only [R₀]; rw [mul_assoc, ← mul_pow]
  have hsqrtB : Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure) ≤
      (Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ) := by
    calc Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure)
        ≤ Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n)) := Real.sqrt_le_sqrt hB2_bd
      _ = Real.sqrt (((Real.sqrt 2 * R₀) ^ n) ^ 2 * (n.factorial : ℝ)) := by
          congr 1
          have hsq2 : ((Real.sqrt 2 * R₀) ^ n) ^ 2 = (2 : ℝ) ^ n * R₀ ^ (2 * n) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num),
              ← pow_mul, mul_comm n 2]
          rw [hsq2]; ring
      _ = (Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsq_bd : ‖hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)‖ ^ 2 ≤
      (M * Real.sqrt C_sh * Real.sqrt δ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hsq]
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun p ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun p ↦ pow_nonneg (abs_nonneg _) n) hA_lp hB_lp
    have hint_le : ∫ p, W_d p.1 * W_d p.2 *
        pairCov ρ ε t₁ (torusBM x δ p.1 - torusBM x δ p.2)
          (shiftPath δ.toNNReal (gluedWienerPath p.1))
          (shiftPath δ.toNNReal (gluedWienerPath p.2)) ^ n ∂kpzBM2Measure ≤
        M ^ 2 * ((C_sh * δ) * ((Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ))) := by
      refine (integral_mono hlhs_int (hAB_int.const_mul (M ^ 2))
        (fun p ↦ (le_abs_self _).trans (hpt_abs p))).trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg M)
      exact mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hfact_pos.le)).trans_eq ?_
    have hfac_div : (n.factorial : ℝ)⁻¹ * Real.sqrt (n.factorial : ℝ) =
        (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
      have h1 : ((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n.factorial : ℝ) := by
        rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hfact_pos.le,
          Real.sqrt_eq_rpow]
        norm_num
      rw [h1]
      have hsqf : Real.sqrt (n.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
      have hsq2 : Real.sqrt (n.factorial : ℝ) ^ 2 = (n.factorial : ℝ) :=
        Real.sq_sqrt hfact_pos.le
      field_simp [hsqf, hfact_pos.ne']; linarith
    have hRsq : (Real.sqrt (Real.sqrt 2 * R₀) ^ n) ^ 2 = (Real.sqrt 2 * R₀) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hrhs : (M * Real.sqrt C_sh * Real.sqrt δ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        M ^ 2 * C_sh * δ * (Real.sqrt 2 * R₀) ^ n * (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC_sh, Real.sq_sqrt hδ, hRsq,
        div_eq_mul_inv]
    rw [hrhs]
    calc (n.factorial : ℝ)⁻¹ *
          (M ^ 2 * ((C_sh * δ) * ((Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ))))
        = M ^ 2 * C_sh * δ * (Real.sqrt 2 * R₀) ^ n *
            ((n.factorial : ℝ)⁻¹ * Real.sqrt (n.factorial : ℝ)) := by ring
      _ = M ^ 2 * C_sh * δ * (Real.sqrt 2 * R₀) ^ n *
            (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by rw [hfac_div]
  have hrhs_nn : 0 ≤ M * Real.sqrt C_sh * Real.sqrt δ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
  nlinarith [norm_nonneg (hgB.toLp (brownianProd W_B K₁ n) - hgC.toLp (brownianProd W_C K₁ n)),
    hsq_bd, hrhs_nn]

end TemporalAndSpaceTimeBounds

end ProbabilityTheory.KpzColeHopf
