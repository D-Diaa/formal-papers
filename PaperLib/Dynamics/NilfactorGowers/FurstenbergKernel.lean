module

public import PaperLib.Dynamics.NilfactorGowers.FurstenbergCompact

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Ergodic.CondExpProjection

/-!
# Relative Disintegration Kernel Properties and Weak-Mixing Orthogonality

This module establishes the kernel equivariance, fiberwise constancy, and conditional-expectation
Cesàro vanishing needed for the relative weak-mixing step of the
Furstenberg–Katznelson–Ornstein proof of Furstenberg's multiple recurrence theorem.

## Main declarations
- `MeasureTheory.map_relProdKernel_ae_eq`: equivariance of `relProdKernel` under $T$.
- `MeasureTheory.relProdKernel_ae_eq_self`: fiberwise constancy of `relProdKernel`.
- `MeasureTheory.ergodic_of_ergodic_prodMap_relProdMeasure`: ergodicity of $T \times T$ on
  $\mu \times_m \mu$ implies ergodicity of $T$ on $\mu$.
- `MeasureTheory.ergodic_prodMap_symm_of_ergodic`: ergodicity of $T \times T$ passes to
  $T^{-1} \times T^{-1}$.
- `MeasureTheory.tendsto_cesaro_condExp_sq_zero`: Cesàro vanishing of
  $\int \mathbb{E}[f \cdot (f \circ T^{ch}) \mid m]^2 \, d\mu$ when $T \times T$ is ergodic on
  $\mu \times_m \mu$ and $\mathbb{E}[f \mid m] = 0$.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace MeasureTheory

section KernelProperties

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} {T : Ω ≃ᵐ Ω}

/-- Pushing forward the disintegration kernel `relProdKernel μ hm.le x` by an invertible
measure-preserving map `T` equals `relProdKernel μ hm.le (T x)` for `μ`-a.e. `x`. -/
lemma map_relProdKernel_ae_eq [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hm : IsInvSubSigma m T) :
    ∀ᵐ x ∂μ, (relProdKernel μ hm.le x).map T = relProdKernel μ hm.le (T x) := by
  have hmT_trim : @MeasurePreserving Ω Ω m m T (μ.trim hm.le) (μ.trim hm.le) :=
    @MeasurePreserving.mk Ω Ω m m T (μ.trim hm.le) (μ.trim hm.le) hm.measurable_toFun <|
      @Measure.ext Ω m _ _ fun s hs ↦ by
        rw [@Measure.map_apply Ω Ω m m _ _ hm.measurable_toFun s hs,
          trim_measurableSet_eq hm.le (hm.measurable_toFun hs),
          trim_measurableSet_eq hm.le hs,
          hT.measure_preimage (hm.le _ hs).nullMeasurableSet]
  have hfin_trim : IsFiniteMeasure (μ.trim hm.le) := isFiniteMeasure_trim hm.le
  have hcomp :
      @Measure.compProd Ω Ω m m₀ (μ.trim hm.le) ((condExpKernel μ m).map T) =
        @Measure.compProd Ω Ω m m₀ (μ.trim hm.le)
          ((condExpKernel μ m).comap T hm.measurable_toFun) := by
    refine @Measure.ext_prod Ω Ω m m₀ _ _ inferInstance fun {s t} hs ht ↦ ?_
    rw [@Measure.compProd_apply_prod Ω Ω m m₀ _ _ _ _ _ _ hs ht,
      @Measure.compProd_apply_prod Ω Ω m m₀ _ _ _ _ _ _ hs ht]
    have hL : ∫⁻ x in s, ((condExpKernel μ m).map T) x t ∂(μ.trim hm.le) =
        μ (s ∩ T ⁻¹' t) := by
      have h1 : ∀ x, ((condExpKernel μ m).map T) x t = condExpKernel μ m x (T ⁻¹' t) :=
        fun x ↦ by rw [Kernel.map_apply' _ hT.measurable _ ht]
      simp_rw [h1]
      rw [← @Measure.compProd_apply_prod Ω Ω m m₀ _ _ _ _ _ _ hs (hT.measurable ht),
        compProd_trim_condExpKernel hm.le]
      have hdiag : @Measurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag :=
        (measurable_id'' hm.le).prodMk measurable_id
      rw [@Measure.map_apply Ω (Ω × Ω) m₀ (m.prod m₀) _ _ hdiag _
        (hs.prod (hT.measurable ht)), Set.diag_preimage_prod]
    have hR : ∫⁻ x in s,
          ((condExpKernel μ m).comap T hm.measurable_toFun) x t ∂(μ.trim hm.le) =
        μ (s ∩ T ⁻¹' t) := by
      have hTs : MeasurableSet[m] (T.symm ⁻¹' s) := hm.measurable_symm hs
      have hs_eq : s = T ⁻¹' (T.symm ⁻¹' s) := by
        ext x; simp [Set.mem_preimage]
      have heTm : @MeasurableEmbedding Ω Ω m m T :=
        @MeasurableEmbedding.mk Ω Ω m m T T.injective hm.measurable_toFun fun u hu ↦ by
          have himg : ⇑T '' u = T.symm ⁻¹' u := T.toEquiv.image_eq_preimage_symm u
          rw [himg]
          exact hm.measurable_symm hu
      have hstep :
          ∫⁻ x in s, condExpKernel μ m (T x) t ∂(μ.trim hm.le) =
            ∫⁻ y in T.symm ⁻¹' s, condExpKernel μ m y t ∂(μ.trim hm.le) := by
        conv_lhs => rw [hs_eq]
        exact @MeasurePreserving.setLIntegral_comp_preimage_emb Ω Ω m m
          (μ.trim hm.le) (μ.trim hm.le) T hmT_trim heTm
          (fun y ↦ condExpKernel μ m y t) (T.symm ⁻¹' s)
      calc ∫⁻ x in s, ((condExpKernel μ m).comap T hm.measurable_toFun) x t ∂(μ.trim hm.le)
          = ∫⁻ x in s, condExpKernel μ m (T x) t ∂(μ.trim hm.le) := rfl
        _ = ∫⁻ y in T.symm ⁻¹' s, condExpKernel μ m y t ∂(μ.trim hm.le) := hstep
        _ = (@Measure.compProd Ω Ω m m₀ (μ.trim hm.le) (condExpKernel μ m))
              ((T.symm ⁻¹' s) ×ˢ t) :=
            (@Measure.compProd_apply_prod Ω Ω m m₀ _ _ _ _ _ _ hTs ht).symm
        _ = μ ((T.symm ⁻¹' s) ∩ t) := by
            rw [compProd_trim_condExpKernel hm.le]
            have hdiag : @Measurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag :=
              (measurable_id'' hm.le).prodMk measurable_id
            rw [@Measure.map_apply Ω (Ω × Ω) m₀ (m.prod m₀) _ _ hdiag _ (hTs.prod ht),
              Set.diag_preimage_prod]
        _ = μ (T ⁻¹' ((T.symm ⁻¹' s) ∩ t)) :=
            (hT.measure_preimage ((hm.le _ hTs).inter ht).nullMeasurableSet).symm
        _ = μ (s ∩ T ⁻¹' t) := by
            congr 1; ext x; simp [Set.mem_preimage]
    exact hL.trans hR.symm
  have hae := Kernel.ae_eq_of_compProd_eq hcomp
  filter_upwards [ae_of_ae_trim hm.le hae] with x hx
  have hx' : (condExpKernel μ m x).map T = condExpKernel μ m (T x) := by
    simpa only [Kernel.map_apply _ hT.measurable, Kernel.comap_apply] using hx
  simpa only [relProdKernel_def, Kernel.comap_apply, id_eq] using hx'

/-- Fiberwise constancy of `relProdKernel`: for `μ`-a.e. `x` and fiber-a.e. `y`,
the conditional measure at `y` coincides with the conditional measure at `x`. -/
lemma relProdKernel_ae_eq_self [IsProbabilityMeasure μ] (hm : m ≤ m₀) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(relProdKernel μ hm x),
      relProdKernel μ hm y = relProdKernel μ hm x := by
  let κ : Kernel Ω Ω := relProdKernel μ hm
  have hmk : IsMarkovKernel κ := isMarkovKernel_relProdKernel μ hm
  have hset : ∀ {A : Set Ω}, MeasurableSet A →
      ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ y).real A = (κ x).real A := fun {A} hA ↦ by
    let g : Ω → ℝ := fun ω ↦ (κ ω).real A
    have hg_eq : g = fun ω ↦ (condExpKernel μ m ω).real A := by
      ext ω; simp [g, κ, relProdKernel_def]
    have hg_m : Measurable[m] g := by
      rw [hg_eq]
      exact ENNReal.measurable_toReal.comp
        (@Kernel.measurable_coe Ω Ω m m₀ (condExpKernel μ m) A hA)
    have hg_meas : Measurable g := hg_m.mono hm le_rfl
    have hg_bdd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bdd)
    have hg2_m : Measurable[m] (fun ω ↦ (g ω) ^ 2) := hg_m.pow_const 2
    have hg2_bdd : ∀ ω, ‖(g ω) ^ 2‖ ≤ 1 := fun ω ↦ by
      rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bdd ω
    have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall hg2_bdd)
    have hce1 : ∀ᵐ ω ∂μ, ∫ y, g y ∂(κ ω) = g ω := by
      have h1 := condExp_ae_eq_integral_condExpKernel hm hg_int
      rw [condExp_of_stronglyMeasurable hm hg_m.stronglyMeasurable hg_int] at h1
      filter_upwards [h1] with ω hω
      simpa only [κ, relProdKernel_def, Kernel.comap_apply, id_eq] using hω.symm
    have hce2 : ∀ᵐ ω ∂μ, ∫ y, (g y) ^ 2 ∂(κ ω) = (g ω) ^ 2 := by
      have h2 := condExp_ae_eq_integral_condExpKernel hm hg2_int
      rw [condExp_of_stronglyMeasurable hm hg2_m.stronglyMeasurable hg2_int] at h2
      filter_upwards [h2] with ω hω
      simpa only [κ, relProdKernel_def, Kernel.comap_apply, id_eq] using hω.symm
    filter_upwards [hce1, hce2] with ω hω1 hω2
    have hg_int_ω : Integrable g (κ ω) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bdd)
    have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall hg2_bdd)
    have hsub_int_ω : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
      hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))
    have hexp : ∀ y, (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := fun y ↦ by
      ring
    have hsq_int : Integrable (fun y ↦ (g y - g ω) ^ 2) (κ ω) :=
      (hsub_int_ω.add (integrable_const ((g ω) ^ 2))).congr
        (Eventually.of_forall fun y ↦ (hexp y).symm)
    have hint_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
      rw [integral_congr_ae (Eventually.of_forall hexp),
        integral_add hsub_int_ω (integrable_const ((g ω) ^ 2)),
        integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω)),
        integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]
      ring
    have hae_zero : (fun y ↦ (g y - g ω) ^ 2) =ᵐ[κ ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _) hsq_int).mp
        hint_zero
    filter_upwards [hae_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_pi : IsPiSystem 𝒜 := fun _ hs _ ht _ ↦ h𝒜.inter_mem hs ht
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = m₀ :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hall : ∀ᵐ x ∂μ, ∀ A ∈ 𝒜, ∀ᵐ y ∂(κ x), (κ y).real A = (κ x).real A :=
    (ae_ball_iff h𝒜_count).mpr fun A hA ↦
      hset (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA)
  filter_upwards [hall] with x hx
  have hx' : ∀ᵐ y ∂(κ x), ∀ A ∈ 𝒜, (κ y).real A = (κ x).real A :=
    (ae_ball_iff h𝒜_count).mpr hx
  filter_upwards [hx'] with y hy
  refine ext_of_generate_finite 𝒜 h𝒜_gen.symm h𝒜_pi (fun A hA ↦ ?_)
    (by simp [measure_univ])
  have hreal := hy A hA
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ y) A) (measure_ne_top (κ x) A)).mp hreal

private lemma relProdKernel_comp_self [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    relProdKernel μ hm ∘ₘ μ = μ := by
  refine (?_ : relProdKernel μ hm ∘ₘ μ = condExpKernel μ m ∘ₘ μ.trim hm).trans
    (condExpKernel_comp_trim hm)
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    @Measure.bind_apply Ω Ω m m₀ _ _ _ hs (Kernel.measurable _).aemeasurable, trim_eq_map hm,
    @lintegral_map Ω Ω m₀ m _ _ _ (Kernel.measurable_coe _ hs) (measurable_id'' hm)]
  simp only [relProdKernel_def, Kernel.comap_apply, id_eq]

/-- Ergodicity of `Prod.map T T` on `relProdMeasure μ hm.le` implies ergodicity of `T` on `μ`. -/
lemma ergodic_of_ergodic_prodMap_relProdMeasure [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun s hs hTs ↦ ?_
  have hs_prod : MeasurableSet (s ×ˢ (Set.univ : Set Ω)) := hs.prod MeasurableSet.univ
  have hpre : Prod.map T T ⁻¹' (s ×ˢ (Set.univ : Set Ω)) = s ×ˢ (Set.univ : Set Ω) := by
    ext p
    have hmem : T p.1 ∈ s ↔ p.1 ∈ s := by
      change p.1 ∈ T ⁻¹' s ↔ p.1 ∈ s; rw [hTs]
    simp [Prod.map, Set.mem_prod, hmem]
  have h01 := herg.ae_empty_or_univ hs_prod.nullMeasurableSet (by rw [hpre])
  have hfst := measurePreserving_fst_relProdMeasure μ hm.le
  rw [eventuallyEmptyOrUniv_iff']
  rcases h01 with h0 | h1
  · refine Or.inl ?_
    have hμ0 : relProdMeasure μ hm.le (Prod.fst ⁻¹' s) = 0 := by
      simpa only [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) by ext p; simp] using
        ae_eq_empty.mp h0
    rw [hfst.measure_preimage hs.nullMeasurableSet] at hμ0
    exact ae_eq_empty.mpr hμ0
  · refine Or.inr ?_
    have hμ1 : relProdMeasure μ hm.le ((Prod.fst ⁻¹' s)ᶜ) = 0 := by
      simpa only [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) by ext p; simp] using
        ae_eq_univ.mp h1
    rw [← Set.preimage_compl, hfst.measure_preimage hs.compl.nullMeasurableSet] at hμ1
    exact ae_eq_univ.mpr hμ1

/-- Ergodicity of `Prod.map T T` on `relProdMeasure` passes to `Prod.map T.symm T.symm`. -/
lemma ergodic_prodMap_symm_of_ergodic [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le)) :
    Ergodic (Prod.map T.symm T.symm) (relProdMeasure μ hm.le) := by
  have hmS : IsInvSubSigma m T.symm :=
    (isInvSubSigma_iff m T.symm).mpr ⟨hm.le, hm.comap_symm_eq⟩
  have hTS : MeasurePreserving T.symm μ μ := hT.symm
  have hmpS : MeasurePreserving (Prod.map T.symm T.symm)
      (relProdMeasure μ hm.le) (relProdMeasure μ hm.le) :=
    measurePreserving_prodMap_relProdMeasure μ hTS hmS
  refine Ergodic.of_preimage_eq hmpS fun s hs hS ↦ ?_
  have hT_pre : Prod.map T T ⁻¹' s = s := by
    ext p
    have hp : (Prod.map T T p) ∈ s ↔ (Prod.map T.symm T.symm (Prod.map T T p)) ∈ s := by
      change Prod.map T T p ∈ s ↔ Prod.map T T p ∈ Prod.map T.symm T.symm ⁻¹' s
      rw [hS]
    simpa [Prod.map] using hp
  exact eventuallyEmptyOrUniv_iff'.mpr <|
    herg.ae_empty_or_univ hs.nullMeasurableSet (by rw [hT_pre])

/-- An a.e.-invariant integrable real function on an ergodic probability space is a.e. constant. -/
private lemma ae_eq_const_of_ergodic_comp_ae_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {S : α → α} (herg : Ergodic S ν) {u : α → ℝ}
    (hu_int : Integrable u ν) (hinv : u ∘ S =ᵐ[ν] u) :
    u =ᵐ[ν] fun _ ↦ ∫ x, u x ∂ν := by
  have hiter : ∀ j : ℕ, (fun x ↦ u (S^[j] x)) =ᵐ[ν] u := fun j ↦ by
    induction j with
    | zero => exact EventuallyEq.rfl
    | succ j ih =>
      have h1 : (fun x ↦ u (S^[j] (S x))) =ᵐ[ν] fun x ↦ u (S x) :=
        herg.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp ih
      have h2 : (fun x ↦ u (S^[j + 1] x)) = fun x ↦ u (S^[j] (S x)) := by
        ext x; rw [Function.iterate_succ_apply]
      exact (h2 ▸ h1).trans hinv
  have hba : ∀ n : ℕ, 1 ≤ n → birkhoffAverage ℝ S u n =ᵐ[ν] u := fun n hn ↦ by
    have hall : ∀ᵐ x ∂ν, ∀ j ∈ Finset.range n, u (S^[j] x) = u x :=
      (ae_ball_iff (Finset.range n).countable_toSet).mpr fun j _ ↦ hiter j
    filter_upwards [hall] with x hx
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j hj ↦ hx j hj, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]
  have hlim := herg.tendsto_integral_abs_birkhoffAverage_sub_average hu_int
  have hconst : ∀ᶠ n : ℕ in atTop,
      ∫ x, |birkhoffAverage ℝ S u n x - ⨍ y, u y ∂ν| ∂ν =
        ∫ x, |u x - ∫ y, u y ∂ν| ∂ν := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine integral_congr_ae ?_
    filter_upwards [hba n hn] with x hx
    simp [hx, average_eq_integral]
  have hzero : ∫ x, |u x - ∫ y, u y ∂ν| ∂ν = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hlim
  have habs_int : Integrable (fun x ↦ |u x - ∫ y, u y ∂ν|) ν :=
    (hu_int.sub (integrable_const _)).abs
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int).mp hzero
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end KernelProperties

section WeakMixingOrthogonality

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} {T : Ω ≃ᵐ Ω}

/-- If `Prod.map T T` is ergodic on `μ ×_m μ`, then every unimodular eigenfunction `G` of
`Prod.map T T` is orthogonal to `f ⊗ f` whenever `μ[f | m] = 0`. -/
private lemma integral_eigenfunction_mul_relProdMeasure_eq_zero [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le))
    {G : Ω × Ω → ℂ} {MG : ℝ} (hMG : 0 ≤ MG) (hG_meas : Measurable G)
    (hG_bdd : ∀ p, ‖G p‖ ≤ MG) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hG_eig : (fun p ↦ G (T p.1, T p.2)) =ᵐ[relProdMeasure μ hm.le] fun p ↦ ζ * G p)
    {f : Ω → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_meas : Measurable f)
    (hf_bdd : ∀ x, ‖f x‖ ≤ Mf) (hf_zero : μ[f | m] =ᵐ[μ] 0) :
    ∫ p, G p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂(relProdMeasure μ hm.le) = 0 := by
  let μ₂ : Measure (Ω × Ω) := relProdMeasure μ hm.le
  let κ : Kernel Ω Ω := relProdKernel μ hm.le
  have hμ₂_eq : μ₂ = (κ ×ₖ κ) ∘ₘ μ := relProdMeasure_def μ hm.le
  have hmk : IsMarkovKernel κ := isMarkovKernel_relProdKernel μ hm.le
  have hprob₂ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_relProdMeasure μ hm.le
  have hconj_ζ : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζ]; norm_num
  -- Define fiber-correlation kernel H(y, w) = ∫ z, conj(G(z, y)) * G(z, w) d(κ y).
  let H : Ω × Ω → ℂ := fun p ↦ ∫ z, starRingEnd ℂ (G (z, p.1)) * G (z, p.2) ∂(κ p.1)
  have hH_meas : Measurable H := by
    let η : Kernel (Ω × Ω) Ω := κ.comap Prod.fst measurable_fst
    let Φ : (Ω × Ω) × Ω → ℂ := fun q ↦ starRingEnd ℂ (G (q.2, q.1.1)) * G (q.2, q.1.2)
    have hΦ_meas : Measurable Φ := by
      have h1 : Measurable fun q : (Ω × Ω) × Ω ↦ G (q.2, q.1.1) :=
        hG_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      have h2 : Measurable fun q : (Ω × Ω) × Ω ↦ G (q.2, q.1.2) :=
        hG_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact (Complex.continuous_conj.measurable.comp h1).mul h2
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η)
      hΦ_meas.stronglyMeasurable).measurable
  have hH_bdd : ∀ p, ‖H p‖ ≤ MG ^ 2 := fun p ↦ by
    calc ‖H p‖
        ≤ ∫ z, ‖starRingEnd ℂ (G (z, p.1)) * G (z, p.2)‖ ∂(κ p.1) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _z, MG ^ 2 ∂(κ p.1) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_mul, RCLike.norm_conj, sq]
          exact mul_le_mul (hG_bdd _) (hG_bdd _) (norm_nonneg _) hMG
      _ = MG ^ 2 := by simp [probReal_univ]
  have hH_int : Integrable H μ₂ :=
    Integrable.of_bound hH_meas.aestronglyMeasurable (MG ^ 2) (Eventually.of_forall hH_bdd)
  -- Show H is (Prod.map T T)-invariant μ₂-a.e.
  have hH_inv : (fun p ↦ H (T p.1, T p.2)) =ᵐ[μ₂] H := by
    have hset_meas : MeasurableSet {p : Ω × Ω | H (T p.1, T p.2) = H p} :=
      measurableSet_eq_fun (hH_meas.comp (hT.measurable.prodMap hT.measurable)) hH_meas
    rw [EventuallyEq, hμ₂_eq]
    refine Measure.ae_comp_of_ae_ae hset_meas ?_
    have hmap_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ y).map T = κ (T y) := by
      have h1 : ∀ᵐ y ∂(κ ∘ₘ μ), (κ y).map T = κ (T y) := by
        rw [relProdKernel_comp_self hm.le]; exact map_relProdKernel_ae_eq hT hm
      exact Measure.ae_ae_of_ae_comp h1
    have heig_ae : ∀ᵐ x ∂μ, ∀ᵐ p ∂((κ x).prod (κ x)),
        G (T p.1, T p.2) = ζ * G p := by
      have h1 : ∀ᵐ x ∂μ, ∀ᵐ p ∂((κ ×ₖ κ) x), G (T p.1, T p.2) = ζ * G p :=
        Measure.ae_ae_of_ae_comp (hμ₂_eq ▸ hG_eig)
      filter_upwards [h1] with x hx
      simpa only [Kernel.prod_apply] using hx
    filter_upwards [relProdKernel_ae_eq_self hm.le, hmap_ae, heig_ae] with x hself hmap heig
    have heig_swap : ∀ᵐ y ∂(κ x), ∀ᵐ z ∂(κ x), G (T z, T y) = ζ * G (z, y) := by
      have hs : MeasurableSet {p : Ω × Ω | G (T p.1, T p.2) = ζ * G p} :=
        measurableSet_eq_fun (hG_meas.comp (hT.measurable.prodMap hT.measurable))
          (measurable_const.mul hG_meas)
      have hsw : ∀ᵐ p ∂((κ x).prod (κ x)), G (T p.2, T p.1) = ζ * G (p.2, p.1) := by
        have hmp_sw := Measure.measurePreserving_swap (μ := κ x) (ν := κ x)
        exact hmp_sw.quasiMeasurePreserving.ae_eq_comp heig
      exact (Measure.ae_prod_iff_ae_ae (measurable_swap hs)).mp hsw
    have hprod_ae : ∀ᵐ p ∂((κ x).prod (κ x)),
        κ p.1 = κ x ∧ (κ p.1).map T = κ (T p.1) ∧
        (∀ᵐ z ∂(κ x), G (T z, T p.1) = ζ * G (z, p.1)) ∧
        (∀ᵐ z ∂(κ x), G (T z, T p.2) = ζ * G (z, p.2)) := by
      have h1 : ∀ᵐ p ∂((κ x).prod (κ x)), κ p.1 = κ x :=
        Measure.quasiMeasurePreserving_fst.ae hself
      have h2 : ∀ᵐ p ∂((κ x).prod (κ x)), (κ p.1).map T = κ (T p.1) :=
        Measure.quasiMeasurePreserving_fst.ae hmap
      have h3 : ∀ᵐ p ∂((κ x).prod (κ x)),
          ∀ᵐ z ∂(κ x), G (T z, T p.1) = ζ * G (z, p.1) :=
        Measure.quasiMeasurePreserving_fst.ae heig_swap
      have h4 : ∀ᵐ p ∂((κ x).prod (κ x)),
          ∀ᵐ z ∂(κ x), G (T z, T p.2) = ζ * G (z, p.2) :=
        Measure.quasiMeasurePreserving_snd.ae heig_swap
      filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4 using ⟨hp1, hp2, hp3, hp4⟩
    rw [Kernel.prod_apply]
    filter_upwards [hprod_ae] with p ⟨hp_eq, hp_map, hp_e1, hp_e2⟩
    change H (T p.1, T p.2) = H p
    have hint_sm : AEStronglyMeasurable
        (fun z ↦ starRingEnd ℂ (G (z, T p.1)) * G (z, T p.2)) ((κ p.1).map T) :=
      ((Complex.continuous_conj.measurable.comp
          (hG_meas.comp (measurable_id.prodMk measurable_const))).mul
        (hG_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    dsimp only [H]
    rw [← hp_map, integral_map hT.measurable.aemeasurable hint_sm, hp_eq]
    refine integral_congr_ae ?_
    filter_upwards [hp_e1, hp_e2] with z hz1 hz2
    rw [hz1, hz2, map_mul]
    calc starRingEnd ℂ ζ * starRingEnd ℂ (G (z, p.1)) * (ζ * G (z, p.2))
        = (starRingEnd ℂ ζ * ζ) * (starRingEnd ℂ (G (z, p.1)) * G (z, p.2)) := by ring
      _ = starRingEnd ℂ (G (z, p.1)) * G (z, p.2) := by rw [hconj_ζ, one_mul]
  -- By ergodicity of Prod.map T T on μ₂, H is μ₂-a.e. constant.
  have hH_const : ∃ c₀ : ℂ, H =ᵐ[μ₂] fun _ ↦ c₀ := by
    have hre := ae_eq_const_of_ergodic_comp_ae_eq herg hH_int.re
      (hH_inv.mono fun p hp ↦ congrArg Complex.re hp)
    have him := ae_eq_const_of_ergodic_comp_ae_eq herg hH_int.im
      (hH_inv.mono fun p hp ↦ congrArg Complex.im hp)
    refine ⟨⟨∫ p, (H p).re ∂μ₂, ∫ p, (H p).im ∂μ₂⟩, ?_⟩
    filter_upwards [hre, him] with p hpr hpi
    exact Complex.ext hpr hpi
  rcases hH_const with ⟨c₀, hH_c₀⟩
  -- Compute I = ∫ H(p) * f(p.1) * f(p.2) dμ₂ = 0 using H = c₀ and μ[f | m] = 0.
  have hI_zero : ∫ p, H p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂μ₂ = 0 := by
    have heq : (fun p : Ω × Ω ↦ H p * (f p.1 : ℂ) * (f p.2 : ℂ)) =ᵐ[μ₂]
        fun p ↦ c₀ * ((f p.1 * f p.2 : ℝ) : ℂ) := by
      filter_upwards [hH_c₀] with p hp
      rw [hp, Complex.ofReal_mul]; ring
    have hof : ∫ p, ((f p.1 * f p.2 : ℝ) : ℂ) ∂μ₂ =
        ((∫ p, f p.1 * f p.2 ∂μ₂ : ℝ) : ℂ) := integral_ofReal
    rw [integral_congr_ae heq, integral_const_mul, hof]
    have hf_L2 : MemLp f 2 μ :=
      MemLp.of_bound hf_meas.aestronglyMeasurable Mf (Eventually.of_forall hf_bdd)
    have hff : ∫ p, f p.1 * f p.2 ∂μ₂ = 0 := by
      rw [integral_mul_relProdMeasure (𝕜 := ℝ) μ hm.le hf_L2 hf_L2]
      have h0 : (fun y ↦ μ[f | m] y * μ[f | m] y) =ᵐ[μ] 0 := by
        filter_upwards [hf_zero] with y hy; simp [hy]
      rw [integral_congr_ae h0]; simp
    rw [hff, Complex.ofReal_zero, mul_zero]
  -- Disintegrate I via μ₂ = (κ ×ₖ κ) ∘ₘ μ and rewrite each fiber via Fubini.
  let Φ : Ω → Ω → ℂ := fun x z ↦ ∫ y, G (z, y) * (f y : ℂ) ∂(κ x)
  have hI_int : Integrable (fun p : Ω × Ω ↦ H p * (f p.1 : ℂ) * (f p.2 : ℂ)) μ₂ := by
    refine Integrable.of_bound
      ((hH_meas.mul (Complex.continuous_ofReal.measurable.comp (hf_meas.comp measurable_fst))).mul
        (Complex.continuous_ofReal.measurable.comp
          (hf_meas.comp measurable_snd))).aestronglyMeasurable
      (MG ^ 2 * Mf * Mf) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul (mul_le_mul (hH_bdd p) (hf_bdd p.1) (norm_nonneg _) (sq_nonneg MG))
      (hf_bdd p.2) (norm_nonneg _) (mul_nonneg (sq_nonneg MG) hMf)
  have hI_disint : ∫ p, H p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂μ₂ =
      ∫ x, ((∫ z, ‖Φ x z‖ ^ 2 ∂(κ x) : ℝ) : ℂ) ∂μ := by
    have hcomp := hI_int
    rw [hμ₂_eq, Measure.comp_eq_comp_const_apply] at hcomp ⊢
    rw [Kernel.integral_comp hcomp, Kernel.const_apply]
    refine integral_congr_ae ?_
    filter_upwards [relProdKernel_ae_eq_self hm.le] with x hx_self
    rw [Kernel.prod_apply]
    have hreplace :
        (fun p : Ω × Ω ↦ H p * (f p.1 : ℂ) * (f p.2 : ℂ)) =ᵐ[(κ x).prod (κ x)]
        fun p ↦ (∫ z, starRingEnd ℂ (G (z, p.1) * (f p.1 : ℂ)) *
          (G (z, p.2) * (f p.2 : ℂ)) ∂(κ x)) := by
      have h1 : ∀ᵐ p ∂((κ x).prod (κ x)), κ p.1 = κ x :=
        Measure.quasiMeasurePreserving_fst.ae hx_self
      filter_upwards [h1] with p hp
      dsimp only [H]
      rw [hp, ← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal]; ring
    rw [integral_congr_ae hreplace]
    -- Apply Fubini to swap ∫_{y,w} ∫_z into ∫_z ∫_{y,w}.
    let Ψ : (Ω × Ω) × Ω → ℂ := fun q ↦
      starRingEnd ℂ (G (q.2, q.1.1) * (f q.1.1 : ℂ)) * (G (q.2, q.1.2) * (f q.1.2 : ℂ))
    have hΨ_meas : Measurable Ψ := by
      have h1 : Measurable fun q : (Ω × Ω) × Ω ↦ G (q.2, q.1.1) * (f q.1.1 : ℂ) :=
        (hG_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp (measurable_fst.comp measurable_fst)))
      have h2 : Measurable fun q : (Ω × Ω) × Ω ↦ G (q.2, q.1.2) * (f q.1.2 : ℂ) :=
        (hG_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp (measurable_snd.comp measurable_fst)))
      exact (Complex.continuous_conj.measurable.comp h1).mul h2
    have hΨ_int : Integrable Ψ (((κ x).prod (κ x)).prod (κ x)) := by
      refine Integrable.of_bound hΨ_meas.aestronglyMeasurable ((MG * Mf) ^ 2)
        (Eventually.of_forall fun q ↦ ?_)
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, sq]
      exact mul_le_mul
        (mul_le_mul (hG_bdd _) (hf_bdd _) (norm_nonneg _) hMG)
        (mul_le_mul (hG_bdd _) (hf_bdd _) (norm_nonneg _) hMG)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hMG hMf)
    rw [integral_integral_swap hΨ_int]
    have hinner : ∀ z : Ω,
        ∫ p, starRingEnd ℂ (G (z, p.1) * (f p.1 : ℂ)) * (G (z, p.2) * (f p.2 : ℂ))
          ∂((κ x).prod (κ x)) = ((‖Φ x z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [integral_prod_mul (f := fun y ↦ starRingEnd ℂ (G (z, y) * (f y : ℂ)))
        (g := fun w ↦ G (z, w) * (f w : ℂ)), integral_conj, Complex.conj_mul']
      simp [Φ]
    simp_rw [hinner]
    exact integral_ofReal
  have hre_zero : ∫ x, (∫ z, ‖Φ x z‖ ^ 2 ∂(κ x)) ∂μ = 0 := by
    have h1 := congrArg Complex.re (hI_disint.symm.trans hI_zero)
    rw [Complex.zero_re] at h1
    have hofReal : ∫ x, ((∫ z, ‖Φ x z‖ ^ 2 ∂(κ x) : ℝ) : ℂ) ∂μ =
        ((∫ x, (∫ z, ‖Φ x z‖ ^ 2 ∂(κ x)) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hofReal, Complex.ofReal_re] at h1
    exact h1
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    let η : Kernel (Ω × Ω) Ω := κ.comap Prod.fst measurable_fst
    let Ψ₂ : (Ω × Ω) × Ω → ℂ := fun q ↦ G (q.1.2, q.2) * (f q.2 : ℂ)
    have hΨ₂_meas : Measurable Ψ₂ :=
      (hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp (hf_meas.comp measurable_snd))
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η)
      hΨ₂_meas.stronglyMeasurable).measurable
  have hΦ_bdd : ∀ x z, ‖Φ x z‖ ≤ MG * Mf := fun x z ↦ by
    calc ‖Φ x z‖
        ≤ ∫ y, ‖G (z, y) * (f y : ℂ)‖ ∂(κ x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, MG * Mf ∂(κ x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (hG_bdd _) (hf_bdd _) (norm_nonneg _) hMG
      _ = MG * Mf := by simp [probReal_univ]
  have houter_meas : Measurable fun x ↦ ∫ z, ‖Φ x z‖ ^ 2 ∂(κ x) :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      ((hΦ_meas.norm.pow_const 2).stronglyMeasurable)).measurable
  have houter_int : Integrable (fun x ↦ ∫ z, ‖Φ x z‖ ^ 2 ∂(κ x)) μ := by
    refine Integrable.of_bound houter_meas.aestronglyMeasurable ((MG * Mf) ^ 2)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    calc ∫ z, ‖Φ x z‖ ^ 2 ∂(κ x)
        ≤ ∫ _z, (MG * Mf) ^ 2 ∂(κ x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hΦ_bdd x z) 2
      _ = (MG * Mf) ^ 2 := by simp [probReal_univ]
  have hΦ_zero : ∀ᵐ x ∂μ, ∀ᵐ z ∂(κ x), Φ x z = 0 := by
    have hx0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _) houter_int).mp hre_zero
    filter_upwards [hx0] with x hx
    have hinner_meas : Measurable fun z ↦ ‖Φ x z‖ ^ 2 :=
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
    have hinner_int : Integrable (fun z ↦ ‖Φ x z‖ ^ 2) (κ x) :=
      Integrable.of_bound hinner_meas.aestronglyMeasurable ((MG * Mf) ^ 2)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hΦ_bdd x z) 2)
    have hz0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hinner_int).mp hx
    filter_upwards [hz0] with z hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  -- Finally disintegrate the target integral ∫ G(p) * f(p.1) * f(p.2) dμ₂.
  have htgt_int : Integrable (fun p : Ω × Ω ↦ G p * (f p.1 : ℂ) * (f p.2 : ℂ)) μ₂ := by
    refine Integrable.of_bound
      ((hG_meas.mul (Complex.continuous_ofReal.measurable.comp (hf_meas.comp measurable_fst))).mul
        (Complex.continuous_ofReal.measurable.comp
          (hf_meas.comp measurable_snd))).aestronglyMeasurable
      (MG * Mf * Mf) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul (mul_le_mul (hG_bdd p) (hf_bdd p.1) (norm_nonneg _) hMG)
      (hf_bdd p.2) (norm_nonneg _) (mul_nonneg hMG hMf)
  have hcomp2 := htgt_int
  rw [hμ₂_eq, Measure.comp_eq_comp_const_apply] at hcomp2
  rw [relProdMeasure_def, Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp hcomp2, Kernel.const_apply]
  have hzero_fib :
      (fun x ↦ ∫ p, G p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂((κ ×ₖ κ) x)) =ᵐ[μ] 0 := by
    filter_upwards [hΦ_zero] with x hx
    rw [Kernel.prod_apply]
    have hint_x : Integrable (fun p : Ω × Ω ↦ G p * (f p.1 : ℂ) * (f p.2 : ℂ))
        ((κ x).prod (κ x)) := by
      refine Integrable.of_bound
        ((hG_meas.mul (Complex.continuous_ofReal.measurable.comp
          (hf_meas.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp measurable_snd))).aestronglyMeasurable
        (MG * Mf * Mf) (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      exact mul_le_mul (mul_le_mul (hG_bdd p) (hf_bdd p.1) (norm_nonneg _) hMG)
        (hf_bdd p.2) (norm_nonneg _) (mul_nonneg hMG hMf)
    rw [integral_prod _ hint_x]
    have hrewrite :
        (fun z ↦ ∫ y, G (z, y) * (f z : ℂ) * (f y : ℂ) ∂(κ x)) =ᵐ[κ x] 0 := by
      filter_upwards [hx] with z hz
      have hpull : (fun y ↦ G (z, y) * (f z : ℂ) * (f y : ℂ)) =
          fun y ↦ (f z : ℂ) * (G (z, y) * (f y : ℂ)) := by ext y; ring
      rw [hpull, integral_const_mul]
      change (f z : ℂ) * Φ x z = 0
      rw [hz, mul_zero]
    rw [integral_congr_ae hrewrite]; simp
  rw [integral_congr_ae hzero_fib]; simp

/-- If `Prod.map T T` is ergodic on `μ ×_m μ`, `μ[f | m] = 0`, and `1 ≤ c`, then the Cesàro
average of `∫ (μ[f · (f ∘ T^{c h}) | m])^2 dμ` converges to `0`. -/
theorem tendsto_cesaro_condExp_sq_zero [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le))
    {f : Ω → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_meas : Measurable f)
    (hf_bdd : ∀ x, ‖f x‖ ≤ Mf) (hf_zero : μ[f | m] =ᵐ[μ] 0) {c : ℕ} (hc : 1 ≤ c) :
    Tendsto
      (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H,
        ∫ x, (μ[fun y ↦ f y * f (T^[c * h] y) | m] x) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let μ₂ : Measure (Ω × Ω) := relProdMeasure μ hm.le
  have hprob₂ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_relProdMeasure μ hm.le
  have hmpTT : MeasurePreserving (Prod.map T T) μ₂ μ₂ :=
    measurePreserving_prodMap_relProdMeasure μ hT hm
  let S : Ω × Ω → Ω × Ω := (Prod.map T T)^[c]
  have hS : MeasurePreserving S μ₂ μ₂ := hmpTT.iterate c
  let φ : Ω × Ω → ℝ := fun p ↦ f p.1 * f p.2
  have hφ_meas : Measurable φ :=
    (hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)
  have hφ_bdd : ∀ p, ‖φ p‖ ≤ Mf ^ 2 := fun p ↦ by
    rw [norm_mul, sq]; exact mul_le_mul (hf_bdd p.1) (hf_bdd p.2) (norm_nonneg _) hMf
  have hφ_L2 : MemLp φ 2 μ₂ :=
    MemLp.of_bound hφ_meas.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall hφ_bdd)
  -- Express each h-th term as ∫ φ(p) * φ(S^[h] p) dμ₂.
  have hterm : ∀ h : ℕ,
      ∫ x, (μ[fun y ↦ f y * f (T^[c * h] y) | m] x) ^ 2 ∂μ =
        ∫ p, φ p * φ (S^[h] p) ∂μ₂ := fun h ↦ by
    let fh : Ω → ℝ := fun y ↦ f y * f (T^[c * h] y)
    have hfh_L2 : MemLp fh 2 μ :=
      MemLp.of_bound
        (hf_meas.mul (hf_meas.comp (hT.measurable.iterate (c * h)))).aestronglyMeasurable
        (Mf ^ 2) (Eventually.of_forall fun y ↦ by
          rw [norm_mul, sq]; exact mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) hMf)
    have hsq := integral_mul_relProdMeasure (𝕜 := ℝ) μ hm.le hfh_L2 hfh_L2
    have hiter : ∀ p : Ω × Ω, S^[h] p = (T^[c * h] p.1, T^[c * h] p.2) := fun p ↦ by
      simp only [S, ← Function.iterate_mul, Prod.map_iterate]; rfl
    calc ∫ x, (μ[fh | m] x) ^ 2 ∂μ
        = ∫ x, μ[fh | m] x * μ[fh | m] x ∂μ := by simp_rw [sq]
      _ = ∫ p, fh p.1 * fh p.2 ∂μ₂ := hsq.symm
      _ = ∫ p, φ p * φ (S^[h] p) ∂μ₂ := by
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only; rw [hiter]; dsimp only [fh, φ]; ring
  -- Clamp F := μ₂[φ | invariants S] to [-Mf^2, Mf^2] for a pointwise bounded invariant F'.
  let F : Ω × Ω → ℝ := μ₂[φ | MeasurableSpace.invariants S]
  let F' : Ω × Ω → ℝ := fun p ↦ max (-(Mf ^ 2)) (min (Mf ^ 2) (F p))
  have hF_meas_inv : Measurable[MeasurableSpace.invariants S] F :=
    stronglyMeasurable_condExp.measurable
  have hF'_meas_inv : Measurable[MeasurableSpace.invariants S] F' :=
    measurable_const.max (measurable_const.min hF_meas_inv)
  have hF'_meas : Measurable F' := hF'_meas_inv.mono (MeasurableSpace.invariants_le S) le_rfl
  have hF'_inv_pt : ∀ p, F' (S p) = F' p :=
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants hF'_meas_inv)
  have hF'_bdd : ∀ p, ‖F' p‖ ≤ Mf ^ 2 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by nlinarith [sq_nonneg Mf]) (min_le_left _ _)⟩
  have hF'_ae : F' =ᵐ[μ₂] F := by
    have hle_hi : F ≤ᵐ[μ₂] fun _ ↦ Mf ^ 2 := by
      have h1 := condExp_mono (m := MeasurableSpace.invariants S)
        (hφ_L2.integrable one_le_two) (integrable_const (Mf ^ 2))
        (Eventually.of_forall fun p ↦ le_trans (le_abs_self (φ p)) (hφ_bdd p))
      rw [condExp_const (MeasurableSpace.invariants_le S)] at h1
      exact h1
    have hle_lo : (fun _ ↦ -(Mf ^ 2)) ≤ᵐ[μ₂] F := by
      have h1 := condExp_mono (m := MeasurableSpace.invariants S)
        (integrable_const (-(Mf ^ 2))) (hφ_L2.integrable one_le_two)
        (Eventually.of_forall fun p ↦ (abs_le.mp (hφ_bdd p)).1)
      rw [condExp_const (MeasurableSpace.invariants_le S)] at h1
      exact h1
    filter_upwards [hle_lo, hle_hi] with p hlo hhi
    simp [F', min_eq_right hhi, max_eq_right hlo]
  -- Prove ∫ φ * F' dμ₂ = 0 by Fourier decomposition into c eigenfunctions of Prod.map T T.
  have hlimit_zero : ∫ p, φ p * F' p ∂μ₂ = 0 := by
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (c : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      have harg : (2 * Real.pi * Complex.I / (c : ℂ)) =
          ((2 * Real.pi / c : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hζ_eq : ζ = Complex.exp (((2 * Real.pi / c : ℝ) : ℂ) * Complex.I) :=
        congrArg Complex.exp harg
      rw [hζ_eq]
      exact Complex.norm_exp_ofReal_mul_I _
    have hζ_ne : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
    have hζ_pow_c : ζ ^ c = 1 := by
      rw [← Complex.exp_nat_mul]
      have hmul : (c : ℂ) * (2 * Real.pi * Complex.I / (c : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)]
      rw [hmul, Complex.exp_two_pi_mul_I]
    let G : Fin c → Ω × Ω → ℂ := fun r p ↦
      ∑ j : Fin c, (ζ ^ (r.1 * j.1))⁻¹ * (F' ((Prod.map T T)^[j.1] p) : ℂ)
    have hG_zero : ∀ r : Fin c,
        ∫ p, G r p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂μ₂ = 0 := fun r ↦ by
      have hG_meas : Measurable (G r) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (hF'_meas.comp (hmpTT.measurable.iterate j.1)))
      have hG_bdd : ∀ p, ‖G r p‖ ≤ (c : ℝ) * Mf ^ 2 := fun p ↦ by
        calc ‖G r p‖
            ≤ ∑ j : Fin c,
                ‖(ζ ^ (r.1 * j.1))⁻¹ * (F' ((Prod.map T T)^[j.1] p) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin c, Mf ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, norm_inv, norm_pow, hζ_norm, one_pow, inv_one, one_mul,
                Complex.norm_real]
              exact hF'_bdd _
          _ = (c : ℝ) * Mf ^ 2 := by simp
      have hG_eig_pt : ∀ p : Ω × Ω, G r (T p.1, T p.2) = ζ ^ r.1 * G r p := fun p ↦ by
        have hstep : G r (T p.1, T p.2) =
            ∑ j : Fin c, (ζ ^ (r.1 * j.1))⁻¹ * (F' ((Prod.map T T)^[j.1 + 1] p) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Function.iterate_succ_apply]; rfl
        rw [hstep, Finset.mul_sum]
        let σ : Fin c ≃ Fin c :=
          { toFun := fun j ↦ ⟨(j.1 + 1) % c, Nat.mod_lt _ hc⟩
            invFun := fun j ↦ ⟨(j.1 + (c - 1)) % c, Nat.mod_lt _ hc⟩
            left_inv := fun j ↦ by
              ext; dsimp
              have hj := j.2
              rw [Nat.mod_add_mod]
              have h1 : j.1 + 1 + (c - 1) = j.1 + c := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            right_inv := fun j ↦ by
              ext; dsimp
              have hj := j.2
              rw [Nat.mod_add_mod]
              have h1 : j.1 + (c - 1) + 1 = j.1 + c := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
        conv_rhs => rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.2
        by_cases hlast : j.1 + 1 < c
        · have hσ : (σ j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlast
          rw [hσ]
          have hpow : ζ ^ r.1 * (ζ ^ (r.1 * (j.1 + 1)))⁻¹ = (ζ ^ (r.1 * j.1))⁻¹ := by
            rw [mul_add, mul_one, pow_add, mul_inv, mul_comm (ζ ^ (r.1 * j.1))⁻¹, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]
          rw [← mul_assoc, hpow]
        · have heq_c : j.1 + 1 = c := by omega
          have hσ : (σ j).1 = 0 := by simp [σ, heq_c]
          rw [hσ, heq_c]
          have hFc : F' ((Prod.map T T)^[c] p) = F' p := hF'_inv_pt p
          rw [hFc, Function.iterate_zero, id_eq, mul_zero, pow_zero, inv_one, one_mul]
          have hpow : (ζ ^ (r.1 * j.1))⁻¹ = ζ ^ r.1 := by
            have hprod : ζ ^ r.1 * ζ ^ (r.1 * j.1) = 1 := by
              rw [← pow_add, show r.1 + r.1 * j.1 = c * r.1 by nlinarith, pow_mul, hζ_pow_c,
                one_pow]
            exact inv_eq_of_mul_eq_one_left hprod
          rw [hpow]
      exact integral_eigenfunction_mul_relProdMeasure_eq_zero hT hm herg
        (mul_nonneg hc_pos.le (sq_nonneg Mf)) hG_meas hG_bdd
        (by rw [norm_pow, hζ_norm, one_pow]) (Eventually.of_forall hG_eig_pt)
        hMf hf_meas hf_bdd hf_zero
    have hsum_G : ∀ p : Ω × Ω, ∑ r : Fin c, G r p = (c : ℂ) * (F' p : ℂ) := fun p ↦ by
      dsimp only [G]
      rw [Finset.sum_comm]
      have hterm_j : ∀ j : Fin c,
          ∑ r : Fin c, (ζ ^ (r.1 * j.1))⁻¹ * (F' ((Prod.map T T)^[j.1] p) : ℂ) =
            if j.1 = 0 then (c : ℂ) * (F' p : ℂ) else 0 := fun j ↦ by
        rw [← Finset.sum_mul]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          let w : ℂ := (ζ ^ j.1)⁻¹
          have hpow_r : ∀ r : Fin c, (ζ ^ (r.1 * j.1))⁻¹ = w ^ r.1 := fun r ↦ by
            simp only [w, inv_pow, ← pow_mul, mul_comm]
          simp_rw [hpow_r]
          have hw_ne1 : w ≠ 1 := by
            intro hw1
            have hζj : ζ ^ j.1 = 1 := by simpa [w] using congrArg Inv.inv hw1
            rw [← Complex.exp_nat_mul] at hζj
            obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζj
            have him := congrArg Complex.im hk
            have hLHS : ((j.1 : ℂ) * (2 * Real.pi * Complex.I / (c : ℂ))).im =
                (j.1 : ℝ) * (2 * Real.pi) / c := by
              have hrewrite :
                  (j.1 : ℂ) * (2 * Real.pi * Complex.I / (c : ℂ)) =
                    (((j.1 : ℝ) * (2 * Real.pi) / c : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [hrewrite, Complex.mul_I_im, Complex.ofReal_re]
            have hRHS : ((k : ℂ) * (2 * Real.pi * Complex.I)).im =
                (k : ℝ) * (2 * Real.pi) := by
              have hrewrite :
                  (k : ℂ) * (2 * Real.pi * Complex.I) =
                    (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [hrewrite, Complex.mul_I_im, Complex.ofReal_re]
            rw [hLHS, hRHS] at him
            have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
            have hk_eq : (j.1 : ℝ) / c = (k : ℝ) := by
              apply mul_right_cancel₀ hpi.ne'
              rw [div_mul_eq_mul_div]
              exact him
            have h0lt : (0 : ℝ) < (k : ℝ) := by
              rw [← hk_eq]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hc_pos
            have hlt1 : (k : ℝ) < 1 := by
              rw [← hk_eq]; exact (div_lt_one hc_pos).mpr (Nat.cast_lt.mpr j.2)
            have hk_pos : (0 : ℤ) < k := by exact_mod_cast h0lt
            have hk_lt1 : k < (1 : ℤ) := by exact_mod_cast hlt1
            omega
          have hwc : w ^ c = 1 := by
            dsimp only [w]
            rw [inv_pow, ← pow_mul, mul_comm j.1 c, pow_mul, hζ_pow_c, one_pow, inv_one]
          have hsum_w : ∑ r : Fin c, w ^ r.1 = 0 := by
            rw [Fin.sum_univ_eq_sum_range (fun r ↦ w ^ r) c]
            have hgeom := mul_geom_sum w c
            rw [hwc, sub_self] at hgeom
            exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)
          rw [hsum_w, zero_mul]
      simp_rw [hterm_j]
      have hidx : ∀ j : Fin c, (j.1 = 0) ↔ j = ⟨0, hc⟩ := fun j ↦ by
        constructor
        · intro h; ext; exact h
        · intro h; rw [h]
      simp_rw [hidx]
      rw [Finset.sum_ite_eq' Finset.univ (⟨0, hc⟩ : Fin c) (fun _ ↦ (c : ℂ) * (F' p : ℂ))]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hsum_int : (c : ℂ) * ((∫ p, φ p * F' p ∂μ₂ : ℝ) : ℂ) = 0 := by
      have h1 : ∑ r : Fin c, ∫ p, G r p * (f p.1 : ℂ) * (f p.2 : ℂ) ∂μ₂ = 0 :=
        Finset.sum_eq_zero fun r _ ↦ hG_zero r
      have hint_r : ∀ r : Fin c,
          Integrable (fun p ↦ G r p * (f p.1 : ℂ) * (f p.2 : ℂ)) μ₂ := fun r ↦ by
        refine Integrable.of_bound
          (((Finset.measurable_sum Finset.univ fun j _ ↦
              measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (hF'_meas.comp (hmpTT.measurable.iterate j.1)))).mul
            (Complex.continuous_ofReal.measurable.comp (hf_meas.comp measurable_fst))).mul
            (Complex.continuous_ofReal.measurable.comp
              (hf_meas.comp measurable_snd))).aestronglyMeasurable
          (((c : ℝ) * Mf ^ 2) * Mf * Mf) (Eventually.of_forall fun p ↦ ?_)
        have hGp : ‖G r p‖ ≤ (c : ℝ) * Mf ^ 2 := by
          calc ‖G r p‖
              ≤ ∑ j : Fin c,
                  ‖(ζ ^ (r.1 * j.1))⁻¹ * (F' ((Prod.map T T)^[j.1] p) : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _j : Fin c, Mf ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, norm_inv, norm_pow, hζ_norm, one_pow, inv_one, one_mul,
                  Complex.norm_real]
                exact hF'_bdd _
            _ = (c : ℝ) * Mf ^ 2 := by simp
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        exact mul_le_mul (mul_le_mul hGp (hf_bdd p.1) (norm_nonneg _)
            (mul_nonneg hc_pos.le (sq_nonneg Mf)))
          (hf_bdd p.2) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hc_pos.le (sq_nonneg Mf)) hMf)
      rw [← integral_finsetSum Finset.univ fun r _ ↦ hint_r r] at h1
      have hpt : (fun p ↦ ∑ r : Fin c, G r p * (f p.1 : ℂ) * (f p.2 : ℂ)) =
          fun p ↦ (c : ℂ) * ((φ p * F' p : ℝ) : ℂ) := by
        ext p
        have hfact : ∑ r : Fin c, G r p * (f p.1 : ℂ) * (f p.2 : ℂ) =
            (∑ r : Fin c, G r p) * ((f p.1 : ℂ) * (f p.2 : ℂ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hfact, hsum_G p, Complex.ofReal_mul, Complex.ofReal_mul]; ring
      have hof : ∫ p, ((φ p * F' p : ℝ) : ℂ) ∂μ₂ =
          ((∫ p, φ p * F' p ∂μ₂ : ℝ) : ℂ) := integral_ofReal
      rw [hpt, integral_const_mul, hof] at h1
      exact h1
    have hcz : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsum_int).resolve_left hcz)
  -- Connect the Ico 1 H average to the Birkhoff average of φ under S.
  have hL1 := TauCeti.Probability.tendsto_integral_abs_birkhoffAverage_sub_condExp S hS hφ_L2
  have hba_lim :
      Tendsto (fun H : ℕ ↦ ∫ p, φ p * birkhoffAverage ℝ S φ H p ∂μ₂)
        atTop (𝓝 0) := by
    have hzeroF : ∫ p, φ p * F p ∂μ₂ = 0 :=
      (integral_congr_ae (hF'_ae.symm.mono fun p hp ↦ by simp [hp])).trans hlimit_zero
    refine squeeze_zero_norm (fun H ↦ ?_)
      (by simpa [mul_zero] using hL1.const_mul (Mf ^ 2))
    rw [Real.norm_eq_abs,
      ← sub_zero (∫ p, φ p * birkhoffAverage ℝ S φ H p ∂μ₂), ← hzeroF]
    have hba_meas : Measurable (birkhoffAverage ℝ S φ H) := by
      have hEq : birkhoffAverage ℝ S φ H =
          fun x ↦ (H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, φ (S^[k] x) := by
        ext x; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [hEq]
      exact (Finset.measurable_sum (Finset.range H) fun j _ ↦
        hφ_meas.comp (hS.measurable.iterate j)).const_mul _
    have hba_int : Integrable (fun p ↦ φ p * birkhoffAverage ℝ S φ H p) μ₂ := by
      refine Integrable.of_bound (hφ_meas.mul hba_meas).aestronglyMeasurable
        (Mf ^ 2 * Mf ^ 2) (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul (hφ_bdd p) ?_ (norm_nonneg _) (sq_nonneg Mf)
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, norm_mul, norm_inv, Real.norm_natCast]
      rcases eq_or_ne H 0 with rfl | hH0
      · simp [sq_nonneg Mf]
      · calc (H : ℝ)⁻¹ * ‖∑ j ∈ Finset.range H, φ (S^[j] p)‖
            ≤ (H : ℝ)⁻¹ * ∑ j ∈ Finset.range H, ‖φ (S^[j] p)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg H))
          _ ≤ (H : ℝ)⁻¹ * ∑ _j ∈ Finset.range H, Mf ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφ_bdd _)
                (inv_nonneg.mpr (Nat.cast_nonneg H))
          _ = Mf ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hH0), one_mul]
    have hF_int : Integrable (fun p ↦ φ p * F p) μ₂ := by
      have hF'_prod : Integrable (fun p ↦ φ p * F' p) μ₂ :=
        Integrable.of_bound (hφ_meas.mul hF'_meas).aestronglyMeasurable (Mf ^ 2 * Mf ^ 2)
          (Eventually.of_forall fun p ↦ by
            rw [norm_mul]
            exact mul_le_mul (hφ_bdd p) (hF'_bdd p) (norm_nonneg _) (sq_nonneg Mf))
      exact hF'_prod.congr (hF'_ae.mono fun p hp ↦ by simp [hp])
    have hL1_ba : Integrable (birkhoffAverage ℝ S φ H) μ₂ := by
      have hEq : birkhoffAverage ℝ S φ H =
          fun x ↦ (H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, φ (S^[k] x) := by
        ext x; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [hEq]
      exact (integrable_finsetSum (Finset.range H) fun j _ ↦
        (hS.iterate j).integrable_comp_of_integrable
          (hφ_L2.integrable one_le_two)).const_mul _
    rw [← integral_sub hba_int hF_int]
    calc |∫ p, (φ p * birkhoffAverage ℝ S φ H p - φ p * F p) ∂μ₂|
        ≤ ∫ p, |φ p * birkhoffAverage ℝ S φ H p - φ p * F p| ∂μ₂ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, Mf ^ 2 * |birkhoffAverage ℝ S φ H p - F p| ∂μ₂ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((hL1_ba.sub integrable_condExp).abs.const_mul (Mf ^ 2))
            (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hφ_bdd p) (abs_nonneg _)
      _ = Mf ^ 2 * ∫ p, |birkhoffAverage ℝ S φ H p - F p| ∂μ₂ := integral_const_mul _ _
  have hdiff :
      Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∫ p, φ p * φ p ∂μ₂) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul, mul_comm] using
      tendsto_const_div_atTop_nhds_zero_nat (∫ p, φ p * φ p ∂μ₂)
  have hfinal := hba_lim.sub hdiff
  rw [sub_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  simp_rw [hterm]
  have hsum_range : ∫ p, φ p * birkhoffAverage ℝ S φ H p ∂μ₂ =
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ p, φ p * φ (S^[h] p) ∂μ₂ := by
    have hpt : (fun p ↦ φ p * birkhoffAverage ℝ S φ H p) =
        fun p ↦ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, φ p * φ (S^[h] p) := by
      ext p; simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [← mul_assoc, mul_comm (φ p), mul_assoc, Finset.mul_sum]
    rw [hpt, integral_const_mul,
      integral_finsetSum (f := fun h p ↦ φ p * φ (S^[h] p)) (Finset.range H) fun h _ ↦
        hφ_L2.integrable_mul (hφ_L2.comp_measurePreserving (hS.iterate h))]
  rw [hsum_range, ← mul_sub]
  congr 1
  have hsplit := Finset.sum_range_eq_add_Ico (fun h ↦ ∫ p, φ p * φ (S^[h] p) ∂μ₂) hH
  simp only [Function.iterate_zero, id_eq] at hsplit
  linarith

end WeakMixingOrthogonality

end MeasureTheory
