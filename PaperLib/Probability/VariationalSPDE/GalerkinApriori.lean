module

public import PaperLib.Probability.VariationalSPDE.GalerkinTruncated
public import PaperLib.Probability.VariationalSPDE.ProgressiveWeak

/-!
# Uniform-in-`n` Galerkin A Priori Estimates and Product-Measure Helpers

Establishes uniform-in-`n` a priori energy, `L^p(V)`, `L^q(V*)`, and Hilbert–Schmidt bounds for
exact finite-dimensional Galerkin SDE solutions on `H_n = galerkinHilbert ι d n`, together with
Tonelli/Fubini swaps and `(prodAmbMeasure P T)`-a.e. conversion helpers reused across the
Galerkin limit and variational existence proofs.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section GalerkinAprioriHelpers

/-- Continuity of the cumulative integral `t ↦ ∫ s in Icc 0 t, g s` on `Iic T`. -/
theorem continuousOn_setIntegral_Icc_nnreal_sde {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ≥0} {g : ℝ → E}
    (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) (t : ℝ), g s) (Iic T) := by
  have hInt : IntervalIntegrable g volume (0 : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mpr hg
  have hcontR : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc (0 : ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt
      (left_mem_uIcc (a := (0 : ℝ)) (b := (T : ℝ)))
    rwa [uIcc_of_le (NNReal.coe_nonneg T)] at h
  have hcomp : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s) (Iic T) :=
    hcontR.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.2, by exact_mod_cast ht⟩
  refine hcomp.congr fun t _ ↦ ?_
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

/-- Integrability of `s ↦ ⟪b s, y s⟫` on `[0, T]` for integrable `b` and continuous `y`. -/
theorem integrableOn_inner_of_continuousOn_sde {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {T : ℝ≥0} {b y : ℝ≥0 → H'}
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T))
    (hy : ContinuousOn y (Iic T)) :
    IntegrableOn (fun s : ℝ ↦ ⟪b s.toNNReal, y s.toNNReal⟫_ℝ) (Icc (0 : ℝ) T) := by
  let S : ℝ := sSup ((fun r : ℝ≥0 ↦ ‖y r‖) '' Iic T)
  have hy_sm :
      AEStronglyMeasurable (fun s : ℝ ↦ y s.toNNReal) (volume.restrict (Icc (0 : ℝ) T)) :=
    (hy.comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
      Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hb.norm.mul_const S).mono' (hb.aestronglyMeasurable.inner hy_sm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic hsT hy) (norm_nonneg _))

private lemma integrable_prod_prog_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g s.toNNReal ω|) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P) :
    Integrable (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2)
      (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hg_ae] with ω hω
    have hsm_ω : AEStronglyMeasurable
        (fun s : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine hω.mono' hsm_ω ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Set.indicator_of_mem hs, Real.norm_eq_abs]
  · have hmeas : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) P :=
      hsm.norm.aestronglyMeasurable.integral_prod_right'
    refine hg_int.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    have heq : (∫ s in Icc (0 : ℝ) T,
        ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) =
        ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω| :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Set.indicator_of_mem hs, Real.norm_eq_abs]
    rw [heq, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]

/-- Tonelli/Fubini swap for strongly progressive real processes with `P`-integrable
time-integrated absolute value on `[0, T]`. -/
theorem integral_setIntegral_swap_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g s.toNNReal ω|) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P) :
    (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), Integrable (fun ω ↦ g s.toNNReal ω) P) ∧
    IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) ∧
    (∀ t ≤ T, (∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P)) := by
  have hprod := integrable_prod_prog_abs hg_prog hg_ae hg_int
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have hae_s : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun ω ↦ g s.toNNReal ω) P := by
    have h1 := (integrable_prod_iff' hsm.aestronglyMeasurable).mp hprod |>.1
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1] with s hs hs_int
    exact hs_int.congr (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _)
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) :=
    hprod.integral_prod_right.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _))
  refine ⟨hae_s, hint_s, fun t ht ↦ ?_⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hprod_t : Integrable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2)
      (P.prod (volume.restrict (Icc (0 : ℝ) t))) :=
    hprod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
  have hswap := integral_integral_swap (f := fun ω s ↦
    (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) hprod_t
  have hlhs : (∫ ω, (∫ s in Icc (0 : ℝ) t,
      (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) ∂P) =
      ∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem (hsub hs) _)
  have hrhs : (∫ s in Icc (0 : ℝ) t,
      (∫ ω, (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s ∂P)) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem (hsub hs) _)
  rw [← hlhs, ← hrhs, hswap]

/-- Integrability and Fubini identity on `prodAmbMeasure P T` from iterated absolute
integrability of a strongly progressive real process. -/
theorem integrable_prodAmb_of_iterated_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g s.toNNReal ω|) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P) :
    Integrable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2) (prodAmbMeasure P T) ∧
      ∫ q, g q.1.1 q.2 ∂(prodAmbMeasure P T) =
        ∫ ω, (∫ s in Icc (0 : ℝ) T, g s.toNNReal ω) ∂P := by
  have hsm : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2) :=
    hg_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
  have hprod := integrable_prod_prog_abs hg_prog hg_ae hg_int
  have hprod_swap : Integrable (fun z : ℝ × Ω ↦ g (toIic T z.1).1 z.2)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    have hsw : Integrable
        (fun z : ℝ × Ω ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal z.2) z.1)
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) :=
      (Measure.measurePreserving_swap (μ := volume.restrict (Icc (0 : ℝ) T))
        (ν := P)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hprod
    refine hsw.congr ?_
    have hmem : ∀ᵐ z : ℝ × Ω ∂((volume.restrict (Icc (0 : ℝ) T)).prod P),
        z.1 ∈ Icc (0 : ℝ) T := by
      have h1 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), s ∈ Icc (0 : ℝ) T :=
        ae_restrict_mem measurableSet_Icc
      exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    filter_upwards [hmem] with z hz
    rw [Set.indicator_of_mem hz, toIic_val_of_mem hz]
  have hint_amb : Integrable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2) (prodAmbMeasure P T) := by
    rw [prodAmbMeasure_eq_map P T]
    exact (integrable_map_measure hsm.aestronglyMeasurable
      ((measurable_toIic T).prodMap measurable_id).aemeasurable).mpr hprod_swap
  refine ⟨hint_amb, ?_⟩
  rw [integral_prodAmbMeasure hsm.aestronglyMeasurable, integral_prod_symm _ hprod_swap]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [toIic_val_of_mem hs])

/-- **Uniform-in-`n` exponential energy, `L^p(V)`, `L^q(V*)`, and Hilbert–Schmidt a priori bounds**
for any exact finite-dimensional Galerkin SDE solution on `galerkinHilbert ι d n`. -/
theorem galerkin_exp_apriori_bounds {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P)
    {X I : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hb_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (X s ω)))
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω))
      (Icc (0 : ℝ) T))
    (hbX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω),
        X s.toNNReal ω⟫_ℝ|) P)
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (X s ω)) I)
    (hrep : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
        (∫ s in Icc (0 : ℝ) t,
          galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω)) +
        I t ω)
    (hjX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T))
    (hjX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) P) :
    let E₀ : ℝ := ∫ ω, ‖X₀ ω‖ ^ 2 ∂P
    let Ef : ℝ := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
    let CH : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef)
    let CV : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef) / θ
    let CA : ℝ := Ef + Cgrow * CV
    let CB : ℝ := K * (T : ℝ) * CH + 3 * Ef + (2 * Cgrow + 2) * CV
    (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ CH) ∧
    (∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
        (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
        (p / (p - 1))) P ∧
    (∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
        (p / (p - 1))) ∂P ≤ CA) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
        (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
        (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) P ∧
    (∫ ω, (∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
        (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) ∂P ≤ CB) := by
  classical
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let b : ℝ≥0 → Ω → Hn := fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (X s ω)
  let σ : ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (X s ω)
  have hK : 0 ≤ K := hadm.monotonicityConst_nonneg
  have hθ : 0 < θ := hadm.coercivityConst_pos
  have hp : 1 < p := hadm.one_lt_exp
  have hC : 0 ≤ Cgrow := hadm.growthConst_nonneg
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = Hn.orthogonalProjectionOnto (X₀ ω) :=
    hrep.mono fun ω hω ↦ by
      have h0 := hω 0 zero_le
      rw [NNReal.coe_zero, Icc_self, Measure.restrict_eq_zero.mpr Real.volume_singleton,
        integral_zero_measure, add_zero, hI.eval_zero ω, add_zero] at h0
      exact h0
  have hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T,
      X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω := by
    filter_upwards [hrep, hX0_ae] with ω hω h0 r hr
    rw [h0]; exact hω r hr
  have hX0_le : ∫ ω, ‖X 0 ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
    refine integral_mono_ae (hX.memLp_eval zero_le).norm.integrable_sq
      hX₀_lp.norm.integrable_sq (hX0_ae.mono fun ω h0 ↦ ?_)
    dsimp only
    rw [h0]
    have hnorm : ‖Hn.orthogonalProjectionOnto (X₀ ω)‖ ≤ ‖X₀ ω‖ :=
      (Hn.orthogonalProjectionOnto.le_opNorm (X₀ ω)).trans
        (mul_le_of_le_one_left (norm_nonneg _) Hn.orthogonalProjectionOnto_norm_le)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hg_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ 2 * ⟪b r ω, X r ω⟫_ℝ + (σ r ω).hilbertSchmidtNorm ^ 2) := fun r hr ↦
    ((hb_prog r hr).inner (hX.isStronglyProgressiveOn r hr)).const_mul 2 |>.add
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) r hr)
  have hg_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ |2 * ⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ +
        (σ s.toNNReal ω).hilbertSchmidtNorm ^ 2|) (Icc (0 : ℝ) T) := by
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hσω
    have h1 := ((integrableOn_inner_of_continuousOn_sde (b := fun r ↦ b r ω) hbω
      (hX.continuousOn_path ω)).const_mul 2).add hσω
    exact h1.norm
  have hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |2 * ⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ +
        (σ s.toNNReal ω).hilbertSchmidtNorm ^ 2|) P := by
    have habs_prog : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ |2 * ⟪b r ω, X r ω⟫_ℝ + (σ r ω).hilbertSchmidtNorm ^ 2|) :=
      fun r hr ↦ continuous_abs.comp_stronglyMeasurable (hg_prog r hr)
    have hsm := (habs_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hbX_int.const_mul 2).fun_add hI.integrable_integral_hilbertSchmidtNorm_sq).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hσω
    have h1_int : IntegrableOn (fun s : ℝ ↦ 2 * |⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ|)
        (Icc (0 : ℝ) T) :=
      (integrableOn_inner_of_continuousOn_sde (b := fun r ↦ b r ω) hbω
        (hX.continuousOn_path ω)).abs.const_mul 2
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul, ← integral_add h1_int hσω]
    refine setIntegral_mono_on (((integrableOn_inner_of_continuousOn_sde (b := fun r ↦ b r ω) hbω
      (hX.continuousOn_path ω)).const_mul 2).add hσω).norm (h1_int.fun_add hσω) measurableSet_Icc
      fun s _ ↦ (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_of_nonneg zero_le_two,
          abs_of_nonneg (sq_nonneg (σ s.toNNReal ω).hilbertSchmidtNorm)])
  have hg_swap := integral_setIntegral_swap_abs hg_prog hg_ae hg_int
  have hf_ae_abs : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |f s.toNNReal ω|) (Icc (0 : ℝ) T) :=
    hadm.ae_integrableOn_forcing.mono fun ω hω ↦ hω.congr_fun
      (fun s hs ↦ (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        ω)).symm) measurableSet_Icc
  have hf_int_abs : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |f s.toNNReal ω|) P :=
    hadm.integrable_integral_forcing.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦
        (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm)
  have hf_swap := integral_setIntegral_swap_abs hadm.isStronglyProgressiveOn_forcing
    hf_ae_abs hf_int_abs
  have hjX_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖j (X r ω)‖ ^ p) := fun r hr ↦
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p)).comp_stronglyMeasurable
      (j.continuous.comp_stronglyMeasurable (hX.isStronglyProgressiveOn r hr))
  have hjX_ae_abs : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ |‖j (X s.toNNReal ω)‖ ^ p|) (Icc (0 : ℝ) T) :=
    hjX_ae.mono fun ω hω ↦ hω.congr_fun
      (fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)).symm) measurableSet_Icc
  have hjX_int_abs : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖j (X s.toNNReal ω)‖ ^ p|) P :=
    hjX_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)).symm)
  have hjX_swap := integral_setIntegral_swap_abs hjX_prog hjX_ae_abs hjX_int_abs
  have hXsq_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖X r ω‖ ^ 2) := fun r hr ↦
    (continuous_norm.pow 2).comp_stronglyMeasurable (hX.isStronglyProgressiveOn r hr)
  have hXsq_int_path : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
    fun ω ↦ ((continuous_norm.pow 2).comp_continuousOn ((hX.continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hXsq_ae_abs : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖X s.toNNReal ω‖ ^ 2|) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ (hXsq_int_path ω).norm
  have hXsq_int_abs : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖X s.toNNReal ω‖ ^ 2|) P := by
    have hsm := (hXsq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hX.memLp_sSup_norm.integrable_sq).const_mul (T : ℝ)).mono'
      (hsm.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
          (abs_of_nonneg (sq_nonneg _)).symm)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    have hle : ∫ s in Icc (0 : ℝ) T, |‖X s.toNNReal ω‖ ^ 2| ≤
        ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Iic T)) ^ 2 := by
      refine setIntegral_mono_on (hXsq_int_path ω).norm
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
          (hX.continuousOn_path ω)) 2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have hXsq_swap := integral_setIntegral_swap_abs hXsq_prog hXsq_ae_abs hXsq_int_abs
  have hcoer_t : ∀ t ≤ T,
      Real.exp (-K * (t : ℝ)) * (∫ ω, ‖X t ω‖ ^ 2 ∂P) +
        θ * Real.exp (-K * (T : ℝ)) * (∫ ω, (∫ s in Icc (0 : ℝ) t, ‖j (X s.toNNReal ω)‖ ^ p) ∂P) ≤
      (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P := by
    intro t ht
    have hito := integral_exp_neg_mul_norm_sq_hilbert hβ ht K hX hb_prog hb_ae hbX_int hI hrep0
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hstep_r : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
        Real.exp (-K * r) * ((∫ ω, (2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
            (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) - K * ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P) ≤
          (∫ ω, f r.toNNReal ω ∂P) -
            θ * Real.exp (-K * (T : ℝ)) * (∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub hg_swap.1,
        ae_restrict_of_ae_restrict_of_subset hsub hf_swap.1,
        ae_restrict_of_ae_restrict_of_subset hsub hjX_swap.1] with r hr hg_r hf_r hj_r
      have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      have hXr_int : Integrable (fun ω ↦ ‖X r.toNNReal ω‖ ^ 2) P :=
        (hX.memLp_eval hrT).norm.integrable_sq
      have hpt : ∀ ω, (2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
            (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) - K * ‖X r.toNNReal ω‖ ^ 2 ≤
          f r.toNNReal ω - θ * ‖j (X r.toNNReal ω)‖ ^ p := fun ω ↦ by
        have hco := (hadm.isVariationalCoercive hrT ω).coercive_bound (j (X r.toNNReal ω))
        have hι : ‖ι (j (X r.toNNReal ω))‖ = ‖X r.toNNReal ω‖ := by
          rw [embed_galerkinLift]; rfl
        have hb_eq : ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ =
            A r.toNNReal ω (j (X r.toNNReal ω)) (j (X r.toNNReal ω)) :=
          inner_galerkinDriftVec ι hadm.injective_embed d n (A r.toNNReal ω) _ _
        have hσ_le : (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            (B r.toNNReal ω (j (X r.toNNReal ω))).hilbertSchmidtNorm ^ 2 :=
          pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (hilbertSchmidtNorm_galerkinDiffOp_le ι hadm.injective_embed d n
              ((hadm.isVariationalMonotone hrT ω).isHilbertSchmidt _)) 2
        rw [hι] at hco; rw [hb_eq]; linarith
      have hint_ineq : (∫ ω, (2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
            (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) - K * ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P ≤
          (∫ ω, f r.toNNReal ω ∂P) - θ * ∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P := by
        rw [← integral_const_mul, ← integral_sub hg_r (hXr_int.const_mul K),
          ← integral_const_mul, ← integral_sub hf_r (hj_r.const_mul θ)]
        exact integral_mono (hg_r.sub (hXr_int.const_mul K)) (hf_r.sub (hj_r.const_mul θ)) hpt
      have hexp_le1 : Real.exp (-K * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      have hexp_ge : Real.exp (-K * (T : ℝ)) ≤ Real.exp (-K * r) :=
        Real.exp_le_exp.mpr (by nlinarith [hr.2, NNReal.coe_le_coe.mpr ht])
      have hf_nn : 0 ≤ ∫ ω, f r.toNNReal ω ∂P :=
        integral_nonneg fun ω ↦ hadm.forcing_nonneg hrT ω
      have hj_nn : 0 ≤ ∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      calc Real.exp (-K * r) * ((∫ ω, (2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
              (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) - K * ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P)
          ≤ Real.exp (-K * r) * ((∫ ω, f r.toNNReal ω ∂P) -
              θ * ∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P) :=
            mul_le_mul_of_nonneg_left hint_ineq (Real.exp_pos _).le
        _ = Real.exp (-K * r) * (∫ ω, f r.toNNReal ω ∂P) -
              θ * Real.exp (-K * r) * (∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P) := by ring
        _ ≤ 1 * (∫ ω, f r.toNNReal ω ∂P) -
              θ * Real.exp (-K * (T : ℝ)) * (∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P) := by
            have h1 := mul_le_mul_of_nonneg_right hexp_le1 hf_nn
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hθ.le) hj_nn
            linarith
        _ = (∫ ω, f r.toNNReal ω ∂P) -
              θ * Real.exp (-K * (T : ℝ)) * (∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P) := by ring
    have hL_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-K * r) *
        ((∫ ω, (2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
          (σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) - K * ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P))
        (Icc (0 : ℝ) t) := by
      have hdiff := (hg_swap.2.1.mono_set hsub).sub ((hXsq_swap.2.1.mono_set hsub).const_mul K)
      refine (hdiff.norm.const_mul 1).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          hdiff.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
    have hR_int : IntegrableOn (fun r : ℝ ↦ (∫ ω, f r.toNNReal ω ∂P) -
        θ * Real.exp (-K * (T : ℝ)) * (∫ ω, ‖j (X r.toNNReal ω)‖ ^ p ∂P)) (Icc (0 : ℝ) t) :=
      (hf_swap.2.1.mono_set hsub).sub ((hjX_swap.2.1.mono_set hsub).const_mul _)
    have hmono := integral_mono_ae hL_int hR_int hstep_r
    rw [integral_sub (hf_swap.2.1.mono_set hsub) ((hjX_swap.2.1.mono_set hsub).const_mul _),
      integral_const_mul, ← hf_swap.2.2 t ht, ← hjX_swap.2.2 t ht] at hmono
    have hf_leT : ∫ ω, (∫ s in Icc (0 : ℝ) t, f s.toNNReal ω) ∂P ≤
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P := by
      refine integral_mono_ae ?_ hadm.integrable_integral_forcing ?_
      · have hsm := (hadm.isStronglyProgressiveOn_forcing.stronglyMeasurable_setIntegral_Icc
          ht).mono (ℱ.le t)
        refine hadm.integrable_integral_forcing.mono' hsm.aestronglyMeasurable
          (hadm.ae_integrableOn_forcing.mono fun ω hω ↦ ?_)
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
          hadm.forcing_nonneg ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω)]
        exact setIntegral_mono_set hω ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) (Eventually.of_forall hsub)
      · exact hadm.ae_integrableOn_forcing.mono fun ω hω ↦
          setIntegral_mono_set hω ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
            hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
            (Eventually.of_forall hsub)
    linarith
  have hCH : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) := by
    intro t ht
    have h1 := hcoer_t t ht
    have h2 : 0 ≤ θ * Real.exp (-K * (T : ℝ)) *
        ∫ ω, (∫ s in Icc (0 : ℝ) t, ‖j (X s.toNNReal ω)‖ ^ p) ∂P :=
      mul_nonneg (mul_nonneg hθ.le (Real.exp_pos _).le)
        (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have h3 : Real.exp (-K * (T : ℝ)) * ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        Real.exp (-K * (t : ℝ)) * ∫ ω, ‖X t ω‖ ^ 2 ∂P :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr ht]))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h4 : Real.exp (-K * (T : ℝ)) * ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (K * (T : ℝ))).le
    rwa [← mul_assoc, ← Real.exp_add, show K * (T : ℝ) + -K * (T : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at h5
  have hCV : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤
      Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) / θ := by
    have h1 := hcoer_t T le_rfl
    have h2 : 0 ≤ Real.exp (-K * (T : ℝ)) * ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have h3 : θ * Real.exp (-K * (T : ℝ)) *
        ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤
        (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P := by linarith
    rw [le_div_iff₀ hθ]
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (K * (T : ℝ))).le
    calc (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P) * θ
        = Real.exp (K * (T : ℝ)) * (θ * Real.exp (-K * (T : ℝ)) *
            ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P) := by
          have : Real.exp (K * (T : ℝ)) * Real.exp (-K * (T : ℝ)) = 1 := by
            rw [← Real.exp_add, show K * (T : ℝ) + -K * (T : ℝ) = 0 by ring, Real.exp_zero]
          calc _ = (Real.exp (K * (T : ℝ)) * Real.exp (-K * (T : ℝ))) *
                ((∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P) * θ) := by
                rw [this, one_mul]
            _ = _ := by ring
      _ ≤ _ := h4
  have hA_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ ‖A r ω (j (X r ω))‖ ^ (p / (p - 1))) := by
    let dV : ℕ → V := TopologicalSpace.denseSeq V
    have hdV : DenseRange dV := TopologicalSpace.denseRange_denseSeq V
    have hnorm_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖A r ω (j (X r ω))‖) := by
      intro t ht
      have hsup : ∀ q : Iic t × Ω,
          ‖A q.1.1 q.2 (j (X q.1.1 q.2))‖ =
            (⨆ k : ℕ, ENNReal.ofReal
              (if dV k = 0 then 0
                else |A q.1.1 q.2 (j (X q.1.1 q.2)) (dV k)| / ‖dV k‖)).toReal := by
        intro q
        let φ : StrongDual ℝ V := A q.1.1 q.2 (j (X q.1.1 q.2))
        have hle_iSup : ENNReal.ofReal ‖φ‖ ≤
            ⨆ k : ℕ, ENNReal.ofReal (if dV k = 0 then 0 else |φ (dV k)| / ‖dV k‖) := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          by_cases hφ0 : ‖φ‖ = 0
          · simp [hφ0]
          · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ0)
            by_cases hεtop : ε = ∞
            · simp [hεtop]
            · have hδ_pos : 0 < min (ε.toReal / 2) (‖φ‖ / 2) :=
                lt_min (div_pos (ENNReal.toReal_pos hε.ne' hεtop) two_pos) (div_pos hφ_pos two_pos)
              obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 ∧
                  ‖φ‖ - min (ε.toReal / 2) (‖φ‖ / 2) < |φ v| / ‖v‖ := by
                by_contra hno
                push Not at hno
                have hle_op : ‖φ‖ ≤ ‖φ‖ - min (ε.toReal / 2) (‖φ‖ / 2) := by
                  refine ContinuousLinearMap.opNorm_le_bound φ
                    (by linarith [min_le_right (ε.toReal / 2) (‖φ‖ / 2)]) fun w ↦ ?_
                  by_cases hw : w = 0
                  · simp [hw]
                  · have h1 := hno w hw
                    rw [Real.norm_eq_abs]
                    exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mp h1
                linarith
              have hopen : IsOpen {w : V | w ≠ 0 ∧
                  ‖φ‖ - min (ε.toReal / 2) (‖φ‖ / 2) < |φ w| / ‖w‖} :=
                isOpen_iff_mem_nhds.mpr fun w hw ↦
                  Filter.inter_mem (isOpen_ne.mem_nhds hw.1)
                    (((continuous_abs.comp φ.continuous).continuousAt.div
                      continuous_norm.continuousAt (norm_pos_iff.mpr hw.1).ne').eventually
                      (Ioi_mem_nhds hw.2))
              obtain ⟨k, hk⟩ := hdV.exists_mem_open hopen ⟨v, hv⟩
              have hle1 : ENNReal.ofReal ‖φ‖ ≤
                  ENNReal.ofReal (|φ (dV k)| / ‖dV k‖) + ε := by
                have hε_eq : ε = ENNReal.ofReal ε.toReal := (ENNReal.ofReal_toReal hεtop).symm
                rw [hε_eq, ← ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (norm_nonneg _))
                  ENNReal.toReal_nonneg]
                refine ENNReal.ofReal_le_ofReal ?_
                linarith [hk.2, min_le_left (ε.toReal / 2) (‖φ‖ / 2)]
              refine hle1.trans (add_le_add ?_ le_rfl)
              refine le_iSup_of_le k ?_
              simp [hk.1]
        have hiSup_le : (⨆ k : ℕ, ENNReal.ofReal
            (if dV k = 0 then 0 else |φ (dV k)| / ‖dV k‖)) ≤ ENNReal.ofReal ‖φ‖ := by
          refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
          split_ifs with h0
          · exact norm_nonneg _
          · exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (φ.le_opNorm (dV k))
        have heq := le_antisymm hle_iSup hiSup_le
        rw [← heq, ENNReal.toReal_ofReal (norm_nonneg _)]
      have hmeas : @Measurable (Iic t × Ω) ℝ (Subtype.instMeasurableSpace.prod (ℱ t)) _
          (fun q ↦ ‖A q.1.1 q.2 (j (X q.1.1 q.2))‖) := by
        have hfun : (fun q : Iic t × Ω ↦ ‖A q.1.1 q.2 (j (X q.1.1 q.2))‖) =
            fun q ↦ (⨆ k : ℕ, ENNReal.ofReal
              (if dV k = 0 then 0 else |A q.1.1 q.2 (j (X q.1.1 q.2)) (dV k)| / ‖dV k‖)).toReal :=
          funext hsup
        rw [hfun]
        refine Measurable.ennreal_toReal (Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp ?_)
        by_cases hk : dV k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hcomp := hadm.isStronglyProgressiveOn_drift_comp (u := fun s ω ↦ j (X s ω))
            (fun s hs ↦ j.continuous.comp_stronglyMeasurable (hX.isStronglyProgressiveOn s hs))
            (dV k) t ht
          exact (continuous_abs.measurable.comp hcomp.measurable).div_const ‖dV k‖
      exact hmeas.stronglyMeasurable
    exact fun r hr ↦ (continuous_id.rpow_const (fun _ ↦ Or.inr (by
      have : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
      exact this.le))).comp_stronglyMeasurable (hnorm_prog r hr)
  have hA_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖A s.toNNReal ω (j (X s.toNNReal ω))‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae] with ω hfω hjω
    refine (hfω.add (hjω.const_mul Cgrow)).mono'
      (stronglyMeasurable_eval_of_progressive hA_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hadm.growth_bound (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (j (X s.toNNReal ω))
  have hA_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (j (X s.toNNReal ω))‖ ^ (p / (p - 1))) P := by
    have hsm := (hA_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hadm.integrable_integral_forcing.fun_add (hjX_int.const_mul Cgrow)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae, hA_ae] with ω hfω hjω hAω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← integral_const_mul, ← integral_add hfω (hjω.const_mul Cgrow)]
    exact setIntegral_mono_on hAω (hfω.add (hjω.const_mul Cgrow)) measurableSet_Icc fun s hs ↦
      hadm.growth_bound (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (j (X s.toNNReal ω))
  have hCA : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (j (X s.toNNReal ω))‖ ^ (p / (p - 1))) ∂P ≤
      (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
        Cgrow * (Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
          ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) / θ) := by
    have hle : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖A s.toNNReal ω (j (X s.toNNReal ω))‖ ^ (p / (p - 1))) ∂P ≤
        (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
          Cgrow * ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P := by
      rw [← integral_const_mul, ← integral_add hadm.integrable_integral_forcing
        (hjX_int.const_mul Cgrow)]
      refine integral_mono_ae hA_int
        (hadm.integrable_integral_forcing.fun_add (hjX_int.const_mul Cgrow)) ?_
      filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae, hA_ae] with ω hfω hjω hAω
      rw [← integral_const_mul, ← integral_add hfω (hjω.const_mul Cgrow)]
      exact setIntegral_mono_on hAω (hfω.add (hjω.const_mul Cgrow)) measurableSet_Icc fun s hs ↦
        hadm.growth_bound (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (j (X s.toNNReal ω))
    linarith [mul_le_mul_of_nonneg_left hCV hC]
  have hB_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ (B r ω (j (X r ω))).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
      (hadm.isStronglyProgressiveOn_diffusion_comp
        (fun r hr ↦ j.continuous.comp_stronglyMeasurable (hX.isStronglyProgressiveOn r hr)))
      (fun r hr ω ↦ (hadm.isVariationalMonotone hr ω).isHilbertSchmidt _)
  have hB_pt : ∀ r ≤ T, ∀ ω,
      (B r ω (j (X r ω))).hilbertSchmidtNorm ^ 2 ≤
        K * ‖X r ω‖ ^ 2 + 3 * f r ω + (2 * Cgrow + 2) * ‖j (X r ω)‖ ^ p := by
    intro r hr ω
    have h1 := hilbertSchmidtNorm_sq_le_of_coercive_growth hp (hadm.forcing_nonneg hr ω) hC
      (hadm.isVariationalCoercive hr ω) (hadm.growth_bound hr ω) (j (X r ω))
    have hι : ‖ι (j (X r ω))‖ = ‖X r ω‖ := by rw [embed_galerkinLift]; rfl
    rwa [hι] at h1
  have hB_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (B s.toNNReal ω (j (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae] with ω hfω hjω
    refine ((((hXsq_int_path ω).const_mul K).fun_add (hfω.const_mul 3)).fun_add
      (hjω.const_mul (2 * Cgrow + 2))).mono'
      (stronglyMeasurable_eval_of_progressive hB_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB_pt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hXsq_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) P :=
    hXsq_int_abs.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ abs_of_nonneg (sq_nonneg _))
  have hB_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (j (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hB_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (((hXsq_int.const_mul K).fun_add
        (hadm.integrable_integral_forcing.const_mul 3)).fun_add
        (hjX_int.const_mul (2 * Cgrow + 2))).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae, hB_ae] with ω hfω hjω hBω
    have hXω := hXsq_int_path ω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hXω.const_mul K) (hfω.const_mul 3),
      ← integral_add ((hXω.const_mul K).fun_add (hfω.const_mul 3))
        (hjω.const_mul (2 * Cgrow + 2))]
    exact setIntegral_mono_on hBω
      (((hXω.const_mul K).fun_add (hfω.const_mul 3)).fun_add (hjω.const_mul (2 * Cgrow + 2)))
      measurableSet_Icc fun s hs ↦ hB_pt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hXsq_bd : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P ≤
      (T : ℝ) * (Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P)) := by
    rw [hXsq_swap.2.2 T le_rfl]
    refine (setIntegral_mono_on hXsq_swap.2.1 (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc
      fun s hs ↦ hCH s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have hCB : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (j (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) ∂P ≤
      K * (T : ℝ) * (Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P)) +
        3 * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
        (2 * Cgrow + 2) * (Real.exp (K * (T : ℝ)) * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
          ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) / θ) := by
    have hle : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        (B s.toNNReal ω (j (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) ∂P ≤
        K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) +
          3 * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
          (2 * Cgrow + 2) * ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hXsq_int.const_mul K) (hadm.integrable_integral_forcing.const_mul 3),
        ← integral_add ((hXsq_int.const_mul K).fun_add
          (hadm.integrable_integral_forcing.const_mul 3)) (hjX_int.const_mul (2 * Cgrow + 2))]
      refine integral_mono_ae hB_int (((hXsq_int.const_mul K).fun_add
        (hadm.integrable_integral_forcing.const_mul 3)).fun_add
        (hjX_int.const_mul (2 * Cgrow + 2))) ?_
      filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae, hB_ae] with ω hfω hjω hBω
      have hXω := hXsq_int_path ω
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hXω.const_mul K) (hfω.const_mul 3),
        ← integral_add ((hXω.const_mul K).fun_add (hfω.const_mul 3))
          (hjω.const_mul (2 * Cgrow + 2))]
      exact setIntegral_mono_on hBω
        (((hXω.const_mul K).fun_add (hfω.const_mul 3)).fun_add (hjω.const_mul (2 * Cgrow + 2)))
        measurableSet_Icc fun s hs ↦ hB_pt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    have h1 := mul_le_mul_of_nonneg_left hXsq_bd hK
    have h2 := mul_le_mul_of_nonneg_left hCV (by linarith : 0 ≤ 2 * Cgrow + 2)
    linarith
  exact ⟨hCH, hCV, hA_ae, hA_int, hCA, hB_ae, hB_int, hCB⟩

/-- Convert a `(prodAmbMeasure P T)`-a.e. property into a `P`-a.e., `dt|_{[0, T]}`-a.e. property. -/
theorem ae_ae_of_ae_prodAmbMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {p : Set.Iic T × Ω → Prop}
    (hp : ∀ᵐ q ∂(prodAmbMeasure P T), p q) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      p (toIic T s, ω) := by
  have h1 : ∀ᵐ z : ℝ × Ω ∂((volume.restrict (Icc (0 : ℝ) T)).prod P), p (toIic T z.1, z.2) := by
    rw [prodAmbMeasure_eq_map P T] at hp
    exact ae_of_ae_map ((measurable_toIic T).prodMap measurable_id).aemeasurable hp
  have h2 : ∀ᵐ z : Ω × ℝ ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))), p (toIic T z.2, z.1) :=
    (Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict (Icc (0 : ℝ) T))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

/-- Convert a `P`-a.e., `dt|_{[0, T]}`-a.e. property on a measurable predicate into a
`(prodAmbMeasure P T)`-a.e. property. -/
theorem ae_prodAmbMeasure_of_ae_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {p : Set.Iic T × Ω → Prop}
    (hp_meas : MeasurableSet {q : Set.Iic T × Ω | p q})
    (hp : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), p (toIic T s, ω)) :
    ∀ᵐ q ∂(prodAmbMeasure P T), p q := by
  rw [prodAmbMeasure_eq_map P T]
  refine (ae_map_iff ((measurable_toIic T).prodMap measurable_id).aemeasurable hp_meas).mpr ?_
  have hprod : ∀ᵐ z : Ω × ℝ ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))), p (toIic T z.2, z.1) := by
    have hm : MeasurableSet {z : Ω × ℝ | p (toIic T z.2, z.1)} :=
      (((measurable_toIic T).comp measurable_snd).prodMk measurable_fst) hp_meas
    exact Measure.ae_prod_iff_ae_ae hm |>.mpr hp
  exact (Measure.measurePreserving_swap (μ := volume.restrict (Icc (0 : ℝ) T))
    (ν := P)).quasiMeasurePreserving.ae hprod


/-- Two integrable functions into a finite-dimensional real Hilbert space with identical
set-integrals against every basis vector are a.e. equal. -/
theorem ae_eq_of_forall_setIntegral_inner_onb {α E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F G : α → E}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (heq : ∀ (i : Fin (Module.finrank ℝ E)) (W : Set α), MeasurableSet W →
      ∫ x in W, ⟪F x, stdOrthonormalBasis ℝ E i⟫_ℝ ∂μ =
        ∫ x in W, ⟪G x, stdOrthonormalBasis ℝ E i⟫_ℝ ∂μ) :
    F =ᵐ[μ] G := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ x ∂μ, ⟪F x, b i⟫_ℝ = ⟪G x, b i⟫_ℝ := fun i ↦ by
    have hFi : Integrable (fun x ↦ ⟪F x, b i⟫_ℝ) μ :=
      ((innerSL ℝ (b i)).integrable_comp hF).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
    have hGi : Integrable (fun x ↦ ⟪G x, b i⟫_ℝ) μ :=
      ((innerSL ℝ (b i)).integrable_comp hG).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
    exact ae_eq_of_forall_setIntegral_eq_real hFi hGi (fun W hW ↦ heq i W hW)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact b.repr.injective (PiLp.ext fun i ↦ by
    simp only [OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm (F x), real_inner_comm (G x), hx i])

/-- Inner product of two `L^2` Hilbert-valued functions is integrable. -/
theorem integrable_inner_of_memLp_two {α E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

/-- Identifies a progressive `L^p` weak limit `Xbar` on `prodAmbMeasure` with a strongly
progressive process `Xlim` when fixed-time weak limits agree against bounded measurable tests. -/
theorem ae_eq_prodAmb_of_weak_eval {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {p CS2 : ℝ} (hp : 1 < p)
    {Xk : ℕ → ℝ≥0 → Ω → E} {Xbar Xlim : ℝ≥0 → Ω → E}
    (hXk_sup : ∀ k, HasContinuousSupMoment ℱ P T 2 (Xk k))
    (hXk_S2 : ∀ k, ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T)) ^ 2 ∂P ≤ CS2)
    (hXbar_lp : MemLp (fun r : Set.Iic T × Ω ↦ Xbar r.1.1 r.2)
      (ENNReal.ofReal p) (prodAmbMeasure P T))
    (hXlim_prog : IsStronglyProgressiveOn ℱ T Xlim)
    (hXlim_int : Integrable (fun r : Set.Iic T × Ω ↦ Xlim r.1.1 r.2) (prodAmbMeasure P T))
    (hXbar_weak : ∀ ψ : Set.Iic T × Ω → StrongDual ℝ E,
      MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (Xk k r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (Xbar r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hXlim_weak_bdd : ∀ t ≤ T, ∀ Y : Ω → E, StronglyMeasurable Y → (∀ ω, ‖Y ω‖ ≤ 1) →
      Tendsto (fun k ↦ ∫ ω, ⟪Xk k t ω, Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪Xlim t ω, Y ω⟫_ℝ ∂P))) :
    (fun r : Set.Iic T × Ω ↦ Xbar r.1.1 r.2) =ᵐ[prodAmbMeasure P T]
      fun r : Set.Iic T × Ω ↦ Xlim r.1.1 r.2 := by
  classical
  let μa := prodAmbMeasure P T
  have hp_pos : 0 < p := by linarith
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_le_ofReal_iff hp_pos.le).mpr hp.le
  refine ae_eq_of_forall_setIntegral_inner_onb (hXbar_lp.integrable hpE_ge) hXlim_int
    fun i W hW ↦ ?_
  let b := stdOrthonormalBasis ℝ E
  let ψ : Set.Iic T × Ω → StrongDual ℝ E := W.indicator (fun _ ↦ innerSL ℝ (b i))
  have hψ_sm : StronglyMeasurable ψ := stronglyMeasurable_const.indicator hW
  have hψ_top : MemLp ψ ∞ μa := memLp_top_of_bound hψ_sm.aestronglyMeasurable 1
    (Eventually.of_forall fun r ↦ by
      by_cases hr : r ∈ W
      · simp only [ψ, Set.indicator_of_mem hr]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
          exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
      · simp [ψ, hr])
  have hlim_bar := hXbar_weak ψ (hψ_top.mono_exponent le_top)
  let g_k : ℕ → ℝ → ℝ := fun k s ↦ ∫ ω, ψ (toIic T s, ω) (Xk k (toIic T s).1 ω) ∂P
  let g_lim : ℝ → ℝ := fun s ↦ ∫ ω, ψ (toIic T s, ω) (Xlim (toIic T s).1 ω) ∂P
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, Tendsto (fun k ↦ g_k k s) atTop (𝓝 (g_lim s)) := by
    intro s _
    let Y : Ω → E := fun ω ↦ if (toIic T s, ω) ∈ W then b i else 0
    have hW_slice : MeasurableSet {ω : Ω | (toIic T s, ω) ∈ W} :=
      (measurable_const.prodMk measurable_id) hW
    have hY_sm : StronglyMeasurable Y :=
      StronglyMeasurable.ite hW_slice stronglyMeasurable_const stronglyMeasurable_const
    have hY_bd : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω ↦ by
      by_cases hω : (toIic T s, ω) ∈ W
      · simp [Y, hω, b.orthonormal.1 i]
      · simp [Y, hω]
    have hlim_s := hXlim_weak_bdd (toIic T s).1 (toIic T s).2 Y hY_sm hY_bd
    have hcongr_k : ∀ k, g_k k s = ∫ ω, ⟪Xk k (toIic T s).1 ω, Y ω⟫_ℝ ∂P := fun k ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        by_cases hω : (toIic T s, ω) ∈ W <;> simp [ψ, Y, hω, real_inner_comm])
    have hcongr_lim : g_lim s = ∫ ω, ⟪Xlim (toIic T s).1 ω, Y ω⟫_ℝ ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        by_cases hω : (toIic T s, ω) ∈ W <;> simp [ψ, Y, hω, real_inner_comm])
    simp_rw [hcongr_k, hcongr_lim]
    exact hlim_s
  have hψ_apply_sm : ∀ {f : Set.Iic T × Ω → E}, StronglyMeasurable f →
      StronglyMeasurable (fun r ↦ ψ r (f r)) := fun {f} hf ↦ by
    have hEq : (fun r ↦ ψ r (f r)) = W.indicator (fun x ↦ innerSL ℝ (b i) (f x)) :=
      funext fun r ↦ by by_cases hr : r ∈ W <;> simp [ψ, hr]
    rw [hEq]
    exact ((innerSL ℝ (b i)).continuous.comp_stronglyMeasurable hf).indicator hW
  have hg_meas (k : ℕ) : AEStronglyMeasurable (g_k k) (volume.restrict (Icc (0 : ℝ) T)) := by
    have hsm_k : StronglyMeasurable (fun z : ℝ × Ω ↦
        ψ (toIic T z.1, z.2) (Xk k (toIic T z.1).1 z.2)) :=
      (hψ_apply_sm ((hXk_sup k).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).comp_measurable
          ((measurable_toIic T).prodMap measurable_id)
    exact hsm_k.aestronglyMeasurable.integral_prod_right'
  have hg_bd (k : ℕ) : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), ‖g_k k s‖ ≤ Real.sqrt CS2 := by
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∫ ω, ψ (toIic T s, ω) (Xk k (toIic T s).1 ω) ∂P|
        ≤ ∫ ω, ‖ψ (toIic T s, ω) (Xk k (toIic T s).1 ω)‖ ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ‖Xk k (toIic T s).1 ω‖ ∂P := by
          have hint1 : Integrable (fun ω ↦ ‖ψ (toIic T s, ω) (Xk k (toIic T s).1 ω)‖) P := by
            have hsm_ω : StronglyMeasurable (fun ω ↦
                ‖ψ (toIic T s, ω) (Xk k (toIic T s).1 ω)‖) :=
              continuous_norm.comp_stronglyMeasurable
                ((hψ_apply_sm ((hXk_sup k).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
                  (progMeasurableSpace_le ℱ T))).comp_measurable
                    (measurable_const.prodMk measurable_id))
            refine (((hXk_sup k).memLp_eval (toIic T s).2).integrable one_le_two).norm.mono'
              hsm_ω.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            by_cases hω : (toIic T s, ω) ∈ W
            · simp only [ψ, Set.indicator_of_mem hω, innerSL_apply_apply, Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
            · simp [ψ, hω]
          refine integral_mono hint1
            (((hXk_sup k).memLp_eval (toIic T s).2).integrable one_le_two).norm fun ω ↦ ?_
          by_cases hω : (toIic T s, ω) ∈ W
          · simp only [ψ, Set.indicator_of_mem hω, innerSL_apply_apply, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
          · simp [ψ, hω]
      _ ≤ Real.sqrt (∫ ω, ‖Xk k (toIic T s).1 ω‖ ^ 2 ∂P) := by
          refine Real.le_sqrt_of_sq_le ?_
          let c : ℝ := ∫ ω, ‖Xk k (toIic T s).1 ω‖ ∂P
          have hf1 : Integrable (fun ω ↦ ‖Xk k (toIic T s).1 ω‖) P :=
            (((hXk_sup k).memLp_eval (toIic T s).2).integrable one_le_two).norm
          have hf2 : Integrable (fun ω ↦ ‖Xk k (toIic T s).1 ω‖ ^ 2) P :=
            ((hXk_sup k).memLp_eval (toIic T s).2).norm.integrable_sq
          have hnn : 0 ≤ ∫ ω, ((‖Xk k (toIic T s).1 ω‖ ^ 2 -
              2 * c * ‖Xk k (toIic T s).1 ω‖) + c ^ 2) ∂P :=
            integral_nonneg fun ω ↦ by
              simp only [Pi.zero_apply]
              nlinarith [sq_nonneg (‖Xk k (toIic T s).1 ω‖ - c)]
          have hsub : Integrable
              (fun ω ↦ ‖Xk k (toIic T s).1 ω‖ ^ 2 - 2 * c * ‖Xk k (toIic T s).1 ω‖) P :=
            (hf2.sub (hf1.const_mul (2 * c))).congr (Eventually.of_forall fun _ ↦ rfl)
          rw [integral_add hsub (integrable_const (c ^ 2)),
            integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
            probReal_univ, one_smul] at hnn
          nlinarith
      _ ≤ Real.sqrt CS2 := Real.sqrt_le_sqrt
          ((integral_mono ((hXk_sup k).memLp_eval (toIic T s).2).norm.integrable_sq
            (hXk_sup k).memLp_sSup_norm.integrable_sq fun ω ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_le_sSup_image_Iic (toIic T s).2
                  ((hXk_sup k).continuousOn_path ω)) 2).trans (hXk_S2 k))
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ Real.sqrt CS2) hg_meas
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg_bd
    ((ae_restrict_mem measurableSet_Icc).mono hpt)
  have hFub_k (k : ℕ) : ∫ r, ψ r (Xk k r.1.1 r.2) ∂μa = ∫ s in Icc (0 : ℝ) T, g_k k s := by
    have hsm_k := hψ_apply_sm
      ((hXk_sup k).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))
    have hXk_int : Integrable (fun r : Set.Iic T × Ω ↦ Xk k r.1.1 r.2) μa := by
      have hnp : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖Xk k r ω‖) := fun r hr ↦
        continuous_norm.comp_stronglyMeasurable ((hXk_sup k).isStronglyProgressiveOn r hr)
      have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖Xk k s.toNNReal ω‖|) (Icc (0 : ℝ) T) :=
        Eventually.of_forall fun ω ↦
          (continuous_norm.comp_continuousOn (((hXk_sup k).continuousOn_path ω).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc.norm
      have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖Xk k s.toNNReal ω‖|) P := by
        have hnp_abs : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |‖Xk k r ω‖|) := fun r hr ↦
          continuous_abs.comp_stronglyMeasurable (hnp r hr)
        have hsm_i := (hnp_abs.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine (((hXk_sup k).memLp_sSup_norm.integrable one_le_two).const_mul (T : ℝ)).mono'
          hsm_i.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
        have hpath : IntegrableOn (fun s : ℝ ↦ |‖Xk k s.toNNReal ω‖|) (Icc (0 : ℝ) T) :=
          (continuous_norm.comp_continuousOn (((hXk_sup k).continuousOn_path ω).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc.norm
        have hle : ∫ s in Icc (0 : ℝ) T, |‖Xk k s.toNNReal ω‖| ≤
            ∫ _ in Icc (0 : ℝ) T, sSup ((fun r : ℝ≥0 ↦ ‖Xk k r ω‖) '' Iic T) :=
          setIntegral_mono_on hpath (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦ by
              rw [abs_of_nonneg (norm_nonneg _)]
              exact norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                ((hXk_sup k).continuousOn_path ω)
        refine hle.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
      exact (integrable_norm_iff ((hXk_sup k).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T)).aestronglyMeasurable).mp
        (integrable_prodAmb_of_iterated_abs (g := fun r ω ↦ ‖Xk k r ω‖) hnp hae hint).1
    have hint_k : Integrable (fun r : Set.Iic T × Ω ↦ ψ r (Xk k r.1.1 r.2)) μa := by
      refine hXk_int.norm.mono' hsm_k.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ W
      · simp only [ψ, Set.indicator_of_mem hr, innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
      · simp [ψ, hr]
    have hprod_k : Integrable (fun z : ℝ × Ω ↦ ψ (toIic T z.1, z.2) (Xk k (toIic T z.1).1 z.2))
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
      rw [show μa = Measure.map (Prod.map (toIic T) id)
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) from prodAmbMeasure_eq_map P T] at hint_k
      exact (integrable_map_measure hsm_k.aestronglyMeasurable
        ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hint_k
    rw [integral_prodAmbMeasure hsm_k.aestronglyMeasurable, integral_prod _ hprod_k]
  have hFub_lim : ∫ r, ψ r (Xlim r.1.1 r.2) ∂μa = ∫ s in Icc (0 : ℝ) T, g_lim s := by
    have hsm_l := hψ_apply_sm
      (hXlim_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
    have hint_l : Integrable (fun r : Set.Iic T × Ω ↦ ψ r (Xlim r.1.1 r.2)) μa := by
      refine hXlim_int.norm.mono' hsm_l.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ W
      · simp only [ψ, Set.indicator_of_mem hr, innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
      · simp [ψ, hr]
    have hprod_l : Integrable (fun z : ℝ × Ω ↦ ψ (toIic T z.1, z.2) (Xlim (toIic T z.1).1 z.2))
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
      rw [show μa = Measure.map (Prod.map (toIic T) id)
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) from prodAmbMeasure_eq_map P T] at hint_l
      exact (integrable_map_measure hsm_l.aestronglyMeasurable
        ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hint_l
    rw [integral_prodAmbMeasure hsm_l.aestronglyMeasurable, integral_prod _ hprod_l]
  have hlim_Xlim : Tendsto (fun k ↦ ∫ r, ψ r (Xk k r.1.1 r.2) ∂μa) atTop
      (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂μa)) := by
    simp_rw [hFub_k, hFub_lim]; exact hdct
  have heq := tendsto_nhds_unique hlim_bar hlim_Xlim
  have hW1 : ∫ r, ψ r (Xbar r.1.1 r.2) ∂μa = ∫ r in W, ⟪Xbar r.1.1 r.2, b i⟫_ℝ ∂μa := by
    rw [← integral_indicator hW]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ W <;> simp [ψ, hr, real_inner_comm]
  have hW2 : ∫ r, ψ r (Xlim r.1.1 r.2) ∂μa = ∫ r in W, ⟪Xlim r.1.1 r.2, b i⟫_ℝ ∂μa := by
    rw [← integral_indicator hW]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ W <;> simp [ψ, hr, real_inner_comm]
  rw [← hW1, ← hW2, heq]

/-- Product-measure form of the exponentially weighted expected Hilbert-space Itô identity
`integral_exp_neg_mul_norm_sq_hilbert` on `prodAmbMeasure P T`. -/
theorem integral_exp_neg_mul_norm_sq_prodAmb {Ω κ U H' : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0} (lam : ℝ)
    {Y b : ℝ≥0 → Ω → H'}
    (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_prog : IsStronglyProgressiveOn ℱ T b)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    (hbY_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ|) P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H')} {I : ℝ≥0 → Ω → H'}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hrep : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω) :
    Integrable (fun r : Set.Iic T × Ω ↦ Real.exp (-lam * (r.1.1 : ℝ)) *
        (2 * ⟪b r.1.1 r.2, Y r.1.1 r.2⟫_ℝ +
          (Φ r.1.1 r.2).hilbertSchmidtNorm ^ 2 - lam * ‖Y r.1.1 r.2‖ ^ 2))
      (prodAmbMeasure P T) ∧
      Real.exp (-lam * (T : ℝ)) * (∫ ω, ‖Y T ω‖ ^ 2 ∂P) - (∫ ω, ‖Y 0 ω‖ ^ 2 ∂P) =
        ∫ r : Set.Iic T × Ω, Real.exp (-lam * (r.1.1 : ℝ)) *
          (2 * ⟪b r.1.1 r.2, Y r.1.1 r.2⟫_ℝ +
            (Φ r.1.1 r.2).hilbertSchmidtNorm ^ 2 - lam * ‖Y r.1.1 r.2‖ ^ 2)
          ∂(prodAmbMeasure P T) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let g₁ : ℝ≥0 → Ω → ℝ := fun r ω ↦ 2 * ⟪b r ω, Y r ω⟫_ℝ + (Φ r ω).hilbertSchmidtNorm ^ 2
  let g : ℝ≥0 → Ω → ℝ := fun r ω ↦ g₁ r ω - lam * ‖Y r ω‖ ^ 2
  let w : ℝ≥0 → Ω → ℝ := fun r ω ↦ Real.exp (-lam * (r : ℝ)) * g r ω
  have hg₁_prog : IsStronglyProgressiveOn ℱ T g₁ := fun r hr ↦
    ((hb_prog r hr).inner (hY.isStronglyProgressiveOn r hr)).const_mul 2 |>.add
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) r hr)
  have hY2_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖Y r ω‖ ^ 2) := fun r hr ↦
    (continuous_norm.pow 2).comp_stronglyMeasurable (hY.isStronglyProgressiveOn r hr)
  have hg_prog : IsStronglyProgressiveOn ℱ T g := fun r hr ↦
    (hg₁_prog r hr).sub ((hY2_prog r hr).const_mul lam)
  have hexp_prog : IsStronglyProgressiveOn ℱ T (fun r _ ↦ Real.exp (-lam * (r : ℝ))) := fun t _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
      continuous_subtype_val).measurable.comp
        (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  have hw_prog : IsStronglyProgressiveOn ℱ T w := fun r hr ↦ (hexp_prog r hr).mul (hg_prog r hr)
  have hY2_path : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖Y s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := fun ω ↦
    ((continuous_norm.pow 2).comp_continuousOn ((hY.continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hY2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Y s.toNNReal ω‖ ^ 2) P := by
    have hsm := (hY2_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hY.memLp_sSup_norm.integrable_sq).const_mul (T : ℝ)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle : ∫ s in Icc (0 : ℝ) T, ‖Y s.toNNReal ω‖ ^ 2 ≤
        ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Y r ω‖) '' Iic T)) ^ 2 :=
      setIntegral_mono_on (hY2_path ω) (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
            (hY.continuousOn_path ω)) 2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have hg₁_ae_abs : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g₁ s.toNNReal ω|) (Icc (0 : ℝ) T) := by
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hΦω
    exact (((integrableOn_inner_of_continuousOn_sde (b := fun r ↦ b r ω) hbω
      (hY.continuousOn_path ω)).const_mul 2).fun_add hΦω).abs
  have hg₁_int_abs : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g₁ s.toNNReal ω|) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |g₁ r ω|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable (hg₁_prog r hr)
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hbY_int.const_mul 2).fun_add hI.integrable_integral_hilbertSchmidtNorm_sq).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq, hg₁_ae_abs] with ω hbω hΦω hgω
    have hi := (integrableOn_inner_of_continuousOn_sde (b := fun r ↦ b r ω) hbω
      (hY.continuousOn_path ω)).abs
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul, ← integral_add (hi.const_mul 2) hΦω]
    refine setIntegral_mono_on hgω ((hi.const_mul 2).fun_add hΦω) measurableSet_Icc fun s _ ↦ ?_
    calc |g₁ s.toNNReal ω|
        ≤ |2 * ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| + |(Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2| :=
          abs_add_le _ _
      _ = 2 * |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| + (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          rw [abs_mul, abs_of_nonneg zero_le_two,
            abs_of_nonneg (sq_nonneg (Φ s.toNNReal ω).hilbertSchmidtNorm)]
  let Mexp : ℝ := max 1 (Real.exp (-lam * (T : ℝ)))
  have hMexp_pos : 0 < Mexp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_le : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) T → Real.exp (-lam * (s.toNNReal : ℝ)) ≤ Mexp := by
    intro s hs
    rw [Real.coe_toNNReal s hs.1]
    by_cases hlam : 0 ≤ lam
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  have hw_abs_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |w r ω|) := fun r hr ↦
    continuous_abs.comp_stronglyMeasurable (hw_prog r hr)
  have hw_ae_abs : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |w s.toNNReal ω|) (Icc (0 : ℝ) T) := by
    filter_upwards [hg₁_ae_abs] with ω hgω
    refine (((hgω.fun_add ((hY2_path ω).const_mul |lam|))).const_mul Mexp).mono'
      (stronglyMeasurable_eval_of_progressive hw_abs_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (hexp_le hs) ?_ (abs_nonneg _) hMexp_pos.le
    exact (abs_sub _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Y s.toNNReal ω‖)]))
  have hw_int_abs : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |w s.toNNReal ω|) P := by
    have hsm := (hw_abs_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hg₁_int_abs.fun_add (hY2_int.const_mul |lam|)).const_mul Mexp).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hg₁_ae_abs, hw_ae_abs] with ω hgω hwω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul, ← integral_add hgω ((hY2_path ω).const_mul |lam|), ← integral_const_mul]
    refine setIntegral_mono_on hwω
      ((hgω.fun_add ((hY2_path ω).const_mul |lam|)).const_mul Mexp) measurableSet_Icc fun s hs ↦ ?_
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (hexp_le hs) ?_ (abs_nonneg _) hMexp_pos.le
    exact (abs_sub _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Y s.toNNReal ω‖)]))
  have hprod := integrable_prodAmb_of_iterated_abs hw_prog hw_ae_abs hw_int_abs
  have hswap_w := integral_setIntegral_swap_abs hw_prog hw_ae_abs hw_int_abs
  have hswap_g₁ := integral_setIntegral_swap_abs hg₁_prog hg₁_ae_abs hg₁_int_abs
  refine ⟨hprod.1, ?_⟩
  rw [hprod.2, hswap_w.2.2 T le_rfl,
    integral_exp_neg_mul_norm_sq_hilbert hβ le_rfl lam hY hb_prog hb_ae hbY_int hI hrep]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hswap_g₁.1] with r hr hg₁r
  have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hY2r : Integrable (fun ω ↦ ‖Y r.toNNReal ω‖ ^ 2) P :=
    (hY.memLp_eval hrT).norm.integrable_sq
  rw [← integral_const_mul, ← integral_sub hg₁r (hY2r.const_mul lam), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [w, g, g₁]
  rw [Real.coe_toNNReal r hr.1]

end GalerkinAprioriHelpers

end ProbabilityTheory
