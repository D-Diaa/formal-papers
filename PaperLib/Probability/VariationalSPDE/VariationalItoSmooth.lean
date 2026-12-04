module

public import PaperLib.Probability.VariationalSPDE.VariationalItoPrep
public import PaperLib.Probability.VariationalSPDE.ExpSmooth
public import PaperLib.Probability.VariationalSPDE.GalerkinApriori

/-!
# Exponentially Smoothed Approximations for the Variational Itô Formula

Implements Steps A–C of the Krylov–Rozovskii variational Itô formula proof via causal exponential
smoothing `expSmooth lam`:

* `isStronglyProgressiveOn_expSmooth` and `exists_everywhere_integrable_version`: progressive
  measurability of exponential smoothings and null-set zeroing to everywhere-integrable versions.
* `smoothState`, `smoothDrift`, `smoothDual`: the smoothed Hilbert-space semimartingales `X_λ`,
  drifts `b_λ = lam • (ι ∘ u - X_λ)`, and smoothed dual drifts `η_λ`.
* `smoothState_stepA`: semimartingale representation `X_λ t = X₀ + ∫_0^t b_λ + I t`, weak pairing
  `⟪X_λ t, ι v⟫ = L_v t - lam⁻¹ η_λ(v)`, `⟪b_λ, ι v⟫ = η_λ(v)`, and
  `⟪b_λ, X_λ⟫ = η_λ(u) - lam⁻¹ ‖b_λ‖^2`.
* `smoothState_stepB`: uniform-in-`λ` `HasContinuousSupMoment ℱ P T 2 X_λ`, pathwise Itô
  squared-norm identity on `X_λ`, and `L^1(P)` integrability of the dissipation integral.
* `smoothState_dissipation_tendsto` and `tendsto_integral_abs_smoothDual_sub`: vanishing of
  `lam⁻¹ E[∫_0^T ‖b_λ‖^2]`, `E[∫_0^T ‖X_λ - ι ∘ u‖^2]`, and `E[∫_0^T |η_λ(u) - η(u)|]` as
  `lam → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Step A: Smoothed semimartingales `X_λ`, `b_λ`, `η_λ` -/

section StepA

/-- Exponentially smoothed Hilbert-space approximation
`X_λ(t) = e^{-λ t} X₀ + ι(U_λ(t)) + I(t) - w_λ(t)`. -/
noncomputable def smoothState {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (I : ℝ≥0 → Ω → H)
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) : H :=
  Real.exp (-lam * (t : ℝ)) • X₀ ω +
    ι (expSmooth lam (fun s ↦ u s.toNNReal ω) t) +
    I t ω - expSmooth lam (fun s ↦ I s.toNNReal ω) t

theorem smoothState_def {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (I : ℝ≥0 → Ω → H)
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) :
    smoothState ι X₀ u I lam t ω =
      Real.exp (-lam * (t : ℝ)) • X₀ ω +
        ι (expSmooth lam (fun s ↦ u s.toNNReal ω) t) +
        I t ω - expSmooth lam (fun s ↦ I s.toNNReal ω) t := rfl

/-- Drift `b_λ(t) = lam • (ι(u(t)) - X_λ(t))` of the smoothed semimartingale `X_λ`. -/
noncomputable def smoothDrift {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (I : ℝ≥0 → Ω → H)
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) : H :=
  lam • (ι (u t ω) - smoothState ι X₀ u I lam t ω)

theorem smoothDrift_def {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (I : ℝ≥0 → Ω → H)
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) :
    smoothDrift ι X₀ u I lam t ω = lam • (ι (u t ω) - smoothState ι X₀ u I lam t ω) := rfl

/-- Smoothed dual drift `η_λ(t) = expSmooth lam η t`. -/
noncomputable def smoothDual {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : ℝ≥0 → Ω → StrongDual ℝ V) (lam : ℝ) (t : ℝ≥0) (ω : Ω) : StrongDual ℝ V :=
  expSmooth lam (fun s ↦ η s.toNNReal ω) t

theorem smoothDual_def {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : ℝ≥0 → Ω → StrongDual ℝ V) (lam : ℝ) (t : ℝ≥0) (ω : Ω) :
    smoothDual η lam t ω = expSmooth lam (fun s ↦ η s.toNNReal ω) t := rfl

private lemma holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) :
    0 < p ∧ 1 < p / (p - 1) ∧ 0 < p / (p - 1) ∧ p.HolderConjugate (p / (p - 1)) := by
  have hp_pos : 0 < p := by linarith
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < p / (p - 1) := by linarith
  refine ⟨hp_pos, hq, hq_pos, ?_⟩
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  field_simp [(by linarith : p - 1 ≠ 0)]; ring

@[simp]
theorem smoothState_zero {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (I : ℝ≥0 → Ω → H)
    (lam : ℝ) (ω : Ω) :
    smoothState ι X₀ u I lam 0 ω = X₀ ω + I 0 ω := by
  simp [smoothState, expSmooth_zero]

@[simp]
theorem smoothDual_zero {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : ℝ≥0 → Ω → StrongDual ℝ V) (lam : ℝ) (ω : Ω) :
    smoothDual η lam 0 ω = 0 := by
  simp [smoothDual, expSmooth_zero]

/-- Upgrade the per-test-vector weak equation to a single simultaneous full-measure event over all
`v : V`, using separability of `V`. -/
theorem ae_forall_weak_eq {Ω V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {ι : V →L[ℝ] H} {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} {u : ℝ≥0 → Ω → V}
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    {I : ℝ≥0 → Ω → H}
    (hweak : ∀ v : V, ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), ∀ v : V,
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ := by
  have _ : Nonempty V := ⟨0⟩
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hall_k : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      ⟪ι (u s.toNNReal ω), ι (d k)⟫_ℝ = ⟪X₀ ω, ι (d k)⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω (d k)) + ⟪I s.toNNReal ω, ι (d k)⟫_ℝ :=
    ae_all_iff.mpr fun k ↦ hweak (d k)
  filter_upwards [hall_k] with ω hω
  have hη_int1 : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  filter_upwards [ae_all_iff.mpr hω, ae_restrict_mem measurableSet_Icc] with s hs_k hs_mem
  have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hs_mem.2
  have hη_s : IntegrableOn (fun r : ℝ ↦ η r.toNNReal ω) (Icc (0 : ℝ) s) := hη_int1.mono_set hsub
  let F₁ : V → ℝ := fun v ↦ ⟪ι (u s.toNNReal ω), ι v⟫_ℝ
  let F₂ : V → ℝ := fun v ↦ ⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω) v +
    ⟪I s.toNNReal ω, ι v⟫_ℝ
  have hF₁ : Continuous F₁ := (innerSL ℝ (ι (u s.toNNReal ω))).continuous.comp ι.continuous
  have hF₂ : Continuous F₂ :=
    (((innerSL ℝ (X₀ ω)).continuous.comp ι.continuous).add
      (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω).continuous).add
      ((innerSL ℝ (I s.toNNReal ω)).continuous.comp ι.continuous)
  have heval (v : V) :
      (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) = (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω) v := by
    simpa using (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hη_s
  have heq : F₁ = F₂ := hF₁.ext_on (TopologicalSpace.denseRange_denseSeq V) hF₂ fun _ ⟨k, hk⟩ ↦ by
    subst hk
    dsimp only [F₁, F₂]
    rw [← heval (d k)]
    exact hs_k k
  intro v
  rw [heval v]
  exact congrFun heq v

/-- **Step A**: pathwise semimartingale identity and weak/drift pairings for `X_λ`, `b_λ`, `η_λ`. -/
theorem smoothState_stepA {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {ι : V →L[ℝ] H} {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hweak_all : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), ∀ v : V,
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) :
    (∀ {lam : ℝ}, 0 < lam →
      IsStronglyProgressiveOn ℱ T (smoothState ι X₀ u I lam) ∧
      (∀ ω, ContinuousOn (fun t ↦ smoothState ι X₀ u I lam t ω) (Iic T)) ∧
      IsStronglyProgressiveOn ℱ T (smoothDrift ι X₀ u I lam) ∧
      (∀ ω, IntegrableOn (fun s : ℝ ↦ smoothDrift ι X₀ u I lam s.toNNReal ω) (Icc (0 : ℝ) T)) ∧
      (∀ ω, ∀ t ≤ T, smoothState ι X₀ u I lam t ω =
        X₀ ω + (∫ s in Icc (0 : ℝ) t, smoothDrift ι X₀ u I lam s.toNNReal ω) + I t ω)) ∧
    (∀ᵐ ω ∂P, ∀ {lam : ℝ}, 0 < lam →
      (∀ t ≤ T, ∀ v : V, ⟪smoothState ι X₀ u I lam t ω, ι v⟫_ℝ =
        ⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) +
          ⟪I t ω, ι v⟫_ℝ - lam⁻¹ * smoothDual η lam t ω v) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
        (∀ v : V, ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, ι v⟫_ℝ =
          smoothDual η lam s.toNNReal ω v) ∧
        ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ =
          smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
            lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2)) := by
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hu_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp (stronglyMeasurable_eval_of_progressive hu_prog ω)
      (hu_all ω)
  have hη_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  have hI_cont_real (ω : Ω) : ContinuousOn (fun s : ℝ ↦ I s.toNNReal ω) (Icc (0 : ℝ) T) :=
    (hI.hasContinuousSupMoment.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hI_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ I s.toNNReal ω) (Icc (0 : ℝ) T) :=
    (hI_cont_real ω).integrableOn_Icc
  refine ⟨fun {lam} hlam ↦ ?_, ?_⟩
  · have hU := isStronglyProgressiveOn_expSmooth lam hu_prog hu_int1
    have hW := isStronglyProgressiveOn_expSmooth lam
      hI.hasContinuousSupMoment.isStronglyProgressiveOn hI_int1
    have hX0_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ Real.exp (-lam * (t : ℝ)) • X₀ ω) :=
      isStronglyProgressiveOn_of_continuousOn
        (fun t _ ↦ (hX₀_meas.mono (ℱ.mono zero_le)).const_smul _)
        (fun ω ↦ ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
          continuous_const).continuousOn)
    have hX_prog : IsStronglyProgressiveOn ℱ T (smoothState ι X₀ u I lam) := fun t ht ↦
      (((hX0_prog t ht).add (ι.continuous.comp_stronglyMeasurable (hU.1 t ht))).add
        (hI.hasContinuousSupMoment.isStronglyProgressiveOn t ht)).sub (hW.1 t ht)
    have hX_cont (ω : Ω) : ContinuousOn (fun t ↦ smoothState ι X₀ u I lam t ω) (Iic T) :=
      (((((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
        continuous_const).continuousOn).add (ι.continuous.comp_continuousOn (hU.2 ω))).add
        (hI.hasContinuousSupMoment.continuousOn_path ω)).sub (hW.2 ω)
    have hb_prog : IsStronglyProgressiveOn ℱ T (smoothDrift ι X₀ u I lam) := fun t ht ↦
      ((ι.continuous.comp_stronglyMeasurable (hu_prog t ht)).sub (hX_prog t ht)).const_smul lam
    have hb_int (ω : Ω) :
        IntegrableOn (fun s : ℝ ↦ smoothDrift ι X₀ u I lam s.toNNReal ω) (Icc (0 : ℝ) T) :=
      ((ι.integrable_comp (hu_int1 ω)).sub
        (((hX_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc)).smul lam
    have hrep (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : smoothState ι X₀ u I lam t ω =
        X₀ ω + (∫ s in Icc (0 : ℝ) t, smoothDrift ι X₀ u I lam s.toNNReal ω) + I t ω := by
      have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht_mem.2
      have hιu_int : IntegrableOn (fun s : ℝ ↦ ι (u s.toNNReal ω)) (Icc (0 : ℝ) T) :=
        ι.integrable_comp (hu_int1 ω)
      have h1_int : IntegrableOn (fun s : ℝ ↦
          lam • (ι (u s.toNNReal ω) - expSmooth lam (fun r ↦ ι (u r.toNNReal ω)) s))
          (Icc (0 : ℝ) t) :=
        ((hιu_int.mono_set hsub).sub
          ((continuousOn_expSmooth hιu_int).mono hsub).integrableOn_Icc).smul lam
      have h2_int : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-lam * s)) • X₀ ω)
          (Icc (0 : ℝ) t) :=
        ((by fun_prop : Continuous fun s : ℝ ↦ (lam * Real.exp (-lam * s)) • X₀ ω).continuousOn)
          |>.integrableOn_Icc
      have h3_int : IntegrableOn (fun s : ℝ ↦
          lam • (I s.toNNReal ω - expSmooth lam (fun r ↦ I r.toNNReal ω) s)) (Icc (0 : ℝ) t) :=
        (((hI_int1 ω).mono_set hsub).sub
          ((continuousOn_expSmooth (hI_int1 ω)).mono hsub).integrableOn_Icc).smul lam
      have hsplit : (∫ s in Icc (0 : ℝ) t, smoothDrift ι X₀ u I lam s.toNNReal ω) =
          (∫ s in Icc (0 : ℝ) t, lam • (ι (u s.toNNReal ω) -
            expSmooth lam (fun r ↦ ι (u r.toNNReal ω)) s)) -
          (∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * s)) • X₀ ω) -
          (∫ s in Icc (0 : ℝ) t, lam • (I s.toNNReal ω -
            expSmooth lam (fun r ↦ I r.toNNReal ω) s)) := by
        have h12 := integral_sub h1_int h2_int
        have h123 := integral_sub (h1_int.fun_sub h2_int) h3_int
        rw [← h12, ← h123]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hsT : s ∈ Icc (0 : ℝ) T := hsub hs
        simp only [smoothDrift, smoothState, Real.coe_toNNReal s hs.1,
          map_expSmooth ι hlam hsT (hu_int1 ω), smul_sub, smul_add, smul_smul]
        abel
      have hT1 : (∫ s in Icc (0 : ℝ) t, lam • (ι (u s.toNNReal ω) -
          expSmooth lam (fun r ↦ ι (u r.toNNReal ω)) s)) =
          ι (expSmooth lam (fun r ↦ u r.toNNReal ω) t) := by
        rw [integral_expSmooth_sub hlam ht_mem hιu_int, map_expSmooth ι hlam ht_mem (hu_int1 ω)]
      have hT2 : (∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * s)) • X₀ ω) =
          (1 - Real.exp (-lam * (t : ℝ))) • X₀ ω := by
        rw [integral_smul_const]
        simpa [sub_zero] using
          congrArg (· • X₀ ω) (integral_exp_mul_right_Icc hlam (NNReal.coe_nonneg t))
      have hT3 : (∫ s in Icc (0 : ℝ) t, lam • (I s.toNNReal ω -
          expSmooth lam (fun r ↦ I r.toNNReal ω) s)) =
          expSmooth lam (fun r ↦ I r.toNNReal ω) t :=
        integral_expSmooth_sub hlam ht_mem (hI_int1 ω)
      rw [hsplit, hT1, hT2, hT3, sub_smul, one_smul]
      dsimp only [smoothState]
      abel
    exact ⟨hX_prog, hX_cont, hb_prog, hb_int, hrep⟩
  · filter_upwards [hweak_all] with ω hω
    intro lam hlam
    have hpair (t : ℝ≥0) (ht : t ≤ T) (v : V) :
        ⟪smoothState ι X₀ u I lam t ω, ι v⟫_ℝ =
          ⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) +
            ⟪I t ω, ι v⟫_ℝ - lam⁻¹ * smoothDual η lam t ω v := by
      have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
      have hηv_int : IntegrableOn (fun r : ℝ ↦ η r.toNNReal ω v) (Icc (0 : ℝ) T) :=
        (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hη_int1 ω)
      have hLv_int1 : IntegrableOn (fun _ : ℝ ↦ ⟪X₀ ω, ι v⟫_ℝ) (Icc (0 : ℝ) T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hLv_int2 : IntegrableOn (fun s : ℝ ↦ ∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v)
          (Icc (0 : ℝ) T) := by
        have hc : ContinuousOn (fun s : ℝ ↦ ∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v)
            (Icc (0 : ℝ) T) := by
          refine ContinuousOn.congr (f := fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, η r.toNNReal ω v) ?_
            fun s hs ↦ by
              dsimp only
              rw [intervalIntegral.integral_of_le hs.1,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          have hi' : IntegrableOn (fun r : ℝ ↦ η r.toNNReal ω v) (uIcc (0 : ℝ) T) := by
            rwa [uIcc_of_le (NNReal.coe_nonneg T)]
          exact (intervalIntegral.continuousOn_primitive_interval hi').mono
            (by rw [uIcc_of_le (NNReal.coe_nonneg T)])
        exact hc.integrableOn_Icc
      have hLv_int3 : IntegrableOn (fun s : ℝ ↦ ⟪I s.toNNReal ω, ι v⟫_ℝ) (Icc (0 : ℝ) T) :=
        ((innerSL ℝ (ι v)).integrable_comp (hI_int1 ω)).congr
          (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      have hexp_eq : expSmooth lam (fun s ↦ ⟪ι (u s.toNNReal ω), ι v⟫_ℝ) t =
          expSmooth lam (fun s ↦ ⟪X₀ ω, ι v⟫_ℝ +
            (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) t :=
        expSmooth_congr_ae ht_mem (hω.mono fun s hs ↦ hs v)
      have hlhs : expSmooth lam (fun s ↦ ⟪ι (u s.toNNReal ω), ι v⟫_ℝ) t =
          ⟪ι (expSmooth lam (fun s ↦ u s.toNNReal ω) t), ι v⟫_ℝ := by
        have hm := map_expSmooth ((innerSL ℝ (ι v)).comp ι) hlam ht_mem (hu_int1 ω)
        dsimp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hm
        rw [real_inner_comm, hm]
        exact expSmooth_congr_ae ht_mem (Eventually.of_forall fun s ↦ real_inner_comm _ _)
      have hrhs : expSmooth lam (fun s ↦ ⟪X₀ ω, ι v⟫_ℝ +
            (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) t =
          (1 - Real.exp (-lam * (t : ℝ))) * ⟪X₀ ω, ι v⟫_ℝ +
            ((∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) - lam⁻¹ * smoothDual η lam t ω v) +
            ⟪expSmooth lam (fun s ↦ I s.toNNReal ω) t, ι v⟫_ℝ := by
        have hadd1 := expSmooth_add hlam ht_mem (hLv_int1.fun_add hLv_int2) hLv_int3
        have hadd2 := expSmooth_add hlam ht_mem hLv_int1 hLv_int2
        rw [hadd1, hadd2,
          expSmooth_const hlam (NNReal.coe_nonneg t), smul_eq_mul,
          expSmooth_setIntegral_real hlam ht_mem hηv_int]
        have hI_sm : expSmooth lam (fun s ↦ ⟪I s.toNNReal ω, ι v⟫_ℝ) t =
            ⟪expSmooth lam (fun s ↦ I s.toNNReal ω) t, ι v⟫_ℝ := by
          have hm := map_expSmooth (innerSL ℝ (ι v)) hlam ht_mem (hI_int1 ω)
          dsimp only [innerSL_apply_apply] at hm
          rw [real_inner_comm, hm]
          exact expSmooth_congr_ae ht_mem (Eventually.of_forall fun s ↦ real_inner_comm _ _)
        have hη_sm : (∫ r in Icc (0 : ℝ) t, Real.exp (-lam * ((t : ℝ) - r)) * η r.toNNReal ω v) =
            lam⁻¹ * smoothDual η lam t ω v := by
          dsimp only [smoothDual]
          have hm := map_expSmooth (ContinuousLinearMap.apply ℝ ℝ v) hlam ht_mem (hη_int1 ω)
          dsimp only [ContinuousLinearMap.apply_apply] at hm
          rw [hm, expSmooth_eq_factor, smul_eq_mul, ← mul_assoc, ← mul_assoc,
            inv_mul_cancel₀ hlam.ne', one_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
          rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [hI_sm, hη_sm]
      rw [hlhs, hrhs] at hexp_eq
      dsimp only [smoothState]
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left]
      linarith
    refine ⟨hpair, ?_⟩
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs_mem.2
    have hb_pair (v : V) :
        ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, ι v⟫_ℝ = smoothDual η lam s.toNNReal ω v := by
      dsimp only [smoothDrift]
      rw [real_inner_smul_left, inner_sub_left, hpair s.toNNReal hsT v,
        Real.coe_toNNReal s hs_mem.1, hs v, sub_sub_cancel, ← mul_assoc,
        mul_inv_cancel₀ hlam.ne', one_mul]
    refine ⟨hb_pair, ?_⟩
    have hX_eq : smoothState ι X₀ u I lam s.toNNReal ω =
        ι (u s.toNNReal ω) - lam⁻¹ • smoothDrift ι X₀ u I lam s.toNNReal ω := by
      dsimp only [smoothDrift]
      rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, sub_sub_cancel]
    rw [hX_eq, inner_sub_right, real_inner_smul_right, hb_pair (u s.toNNReal ω),
      real_inner_self_eq_norm_sq]

end StepA

/-! ### Step B: Uniform `L^2` sup-moment bound and pathwise Itô identity on `X_λ` -/

section StepB

/-- **Step B**: uniform-in-`λ` `HasContinuousSupMoment ℱ P T 2 (smoothState ... lam)`, pathwise
Itô identity on `X_λ`, and `L^1(P)` integrability of the dissipation integral. -/
theorem smoothState_stepB {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {ι : V →L[ℝ] H} {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hweak_all : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), ∀ v : V,
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) :
    ∀ {lam : ℝ}, 0 < lam →
      HasContinuousSupMoment ℱ P T 2 (smoothState ι X₀ u I lam) ∧
      (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I lam t ω‖) '' Iic T)) ^ 2 ∂P ≤
        2 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        4 * ((1 / p) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) +
          (1 / (p / (p - 1))) *
            (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) ∂P)) +
        326 * (∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) P ∧
      ∃ M : ℝ≥0 → Ω → ℝ,
        IsCylindricalInnerIntegral ℱ P β e T (smoothState ι X₀ u I lam) Z M ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T, ‖smoothState ι X₀ u I lam t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ s in Icc (0 : ℝ) t, smoothDual η lam s.toNNReal ω (u s.toNNReal ω)) -
          2 * (∫ s in Icc (0 : ℝ) t, lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) +
          2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, hq, hq_pos, hconj⟩ := holderConjugate_div_sub_one hp
  have hA := smoothState_stepA hp hX₀_meas hu_prog hu_all hη_prog hη_all hI hweak_all
  let g_unif : Ω → ℝ := fun ω ↦
    (1 / p) * (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) +
    (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q)
  have hg_nn : ∀ᵐ ω ∂P, 0 ≤ g_unif ω := Eventually.of_forall fun ω ↦ by
    dsimp only [g_unif]
    have h1 : 0 ≤ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    positivity
  have hg_int : Integrable g_unif P :=
    (hu_int.const_mul (1 / p)).fun_add (hη_int.const_mul (1 / q))
  have hEg : ∫ ω, g_unif ω ∂P =
      (1 / p) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) +
      (1 / q) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P) := by
    dsimp only [g_unif]
    rw [integral_add (hu_int.const_mul _) (hη_int.const_mul _),
      integral_const_mul, integral_const_mul]
  intro lam hlam
  obtain ⟨hX_prog, hX_cont, hb_prog, hb_int, hrep⟩ := hA.1 hlam
  have hη_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  have hη_sm := isStronglyProgressiveOn_expSmooth lam hη_prog hη_int1
  have hηu_dom (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)|)
        (Icc (0 : ℝ) T) ∧
      ∫ s in Icc (0 : ℝ) T, |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)| ≤ g_unif ω := by
    have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hq.le hlam
      (stronglyMeasurable_eval_of_progressive hη_prog ω) (hη_all ω)
    have hdom_s : IntegrableOn (fun s : ℝ ↦
        (1 / p) * ‖u s.toNNReal ω‖ ^ p + (1 / q) * ‖smoothDual η lam s.toNNReal ω‖ ^ q)
        (Icc (0 : ℝ) T) :=
      ((hu_all ω).const_mul (1 / p)).fun_add
        ((hcontr.1.congr_fun (fun s hs ↦ by
          dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc).const_mul
            (1 / q))
    have hpt (s : ℝ) : |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)| ≤
        (1 / p) * ‖u s.toNNReal ω‖ ^ p + (1 / q) * ‖smoothDual η lam s.toNNReal ω‖ ^ q := by
      have h1 : |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)| ≤
          ‖u s.toNNReal ω‖ * ‖smoothDual η lam s.toNNReal ω‖ := by
        rw [mul_comm, ← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (smoothDual η lam s.toNNReal ω)) hconj
      dsimp only [q]
      linarith [show ‖u s.toNNReal ω‖ ^ p / p = (1 / p) * ‖u s.toNNReal ω‖ ^ p by ring,
        show ‖smoothDual η lam s.toNNReal ω‖ ^ (p / (p - 1)) / (p / (p - 1)) =
          (1 / (p / (p - 1))) * ‖smoothDual η lam s.toNNReal ω‖ ^ (p / (p - 1)) by ring]
    have hηu_asm : AEStronglyMeasurable
        (fun s : ℝ ↦ |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)|)
        (volume.restrict (Icc (0 : ℝ) T)) := by
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ |smoothDual η lam s ω (u s ω)|) :=
        fun r hr ↦ continuous_abs.comp_stronglyMeasurable
          (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hη_sm.1 r hr).prodMk (hu_prog r hr)))
      exact stronglyMeasurable_eval_of_progressive hprog ω
    have hint : IntegrableOn (fun s : ℝ ↦ |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)|)
        (Icc (0 : ℝ) T) :=
      hdom_s.mono' hηu_asm (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt s)
    refine ⟨hint, (setIntegral_mono_on hint hdom_s measurableSet_Icc fun s _ ↦ hpt s).trans ?_⟩
    rw [integral_add ((hu_all ω).const_mul _) ((hcontr.1.congr_fun (fun s hs ↦ by
      dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc).const_mul _),
      integral_const_mul, integral_const_mul]
    have heq2 : (∫ s in Icc (0 : ℝ) T, ‖smoothDual η lam s.toNNReal ω‖ ^ q) =
        ∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ q :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs.1]
    rw [heq2]
    dsimp only [g_unif]
    linarith [mul_le_mul_of_nonneg_left hcontr.2 (by positivity : (0 : ℝ) ≤ 1 / q)]
  have hdrift_le : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ∫ s in Icc (0 : ℝ) t, ⟪smoothDrift ι X₀ u I lam s.toNNReal ω,
        smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ ≤ g_unif ω := by
    filter_upwards [hA.2] with ω hω
    have hω_lam := (hω hlam).2
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hi_in : IntegrableOn (fun s : ℝ ↦
        ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ)
        (Icc (0 : ℝ) t) :=
      (integrableOn_inner_of_continuousOn_sde
        (b := fun s ↦ smoothDrift ι X₀ u I lam s ω) (hb_int ω) (hX_cont ω)).mono_set hsub
    have hle1 : (∫ s in Icc (0 : ℝ) t, ⟪smoothDrift ι X₀ u I lam s.toNNReal ω,
          smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ) ≤
        ∫ s in Icc (0 : ℝ) t, |smoothDual η lam s.toNNReal ω (u s.toNNReal ω)| := by
      refine integral_mono_ae hi_in ((hηu_dom ω).1.mono_set hsub) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hω_lam] with s hs
      rw [hs.2]
      have hsq : 0 ≤ lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2 := by positivity
      linarith [le_abs_self (smoothDual η lam s.toNNReal ω (u s.toNNReal ω))]
    exact hle1.trans ((setIntegral_mono_set (hηu_dom ω).1
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)).trans (hηu_dom ω).2)
  obtain ⟨hX_sup, hX_sup_bd⟩ := hasContinuousSupMoment_of_hilbert_semimartingale hβ hX₀_meas hX₀_lp
    hX_prog hX_cont hb_prog (Eventually.of_forall hb_int) hI (Eventually.of_forall hrep)
    hg_nn hg_int hdrift_le
  rw [hEg] at hX_sup_bd
  obtain ⟨M, hM⟩ := hβ.exists_isCylindricalInnerIntegral e T hX_sup hI.isStronglyProgressiveOn
    (fun _ ht ↦ hI.isHilbertSchmidt ht) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hX0_eq (ω : Ω) : smoothState ι X₀ u I lam 0 ω = X₀ ω := by
    simp [smoothState_zero, hI.eval_zero ω]
  have hito_raw := ito_norm_sq_hilbert hβ hX_sup (Eventually.of_forall hb_int) hI hM
    (Eventually.of_forall fun ω r hr ↦ by rw [hX0_eq ω]; exact hrep ω r hr)
  have hito : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖smoothState ι X₀ u I lam t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t, smoothDual η lam s.toNNReal ω (u s.toNNReal ω)) -
      2 * (∫ s in Icc (0 : ℝ) t, lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) +
      2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hito_raw, hA.2] with ω hω_ito hω_A
    have hω_lam := (hω_A hlam).2
    have hηu_int_ω : IntegrableOn (fun s : ℝ ↦ smoothDual η lam s.toNNReal ω (u s.toNNReal ω))
        (Icc (0 : ℝ) T) := by
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ smoothDual η lam s ω (u s ω)) :=
        fun r hr ↦ isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hη_sm.1 r hr).prodMk (hu_prog r hr))
      exact (hηu_dom ω).1.mono' (stronglyMeasurable_eval_of_progressive hprog ω)
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
    have hb2_int_ω : IntegrableOn (fun s : ℝ ↦
        lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := by
      have hi_in := integrableOn_inner_of_continuousOn_sde
        (b := fun s ↦ smoothDrift ι X₀ u I lam s ω) (hb_int ω) (hX_cont ω)
      exact (hηu_int_ω.fun_sub hi_in).congr (hω_lam.mono fun s hs ↦ by
        dsimp only; linarith [hs.2])
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have heq_in : (∫ s in Icc (0 : ℝ) t, ⟪smoothDrift ι X₀ u I lam s.toNNReal ω,
          smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ) =
        (∫ s in Icc (0 : ℝ) t, smoothDual η lam s.toNNReal ω (u s.toNNReal ω)) -
          ∫ s in Icc (0 : ℝ) t, lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2 := by
      rw [← integral_sub (hηu_int_ω.mono_set hsub) (hb2_int_ω.mono_set hsub)]
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hω_lam).mono
        fun s hs ↦ hs.2)
    have h1 := hω_ito t ht
    rw [hX0_eq ω, heq_in] at h1
    linarith
  have hdiss_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) P := by
    have hdiss_prog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ lam⁻¹ * ‖smoothDrift ι X₀ u I lam s ω‖ ^ 2) := fun r hr ↦
      ((continuous_norm.pow 2).comp_stronglyMeasurable (hb_prog r hr)).const_mul lam⁻¹
    have hsm := ((hdiss_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable (μ := P)
    have hdom : Integrable (fun ω ↦
        (1 / 2 : ℝ) * (‖X₀ ω‖ ^ 2 + 2 * g_unif ω + 2 * |M T ω| +
          ∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2)) P :=
      (((hX₀_lp.norm.integrable_sq.fun_add (hg_int.const_mul 2)).fun_add
        (((hM.hasContinuousSupMoment.memLp_eval le_rfl).integrable le_rfl).abs.const_mul 2)).fun_add
        hI.integrable_integral_hilbertSchmidtNorm_sq).const_mul (1 / 2)
    refine hdom.mono' hsm ?_
    filter_upwards [hito] with ω hω
    have hT := hω T le_rfl
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)]
    have hη_le : ∫ s in Icc (0 : ℝ) T, smoothDual η lam s.toNNReal ω (u s.toNNReal ω) ≤ g_unif ω :=
      (le_abs_self _).trans (abs_integral_le_integral_abs.trans (hηu_dom ω).2)
    have hX_nn : 0 ≤ ‖smoothState ι X₀ u I lam T ω‖ ^ 2 := sq_nonneg _
    have hM_le : M T ω ≤ |M T ω| := le_abs_self _
    linarith
  exact ⟨hX_sup, hX_sup_bd, hdiss_int, M, hM, hito⟩

end StepB

/-! ### Step C: Dissipation vanishing as `lam → ∞` -/

section StepC

/-- Pointwise-in-`ω` dissipation bound for the Yosida-smoothed drift `smoothDrift` using a
`V`-valued initial approximation `v₀` and `V`-valued Wiener approximation `W_V`. -/
private lemma smoothDrift_dissipation_omega_bound {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ≥0} {ι : V →L[ℝ] H} {p : ℝ} (hp : 1 < p) {lam δ R₀ : ℝ}
    (hlam_pos : 0 < lam) (hδ_pos : 0 < δ) (hR₀_nn : 0 ≤ R₀)
    {X₀ : Ω → H} {v₀ : Ω → V} {u W_V : ℝ≥0 → Ω → V}
    {η : ℝ≥0 → Ω → StrongDual ℝ V} {I I_V : ℝ≥0 → Ω → H} (ω : Ω)
    (hv₀_bd : ‖v₀ ω‖ ≤ R₀)
    (hu_meas : AEStronglyMeasurable (fun s : ℝ ↦ u s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)))
    (hu_all : IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hη_meas : AEStronglyMeasurable (fun s : ℝ ↦ η s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)))
    (hη_all : IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hW_meas : AEStronglyMeasurable (fun s : ℝ ↦ W_V s.toNNReal ω)
      (volume.restrict (Icc (0 : ℝ) T)))
    (hW_all : IntegrableOn (fun s : ℝ ↦ ‖W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hI_cont : ContinuousOn (fun t ↦ I t ω) (Iic T))
    (hIV_cont : ContinuousOn (fun t ↦ I_V t ω) (Iic T))
    (hIV_eq_W : ∀ t ≤ T, I_V t ω = ι (W_V t ω))
    (hX_cont : ContinuousOn (fun t ↦ smoothState ι X₀ u I lam t ω) (Iic T))
    (hb_int : IntegrableOn (fun s : ℝ ↦ smoothDrift ι X₀ u I lam s.toNNReal ω) (Icc (0 : ℝ) T))
    (hω_lam : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      (∀ v : V, ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, ι v⟫_ℝ = smoothDual η lam s.toNNReal ω v) ∧
      ⟪smoothDrift ι X₀ u I lam s.toNNReal ω, smoothState ι X₀ u I lam s.toNNReal ω⟫_ℝ =
        smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
          lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2)
    (hηu_meas : AEStronglyMeasurable (fun s : ℝ ↦ smoothDual η lam s.toNNReal ω (u s.toNNReal ω))
      (volume.restrict (Icc (0 : ℝ) T))) :
    (∫ s in Icc (0 : ℝ) T, lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ≤
      2 * (δ ^ (p / (p - 1)) / (p / (p - 1))) *
        (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) +
      (2 * (δ ^ (-p) / p) * 3 ^ p) *
        ((∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p) +
          R₀ ^ p * (lam * p)⁻¹ +
          (∫ s in Icc (0 : ℝ) T,
            ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p)) +
      lam * (∫ s in Icc (0 : ℝ) T,
        ‖Real.exp (-lam * (s.toNNReal : ℝ)) • (X₀ ω - ι (v₀ ω)) +
          (I s.toNNReal ω - I_V s.toNNReal ω) -
          expSmooth lam (fun r ↦ I r.toNNReal ω - I_V r.toNNReal ω) s.toNNReal‖ ^ 2) := by
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, hq, hq_pos, hconj⟩ := holderConjugate_div_sub_one hp
  let C_fac : ℝ := 2 * (δ ^ (-p) / p) * 3 ^ p
  have hC_fac_pos : 0 < C_fac := by
    have : 0 < δ ^ (-p) := Real.rpow_pos_of_pos hδ_pos _
    dsimp only [C_fac]; positivity
  let R : ℝ≥0 → H := fun t ↦ Real.exp (-lam * (t : ℝ)) • (X₀ ω - ι (v₀ ω)) + (I t ω - I_V t ω) -
    expSmooth lam (fun s ↦ I s.toNNReal ω - I_V s.toNNReal ω) t
  have hu_int1 : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp hu_meas hu_all
  have hη_int1 : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq hη_meas hη_all
  have hW_int1 : IntegrableOn (fun s : ℝ ↦ W_V s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp hW_meas hW_all
  have hcontr_η := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hq.le hlam_pos
    hη_meas hη_all
  have hcontr_u := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hp.le hlam_pos
    hu_meas hu_all
  have hcontr_W := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hp.le hlam_pos
    hW_meas hW_all
  have hU_sub_int : IntegrableOn (fun s : ℝ ↦
      ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
    ((hcontr_u.1.fun_add hu_all).const_mul (2 ^ p)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((continuousOn_expSmooth hu_int1).aestronglyMeasurable measurableSet_Icc).sub hu_meas))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le))
  have hW_sub_int : IntegrableOn (fun s : ℝ ↦
      ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
    ((hcontr_W.1.fun_add hW_all).const_mul (2 ^ p)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((continuousOn_expSmooth hW_int1).aestronglyMeasurable measurableSet_Icc).sub hW_meas))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le))
  have hExp_int : IntegrableOn (fun s : ℝ ↦ R₀ ^ p * Real.exp (-(lam * p) * s)) (Icc (0 : ℝ) T) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ R₀ ^ p * Real.exp (-(lam * p) * s)).continuousOn)
      |>.integrableOn_Icc
  have hV0_int_le : (∫ s in Icc (0 : ℝ) T, Real.exp (-(lam * p) * s)) ≤ (lam * p)⁻¹ := by
    have hlp : 0 < lam * p := mul_pos hlam_pos hp_pos
    have h1 := integral_exp_mul_right_Icc hlp (NNReal.coe_nonneg T)
    rw [integral_const_mul] at h1
    have h2 : ∫ s in Icc (0 : ℝ) T, Real.exp (-(lam * p) * s) =
        (1 - Real.exp (-(lam * p) * (T : ℝ))) / (lam * p) := by
      rw [eq_div_iff hlp.ne', mul_comm]
      simpa [sub_zero] using h1
    rw [h2, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hlp.le)
      (by linarith [Real.exp_pos (-(lam * p) * (T : ℝ))])
  have hR_s_int : IntegrableOn (fun s : ℝ ↦ lam * ‖R s.toNNReal‖ ^ 2) (Icc (0 : ℝ) T) := by
    have hΔI_cont : ContinuousOn (fun s : ℝ ↦ I s.toNNReal ω - I_V s.toNNReal ω) (Icc (0 : ℝ) T) :=
      (hI_cont.sub hIV_cont).comp continuous_real_toNNReal.continuousOn
        fun s hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hR_real_cont : ContinuousOn (fun s : ℝ ↦ R s.toNNReal) (Icc (0 : ℝ) T) := by
      have hc1 : ContinuousOn (fun s : ℝ ↦ Real.exp (-lam * s) • (X₀ ω - ι (v₀ ω)) +
          (I s.toNNReal ω - I_V s.toNNReal ω) -
          expSmooth lam (fun r ↦ I r.toNNReal ω - I_V r.toNNReal ω) s) (Icc (0 : ℝ) T) :=
        (((by fun_prop : Continuous fun s : ℝ ↦
            Real.exp (-lam * s) • (X₀ ω - ι (v₀ ω))).continuousOn).add
          hΔI_cont).sub (continuousOn_expSmooth hΔI_cont.integrableOn_Icc)
      exact hc1.congr fun s hs ↦ by dsimp only [R]; rw [Real.coe_toNNReal s hs.1]
    exact ((hR_real_cont.norm.pow 2).const_mul lam).integrableOn_Icc
  have hb_int_ω : IntegrableOn (fun s : ℝ ↦
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := by
    have hi_in := integrableOn_inner_of_continuousOn_sde
      (b := fun s ↦ smoothDrift ι X₀ u I lam s ω) hb_int hX_cont
    have hηu_int_ω : IntegrableOn (fun s : ℝ ↦
        smoothDual η lam s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) := by
      have hdom_s : IntegrableOn (fun s : ℝ ↦ (1 / p) * ‖u s.toNNReal ω‖ ^ p +
          (1 / q) * ‖smoothDual η lam s.toNNReal ω‖ ^ q) (Icc (0 : ℝ) T) :=
        (hu_all.const_mul (1 / p)).fun_add
          ((hcontr_η.1.congr_fun (fun s hs ↦ by
            dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc).const_mul
              (1 / q))
      refine hdom_s.mono' hηu_meas (Eventually.of_forall fun s ↦ ?_)
      have h1 : ‖smoothDual η lam s.toNNReal ω (u s.toNNReal ω)‖ ≤
          ‖u s.toNNReal ω‖ * ‖smoothDual η lam s.toNNReal ω‖ := by
        rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ _
      have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (smoothDual η lam s.toNNReal ω)) hconj
      dsimp only [q]
      linarith [show ‖u s.toNNReal ω‖ ^ p / p = (1 / p) * ‖u s.toNNReal ω‖ ^ p by ring,
        show ‖smoothDual η lam s.toNNReal ω‖ ^ (p / (p - 1)) / (p / (p - 1)) =
          (1 / (p / (p - 1))) * ‖smoothDual η lam s.toNNReal ω‖ ^ (p / (p - 1)) by ring]
    exact (hηu_int_ω.fun_sub hi_in).congr (hω_lam.mono fun s hs ↦ by
      dsimp only; linarith [hs.2])
  let RHS : ℝ → ℝ := fun s ↦
    2 * (δ ^ q / q) * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ q +
    C_fac * (‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p +
      R₀ ^ p * Real.exp (-(lam * p) * s) +
      ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p) +
    lam * ‖R s.toNNReal‖ ^ 2
  have hRHS_int : IntegrableOn RHS (Icc (0 : ℝ) T) :=
    ((hcontr_η.1.const_mul _).fun_add
      (((hU_sub_int.fun_add hExp_int).fun_add hW_sub_int).const_mul C_fac)).fun_add hR_s_int
  have hpt_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2 ≤ RHS s := by
    filter_upwards [hω_lam, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs_mem.2
    let V_s : V := Real.exp (-lam * s) • v₀ ω + expSmooth lam (fun r ↦ u r.toNNReal ω) s +
      W_V s.toNNReal ω - expSmooth lam (fun r ↦ W_V r.toNNReal ω) s
    have hdecomp : smoothState ι X₀ u I lam s.toNNReal ω = ι V_s + R s.toNNReal := by
      have hI_int1 : IntegrableOn (fun r : ℝ ↦ I r.toNNReal ω) (Icc (0 : ℝ) T) :=
        (hI_cont.comp continuous_real_toNNReal.continuousOn fun r (hr : r ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hr.2).integrableOn_Icc
      have hIV_int1 : IntegrableOn (fun r : ℝ ↦ I_V r.toNNReal ω) (Icc (0 : ℝ) T) :=
        (hIV_cont.comp continuous_real_toNNReal.continuousOn fun r (hr : r ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hr.2).integrableOn_Icc
      have hsm_IV : expSmooth lam (fun r ↦ I_V r.toNNReal ω) s =
          ι (expSmooth lam (fun r ↦ W_V r.toNNReal ω) s) := by
        rw [map_expSmooth ι hlam_pos hs_mem hW_int1]
        exact expSmooth_congr_ae hs_mem ((ae_restrict_mem measurableSet_Icc).mono
          fun r hr ↦ hIV_eq_W r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
      have hsm_sub := expSmooth_sub hlam_pos hs_mem hI_int1 hIV_int1
      dsimp only [smoothState, V_s, R]
      rw [Real.coe_toNNReal s hs_mem.1, map_sub, map_add, map_add, map_smul,
        hsm_sub, hsm_IV, hIV_eq_W s.toNNReal hsT]
      module
    have hι_diff : ι (u s.toNNReal ω - V_s) =
        lam⁻¹ • smoothDrift ι X₀ u I lam s.toNNReal ω + R s.toNNReal := by
      rw [map_sub, smoothDrift_def, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul, hdecomp]
      abel
    have hpair := hs.1 (u s.toNNReal ω - V_s)
    rw [hι_diff, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hpair
    let bval := smoothDrift ι X₀ u I lam s.toNNReal ω
    have hcs : |⟪bval, R s.toNNReal⟫_ℝ| ≤
        (1 / 2) * (lam⁻¹ * ‖bval‖ ^ 2) + (1 / 2) * (lam * ‖R s.toNNReal‖ ^ 2) := by
      have h1 := abs_real_inner_le_norm bval (R s.toNNReal)
      have hsq := sq_nonneg (Real.sqrt lam⁻¹ * ‖bval‖ - Real.sqrt lam * ‖R s.toNNReal‖)
      have hm : Real.sqrt lam⁻¹ * Real.sqrt lam = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hlam_pos.le), inv_mul_cancel₀ hlam_pos.ne',
          Real.sqrt_one]
      have hs1 : (Real.sqrt lam⁻¹) ^ 2 = lam⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hlam_pos.le)
      have hs2 : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      have hsq1 : (Real.sqrt lam⁻¹ * ‖bval‖) ^ 2 = lam⁻¹ * ‖bval‖ ^ 2 := by rw [mul_pow, hs1]
      have hsq2 : (Real.sqrt lam * ‖R s.toNNReal‖) ^ 2 = lam * ‖R s.toNNReal‖ ^ 2 := by
        rw [mul_pow, hs2]
      have hmul : (Real.sqrt lam⁻¹ * ‖bval‖) * (Real.sqrt lam * ‖R s.toNNReal‖) =
          ‖bval‖ * ‖R s.toNNReal‖ := by
        calc (Real.sqrt lam⁻¹ * ‖bval‖) * (Real.sqrt lam * ‖R s.toNNReal‖)
            = (Real.sqrt lam⁻¹ * Real.sqrt lam) * (‖bval‖ * ‖R s.toNNReal‖) := by ring
          _ = ‖bval‖ * ‖R s.toNNReal‖ := by rw [hm, one_mul]
      nlinarith
    have hη_le : smoothDual η lam s.toNNReal ω (u s.toNNReal ω - V_s) ≤
        (δ ^ q / q) * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ q +
        (δ ^ (-p) / p) * ‖u s.toNNReal ω - V_s‖ ^ p := by
      have h1 : smoothDual η lam s.toNNReal ω (u s.toNNReal ω - V_s) ≤
          (δ⁻¹ * ‖u s.toNNReal ω - V_s‖) * (δ * ‖smoothDual η lam s.toNNReal ω‖) := by
        have hnorm : smoothDual η lam s.toNNReal ω (u s.toNNReal ω - V_s) ≤
            ‖smoothDual η lam s.toNNReal ω‖ * ‖u s.toNNReal ω - V_s‖ :=
          (le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]; exact (smoothDual η lam s.toNNReal ω).le_opNorm _)
        have heq : (δ⁻¹ * ‖u s.toNNReal ω - V_s‖) * (δ * ‖smoothDual η lam s.toNNReal ω‖) =
            ‖smoothDual η lam s.toNNReal ω‖ * ‖u s.toNNReal ω - V_s‖ := by
          field_simp [hδ_pos.ne']
        linarith
      have hy := Real.young_inequality_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg (u s.toNNReal ω - V_s)))
        (mul_nonneg hδ_pos.le (norm_nonneg (smoothDual η lam s.toNNReal ω))) hconj
      rw [Real.mul_rpow (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _),
        Real.mul_rpow hδ_pos.le (norm_nonneg _),
        Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le] at hy
      have hη_eq : ‖smoothDual η lam s.toNNReal ω‖ =
          ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ := by
        dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs_mem.1]
      have h1' : smoothDual η lam s.toNNReal ω (u s.toNNReal ω - V_s) ≤
          (δ⁻¹ * ‖u s.toNNReal ω - V_s‖) * (δ * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖) :=
        by simpa only [hη_eq] using h1
      rw [hη_eq] at hy
      dsimp only [q]
      linarith [show δ ^ (-p) * ‖u s.toNNReal ω - V_s‖ ^ p / p =
          (δ ^ (-p) / p) * ‖u s.toNNReal ω - V_s‖ ^ p by ring,
        show δ ^ (p / (p - 1)) * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ (p / (p - 1)) /
            (p / (p - 1)) =
          (δ ^ (p / (p - 1)) / (p / (p - 1))) *
            ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ (p / (p - 1)) by ring]
    have hdiff_V : ‖u s.toNNReal ω - V_s‖ ^ p ≤ 3 ^ p *
        (‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p +
          R₀ ^ p * Real.exp (-(lam * p) * s) +
          ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p) := by
      let a : ℝ := ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖
      let b : ℝ := R₀ * Real.exp (-lam * s)
      let c : ℝ := ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := mul_nonneg hR₀_nn (Real.exp_pos _).le
      have hc : 0 ≤ c := norm_nonneg _
      have htri : ‖u s.toNNReal ω - V_s‖ ≤ a + b + c := by
        have heq : u s.toNNReal ω - V_s =
            (-(expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω)) -
            Real.exp (-lam * s) • v₀ ω +
            (expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω) := by
          dsimp only [V_s]; abel
        rw [heq]
        have h1 := norm_add_le
          ((-(expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω)) -
            Real.exp (-lam * s) • v₀ ω)
          (expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω)
        have h2 := norm_sub_le
          (-(expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω))
          (Real.exp (-lam * s) • v₀ ω)
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
        have h3 : Real.exp (-lam * s) * ‖v₀ ω‖ ≤ b := by
          dsimp only [b]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hv₀_bd (Real.exp_pos _).le
        dsimp only [a, c]; linarith
      let m : ℝ := max (max a b) c
      have hm_nn : 0 ≤ m := le_trans ha ((le_max_left a b).trans (le_max_left _ c))
      have hsum_le : a + b + c ≤ 3 * m := by
        have hma : a ≤ m := (le_max_left a b).trans (le_max_left _ c)
        have hmb : b ≤ m := (le_max_right a b).trans (le_max_left _ c)
        have hmc : c ≤ m := le_max_right _ c
        linarith
      have hmp : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
        have hnn_a : 0 ≤ a ^ p := Real.rpow_nonneg ha p
        have hnn_b : 0 ≤ b ^ p := Real.rpow_nonneg hb p
        have hnn_c : 0 ≤ c ^ p := Real.rpow_nonneg hc p
        rcases le_total (max a b) c with h1 | h1
        · rw [show m = c from max_eq_right h1]; linarith
        · rw [show m = max a b from max_eq_left h1]
          rcases le_total a b with h2 | h2
          · rw [max_eq_right h2]; linarith
          · rw [max_eq_left h2]; linarith
      have hbp : b ^ p = R₀ ^ p * Real.exp (-(lam * p) * s) := by
        dsimp only [b]
        rw [Real.mul_rpow hR₀_nn (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring
      calc ‖u s.toNNReal ω - V_s‖ ^ p
          ≤ (3 * m) ^ p := Real.rpow_le_rpow (norm_nonneg _) (htri.trans hsum_le) hp_pos.le
        _ = 3 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
        _ ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) :=
            mul_le_mul_of_nonneg_left hmp (by positivity)
        _ = 3 ^ p * (a ^ p + R₀ ^ p * Real.exp (-(lam * p) * s) + c ^ p) := by rw [hbp]
    have hstep1 : lam⁻¹ * ‖bval‖ ^ 2 ≤
        2 * smoothDual η lam s.toNNReal ω (u s.toNNReal ω - V_s) + lam * ‖R s.toNNReal‖ ^ 2 := by
      linarith [neg_abs_le ⟪bval, R s.toNNReal⟫_ℝ]
    have hfac_nn : 0 ≤ 2 * (δ ^ (-p) / p) := by
      have : 0 ≤ δ ^ (-p) := Real.rpow_nonneg hδ_pos.le _
      positivity
    have hcomb := mul_le_mul_of_nonneg_left hdiff_V hfac_nn
    dsimp only [RHS, C_fac]
    linarith
  have hint_le := integral_mono_ae hb_int_ω hRHS_int hpt_ae
  have hRHS_eq : ∫ s in Icc (0 : ℝ) T, RHS s =
      2 * (δ ^ q / q) * (∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ q) +
      C_fac * ((∫ s in Icc (0 : ℝ) T,
          ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p) +
        R₀ ^ p * (∫ s in Icc (0 : ℝ) T, Real.exp (-(lam * p) * s)) +
        (∫ s in Icc (0 : ℝ) T,
          ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p)) +
      lam * (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal‖ ^ 2) := by
    dsimp only [RHS]
    rw [integral_add ((hcontr_η.1.const_mul _).fun_add
        (((hU_sub_int.fun_add hExp_int).fun_add hW_sub_int).const_mul C_fac)) hR_s_int,
      integral_add (hcontr_η.1.const_mul _)
        (((hU_sub_int.fun_add hExp_int).fun_add hW_sub_int).const_mul C_fac),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hU_sub_int.fun_add hExp_int) hW_sub_int,
      integral_add hU_sub_int hExp_int, integral_const_mul]
  rw [hRHS_eq] at hint_le
  have h1 := mul_le_mul_of_nonneg_left hcontr_η.2 (by positivity : 0 ≤ 2 * (δ ^ q / q))
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hV0_int_le (Real.rpow_nonneg hR₀_nn p)) hC_fac_pos.le
  dsimp only [q, C_fac, R] at hint_le h1 h2
  linarith only [hint_le, h1, h2]

/-- **Step C**: as `lam → ∞`, both the smoothed dissipation `lam⁻¹ E[∫_0^T ‖b_λ‖^2]` and the `L^2`
approximation error `E[∫_0^T ‖X_λ - ι ∘ u‖^2]` converge to `0`. -/
theorem smoothState_dissipation_tendsto {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hweak_all : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), ∀ v : V,
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) :
    Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ∂P) atTop (𝓝 0) ∧
    Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖smoothState ι X₀ u I lam s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, hq, hq_pos, _⟩ := holderConjugate_div_sub_one hp
  have hA := smoothState_stepA hp hX₀_meas hu_prog hu_all hη_prog hη_all hI hweak_all
  have hB := fun {lam : ℝ} (hlam : 0 < lam) ↦
    smoothState_stepB hβ hp hX₀_meas hX₀_lp hu_prog hu_all hu_int hη_prog hη_all hη_int
      hI hweak_all hlam
  have hu_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp (stronglyMeasurable_eval_of_progressive hu_prog ω)
      (hu_all ω)
  have hη_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  have hmain : Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨v₀, R₀, hR₀_nn, hv₀_meas, hv₀_bd, hv₀_err⟩ :=
      exists_stronglyMeasurable_v_approx (ℱ.le 0) hι_dense hX₀_meas hX₀_lp
        (by positivity : 0 < ε / 4)
    obtain ⟨Z_V, W_V, I_V, hI_V, hW_cont, _, hW_prog, hIV_eq_W, _, hW_p_int, hZ_err⟩ :=
      exists_v_step_wiener_approx hβ e T hι_dense hp hI (by positivity : 0 < ε / 4)
    have hW_all (ω : Ω) : IntegrableOn (fun s : ℝ ↦ ‖W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
        ((hW_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
    have hW_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ W_V s.toNNReal ω) (Icc (0 : ℝ) T) :=
      integrableOn_of_integrableOn_rpow hp (stronglyMeasurable_eval_of_progressive hW_prog ω)
        (hW_all ω)
    let ΔX₀ : Ω → H := fun ω ↦ X₀ ω - ι (v₀ ω)
    have hΔX₀_meas : StronglyMeasurable[ℱ 0] ΔX₀ :=
      hX₀_meas.sub (ι.continuous.comp_stronglyMeasurable hv₀_meas)
    have hΔX₀_lp : MemLp ΔX₀ 2 P :=
      hX₀_lp.sub (MemLp.of_bound ((ι.continuous.comp_stronglyMeasurable
        (hv₀_meas.mono (ℱ.le 0))).aestronglyMeasurable) (‖ι‖ * R₀)
        (Eventually.of_forall fun ω ↦ (ι.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hv₀_bd ω) (norm_nonneg ι))))
    have hΔI := hI.wSub hβ hI_V
    let Cη : ℝ := (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P) + 1
    have hCη_pos : 0 < Cη := by
      have hnn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P :=
        integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _
      dsimp only [Cη]; linarith
    let δ : ℝ := (ε * q / (8 * Cη)) ^ (1 / q)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hδq : δ ^ q = ε * q / (8 * Cη) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hη_term : 2 * (δ ^ q / q) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P) <
        ε / 4 := by
      rw [hδq]
      have hlt : (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P) < Cη := by
        dsimp only [Cη]; linarith
      have h1 : 2 * (ε * q / (8 * Cη) / q) = ε / (4 * Cη) := by
        dsimp only [q]; field_simp [hq_pos.ne', hCη_pos.ne']; ring
      rw [h1]
      have h2 : ε / (4 * Cη) * Cη = ε / 4 := by field_simp [hCη_pos.ne']
      calc ε / (4 * Cη) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P)
          < ε / (4 * Cη) * Cη := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε / 4 := h2
    have hlim_u := tendsto_integral_expSmooth_sub_rpow_prod hp hu_prog hu_all hu_int
    have hlim_W := tendsto_integral_expSmooth_sub_rpow_prod hp hW_prog hW_all hW_p_int
    let C_fac : ℝ := 2 * (δ ^ (-p) / p) * 3 ^ p
    have hC_fac_pos : 0 < C_fac := by
      have : 0 < δ ^ (-p) := Real.rpow_pos_of_pos hδ_pos _
      dsimp only [C_fac]; positivity
    obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hlim_u.eventually (Iio_mem_nhds
      (by positivity : 0 < ε / (6 * C_fac))))
    obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hlim_W.eventually (Iio_mem_nhds
      (by positivity : 0 < ε / (6 * C_fac))))
    let L₃ : ℝ := (R₀ ^ p + 1) * (6 * C_fac) / (p * ε) + 1
    refine ⟨max (max L₁ L₂) (max L₃ 1), fun lam hlam_ge ↦ ?_⟩
    have hlam_L1 : L₁ ≤ lam := (le_max_left L₁ L₂).trans ((le_max_left _ _).trans hlam_ge)
    have hlam_L2 : L₂ ≤ lam := (le_max_right L₁ L₂).trans ((le_max_left _ _).trans hlam_ge)
    have hlam_L3 : L₃ ≤ lam := (le_max_left L₃ 1).trans ((le_max_right _ _).trans hlam_ge)
    have hlam_pos : 0 < lam := by
      have : (1 : ℝ) ≤ lam := (le_max_right L₃ 1).trans ((le_max_right _ _).trans hlam_ge)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)]
    obtain ⟨hR2_int, hR_bd⟩ := smoothRemainder_energy_bound hβ hΔX₀_meas hΔX₀_lp hΔI hlam_pos
    let R : ℝ≥0 → Ω → H := fun t ω ↦
      Real.exp (-lam * (t : ℝ)) • ΔX₀ ω + (I t ω - I_V t ω) -
        expSmooth lam (fun s ↦ I s.toNNReal ω - I_V s.toNNReal ω) t
    have hR_small : lam * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) ∂P) < ε / 4 := by
      have h1 : 2 * lam * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) ∂P) < ε / 2 := by
        linarith
      linarith
    let U_err : Ω → ℝ := fun ω ↦
      ∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p
    let W_err : Ω → ℝ := fun ω ↦
      ∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p
    have hU_err_int : Integrable U_err P := by
      have hsm := (isStronglyProgressiveOn_expSmooth lam hu_prog hu_int1).1
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
          ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s ω‖ ^ p) := fun t ht ↦
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
          ((hsm t ht).sub (hu_prog t ht))
      refine ((hu_int.const_mul 2).const_mul (2 ^ p)).mono'
        (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
          (ℱ.le T)).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
            setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
              rw [Real.coe_toNNReal s hs.1]))
        (Eventually.of_forall fun ω ↦ ?_)
      have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hp.le hlam_pos
        (stronglyMeasurable_eval_of_progressive hu_prog ω) (hu_all ω)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
      have hdom_ω : IntegrableOn (fun s : ℝ ↦
          2 ^ p * (‖expSmooth lam (fun r ↦ u r.toNNReal ω) s‖ ^ p + ‖u s.toNNReal ω‖ ^ p))
          (Icc (0 : ℝ) T) := (hcontr.1.fun_add (hu_all ω)).const_mul (2 ^ p)
      have hsub_ω : IntegrableOn (fun s : ℝ ↦
          ‖expSmooth lam (fun r ↦ u r.toNNReal ω) s - u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
        hdom_ω.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
            (((continuousOn_expSmooth (hu_int1 ω)).aestronglyMeasurable measurableSet_Icc).sub
              (stronglyMeasurable_eval_of_progressive hu_prog ω)))
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
              (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le))
      have hle := setIntegral_mono_on hsub_ω hdom_ω measurableSet_Icc fun s _ ↦
        (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      rw [integral_const_mul, integral_add hcontr.1 (hu_all ω)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hcontr.2]) (by positivity))
    have hW_err_int : Integrable W_err P := by
      have hsm := (isStronglyProgressiveOn_expSmooth lam hW_prog hW_int1).1
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
          ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s ω‖ ^ p) := fun t ht ↦
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
          ((hsm t ht).sub (hW_prog t ht))
      refine ((hW_p_int.const_mul 2).const_mul (2 ^ p)).mono'
        (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
          (ℱ.le T)).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
            setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
              rw [Real.coe_toNNReal s hs.1]))
        (Eventually.of_forall fun ω ↦ ?_)
      have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hp.le hlam_pos
        (stronglyMeasurable_eval_of_progressive hW_prog ω) (hW_all ω)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
      have hdom_ω : IntegrableOn (fun s : ℝ ↦
          2 ^ p * (‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s‖ ^ p + ‖W_V s.toNNReal ω‖ ^ p))
          (Icc (0 : ℝ) T) := (hcontr.1.fun_add (hW_all ω)).const_mul (2 ^ p)
      have hsub_ω : IntegrableOn (fun s : ℝ ↦
          ‖expSmooth lam (fun r ↦ W_V r.toNNReal ω) s - W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
        hdom_ω.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
            (((continuousOn_expSmooth (hW_int1 ω)).aestronglyMeasurable measurableSet_Icc).sub
              (stronglyMeasurable_eval_of_progressive hW_prog ω)))
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
              (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le))
      have hle := setIntegral_mono_on hsub_ω hdom_ω measurableSet_Icc fun s _ ↦
        (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      rw [integral_const_mul, integral_add hcontr.1 (hW_all ω)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hcontr.2]) (by positivity))
    have hη_sm := (isStronglyProgressiveOn_expSmooth lam hη_prog hη_int1).1
    have hηu_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ smoothDual η lam s ω (u s ω)) :=
      fun r hr ↦ isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hη_sm r hr).prodMk (hu_prog r hr))
    obtain ⟨_, hX_cont, _, hb_int, _⟩ := hA.1 hlam_pos
    have hω_le : ∀ᵐ ω ∂P,
        (∫ s in Icc (0 : ℝ) T, lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ≤
        2 * (δ ^ q / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) +
        C_fac * (U_err ω + R₀ ^ p * (lam * p)⁻¹ + W_err ω) +
        lam * (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) := by
      filter_upwards [hA.2, hIV_eq_W] with ω hω_A hω_IV
      dsimp only [q, C_fac, U_err, W_err, R, ΔX₀]
      exact smoothDrift_dissipation_omega_bound hp hlam_pos hδ_pos hR₀_nn ω (hv₀_bd ω)
        (stronglyMeasurable_eval_of_progressive hu_prog ω) (hu_all ω)
        (stronglyMeasurable_eval_of_progressive hη_prog ω) (hη_all ω)
        (stronglyMeasurable_eval_of_progressive hW_prog ω) (hW_all ω)
        (hI.hasContinuousSupMoment.continuousOn_path ω)
        (hI_V.hasContinuousSupMoment.continuousOn_path ω)
        hω_IV (hX_cont ω) (hb_int ω) (hω_A hlam_pos).2
        (stronglyMeasurable_eval_of_progressive hηu_prog ω)
    have hRHS_P_int : Integrable (fun ω ↦
        2 * (δ ^ q / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) +
        C_fac * (U_err ω + R₀ ^ p * (lam * p)⁻¹ + W_err ω) +
        lam * (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2)) P :=
      ((hη_int.const_mul _).fun_add
        (((hU_err_int.fun_add (integrable_const _)).fun_add hW_err_int).const_mul C_fac)).fun_add
        (hR2_int.const_mul lam)
    have hE_le := integral_mono_ae (hB hlam_pos).2.2.1 hRHS_P_int hω_le
    rw [integral_add ((hη_int.const_mul _).fun_add
        (((hU_err_int.fun_add (integrable_const _)).fun_add hW_err_int).const_mul C_fac))
        (hR2_int.const_mul lam),
      integral_add (hη_int.const_mul _)
        (((hU_err_int.fun_add (integrable_const _)).fun_add hW_err_int).const_mul C_fac),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hU_err_int.fun_add (integrable_const _)) hW_err_int,
      integral_add hU_err_int (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hE_le
    have hU_lt : ∫ ω, U_err ω ∂P < ε / (6 * C_fac) := hL₁ lam hlam_L1
    have hW_lt : ∫ ω, W_err ω ∂P < ε / (6 * C_fac) := hL₂ lam hlam_L2
    have hV0_lt : R₀ ^ p * (lam * p)⁻¹ < ε / (6 * C_fac) := by
      have hlam_gt : (R₀ ^ p + 1) * (6 * C_fac) / (p * ε) < lam := by
        dsimp only [L₃] at hlam_L3; linarith
      have h1 : (R₀ ^ p + 1) * (6 * C_fac) < lam * (p * ε) :=
        (div_lt_iff₀ (mul_pos hp_pos hε)).mp hlam_gt
      have hlp : 0 < lam * p := mul_pos hlam_pos hp_pos
      have h6C : 0 < 6 * C_fac := by positivity
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hlp h6C]
      have h2 : R₀ ^ p * (6 * C_fac) < (R₀ ^ p + 1) * (6 * C_fac) := by
        have : R₀ ^ p < R₀ ^ p + 1 := lt_add_one _
        exact mul_lt_mul_of_pos_right this h6C
      calc R₀ ^ p * (6 * C_fac) < (R₀ ^ p + 1) * (6 * C_fac) := h2
        _ < lam * (p * ε) := h1
        _ = ε * (lam * p) := by ring
    have hC_sum : C_fac * ((∫ ω, U_err ω ∂P) + R₀ ^ p * (lam * p)⁻¹ + ∫ ω, W_err ω ∂P) <
        ε / 2 := by
      have hlt : (∫ ω, U_err ω ∂P) + R₀ ^ p * (lam * p)⁻¹ + ∫ ω, W_err ω ∂P <
          3 * (ε / (6 * C_fac)) := by
        linarith only [hU_lt, hW_lt, hV0_lt]
      have heq : C_fac * (3 * (ε / (6 * C_fac))) = ε / 2 := by
        field_simp [hC_fac_pos.ne']; ring
      linarith only [mul_lt_mul_of_pos_left hlt hC_fac_pos, heq]
    linarith only [hE_le, hη_term, hC_sum, hR_small]
  refine ⟨hmain, ?_⟩
  -- Deduce E[∫_0^T ‖X_λ - ι u‖^2] = lam⁻¹ * (lam⁻¹ E[∫_0^T ‖b_λ‖^2]) → 0
  have heq : ∀ᶠ lam : ℝ in atTop,
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖smoothState ι X₀ u I lam s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) ∂P) =
      lam⁻¹ * (∫ ω, (∫ s in Icc (0 : ℝ) T,
        lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ∂P) := by
    refine eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := by linarith
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [smoothDrift]
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow, norm_sub_rev]
    field_simp [hlam_pos.ne']
  have hlim0 : Tendsto (fun lam : ℝ ↦ lam⁻¹ * (∫ ω, (∫ s in Icc (0 : ℝ) T,
      lam⁻¹ * ‖smoothDrift ι X₀ u I lam s.toNNReal ω‖ ^ 2) ∂P)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul hmain
  exact hlim0.congr' (heq.mono fun _ h ↦ h.symm)

/-- Vanishing of the smoothed dual-pairing approximation error
`E[∫_0^T |η_λ(u) - η(u)|] → 0` as `lam → ∞`. -/
theorem tendsto_integral_abs_smoothDual_sub {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P) :
    Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
        η s.toNNReal ω (u s.toNNReal ω)|) ∂P) atTop (𝓝 0) := by
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, hq, hq_pos, hconj⟩ := holderConjugate_div_sub_one hp
  have hη_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  have hlim_η := tendsto_integral_expSmooth_sub_rpow_prod hq hη_prog hη_all hη_int
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Cu : ℝ := (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) + 1
  have hCu_pos : 0 < Cu := by
    have hnn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [Cu]; linarith
  let δ : ℝ := (ε * p / (2 * Cu)) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδp : δ ^ p = ε * p / (2 * Cu) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hu_term : (δ ^ p / p) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) < ε / 2 := by
    rw [hδp]
    have hlt : (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) < Cu := by
      dsimp only [Cu]; linarith
    have h1 : ε * p / (2 * Cu) / p = ε / (2 * Cu) := by
      field_simp [hp_pos.ne', hCu_pos.ne']
    rw [h1]
    have h2 : ε / (2 * Cu) * Cu = ε / 2 := by field_simp [hCu_pos.ne']
    calc ε / (2 * Cu) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P)
        < ε / (2 * Cu) * Cu := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := h2
  have hfac_pos : 0 < δ ^ (-q) / q := div_pos (Real.rpow_pos_of_pos hδ_pos _) hq_pos
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim_η.eventually (Iio_mem_nhds
    (div_pos (by positivity : 0 < ε / 2) hfac_pos)))
  refine ⟨max L 1, fun lam hlam_ge ↦ ?_⟩
  have hlam_L : L ≤ lam := (le_max_left L 1).trans hlam_ge
  have hlam_pos : 0 < lam := by linarith [le_max_right L 1]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
  have hη_sm := (isStronglyProgressiveOn_expSmooth lam hη_prog hη_int1).1
  let Eη : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ q
  have hEη_int : Integrable Eη P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
        ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s ω‖ ^ q) := fun t ht ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
        ((hη_sm t ht).sub (hη_prog t ht))
    refine ((hη_int.const_mul 2).const_mul (2 ^ q)).mono'
      (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
        (ℱ.le T)).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            rw [Real.coe_toNNReal s hs.1]))
      (Eventually.of_forall fun ω ↦ ?_)
    have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hq.le hlam_pos
      (stronglyMeasurable_eval_of_progressive hη_prog ω) (hη_all ω)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
    have hdom_ω : IntegrableOn (fun s : ℝ ↦
        2 ^ q * (‖expSmooth lam (fun r ↦ η r.toNNReal ω) s‖ ^ q + ‖η s.toNNReal ω‖ ^ q))
        (Icc (0 : ℝ) T) := (hcontr.1.fun_add (hη_all ω)).const_mul (2 ^ q)
    have hsub_ω : IntegrableOn (fun s : ℝ ↦
        ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ q) (Icc (0 : ℝ) T) :=
      hdom_ω.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
        (((continuousOn_expSmooth (hη_int1 ω)).aestronglyMeasurable measurableSet_Icc).sub
          (stronglyMeasurable_eval_of_progressive hη_prog ω)))
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
            (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le))
    have hle := setIntegral_mono_on hsub_ω hdom_ω measurableSet_Icc fun s _ ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le)
    rw [integral_const_mul, integral_add hcontr.1 (hη_all ω)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hcontr.2]) (by positivity))
  have hω_le (ω : Ω) :
      (∫ s in Icc (0 : ℝ) T, |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
        η s.toNNReal ω (u s.toNNReal ω)|) ≤
      (δ ^ p / p) * (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) +
      (δ ^ (-q) / q) * Eη ω := by
    have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hq.le hlam_pos
      (stronglyMeasurable_eval_of_progressive hη_prog ω) (hη_all ω)
    have hsub_ω : IntegrableOn (fun s : ℝ ↦
        ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ q) (Icc (0 : ℝ) T) :=
      ((hcontr.1.fun_add (hη_all ω)).const_mul (2 ^ q)).mono'
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
          (((continuousOn_expSmooth (hη_int1 ω)).aestronglyMeasurable measurableSet_Icc).sub
            (stronglyMeasurable_eval_of_progressive hη_prog ω)))
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
            (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le))
    have hdom_s : IntegrableOn (fun s : ℝ ↦ (δ ^ p / p) * ‖u s.toNNReal ω‖ ^ p +
        (δ ^ (-q) / q) * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ q)
        (Icc (0 : ℝ) T) := ((hu_all ω).const_mul _).fun_add (hsub_ω.const_mul _)
    have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
        |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) - η s.toNNReal ω (u s.toNNReal ω)| ≤
        (δ ^ p / p) * ‖u s.toNNReal ω‖ ^ p +
        (δ ^ (-q) / q) * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ q := by
      have h1 : |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)| ≤
          (δ * ‖u s.toNNReal ω‖) * (δ⁻¹ * ‖smoothDual η lam s.toNNReal ω - η s.toNNReal ω‖) := by
        have hsub_app : smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
            η s.toNNReal ω (u s.toNNReal ω) =
            (smoothDual η lam s.toNNReal ω - η s.toNNReal ω) (u s.toNNReal ω) := rfl
        rw [hsub_app, ← Real.norm_eq_abs]
        have hle := (smoothDual η lam s.toNNReal ω - η s.toNNReal ω).le_opNorm (u s.toNNReal ω)
        have heq : (δ * ‖u s.toNNReal ω‖) * (δ⁻¹ * ‖smoothDual η lam s.toNNReal ω -
            η s.toNNReal ω‖) = ‖smoothDual η lam s.toNNReal ω - η s.toNNReal ω‖ *
            ‖u s.toNNReal ω‖ := by field_simp [hδ_pos.ne']
        linarith
      have hy := Real.young_inequality_of_nonneg
        (mul_nonneg hδ_pos.le (norm_nonneg (u s.toNNReal ω)))
        (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
          (norm_nonneg (smoothDual η lam s.toNNReal ω - η s.toNNReal ω))) hconj
      rw [Real.mul_rpow hδ_pos.le (norm_nonneg _),
        Real.mul_rpow (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _),
        Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le] at hy
      have hη_eq : smoothDual η lam s.toNNReal ω = expSmooth lam (fun r ↦ η r.toNNReal ω) s := by
        dsimp only [smoothDual]; rw [Real.coe_toNNReal s hs.1]
      have h1' : |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)| ≤
          (δ * ‖u s.toNNReal ω‖) *
            (δ⁻¹ * ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖) := by
        simpa only [hη_eq] using h1
      rw [hη_eq] at hy
      dsimp only [q]
      linarith [show δ ^ p * ‖u s.toNNReal ω‖ ^ p / p =
          (δ ^ p / p) * ‖u s.toNNReal ω‖ ^ p by ring,
        show δ ^ (-(p / (p - 1))) *
            ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ (p / (p - 1)) /
              (p / (p - 1)) =
          (δ ^ (-(p / (p - 1))) / (p / (p - 1))) *
            ‖expSmooth lam (fun r ↦ η r.toNNReal ω) s - η s.toNNReal ω‖ ^ (p / (p - 1)) by ring]
    have hprog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ |smoothDual η lam s ω (u s ω) - η s ω (u s ω)|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hη_sm r hr).prodMk (hu_prog r hr))).sub
          (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hη_prog r hr).prodMk (hu_prog r hr))))
    have hlhs_int : IntegrableOn (fun s : ℝ ↦
        |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) - η s.toNNReal ω (u s.toNNReal ω)|)
        (Icc (0 : ℝ) T) :=
      hdom_s.mono' (stronglyMeasurable_eval_of_progressive hprog ω)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt s hs)
    have hle := setIntegral_mono_on hlhs_int hdom_s measurableSet_Icc hpt
    rw [integral_add ((hu_all ω).const_mul _) (hsub_ω.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  have hlhs_P_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |smoothDual η lam s.toNNReal ω (u s.toNNReal ω) - η s.toNNReal ω (u s.toNNReal ω)|) P := by
    have hprog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ |smoothDual η lam s ω (u s ω) - η s ω (u s ω)|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hη_sm r hr).prodMk (hu_prog r hr))).sub
          (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hη_prog r hr).prodMk (hu_prog r hr))))
    refine ((hu_int.const_mul _).fun_add (hEη_int.const_mul _)).mono'
      (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
        exact hω_le ω)
  have hE_le := integral_mono hlhs_P_int ((hu_int.const_mul _).fun_add (hEη_int.const_mul _)) hω_le
  rw [integral_add (hu_int.const_mul _) (hEη_int.const_mul _),
    integral_const_mul, integral_const_mul] at hE_le
  have hη_lt : (δ ^ (-q) / q) * (∫ ω, Eη ω ∂P) < ε / 2 :=
    (lt_div_iff₀' hfac_pos).mp (hL lam hlam_L)
  linarith

end StepC

end ProbabilityTheory
