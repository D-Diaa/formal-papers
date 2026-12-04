module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Dynamics.Flow.SuspensionMeasure.Ergodicity

/-!
# Shadow Hole Survival Decay and Nontrivial ZMod 3 Witnesses

Building on `PaperLib.Dynamics.Flow.SuspensionMeasure.Basic` and
`PaperLib.Dynamics.Flow.SuspensionMeasure.Ergodicity`, this module develops discrete and
continuous-time hole-avoidance survival sets, ergodic shadow hole-hitting decay, and concrete
`[Nontrivial]` witnesses over `ZMod 3`:

1. **Discrete and continuous-time hole survival sets and shadow comparison**:
   - `Dynamics.discreteSurvivalSet` and `Dynamics.continuousSurvivalSet`: discrete and
     continuous-time hole-avoidance survival sets, antitonicity, and bounded-roof shadow inclusion
     `Dynamics.continuousSurvivalSet_inter_specialPhaseSpace_subset`.

2. **Ergodic hole-hitting and asymptotic survival decay**:
   - `Dynamics.measure_iInter_discreteSurvivalSet_eq_zero`,
     `Dynamics.ae_exists_iterate_mem_of_ergodic`, and
     `Dynamics.tendsto_measure_discreteSurvivalSet_atTop`: almost-everywhere forward orbit hitting
     and discrete survival vanishing for positive-measure null-measurable holes.
   - `Dynamics.tendsto_prod_volume_continuousSurvivalSet_atTop` and
     `Dynamics.tendsto_suspensionMeasure_real_continuousSurvivalSet_atTop`: continuous-time shadow
     survival vanishing under product volume and `MeasureTheory.suspensionMeasure`.

3. **Concrete `[Nontrivial]` positive and negative witnesses over `ZMod 3`**:
   - `Dynamics.zmodThreeRoof`, `Dynamics.zmodThreeUniformMeasure`,
     `Dynamics.nontrivial_specialPhaseSubtype_zmodThreeRoof`,
     `Dynamics.measurePreserving_specialSemiflow_zmodThreeRoof`,
     `Dynamics.isErgodicSemigroupAction_specialSemiflow_zmodThreeRoof`, and
     `Dynamics.not_isErgodicSemigroupAction_id_dirac_zmodThree`.

## Main declarations

- `Dynamics.discreteSurvivalSet`, `Dynamics.continuousSurvivalSet`,
  `Dynamics.measure_iInter_discreteSurvivalSet_eq_zero`,
  `Dynamics.ae_exists_iterate_mem_of_ergodic`,
  `Dynamics.tendsto_measure_discreteSurvivalSet_atTop`,
  `Dynamics.continuousSurvivalSet_inter_specialPhaseSpace_subset`,
  `Dynamics.tendsto_prod_volume_continuousSurvivalSet_atTop`,
  `Dynamics.tendsto_suspensionMeasure_real_continuousSurvivalSet_atTop`
- `Dynamics.zmodThreeRoof`, `Dynamics.zmodThreeUniformMeasure`,
  `Dynamics.nontrivial_specialPhaseSubtype_zmodThreeRoof`,
  `Dynamics.measurePreserving_specialSemiflow_zmodThreeRoof`,
  `Dynamics.isErgodicSemigroupAction_specialSemiflow_zmodThreeRoof`,
  `Dynamics.not_isErgodicSemigroupAction_id_dirac_zmodThree`
-/

@[expose] public section

namespace Dynamics

open MeasureTheory Set Filter Topology
open scoped ENNReal

section HoleSurvival

variable {X : Type*}

/-- The discrete survival set `S_disc(T, A, N) = {x : X | ∀ i < N, T^[i] x ∉ A}` of points avoiding
a hole `A ⊆ X` along the first `N` iterates of `T`. -/
def discreteSurvivalSet (T : X → X) (A : Set X) (N : ℕ) : Set X :=
  {x : X | ∀ i < N, T^[i] x ∉ A}

/-- Definitional characterization of `Dynamics.discreteSurvivalSet`. -/
theorem discreteSurvivalSet_def (T : X → X) (A : Set X) (N : ℕ) :
    discreteSurvivalSet T A N = {x : X | ∀ i < N, T^[i] x ∉ A} :=
  rfl

/-- Membership characterization for `Dynamics.discreteSurvivalSet`. -/
@[simp, grind =]
theorem mem_discreteSurvivalSet_iff (T : X → X) (A : Set X) (N : ℕ) (x : X) :
    x ∈ discreteSurvivalSet T A N ↔ ∀ i < N, T^[i] x ∉ A :=
  Iff.rfl

/-- At horizon `0`, the discrete survival set is `Set.univ`. -/
@[simp, grind =]
theorem discreteSurvivalSet_zero (T : X → X) (A : Set X) :
    discreteSurvivalSet T A 0 = univ := by
  ext x
  simp

/-- Antitonicity of `Dynamics.discreteSurvivalSet` in the discrete horizon `N`. -/
theorem discreteSurvivalSet_anti (T : X → X) (A : Set X) :
    Antitone (discreteSurvivalSet T A) :=
  fun _ _ hmn _ hx i hi ↦ hx i (hi.trans_le hmn)

/-- The continuous-time survival set `S_cont(Φ, H, t) = {p | ∀ s ∈ Icc 0 t, Φ s p ∉ H}` of points
whose trajectory under `Φ : ℝ → Ω → Ω` avoids `H ⊆ Ω` on `[0, t]`. -/
def continuousSurvivalSet {Ω : Type*} (Φ : ℝ → Ω → Ω) (H : Set Ω) (t : ℝ) : Set Ω :=
  {p : Ω | ∀ s ∈ Icc 0 t, Φ s p ∉ H}

/-- Definitional characterization of `Dynamics.continuousSurvivalSet`. -/
theorem continuousSurvivalSet_def {Ω : Type*} (Φ : ℝ → Ω → Ω) (H : Set Ω) (t : ℝ) :
    continuousSurvivalSet Φ H t = {p : Ω | ∀ s ∈ Icc 0 t, Φ s p ∉ H} :=
  rfl

/-- Membership characterization for `Dynamics.continuousSurvivalSet`. -/
@[simp, grind =]
theorem mem_continuousSurvivalSet_iff {Ω : Type*} (Φ : ℝ → Ω → Ω) (H : Set Ω) (t : ℝ) (p : Ω) :
    p ∈ continuousSurvivalSet Φ H t ↔ ∀ s ∈ Icc 0 t, Φ s p ∉ H :=
  Iff.rfl

/-- Antitonicity of `Dynamics.continuousSurvivalSet` in the continuous horizon `t`. -/
theorem continuousSurvivalSet_anti {Ω : Type*} (Φ : ℝ → Ω → Ω) (H : Set Ω) :
    Antitone (continuousSurvivalSet Φ H) :=
  fun _ _ ht₁₂ _ hp s hs ↦ hp s ⟨hs.1, hs.2.trans ht₁₂⟩

/-- Shadow survival comparison: when `0 < f y ≤ M` for all `y : X`, any point in
`continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) (N * M) ∩ specialPhaseSpace f` lies in
`discreteSurvivalSet T A (N + 1) ×ˢ Ico 0 M`. -/
theorem continuousSurvivalSet_inter_specialPhaseSpace_subset (T : X → X) {f : X → ℝ}
    (hf_pos : ∀ y, 0 < f y) {M : ℝ} (hf_hi : ∀ y, f y ≤ M) (A : Set X) (N : ℕ) :
    continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) ((N : ℝ) * M) ∩
        specialPhaseSpace f ⊆
      discreteSurvivalSet T A (N + 1) ×ˢ Ico 0 M := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ (hf_pos y).le
  rintro ⟨x, s⟩ ⟨h_surv, hs₀, hs_fx⟩
  have hM_pos : 0 < M := (hf_pos x).trans_le (hf_hi x)
  refine ⟨fun k hk hkA ↦ ?_, hs₀, hs_fx.trans_le (hf_hi x)⟩
  have hk_le : k ≤ N := Nat.le_of_lt_succ hk
  have h_sum_le : birkhoffSum T f k x ≤ (N : ℝ) * M := by
    calc birkhoffSum T f k x
      _ ≤ ∑ _i ∈ Finset.range k, M := Finset.sum_le_sum fun i _ ↦ hf_hi (T^[i] x)
      _ = (k : ℝ) * M := by simp
      _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hM_pos.le
  rcases k.eq_zero_or_pos with rfl | hk_pos
  · exact h_surv 0 ⟨le_rfl, mul_nonneg (Nat.cast_nonneg N) hM_pos.le⟩ <| by
      rw [specialSemiflow_zero_of_mem T ⟨hs₀, hs_fx⟩]
      exact ⟨hkA, trivial⟩
  · have hs_lt_sum : s < birkhoffSum T f k x := by
      have h1 : birkhoffSum T f 1 x ≤ birkhoffSum T f k x :=
        monotone_birkhoffSum_of_nonneg T hf₀ x hk_pos
      rw [birkhoffSum_one_apply] at h1
      linarith
    let τ : ℝ := birkhoffSum T f k x - s
    have hτ_mem : τ ∈ Icc 0 ((N : ℝ) * M) := ⟨by linarith, by linarith⟩
    refine h_surv τ hτ_mem ?_
    have h_le : birkhoffSum T f k x ≤ s + τ := by
      dsimp only [τ]
      linarith
    have h_lt : s + τ < birkhoffSum T f (k + 1) x := by
      rw [birkhoffSum_succ_apply]
      dsimp only [τ]
      linarith [hf_pos (T^[k] x)]
    rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt]
    exact ⟨hkA, trivial⟩

end HoleSurvival

section HoleSurvivalMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Under an ergodic transformation of a finite measure space, the infinite discrete survival
intersection `⋂ N : ℕ, discreteSurvivalSet T A N` has `μ`-measure zero for every null-measurable
hole `A` with `μ A ≠ 0`. -/
theorem measure_iInter_discreteSurvivalSet_eq_zero {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : Ergodic T μ) {A : Set X} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ 0) :
    μ (⋂ N : ℕ, discreteSurvivalSet T A N) = 0 := by
  set S := ⋂ N : ℕ, discreteSurvivalSet T A N
  have hS_eq : S = ⋂ k : ℕ, (T^[k] ⁻¹' A)ᶜ := by
    ext x
    simp only [S, mem_iInter, mem_discreteSurvivalSet_iff, mem_compl_iff, mem_preimage]
    exact ⟨fun h k ↦ h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ ↦ h k⟩
  have hS_nm : NullMeasurableSet S μ := by
    rw [hS_eq]
    exact NullMeasurableSet.iInter fun k ↦
      (hA.preimage (hT.toMeasurePreserving.iterate k).quasiMeasurePreserving).compl
  have hS_sub : S ⊆ T ⁻¹' S := by
    intro x hx
    rw [hS_eq, mem_iInter] at hx
    rw [mem_preimage, hS_eq, mem_iInter]
    intro k
    simpa only [mem_compl_iff, mem_preimage, ← Function.iterate_succ_apply] using hx (k + 1)
  rcases hT.ae_empty_or_univ_of_ae_le_preimage hS_nm hS_sub.eventuallySubset with h_emp | h_univ
  · rwa [ae_eq_empty] at h_emp
  · exfalso
    have hSA_disj : S ∩ A = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxS hxA
      rw [hS_eq, mem_iInter] at hxS
      exact hxS 0 hxA
    have hA_zero : μ A = 0 := by
      have h_ae_A : (S ∩ A : Set X) =ᵐ[μ] A := by
        filter_upwards [h_univ] with x hx
        simp only [mem_inter_iff, and_iff_right_iff_imp]
        intro _
        simpa using hx
      rw [← measure_congr h_ae_A, hSA_disj, measure_empty]
    exact hμA hA_zero

/-- Almost-everywhere forward orbit hitting of a positive-measure null-measurable hole `A` under
an ergodic transformation of a finite measure space. -/
theorem ae_exists_iterate_mem_of_ergodic {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : Ergodic T μ) {A : Set X} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ 0) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, T^[k] x ∈ A := by
  have h0 := measure_iInter_discreteSurvivalSet_eq_zero hT hA hμA
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with x hx
  simp only [mem_iInter, mem_discreteSurvivalSet_iff, not_forall, Classical.not_not] at hx
  rcases hx with ⟨_, k, _, hk⟩
  exact ⟨k, hk⟩

/-- Discrete hole survival decay: under an ergodic transformation of a finite measure space,
`μ (discreteSurvivalSet T A N) → 0` as `N → ∞` whenever `A` is null-measurable with `μ A ≠ 0`. -/
theorem tendsto_measure_discreteSurvivalSet_atTop {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : Ergodic T μ) {A : Set X} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ 0) :
    Tendsto (fun N : ℕ ↦ μ (discreteSurvivalSet T A N)) atTop (𝓝 0) := by
  have h_nm : ∀ N : ℕ, NullMeasurableSet (discreteSurvivalSet T A N) μ := by
    intro N
    have h_eq : discreteSurvivalSet T A N = ⋂ i ∈ (Finset.range N : Set ℕ), (T^[i] ⁻¹' A)ᶜ := by
      ext x
      simp [mem_discreteSurvivalSet_iff]
    rw [h_eq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range N)) fun i _ ↦
      (hA.preimage (hT.toMeasurePreserving.iterate i).quasiMeasurePreserving).compl
  have h_tend :=
    tendsto_measure_iInter_atTop h_nm (discreteSurvivalSet_anti T A) ⟨0, measure_ne_top μ _⟩
  rwa [measure_iInter_discreteSurvivalSet_eq_zero hT hA hμA] at h_tend

/-- Continuous-time shadow hole survival vanishing on `specialPhaseSpace f` under `μ.prod volume`
when `Ergodic T μ` (`IsFiniteMeasure μ`), `0 < f y ≤ M` for all `y : X`, and `A` is
null-measurable with `μ A ≠ 0`. -/
theorem tendsto_prod_volume_continuousSurvivalSet_atTop {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : Ergodic T μ) {f : X → ℝ} (hf_pos : ∀ y, 0 < f y) {M : ℝ}
    (hf_hi : ∀ y, f y ≤ M) {A : Set X} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        (μ.prod volume)
          (continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) t ∩ specialPhaseSpace f))
      atTop (𝓝 0) := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero hμA
  have hM_pos : 0 < M := (hf_pos x₀).trans_le (hf_hi x₀)
  have h_tend_disc := tendsto_measure_discreteSurvivalSet_atTop hT hA hμA
  rw [ENNReal.tendsto_nhds_zero] at h_tend_disc ⊢
  intro η hη
  have hη_div : 0 < η / ENNReal.ofReal M := ENNReal.div_pos hη.ne' ENNReal.ofReal_ne_top
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_tend_disc _ hη_div)
  rw [eventually_atTop]
  refine ⟨(N₀ : ℝ) * M, fun t ht ↦ ?_⟩
  have h_sub := (inter_subset_inter_left _ (continuousSurvivalSet_anti _ _ ht)).trans
    (continuousSurvivalSet_inter_specialPhaseSpace_subset T hf_pos hf_hi A N₀)
  calc (μ.prod volume)
        (continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) t ∩ specialPhaseSpace f)
    _ ≤ (μ.prod volume) (discreteSurvivalSet T A (N₀ + 1) ×ˢ Ico 0 M) := measure_mono h_sub
    _ = μ (discreteSurvivalSet T A (N₀ + 1)) * ENNReal.ofReal M := by
        rw [Measure.prod_prod, Real.volume_Ico, sub_zero]
    _ ≤ (η / ENNReal.ofReal M) * ENNReal.ofReal M :=
        mul_le_mul_of_nonneg_right (hN₀ (N₀ + 1) (Nat.le_succ N₀)) zero_le
    _ = η := ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top

/-- Continuous-time shadow hole survival decay under `MeasureTheory.suspensionMeasure`: if
`Ergodic T μ` (`IsFiniteMeasure μ`), `f : X → ℝ` is measurable with `0 < f y ≤ M` for all `y : X`,
and `A` is null-measurable with `μ A ≠ 0`, then
`(suspensionMeasure μ f).real (continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) t) → 0`
as `t → ∞`. -/
theorem tendsto_suspensionMeasure_real_continuousSurvivalSet_atTop {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : Ergodic T μ) {f : X → ℝ} (hf : Measurable f)
    (hf_pos : ∀ y, 0 < f y) {M : ℝ} (hf_hi : ∀ y, f y ≤ M) {A : Set X}
    (hA : NullMeasurableSet A μ) (hμA : μ A ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        (suspensionMeasure μ f).real
          (continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) t))
      atTop (𝓝 0) := by
  by_cases hf_int : Integrable f μ
  · by_cases h_pos : 0 < ∫ x, f x ∂μ
    · simp_rw [suspensionMeasure_real_apply μ hf hf_int h_pos]
      have h_prod := tendsto_prod_volume_continuousSurvivalSet_atTop hT hf_pos hf_hi hA hμA
      have h_real : Tendsto
          (fun t : ℝ ↦
            (μ.prod volume).real
              (continuousSurvivalSet (specialSemiflow T f) (A ×ˢ univ) t ∩ specialPhaseSpace f))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_prod
      simpa only [zero_div] using h_real.div_const (∫ x, f x ∂μ)
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]
      simp
  · rw [suspensionMeasure_of_not_integrable μ hf_int]
    simp

end HoleSurvivalMeasure

section ZModThreeWitnesses

/-- Concrete variable roof `f : ZMod 3 → ℝ` taking value `2` at `1` and `1` at `0` and `2`. -/
def zmodThreeRoof (x : ZMod 3) : ℝ :=
  if x = 1 then 2 else 1

/-- Definitional unfolding of `Dynamics.zmodThreeRoof`. -/
theorem zmodThreeRoof_def (x : ZMod 3) :
    zmodThreeRoof x = if x = 1 then 2 else 1 :=
  rfl

/-- Value of `Dynamics.zmodThreeRoof` at `0 : ZMod 3`. -/
@[simp, grind =]
theorem zmodThreeRoof_zero : zmodThreeRoof 0 = 1 := rfl

/-- Value of `Dynamics.zmodThreeRoof` at `1 : ZMod 3`. -/
@[simp, grind =]
theorem zmodThreeRoof_one : zmodThreeRoof 1 = 2 := rfl

/-- Value of `Dynamics.zmodThreeRoof` at `2 : ZMod 3`. -/
@[simp, grind =]
theorem zmodThreeRoof_two : zmodThreeRoof 2 = 1 := rfl

/-- Uniform lower bound `1 ≤ zmodThreeRoof x` for every `x : ZMod 3`. -/
theorem one_le_zmodThreeRoof (x : ZMod 3) : (1 : ℝ) ≤ zmodThreeRoof x := by
  rw [zmodThreeRoof_def]
  split_ifs <;> norm_num

/-- The phase space subtype `SpecialPhaseSubtype zmodThreeRoof` over `ZMod 3` is nontrivial. -/
theorem nontrivial_specialPhaseSubtype_zmodThreeRoof :
    Nontrivial (SpecialPhaseSubtype zmodThreeRoof) := by
  refine ⟨⟨⟨(0, 0), le_rfl, by simp⟩, ⟨(1, 0), le_rfl, by simp⟩, fun h ↦ ?_⟩⟩
  exact zero_ne_one (congrArg (fun p : SpecialPhaseSubtype zmodThreeRoof ↦ p.1.1) h)

/-- Uniform probability measure `(3 : ℝ≥0∞)⁻¹ • Measure.count` on `ZMod 3`. -/
noncomputable def zmodThreeUniformMeasure : Measure (ZMod 3) :=
  (3 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `Dynamics.zmodThreeUniformMeasure`. -/
theorem zmodThreeUniformMeasure_def :
    zmodThreeUniformMeasure = (3 : ℝ≥0∞)⁻¹ • Measure.count :=
  rfl

/-- `Dynamics.zmodThreeUniformMeasure` is a probability measure on `ZMod 3`. -/
scoped instance instIsProbabilityMeasureZmodThreeUniformMeasure :
    IsProbabilityMeasure zmodThreeUniformMeasure := by
  constructor
  simp [zmodThreeUniformMeasure_def, Measure.count_univ, ENNReal.inv_mul_cancel]

private lemma measurePreserving_add_one_zmodThreeUniformMeasure :
    MeasurePreserving (fun x : ZMod 3 ↦ x + 1) zmodThreeUniformMeasure zmodThreeUniformMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs]
  simp only [zmodThreeUniformMeasure_def, smul_apply, Measure.count_apply hs,
    Measure.count_apply (measurable_of_finite _ hs), smul_eq_mul]
  congr 2
  exact Set.encard_preimage_of_injective_subset_range (add_left_injective 1)
    (fun y _ ↦ ⟨y - 1, sub_add_cancel y 1⟩)

private lemma ergodic_add_one_zmodThreeUniformMeasure :
    Ergodic (fun x : ZMod 3 ↦ x + 1) zmodThreeUniformMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_add_one_zmodThreeUniformMeasure ?_
  intro s _ h_inv
  rw [eventuallyEmptyOrUniv_iff]
  have h_step : ∀ x : ZMod 3, (x + 1 ∈ s) ↔ (x ∈ s) := fun x ↦ by
    change x ∈ (fun y : ZMod 3 ↦ y + 1) ⁻¹' s ↔ x ∈ s
    rw [h_inv]
  have h20 : (2 : ZMod 3) + 1 = 0 := rfl
  have h12 : (1 : ZMod 3) + 1 = 2 := rfl
  have h01 : (0 : ZMod 3) + 1 = 1 := rfl
  by_cases h0 : (0 : ZMod 3) ∈ s
  · have h2 : (2 : ZMod 3) ∈ s := (h_step 2).mp (h20.symm ▸ h0)
    have h1 : (1 : ZMod 3) ∈ s := (h_step 1).mp (h12.symm ▸ h2)
    exact Or.inl (Eventually.of_forall fun x ↦ by fin_cases x <;> assumption)
  · have h1 : (1 : ZMod 3) ∉ s := fun h1s ↦ h0 ((h_step 0).mp (h01.symm ▸ h1s))
    have h2 : (2 : ZMod 3) ∉ s := fun h2s ↦ h1 ((h_step 1).mp (h12.symm ▸ h2s))
    exact Or.inr (Eventually.of_forall fun x ↦ by fin_cases x <;> assumption)

/-- Concrete nontrivial witness: the variable-roof special semiflow `zmodThreeRoof` over
`x ↦ x + 1` on `ZMod 3` preserves `suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof` for
every `0 ≤ t`. -/
theorem measurePreserving_specialSemiflow_zmodThreeRoof {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (specialSemiflow (fun x : ZMod 3 ↦ x + 1) zmodThreeRoof t)
      (suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof)
      (suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof) :=
  measurePreserving_specialSemiflow_suspensionMeasure
    measurePreserving_add_one_zmodThreeUniformMeasure (measurable_of_finite zmodThreeRoof)
    zero_lt_one one_le_zmodThreeRoof ht

/-- Concrete positive `[Nontrivial]` witness: the variable-roof special semiflow `zmodThreeRoof`
over `x ↦ x + 1` on `ZMod 3` is an ergodic `ℝ≥0`-semigroup action with respect to the probability
measure `suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof` (and on `SpecialPhaseSubtype`). -/
theorem isErgodicSemigroupAction_specialSemiflow_zmodThreeRoof :
    IsProbabilityMeasure (suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof) ∧
      IsErgodicSemigroupAction NNReal
        (suspensionMeasure zmodThreeUniformMeasure zmodThreeRoof)
        (fun t : NNReal ↦ specialSemiflow (fun x : ZMod 3 ↦ x + 1) zmodThreeRoof (t : ℝ)) ∧
      IsErgodicSemigroupAction NNReal
        ((zmodThreeUniformMeasure.prod volume).comap Subtype.val)
        (fun t : NNReal ↦
          specialSemiflowRestrict (fun x : ZMod 3 ↦ x + 1) zero_lt_one one_le_zmodThreeRoof
            (NNReal.coe_nonneg t)) := by
  have hint : Integrable zmodThreeRoof zmodThreeUniformMeasure := Integrable.of_finite
  have hpos : 0 < ∫ x, zmodThreeRoof x ∂zmodThreeUniformMeasure := by
    have hnonneg : ∀ x : ZMod 3, 0 ≤ zmodThreeRoof x :=
      fun x ↦ zero_le_one.trans (one_le_zmodThreeRoof x)
    have hgt : 0 < zmodThreeUniformMeasure {0} := by
      simp [zmodThreeUniformMeasure_def]
    refine (integral_pos_iff_support_of_nonneg hnonneg hint).mpr ?_
    refine lt_of_lt_of_le hgt (measure_mono fun x hx ↦ ?_)
    rw [mem_singleton_iff] at hx
    subst hx
    simp [Function.mem_support]
  exact ⟨isProbabilityMeasure_suspensionMeasure zmodThreeUniformMeasure
      (measurable_of_finite zmodThreeRoof) hint hpos
      (fun x ↦ zero_le_one.trans (one_le_zmodThreeRoof x)),
    isErgodicSemigroupAction_specialSemiflow_suspensionMeasure
      ergodic_add_one_zmodThreeUniformMeasure (measurable_of_finite zmodThreeRoof)
      zero_lt_one one_le_zmodThreeRoof,
    isErgodicSemigroupAction_specialSemiflowRestrict
      ergodic_add_one_zmodThreeUniformMeasure (measurable_of_finite zmodThreeRoof)
      zero_lt_one one_le_zmodThreeRoof⟩

/-- Concrete negative `[Nontrivial]` witness: on `ZMod 3` with `Measure.dirac 0 + Measure.dirac 1`,
neither the discrete identity action nor the unit-roof special semiflow over `id` is ergodic. -/
theorem not_isErgodicSemigroupAction_id_dirac_zmodThree :
    ¬ IsErgodicSemigroupAction ℕ (Measure.dirac (0 : ZMod 3) + Measure.dirac 1)
        (fun _ : ℕ ↦ (id : ZMod 3 → ZMod 3)) ∧
      ¬ IsErgodicSemigroupAction NNReal
        (((Measure.dirac (0 : ZMod 3) + Measure.dirac 1).prod volume).restrict
          (specialPhaseSpace (fun _ : ZMod 3 ↦ (1 : ℝ))))
        (fun t : NNReal ↦
          specialSemiflow (id : ZMod 3 → ZMod 3) (fun _ : ZMod 3 ↦ (1 : ℝ)) (t : ℝ)) := by
  let μ : Measure (ZMod 3) := Measure.dirac 0 + Measure.dirac 1
  constructor
  · intro h
    have hinv : IsAlmostInvariantSemigroupSet ℕ μ (fun _ : ℕ ↦ (id : ZMod 3 → ZMod 3)) {0} := by
      intro _
      simp
    rcases h {0} (measurableSet_singleton 0) hinv with h0 | h1
    · simp at h0
    · have hmem : (1 : ZMod 3) ∈ ({0}ᶜ : Set (ZMod 3)) :=
        mem_compl_singleton_iff.mpr one_ne_zero
      have hval : μ {0}ᶜ = Measure.dirac (0 : ZMod 3) {0}ᶜ + Measure.dirac (1 : ZMod 3) {0}ᶜ :=
        add_apply _ _ _
      rw [h1, Measure.dirac_apply' _ (measurableSet_singleton (0 : ZMod 3)).compl] at hval
      simp [hmem] at hval
  · intro h
    let E : Set (ZMod 3 × ℝ) := ({0} : Set (ZMod 3)) ×ˢ univ
    have hE : MeasurableSet E := (measurableSet_singleton 0).prod MeasurableSet.univ
    have hinv : IsAlmostInvariantSemigroupSet NNReal
        ((μ.prod volume).restrict (specialPhaseSpace (fun _ : ZMod 3 ↦ (1 : ℝ))))
        (fun t : NNReal ↦
          specialSemiflow (id : ZMod 3 → ZMod 3) (fun _ : ZMod 3 ↦ (1 : ℝ)) (t : ℝ)) E := by
      intro t
      have hpre : specialSemiflow (id : ZMod 3 → ZMod 3) (fun _ : ZMod 3 ↦ (1 : ℝ)) (t : ℝ) ⁻¹' E =
          E := by
        ext ⟨x, s⟩
        simp [E]
      simp [hpre]
    have h_sf : MeasurableSet (specialPhaseSpace (fun _ : ZMod 3 ↦ (1 : ℝ))) :=
      measurableSet_specialPhaseSpace measurable_const
    rcases h E hE hinv with h0 | h1
    · rw [Measure.restrict_apply hE] at h0
      have h_eq : E ∩ specialPhaseSpace (fun _ : ZMod 3 ↦ (1 : ℝ)) =
          ({0} : Set (ZMod 3)) ×ˢ Ico (0 : ℝ) 1 := by
        ext ⟨x, s⟩
        simp [E]
      rw [h_eq, Measure.prod_prod, Real.volume_Ico] at h0
      simp at h0
    · rw [Measure.restrict_apply hE.compl] at h1
      have h_sub : ({1} : Set (ZMod 3)) ×ˢ Ico (0 : ℝ) 1 ⊆
          Eᶜ ∩ specialPhaseSpace (fun _ : ZMod 3 ↦ (1 : ℝ)) := by
        rintro ⟨x, s⟩ ⟨hx, hs⟩
        rw [mem_singleton_iff] at hx
        subst hx
        exact ⟨fun hmem ↦ one_ne_zero hmem.1, hs⟩
      have h_zero := measure_mono_null h_sub h1
      rw [Measure.prod_prod, Real.volume_Ico] at h_zero
      simp at h_zero

/-- Concrete positive `[Nontrivial]` witness for `Dynamics.IsAlmostInvariantSemigroupSet`: on
`ZMod 3` with `zmodThreeUniformMeasure`, the singleton `{0}` is almost invariant under the trivial
identity semigroup action. -/
theorem isAlmostInvariantSemigroupSet_id_zmodThreeUniformMeasure :
    IsAlmostInvariantSemigroupSet ℕ zmodThreeUniformMeasure
      (fun _ : ℕ ↦ (id : ZMod 3 → ZMod 3)) {(0 : ZMod 3)} := by
  intro _
  simp

/-- Concrete negative `[Nontrivial]` witness for `Dynamics.IsAlmostInvariantSemigroupSet`: on
`ZMod 3` with `zmodThreeUniformMeasure`, the singleton `{0}` is not almost invariant under the
cyclic shift action `n ↦ (x ↦ x + 1)^[n]`. -/
theorem not_isAlmostInvariantSemigroupSet_add_one_zmodThreeUniformMeasure :
    ¬ IsAlmostInvariantSemigroupSet ℕ zmodThreeUniformMeasure
        (fun n : ℕ ↦ (fun x : ZMod 3 ↦ x + 1)^[n]) {(0 : ZMod 3)} := by
  intro h
  have h1 := h 1
  have hmem : (0 : ZMod 3) ∈
      symmDiff ((fun x : ZMod 3 ↦ x + 1)^[1] ⁻¹' {(0 : ZMod 3)}) {(0 : ZMod 3)} := by
    refine Set.mem_symmDiff.mpr (Or.inr ⟨mem_singleton 0, ?_⟩)
    simp only [Function.iterate_one, mem_preimage, zero_add, mem_singleton_iff]
    exact one_ne_zero
  have hpos : 0 < zmodThreeUniformMeasure {(0 : ZMod 3)} := by
    simp [zmodThreeUniformMeasure_def]
  have hle : zmodThreeUniformMeasure {(0 : ZMod 3)} ≤
      zmodThreeUniformMeasure
        (symmDiff ((fun x : ZMod 3 ↦ x + 1)^[1] ⁻¹' {(0 : ZMod 3)}) {(0 : ZMod 3)}) :=
    measure_mono (singleton_subset_iff.mpr hmem)
  rw [h1] at hle
  exact (not_le_of_gt hpos) hle

end ZModThreeWitnesses

end Dynamics
