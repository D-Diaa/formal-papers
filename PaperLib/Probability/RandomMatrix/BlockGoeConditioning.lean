module

public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.RandomMatrix.GoeConditioning
public import Mathlib.Probability.IdentDistrib

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Regular Conditional Laws Along Sub-$\sigma$-Algebras and Block GOE Conditioning

This module develops a `StandardBorelSpace`-free theory of regular conditional laws along a
sub-$\sigma$-algebra (`PaperLib.ProbabilityTheory.HasCondLawAlong`), block
orthogonal-projection matrix
decompositions, and the inductive Gaussian Orthogonal Ensemble (GOE) conditioning theorem:

1. **Regular conditional laws (`PaperLib.ProbabilityTheory.HasCondLawAlong`)**: test-function
   identity on
   `(Ω, m) × α`, summary composition (`lintegral_comp`), marginal law and independence from
   constant kernels (`hasLaw_of_const`, `indep_of_const`, `indepFun_of_const`), pushforward
   (`map`), creation from independence (`of_indep`), joint-law uniqueness (`map_pair_eq`,
   `identDistrib_pair`), and $\sigma$-algebra enlargement (`sup_comap`, `sup_comap_of_map`).
2. **Orthogonal-projection decomposition and idempotent extension**: three-term splitting,
   symmetry off-diagonal identity, Moore–Penrose formula via `(Vᵀ * V).pinv * (J * V)ᵀ`, and
   symmetric idempotent extension `P₀ + orthColProjMatrix ((1 - P₀) * V)`
   (`mul_proj_extend_right`, `left_mul_one_sub_proj_extend`).
3. **Inductive GOE conditioning (`PaperLib.ProbabilityTheory.goeProjKernel`)**: `updatedProj`,
   `updatedKnownPart`, deterministic independence and disintegration, `HasCondLawAlong` update
   and measurability, fresh-GOE replacement, and a non-trivial two-dimensional witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regular conditional laws along a sub-$\sigma$-algebra -/

section CondLawAlong

/-- Regular conditional law of `X : Ω → α` along a sub-$\sigma$-algebra `m` under `P`. -/
def HasCondLawAlong {Ω α : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] (P : @Measure Ω mΩ) (X : Ω → α) (κ : Ω → Measure α) : Prop :=
  ∀ f : Ω × α → ℝ≥0∞, Measurable[m.prod inferInstance] f →
    ∫⁻ ω, f (ω, X ω) ∂P = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ ω) ∂P

/-- Definitional expansion of `PaperLib.ProbabilityTheory.HasCondLawAlong`. -/
theorem hasCondLawAlong_def {Ω α : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] (P : @Measure Ω mΩ) (X : Ω → α) (κ : Ω → Measure α) :
    HasCondLawAlong m P X κ =
      (∀ f : Ω × α → ℝ≥0∞, Measurable[m.prod inferInstance] f →
        ∫⁻ ω, f (ω, X ω) ∂P = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ ω) ∂P) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.HasCondLawAlong`. -/
theorem hasCondLawAlong_iff {Ω α : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : @Measure Ω mΩ} {X : Ω → α} {κ : Ω → Measure α} :
    HasCondLawAlong m P X κ ↔
      ∀ f : Ω × α → ℝ≥0∞, Measurable[m.prod inferInstance] f →
        ∫⁻ ω, f (ω, X ω) ∂P = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ ω) ∂P := by rfl

/-- Any map has any regular conditional law along `m` under the zero measure. -/
@[simp]
theorem hasCondLawAlong_zero_measure {Ω α : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] (X : Ω → α) (κ : Ω → Measure α) :
    HasCondLawAlong m (0 : @Measure Ω mΩ) X κ :=
  fun _ _ ↦ by simp

/-- Applying `HasCondLawAlong` to an `(m.prod inferInstance)`-measurable `ℝ≥0∞`-valued function. -/
theorem HasCondLawAlong.lintegral {Ω α : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : @Measure Ω mΩ} {X : Ω → α} {κ : Ω → Measure α}
    (h : HasCondLawAlong m P X κ) {f : Ω × α → ℝ≥0∞}
    (hf : Measurable[m.prod inferInstance] f) :
    ∫⁻ ω, f (ω, X ω) ∂P = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ ω) ∂P :=
  (hasCondLawAlong_iff.mp h) f hf

/-- Evaluating `HasCondLawAlong` on `g (Z ω, X ω)` for an `m`-measurable summary `Z : Ω → β`. -/
theorem HasCondLawAlong.lintegral_comp {Ω α β : Type*} {m : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    {P : @Measure Ω mΩ} {X : Ω → α} {κ : Ω → Measure α}
    (h : HasCondLawAlong m P X κ) {Z : Ω → β} (hZ : Measurable[m] Z)
    {g : β × α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (Z ω, X ω) ∂P = ∫⁻ ω, ∫⁻ y, g (Z ω, y) ∂(κ ω) ∂P :=
  h.lintegral (hg.comp ((hZ.comp (@measurable_fst Ω α m inferInstance)).prodMk
    (@measurable_snd Ω α m inferInstance)))

/-- Monotonicity of `HasCondLawAlong` under coarsening the sub-$\sigma$-algebra `m' ≤ m`. -/
theorem HasCondLawAlong.mono {Ω α : Type*} {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : @Measure Ω mΩ} {X : Ω → α} {κ : Ω → Measure α}
    (hm : m' ≤ m) (h : HasCondLawAlong m P X κ) : HasCondLawAlong m' P X κ :=
  fun _ hf ↦ h.lintegral (hf.mono (MeasurableSpace.prod_mono hm le_rfl) le_rfl)

/-- Almost-everywhere congruence in both the random variable and the conditional kernel. -/
theorem HasCondLawAlong.congr_ae {Ω α : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : @Measure Ω mΩ} {X X' : Ω → α} {κ κ' : Ω → Measure α}
    (h : HasCondLawAlong m P X κ) (hX : X =ᵐ[P] X') (hκ : κ =ᵐ[P] κ') :
    HasCondLawAlong m P X' κ' := by
  intro f hf
  calc ∫⁻ ω, f (ω, X' ω) ∂P
      = ∫⁻ ω, f (ω, X ω) ∂P :=
        lintegral_congr_ae (hX.mono fun ω hω ↦ congrArg (fun x ↦ f (ω, x)) hω.symm)
    _ = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ ω) ∂P := h.lintegral hf
    _ = ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(κ' ω) ∂P :=
        lintegral_congr_ae (hκ.mono fun ω hω ↦ congrArg (fun μ ↦ ∫⁻ y, f (ω, y) ∂μ) hω)

/-- A constant conditional law `fun _ ↦ μ` along `m` forces the unconditional law `HasLaw X μ P`. -/
theorem HasCondLawAlong.hasLaw_of_const {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {X : Ω → α} {μ : Measure α} (h : HasCondLawAlong m P X (fun _ ↦ μ))
    (hX : AEMeasurable X P) : HasLaw X μ P := by
  refine ⟨hX, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hX hs]
  let f : Ω × α → ℝ≥0∞ := fun p ↦ s.indicator 1 p.2
  have hsi : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  have hlhs : ∫⁻ ω, f (ω, X ω) ∂P = P (X ⁻¹' s) := by
    rw [← lintegral_indicator_one₀ (hX.nullMeasurableSet_preimage hs)]; rfl
  have hrhs : ∫⁻ ω, ∫⁻ y, f (ω, y) ∂μ ∂P = μ s := by
    simp [f, lintegral_indicator_one hs, measure_univ]
  rw [← hlhs, ← hrhs]
  exact h.lintegral (hsi.comp (@measurable_snd Ω α m inferInstance))

/-- A constant conditional law `fun _ ↦ μ` along `m` implies `Indep m (comap X _) P`. -/
theorem HasCondLawAlong.indep_of_const {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {X : Ω → α} {μ : Measure α} (hm : m ≤ mΩ)
    (h : HasCondLawAlong m P X (fun _ ↦ μ)) (hX : Measurable X) :
    Indep m (MeasurableSpace.comap X inferInstance) P := by
  have hlaw : HasLaw X μ P := h.hasLaw_of_const hX.aemeasurable
  rw [Indep_iff]; rintro t₁ _ ht₁ ⟨s, hs, rfl⟩
  let f : Ω × α → ℝ≥0∞ := fun p ↦ t₁.indicator 1 p.1 * s.indicator 1 p.2
  have ht1m : Measurable[m] (t₁.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator ht₁
  have hsi : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  have hf : Measurable[m.prod inferInstance] f :=
    (ht1m.comp (@measurable_fst Ω α m inferInstance)).mul
      (hsi.comp (@measurable_snd Ω α m inferInstance))
  have hlhs : ∫⁻ ω, f (ω, X ω) ∂P = P (t₁ ∩ X ⁻¹' s) := by
    rw [← lintegral_indicator_one ((hm _ ht₁).inter (hX hs))]
    congr 1 with ω; by_cases h1 : ω ∈ t₁ <;> by_cases h2 : X ω ∈ s <;> simp [f, h1, h2]
  have hrhs : ∫⁻ ω, ∫⁻ y, f (ω, y) ∂μ ∂P = P t₁ * P (X ⁻¹' s) := by
    have hμs : μ s = P (X ⁻¹' s) := by rw [← hlaw.map_eq, Measure.map_apply hX hs]
    have hint : ∀ ω, ∫⁻ y, f (ω, y) ∂μ = t₁.indicator 1 ω * μ s := fun ω ↦ by
      simp only [f]; rw [lintegral_const_mul _ hsi, lintegral_indicator_one hs]
    have ht1Ω : Measurable (t₁.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator (hm _ ht₁)
    simp_rw [hint]; rw [lintegral_mul_const _ ht1Ω, lintegral_indicator_one (hm _ ht₁), hμs]
  rw [← hlhs, ← hrhs]; exact h.lintegral hf

/-- A constant conditional law along `m` yields `IndepFun Z X P` for every `m`-measurable `Z`. -/
theorem HasCondLawAlong.indepFun_of_const {Ω α β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {X : Ω → α} {μ : Measure α} (hm : m ≤ mΩ)
    (h : HasCondLawAlong m P X (fun _ ↦ μ)) (hX : Measurable X)
    {Z : Ω → β} (hZ : Measurable[m] Z) : IndepFun Z X P :=
  indep_of_indep_of_le_left (h.indep_of_const hm hX) hZ.comap_le

/-- Pushforward of `HasCondLawAlong` along an `(m.prod inferInstance)`-measurable family `Φ`. -/
theorem HasCondLawAlong.map {Ω α γ : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace γ] {P : @Measure Ω mΩ} {X : Ω → α} {κ : Ω → Measure α}
    (h : HasCondLawAlong m P X κ) {Φ : Ω → α → γ}
    (hΦ : Measurable[m.prod inferInstance] (Function.uncurry Φ)) :
    HasCondLawAlong m P (fun ω ↦ Φ ω (X ω)) (fun ω ↦ (κ ω).map (Φ ω)) := by
  intro g hg
  calc ∫⁻ ω, g (ω, Φ ω (X ω)) ∂P
      = ∫⁻ ω, ∫⁻ y, g (ω, Φ ω y) ∂(κ ω) ∂P :=
        h.lintegral (hg.comp ((@measurable_fst Ω α m inferInstance).prodMk hΦ))
    _ = ∫⁻ ω, ∫⁻ z, g (ω, z) ∂((κ ω).map (Φ ω)) ∂P := by
        congr 1 with ω
        have hΦω : Measurable (Φ ω) := hΦ.comp (@measurable_prodMk_left Ω α m inferInstance ω)
        have hgω : Measurable (fun z : γ ↦ g (ω, z)) :=
          hg.comp (@measurable_prodMk_left Ω γ m inferInstance ω)
        rw [lintegral_map hgω hΦω]

private lemma hasCondLawAlong_of_indep_measurable {Ω γ : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace γ] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {W : Ω → γ} {μW : Measure γ} (hW_meas : Measurable W)
    (hW_map : P.map W = μW) (hind : Indep m (MeasurableSpace.comap W inferInstance) P) :
    HasCondLawAlong m P W (fun _ ↦ μW) := by
  intro f hf
  let mProd : MeasurableSpace (Ω × γ) := m.prod inferInstance
  let ψ : Ω → Ω × γ := fun ω ↦ (ω, W ω)
  have hψ : @Measurable Ω (Ω × γ) mΩ mProd ψ :=
    (@measurable_id Ω mΩ |>.mono le_rfl hm).prodMk hW_meas
  let ν₁ : @Measure (Ω × γ) mProd := @Measure.map Ω (Ω × γ) mΩ mProd ψ P
  let Pm : @Measure Ω m := P.trim hm
  have : IsProbabilityMeasure Pm :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  have : IsProbabilityMeasure μW := by
    rw [← hW_map]
    exact (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  let ν₂ : @Measure (Ω × γ) mProd := @Measure.prod Ω γ m inferInstance Pm μW
  have : IsFiniteMeasure ν₁ := by
    have : IsProbabilityMeasure ν₁ :=
      (@Measure.isProbabilityMeasure_map_iff Ω (Ω × γ) mΩ mProd P ψ
        hψ.aemeasurable).mpr inferInstance
    infer_instance
  have hν : ν₁ = ν₂ := by
    refine @Measure.ext_prod Ω γ m inferInstance ν₁ ν₂ _ fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply hψ (hs.prod ht)]
    have hpre : ψ ⁻¹' (s ×ˢ t) = s ∩ W ⁻¹' t := rfl
    have hPt : P (W ⁻¹' t) = μW t := by rw [← hW_map, Measure.map_apply hW_meas ht]
    rw [hpre, (Indep_iff m (MeasurableSpace.comap W inferInstance) P).mp hind s (W ⁻¹' t) hs
      ⟨t, ht, rfl⟩, ← trim_measurableSet_eq hm hs, hPt]
    exact (@Measure.prod_prod Ω γ m inferInstance Pm μW _ s t).symm
  rw [← @MeasureTheory.lintegral_map Ω (Ω × γ) mΩ mProd P f ψ hf hψ]
  change ∫⁻ p, f p ∂ν₁ = _
  have hae : @AEMeasurable (Ω × γ) ℝ≥0∞ _ mProd f ν₂ :=
    @Measurable.aemeasurable _ _ mProd _ _ ν₂ hf
  rw [hν, @MeasureTheory.lintegral_prod Ω γ m inferInstance Pm μW _ f hae]
  have houter : Measurable[m] (fun ω ↦ ∫⁻ y, f (ω, y) ∂μW) :=
    @Measurable.lintegral_prod_right' Ω γ m inferInstance μW _ f hf
  exact @lintegral_trim Ω m mΩ P hm _ houter

/-- If `W ~ μW` under `P` and `W` is independent of `m`, then `W` has constant conditional law
`fun _ ↦ μW` along `m`. -/
theorem HasCondLawAlong.of_indep_id {Ω γ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace γ] {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {W : Ω → γ} {μW : Measure γ} (hW : HasLaw W μW P)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P) :
    HasCondLawAlong m P W (fun _ ↦ μW) := by
  let W' : Ω → γ := hW.aemeasurable.mk W
  have hWW' : W =ᵐ[P] W' := hW.aemeasurable.ae_eq_mk
  have hW'_map : P.map W' = μW := by rw [← hW.map_eq]; exact Measure.map_congr hWW'.symm
  have hind' : Indep m (MeasurableSpace.comap W' inferInstance) P := by
    rw [Indep_iff]; rintro t₁ _ ht₁ ⟨s, hs, rfl⟩
    have hpre_ae : W' ⁻¹' s =ᵐ[P] W ⁻¹' s :=
      hWW'.symm.mono fun ω (hω : W' ω = W ω) ↦ by simp [hω]
    rw [measure_congr (ae_eq_set_inter .rfl hpre_ae), measure_congr hpre_ae]
    exact (Indep_iff m (MeasurableSpace.comap W inferInstance) P).mp hind t₁ (W ⁻¹' s) ht₁
      ⟨s, hs, rfl⟩
  exact (hasCondLawAlong_of_indep_measurable hm hW.aemeasurable.measurable_mk
    hW'_map hind').congr_ae hWW'.symm EventuallyEq.rfl

/-- Creating a regular conditional law along `m` from independent `W ~ μW` and an
`(m.prod inferInstance)`-measurable map family `Φ : Ω → γ → α`. -/
theorem HasCondLawAlong.of_indep {Ω α γ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {W : Ω → γ} {μW : Measure γ} (hW : HasLaw W μW P)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P)
    {Φ : Ω → γ → α} (hΦ : Measurable[m.prod inferInstance] (Function.uncurry Φ)) :
    HasCondLawAlong m P (fun ω ↦ Φ ω (W ω)) (fun ω ↦ μW.map (Φ ω)) :=
  (HasCondLawAlong.of_indep_id hm hW hind).map hΦ

/-- Two variables with the same conditional law along `m` induce the same law on `(Ω, m) × α`. -/
theorem HasCondLawAlong.map_pair_eq {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {P : @Measure Ω mΩ} (hm : m ≤ mΩ)
    {X₁ X₂ : Ω → α} {κ : Ω → Measure α} (h₁ : HasCondLawAlong m P X₁ κ)
    (h₂ : HasCondLawAlong m P X₂ κ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    @Measure.map Ω (Ω × α) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X₁ ω)) P =
      @Measure.map Ω (Ω × α) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X₂ ω)) P := by
  let mProd : MeasurableSpace (Ω × α) := m.prod inferInstance
  have hψ₁ : @Measurable Ω (Ω × α) mΩ mProd (fun ω ↦ (ω, X₁ ω)) :=
    (@measurable_id Ω mΩ |>.mono le_rfl hm).prodMk hX₁
  have hψ₂ : @Measurable Ω (Ω × α) mΩ mProd (fun ω ↦ (ω, X₂ ω)) :=
    (@measurable_id Ω mΩ |>.mono le_rfl hm).prodMk hX₂
  refine @Measure.ext (Ω × α) mProd _ _ fun s hs ↦ ?_
  rw [Measure.map_apply hψ₁ hs, Measure.map_apply hψ₂ hs]
  have hsi : Measurable[mProd] (s.indicator (1 : Ω × α → ℝ≥0∞)) := measurable_const.indicator hs
  have hlhs : P ((fun ω ↦ (ω, X₁ ω)) ⁻¹' s) = ∫⁻ ω, s.indicator 1 (ω, X₁ ω) ∂P := by
    rw [← lintegral_indicator_one (hψ₁ hs)]; rfl
  have hrhs : P ((fun ω ↦ (ω, X₂ ω)) ⁻¹' s) = ∫⁻ ω, s.indicator 1 (ω, X₂ ω) ∂P := by
    rw [← lintegral_indicator_one (hψ₂ hs)]; rfl
  rw [hlhs, hrhs, h₁.lintegral hsi, h₂.lintegral hsi]

/-- Two variables with the same conditional law along `m` satisfy `IdentDistrib` with any
`m`-measurable summary `Z : Ω → β`. -/
theorem HasCondLawAlong.identDistrib_pair {Ω α β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : @Measure Ω mΩ}
    (hm : m ≤ mΩ) {X₁ X₂ : Ω → α} {κ : Ω → Measure α} (h₁ : HasCondLawAlong m P X₁ κ)
    (h₂ : HasCondLawAlong m P X₂ κ) (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z : Ω → β} (hZ : Measurable[m] Z) :
    IdentDistrib (fun ω ↦ (Z ω, X₁ ω)) (fun ω ↦ (Z ω, X₂ ω)) P P := by
  have hZΩ : Measurable Z := hZ.mono hm le_rfl
  refine ⟨hZΩ.aemeasurable.prodMk hX₁, hZΩ.aemeasurable.prodMk hX₂, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hZΩ.aemeasurable.prodMk hX₁) hs,
    Measure.map_apply_of_aemeasurable (hZΩ.aemeasurable.prodMk hX₂) hs]
  have hg : Measurable (s.indicator (1 : β × α → ℝ≥0∞)) := measurable_const.indicator hs
  have hlhs : P ((fun ω ↦ (Z ω, X₁ ω)) ⁻¹' s) = ∫⁻ ω, s.indicator 1 (Z ω, X₁ ω) ∂P := by
    rw [← lintegral_indicator_one₀ ((hZΩ.aemeasurable.prodMk hX₁).nullMeasurableSet_preimage hs)]
    rfl
  have hrhs : P ((fun ω ↦ (Z ω, X₂ ω)) ⁻¹' s) = ∫⁻ ω, s.indicator 1 (Z ω, X₂ ω) ∂P := by
    rw [← lintegral_indicator_one₀ ((hZΩ.aemeasurable.prodMk hX₂).nullMeasurableSet_preimage hs)]
    rfl
  rw [hlhs, hrhs, h₁.lintegral_comp hZ hg, h₂.lintegral_comp hZ hg]

/-- Lifting a joint conditional law along `m` to `m ⊔ comap Y _` via a Markov transition kernel
`κ' : Ω × β → Measure α` verifying rectangle disintegration. -/
theorem HasCondLawAlong.sup_comap {Ω α β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Y : Ω → β} (hY : Measurable Y) {X : Ω → α} (hX : Measurable X)
    {κYX : Ω → Measure (β × α)} (h_joint : HasCondLawAlong m P (fun ω ↦ (Y ω, X ω)) κYX)
    {κ' : Ω × β → Measure α}
    (hκ'_meas : ∀ T : Set α, MeasurableSet T →
      Measurable[m.prod inferInstance] (fun p : Ω × β ↦ κ' p T))
    (hκ'_prob : ∀ p : Ω × β, IsProbabilityMeasure (κ' p))
    (h_split : ∀ᵐ ω ∂P, ∀ B : Set β, MeasurableSet B → ∀ T : Set α, MeasurableSet T →
      κYX ω (B ×ˢ T) = ∫⁻ p in Prod.fst ⁻¹' B, κ' (ω, p.1) T ∂(κYX ω)) :
    HasCondLawAlong (m ⊔ MeasurableSpace.comap Y inferInstance) P X (fun ω ↦ κ' (ω, Y ω)) := by
  let m₁ : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap Y inferInstance
  have hm₁ : m₁ ≤ mΩ := sup_le hm hY.comap_le
  have hleL : m ≤ m₁ := le_sup_left
  have hleR : MeasurableSpace.comap Y inferInstance ≤ m₁ := le_sup_right
  let P₁ : @Measure Ω m₁ := P.trim hm₁
  have : IsProbabilityMeasure P₁ :=
    ⟨by rw [trim_measurableSet_eq hm₁ MeasurableSet.univ, measure_univ]⟩
  have hpairY : @Measurable Ω (Ω × β) m₁ (m.prod inferInstance) (fun ω ↦ (ω, Y ω)) :=
    (@measurable_id Ω m₁ |>.mono le_rfl hleL).prodMk
      ((measurable_iff_comap_le.mpr le_rfl).mono hleR le_rfl)
  let K : @Kernel Ω α m₁ inferInstance :=
    { toFun := fun ω ↦ κ' (ω, Y ω)
      measurable' := Measure.measurable_measure.mpr fun T hT ↦ (hκ'_meas T hT).comp hpairY }
  have : @IsMarkovKernel Ω α m₁ inferInstance K := ⟨fun ω ↦ hκ'_prob (ω, Y ω)⟩
  let m₁Prod : MeasurableSpace (Ω × α) := m₁.prod inferInstance
  have hψ : @Measurable Ω (Ω × α) mΩ m₁Prod (fun ω ↦ (ω, X ω)) :=
    (@measurable_id Ω mΩ |>.mono le_rfl hm₁).prodMk hX
  let ν₁ : @Measure (Ω × α) m₁Prod := @Measure.map Ω (Ω × α) mΩ m₁Prod (fun ω ↦ (ω, X ω)) P
  let ν₂ : @Measure (Ω × α) m₁Prod := @Measure.compProd Ω α m₁ inferInstance P₁ K
  have : IsFiniteMeasure ν₁ := by
    have : IsProbabilityMeasure ν₁ :=
      (@Measure.isProbabilityMeasure_map_iff Ω (Ω × α) mΩ m₁Prod P _
        hψ.aemeasurable).mpr inferInstance
    infer_instance
  let C : Set (Set Ω) :=
    {S | ∃ (A : Set Ω) (B : Set β), MeasurableSet[m] A ∧ MeasurableSet B ∧ S = A ∩ Y ⁻¹' B}
  have hm₁_gen : m₁ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, MeasurableSet.univ, hB,
        by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩; exact (hleL _ hA).inter (hleR _ ⟨B, hB, rfl⟩)
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext ω; simp; tauto⟩
  have hν_rect : ∀ {E : Set Ω} {T : Set α}, MeasurableSet[m₁] E → MeasurableSet T →
      ν₁ (E ×ˢ T) = ν₂ (E ×ˢ T) := by
    intro E T hE hT
    let μL : @Measure Ω m₁ := (P.restrict (X ⁻¹' T)).trim hm₁
    let μR : @Measure Ω m₁ := P₁.withDensity (fun ω ↦ K ω T)
    have : IsFiniteMeasure μL := ⟨by
      rw [trim_measurableSet_eq hm₁ MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact measure_lt_top P _⟩
    have hμL : ∀ {S : Set Ω}, MeasurableSet[m₁] S → μL S = P (S ∩ X ⁻¹' T) := fun {S} hS ↦ by
      rw [trim_measurableSet_eq hm₁ hS, Measure.restrict_apply (hm₁ _ hS)]
    have hμR : ∀ {S : Set Ω}, MeasurableSet[m₁] S → μR S = ∫⁻ ω in S, K ω T ∂P₁ :=
      fun {S} hS ↦ withDensity_apply _ hS
    have hμ_agree : ∀ S ∈ C, μL S = μR S := by
      rintro _ ⟨A, B, hA, hB, rfl⟩
      have hAB₁ : MeasurableSet[m₁] (A ∩ Y ⁻¹' B) := (hleL _ hA).inter (hleR _ ⟨B, hB, rfl⟩)
      rw [hμL hAB₁, hμR hAB₁]
      have hmA : Measurable[m] (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
      have hBTi : Measurable ((B ×ˢ T).indicator (1 : β × α → ℝ≥0∞)) :=
        measurable_const.indicator (hB.prod hT)
      have hBi : Measurable (B.indicator (1 : β → ℝ≥0∞)) := measurable_const.indicator hB
      let f₁ : Ω × (β × α) → ℝ≥0∞ := fun p ↦ A.indicator 1 p.1 * (B ×ˢ T).indicator 1 p.2
      have hf₁ : Measurable[m.prod inferInstance] f₁ :=
        (hmA.comp (@measurable_fst Ω (β × α) m inferInstance)).mul
          (hBTi.comp (@measurable_snd Ω (β × α) m inferInstance))
      let f₂ : Ω × (β × α) → ℝ≥0∞ := fun p ↦
        A.indicator 1 p.1 * (B.indicator 1 p.2.1 * κ' (p.1, p.2.1) T)
      have hf₂ : Measurable[m.prod inferInstance] f₂ :=
        (hmA.comp (@measurable_fst Ω (β × α) m inferInstance)).mul
          ((hBi.comp (measurable_fst.comp (@measurable_snd Ω (β × α) m inferInstance))).mul
            ((hκ'_meas T hT).comp ((@measurable_fst Ω (β × α) m inferInstance).prodMk
              (measurable_fst.comp (@measurable_snd Ω (β × α) m inferInstance)))))
      have hLHS : P ((A ∩ Y ⁻¹' B) ∩ X ⁻¹' T) = ∫⁻ ω, f₁ (ω, (Y ω, X ω)) ∂P := by
        rw [← lintegral_indicator_one (((hm _ hA).inter (hY hB)).inter (hX hT))]
        congr 1 with ω; by_cases ha : ω ∈ A <;> by_cases hb : Y ω ∈ B <;>
          by_cases hx : X ω ∈ T <;> simp [f₁, ha, hb, hx]
      have hRHS : ∫⁻ ω in A ∩ Y ⁻¹' B, K ω T ∂P₁ = ∫⁻ ω, f₂ (ω, (Y ω, X ω)) ∂P := by
        have hK_meas : Measurable[m₁] (fun ω ↦ K ω T) :=
          (Measure.measurable_measure.mp K.measurable') T hT
        rw [@MeasureTheory.setLIntegral_trim Ω m₁ mΩ P hm₁ _ hK_meas (A ∩ Y ⁻¹' B) hAB₁,
          ← lintegral_indicator (hm₁ _ hAB₁)]
        congr 1 with ω; by_cases ha : ω ∈ A <;> by_cases hb : Y ω ∈ B <;> simp [f₂, K, ha, hb]
      have hmid : ∫⁻ ω, ∫⁻ p, f₁ (ω, p) ∂(κYX ω) ∂P =
          ∫⁻ ω, ∫⁻ p, f₂ (ω, p) ∂(κYX ω) ∂P := by
        refine lintegral_congr_ae (h_split.mono fun ω hω ↦ ?_)
        dsimp only
        have h1 : ∫⁻ p, f₁ (ω, p) ∂(κYX ω) = A.indicator 1 ω * κYX ω (B ×ˢ T) := by
          simp only [f₁]; rw [lintegral_const_mul _ hBTi, lintegral_indicator_one (hB.prod hT)]
        have h2 : ∫⁻ p, f₂ (ω, p) ∂(κYX ω) =
            A.indicator 1 ω * ∫⁻ p in Prod.fst ⁻¹' B, κ' (ω, p.1) T ∂(κYX ω) := by
          have hmκ : Measurable (fun p : β × α ↦ B.indicator 1 p.1 * κ' (ω, p.1) T) :=
            (hBi.comp measurable_fst).mul (((hκ'_meas T hT).comp
              (@measurable_prodMk_left Ω β m inferInstance ω)).comp measurable_fst)
          simp only [f₂]; rw [lintegral_const_mul _ hmκ]; congr 1
          rw [← lintegral_indicator (measurable_fst hB)]
          congr 1 with p; by_cases hp : p.1 ∈ B <;> simp [hp]
        rw [h1, h2, hω B hB T hT]
      rw [hLHS, h_joint.lintegral hf₁, hmid, ← h_joint.lintegral hf₂, hRHS]
    have hμ_eq : μL = μR := @MeasureTheory.ext_of_generate_finite Ω m₁ μL μR C hm₁_gen hC_pi _
      hμ_agree (hμ_agree _ ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩)
    have hE_eq := congrArg (fun μ : @Measure Ω m₁ ↦ μ E) hμ_eq
    rw [hμL hE, hμR hE] at hE_eq
    rw [Measure.map_apply hψ (hE.prod hT)]
    change P (E ∩ X ⁻¹' T) = ν₂ (E ×ˢ T)
    rw [hE_eq, @Measure.compProd_apply_prod Ω α m₁ inferInstance P₁ K _ _ _ _ hE hT]
  have hν : ν₁ = ν₂ :=
    @Measure.ext_prod Ω α m₁ inferInstance ν₁ ν₂ _ fun {E T} hE hT ↦ hν_rect hE hT
  intro f hf
  rw [← @MeasureTheory.lintegral_map Ω (Ω × α) mΩ m₁Prod P f (fun ω ↦ (ω, X ω)) hf hψ]
  change ∫⁻ p, f p ∂ν₁ = _
  rw [hν, @Measure.lintegral_compProd Ω α m₁ inferInstance P₁ K _ _ _ hf]
  exact @lintegral_trim Ω m₁ mΩ P hm₁ _
    (@Measurable.lintegral_kernel_prod_right' Ω α m₁ inferInstance K _ f hf)

/-- Specialization of `HasCondLawAlong.sup_comap` when `Y ω = φ ω (X ω)` for an
`(m.prod inferInstance)`-measurable map `φ : Ω → α → β`. -/
theorem HasCondLawAlong.sup_comap_of_map {Ω α β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {φ : Ω → α → β} (hφ : Measurable[m.prod inferInstance] (Function.uncurry φ))
    {X : Ω → α} (hX : Measurable X) {κ₀ : Ω → Measure α}
    (h_cond : HasCondLawAlong m P X κ₀)
    {κ' : Ω × β → Measure α}
    (hκ'_meas : ∀ T : Set α, MeasurableSet T →
      Measurable[m.prod inferInstance] (fun p : Ω × β ↦ κ' p T))
    (hκ'_prob : ∀ p : Ω × β, IsProbabilityMeasure (κ' p))
    (h_split : ∀ᵐ ω ∂P, ∀ B : Set β, MeasurableSet B → ∀ T : Set α, MeasurableSet T →
      κ₀ ω (φ ω ⁻¹' B ∩ T) = ∫⁻ x in φ ω ⁻¹' B, κ' (ω, φ ω x) T ∂(κ₀ ω)) :
    HasCondLawAlong (m ⊔ MeasurableSpace.comap (fun ω ↦ φ ω (X ω)) inferInstance) P X
      (fun ω ↦ κ' (ω, φ ω (X ω))) := by
  have hY : Measurable (fun ω ↦ φ ω (X ω)) :=
    hφ.comp ((@measurable_id Ω mΩ |>.mono le_rfl hm).prodMk hX)
  let Ψ : Ω → α → β × α := fun ω x ↦ (φ ω x, x)
  have hΨ : Measurable[m.prod inferInstance] (Function.uncurry Ψ) :=
    hφ.prodMk (@measurable_snd Ω α m inferInstance)
  refine (h_cond.map hΨ).sup_comap hm hY hX hκ'_meas hκ'_prob (h_split.mono fun ω hω B hB T hT ↦ ?_)
  have hΨω : Measurable (Ψ ω) := hΨ.comp (@measurable_prodMk_left Ω α m inferInstance ω)
  have hκω : Measurable (fun b : β ↦ κ' (ω, b) T) :=
    (hκ'_meas T hT).comp (@measurable_prodMk_left Ω β m inferInstance ω)
  rw [Measure.map_apply hΨω (hB.prod hT),
    show Ψ ω ⁻¹' (B ×ˢ T) = φ ω ⁻¹' B ∩ T by ext x; simp [Ψ], hω B hB T hT]
  exact (setLIntegral_map (measurable_fst hB) (hκω.comp measurable_fst) hΨω).symm

end CondLawAlong

/-! ### 2. Orthogonal-projection matrix decomposition and idempotent extension -/

section MatrixProjectionDecomposition

variable {n p : Type*}

/-- Three-term orthogonal-projection decomposition of a square matrix `J`. -/
theorem goe_cond_proj_decomposition [Fintype n] [DecidableEq n] (J P_proj : Matrix n n ℝ) :
    J = P_proj * J + (1 - P_proj) * J * P_proj + (1 - P_proj) * J * (1 - P_proj) := by
  rw [add_assoc, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, ← Matrix.add_mul, add_sub_cancel,
    Matrix.one_mul]

/-- Symmetry transpose identity for `(1 - P_proj) * J * P_proj` when `J` and `P_proj` are
symmetric. -/
theorem goe_cond_proj_off_diag_eq [Fintype n] [DecidableEq n] {J P_proj : Matrix n n ℝ}
    (hJ : J.IsSymm) (hP : P_proj.IsSymm) :
    (1 - P_proj) * J * P_proj = (1 - P_proj) * (P_proj * J)ᵀ := by
  rw [Matrix.transpose_mul, hJ.eq, hP.eq, Matrix.mul_assoc]

/-- Gram–pseudoinverse representation `Matrix.orthColProjMatrix V = V * (Vᵀ * V).pinv * Vᵀ`. -/
theorem orthColProjMatrix_eq_mul_pinv_gram_mul_transpose [Fintype n] [Fintype p]
    (V : Matrix n p ℝ) : Matrix.orthColProjMatrix V = V * (Vᵀ * V).pinv * Vᵀ := by
  rw [Matrix.orthColProjMatrix_def, Matrix.mul_pinv_transpose_mul_self_mul_transpose]

/-- For symmetric `J`, `Matrix.orthColProjMatrix V * J = V * (Vᵀ * V).pinv * (J * V)ᵀ`. -/
theorem orthColProjMatrix_mul_of_isSymm [Fintype n] [Fintype p] {J : Matrix n n ℝ} (hJ : J.IsSymm)
    (V : Matrix n p ℝ) : Matrix.orthColProjMatrix V * J = V * (Vᵀ * V).pinv * (J * V)ᵀ := by
  rw [orthColProjMatrix_eq_mul_pinv_gram_mul_transpose, Matrix.transpose_mul, hJ.eq]
  simp only [Matrix.mul_assoc]

/-- Orthogonal symmetric projectors satisfy `Q * P₀ = 0` whenever `P₀ * Q = 0`. -/
theorem mul_eq_zero_of_isSymm_mul_eq_zero [Fintype n] {P₀ Q : Matrix n n ℝ} (hP₀ : P₀.IsSymm)
    (hQ : Q.IsSymm) (hPQ : P₀ * Q = 0) : Q * P₀ = 0 := by
  have ht := congrArg Matrix.transpose hPQ
  rwa [Matrix.transpose_mul, hQ.eq, hP₀.eq, Matrix.transpose_zero] at ht

/-- The sum `P₀ + Q` of two symmetric matrices is symmetric. -/
theorem isSymm_proj_extend {P₀ Q : Matrix n n ℝ} (hP₀ : P₀.IsSymm) (hQ : Q.IsSymm) :
    (P₀ + Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, hP₀.eq, hQ.eq]

/-- The sum `P₀ + Q` of two mutually orthogonal symmetric idempotents is idempotent. -/
theorem proj_extend_mul_self [Fintype n] {P₀ Q : Matrix n n ℝ} (hP₀_symm : P₀.IsSymm)
    (hP₀_idem : P₀ * P₀ = P₀) (hQ_symm : Q.IsSymm) (hQ_idem : Q * Q = Q) (hPQ : P₀ * Q = 0) :
    (P₀ + Q) * (P₀ + Q) = P₀ + Q := by
  have hQP := mul_eq_zero_of_isSymm_mul_eq_zero hP₀_symm hQ_symm hPQ
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hP₀_idem, hPQ, hQP, hQ_idem, add_zero,
    zero_add]

/-- Left absorption `(P₀ + Q) * P₀ = P₀` for mutually orthogonal symmetric idempotents. -/
theorem proj_extend_mul_left [Fintype n] {P₀ Q : Matrix n n ℝ} (hP₀_symm : P₀.IsSymm)
    (hP₀_idem : P₀ * P₀ = P₀) (hQ_symm : Q.IsSymm) (hPQ : P₀ * Q = 0) :
    (P₀ + Q) * P₀ = P₀ := by
  rw [Matrix.add_mul, hP₀_idem, mul_eq_zero_of_isSymm_mul_eq_zero hP₀_symm hQ_symm hPQ, add_zero]

/-- Right absorption `P₀ * (P₀ + Q) = P₀` for mutually orthogonal idempotents. -/
theorem mul_proj_extend_right [Fintype n] {P₀ Q : Matrix n n ℝ} (hP₀_idem : P₀ * P₀ = P₀)
    (hPQ : P₀ * Q = 0) : P₀ * (P₀ + Q) = P₀ := by
  rw [Matrix.mul_add, hP₀_idem, hPQ, add_zero]

/-- Complementary projection identity `(1 - (P₀ + Q)) * (1 - P₀) = 1 - (P₀ + Q)`. -/
theorem one_sub_proj_extend_mul_one_sub [Fintype n] [DecidableEq n] {P₀ Q : Matrix n n ℝ}
    (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀) (hQ_symm : Q.IsSymm) (hPQ : P₀ * Q = 0) :
    (1 - (P₀ + Q)) * (1 - P₀) = 1 - (P₀ + Q) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    proj_extend_mul_left hP₀_symm hP₀_idem hQ_symm hPQ]; abel

/-- Right complementary projection identity `(1 - P₀) * (1 - (P₀ + Q)) = 1 - (P₀ + Q)`. -/
theorem one_sub_mul_one_sub_proj_extend [Fintype n] [DecidableEq n] {P₀ Q : Matrix n n ℝ}
    (hP₀_idem : P₀ * P₀ = P₀) (hPQ : P₀ * Q = 0) :
    (1 - P₀) * (1 - (P₀ + Q)) = 1 - (P₀ + Q) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    mul_proj_extend_right hP₀_idem hPQ]; abel

/-- Annihilation identity `(1 - (P₀ + Q)) * P₀ = 0`. -/
theorem one_sub_proj_extend_mul_left [Fintype n] [DecidableEq n] {P₀ Q : Matrix n n ℝ}
    (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀) (hQ_symm : Q.IsSymm) (hPQ : P₀ * Q = 0) :
    (1 - (P₀ + Q)) * P₀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, proj_extend_mul_left hP₀_symm hP₀_idem hQ_symm hPQ, sub_self]

/-- Right annihilation identity `P₀ * (1 - (P₀ + Q)) = 0`. -/
theorem left_mul_one_sub_proj_extend [Fintype n] [DecidableEq n] {P₀ Q : Matrix n n ℝ}
    (hP₀_idem : P₀ * P₀ = P₀) (hPQ : P₀ * Q = 0) : P₀ * (1 - (P₀ + Q)) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_proj_extend_right hP₀_idem hPQ, sub_self]

/-- Any idempotent `P₀` is left-orthogonal to `Matrix.orthColProjMatrix ((1 - P₀) * V)`. -/
theorem mul_orthColProjMatrix_one_sub_mul_eq_zero [Fintype n] [DecidableEq n] [Fintype p]
    {P₀ : Matrix n n ℝ} (hP₀_idem : P₀ * P₀ = P₀) (V : Matrix n p ℝ) :
    P₀ * Matrix.orthColProjMatrix ((1 - P₀) * V) = 0 := by
  have hP01 : P₀ * (1 - P₀) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₀_idem, sub_self]
  rw [Matrix.orthColProjMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP01,
    Matrix.zero_mul, Matrix.zero_mul]

/-- The complementary projector `1 - (P₀ + orthColProjMatrix ((1 - P₀) * V))` kills
`(1 - P₀) * V`. -/
theorem one_sub_proj_extend_orthColProj_mul_eq_zero [Fintype n] [DecidableEq n] [Fintype p]
    {P₀ : Matrix n n ℝ} (hP₀_idem : P₀ * P₀ = P₀) (V : Matrix n p ℝ) :
    (1 - (P₀ + Matrix.orthColProjMatrix ((1 - P₀) * V))) * ((1 - P₀) * V) = 0 := by
  have hP01 : P₀ * (1 - P₀) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₀_idem, sub_self]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, ← Matrix.mul_assoc P₀, hP01,
    Matrix.zero_mul, zero_add, Matrix.orthColProjMatrix_mul_self_right, sub_self]

end MatrixProjectionDecomposition

/-! ### 3. Matrix measurability helpers -/

section MatrixMeasurability

private lemma measurable_mat_entry {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {f : Ω → Matrix m n ℝ} (hf : @Measurable Ω _ mΩ _ f) (i : m) (j : n) :
    @Measurable Ω _ mΩ _ (fun ω ↦ f ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)

private lemma measurable_mat_add {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {f g : Ω → Matrix m n ℝ} (hf : @Measurable Ω _ mΩ _ f) (hg : @Measurable Ω _ mΩ _ g) :
    @Measurable Ω _ mΩ _ (fun ω ↦ f ω + g ω) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_mat_entry hf i j).add (measurable_mat_entry hg i j)

private lemma measurable_mat_sub {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {f g : Ω → Matrix m n ℝ} (hf : @Measurable Ω _ mΩ _ f) (hg : @Measurable Ω _ mΩ _ g) :
    @Measurable Ω _ mΩ _ (fun ω ↦ f ω - g ω) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_mat_entry hf i j).sub (measurable_mat_entry hg i j)

private lemma measurable_mat_one_sub {Ω n : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq n]
    {f : Ω → Matrix n n ℝ} (hf : @Measurable Ω _ mΩ _ f) :
    @Measurable Ω _ mΩ _ (fun ω ↦ 1 - f ω) :=
  measurable_mat_sub (@measurable_const (Matrix n n ℝ) Ω _ mΩ 1) hf

private lemma measurable_mat_smul {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) {f : Ω → Matrix m n ℝ} (hf : @Measurable Ω _ mΩ _ f) :
    @Measurable Ω _ mΩ _ (fun ω ↦ c • f ω) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.mul (measurable_mat_entry hf i j)

private lemma measurable_mat_mul {Ω l m n : Type*} {mΩ : MeasurableSpace Ω} [Fintype m]
    {f : Ω → Matrix l m ℝ} {g : Ω → Matrix m n ℝ}
    (hf : @Measurable Ω _ mΩ _ f) (hg : @Measurable Ω _ mΩ _ g) :
    @Measurable Ω _ mΩ _ (fun ω ↦ f ω * g ω) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_mat_entry hf i k).mul (measurable_mat_entry hg k j)

private lemma measurable_mat_transpose {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {f : Ω → Matrix m n ℝ} (hf : @Measurable Ω _ mΩ _ f) :
    @Measurable Ω _ mΩ _ (fun ω ↦ (f ω)ᵀ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_mat_entry hf j i

private lemma measurable_pinv_real {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ) := by
  classical
  let e₁ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let e₂ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have heq : (Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ) =
      fun A ↦ ((A.submatrix e₁ e₂).pinv).submatrix e₂.symm e₁.symm := by
    funext A
    have hmp : Matrix.IsMoorePenroseInverse (A.submatrix e₁ e₂) (A.pinv.submatrix e₂ e₁) := by
      rw [Matrix.isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Matrix.submatrix_mul A A.pinv e₁ e₂ e₁ e₂.bijective,
          ← Matrix.submatrix_mul (A * A.pinv) A e₁ e₁ e₂ e₁.bijective, Matrix.mul_pinv_mul_self]
      · rw [← Matrix.submatrix_mul A.pinv A e₂ e₁ e₂ e₁.bijective,
          ← Matrix.submatrix_mul (A.pinv * A) A.pinv e₂ e₂ e₁ e₂.bijective,
          Matrix.pinv_mul_self_mul_pinv]
      · rw [← Matrix.submatrix_mul A A.pinv e₁ e₂ e₁ e₂.bijective]
        exact (Matrix.isHermitian_mul_pinv A).submatrix e₁
      · rw [← Matrix.submatrix_mul A.pinv A e₂ e₁ e₂ e₁.bijective]
        exact (Matrix.isHermitian_pinv_mul A).submatrix e₂
    rw [← hmp.eq_pinv]; ext i j; simp [e₁, e₂]
  rw [heq]
  have hL : Measurable (fun A : Matrix m n ℝ ↦ A.submatrix e₁ e₂) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_mat_entry measurable_id (e₁ i) (e₂ j)
  have hR : Measurable (fun B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) ℝ ↦
      B.submatrix e₂.symm e₁.symm) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_mat_entry measurable_id (e₂.symm i) (e₁.symm j)
  exact hR.comp (Matrix.measurable_pinv.comp hL)

end MatrixMeasurability

/-! ### 4. Inductive conditional GOE kernel, update theorem, and replacement -/

section BlockGoeConditioning

/-- Pushforward GOE conditional kernel: law of `K₀ + (1 - P₀) * ((1 / √N) • W) * (1 - P₀)`. -/
def goeProjKernel (N : ℕ) (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) :
    Measure (Matrix (Fin N) (Fin N) ℝ) :=
  (goeMatrixMeasure N).map (fun W ↦ K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.goeProjKernel`. -/
theorem goeProjKernel_def (N : ℕ) (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) :
    goeProjKernel N P₀ K₀ = (goeMatrixMeasure N).map
      (fun W ↦ K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀)) := by rfl

/-- When `P₀ = 1`, `PaperLib.ProbabilityTheory.goeProjKernel` collapses to the Dirac mass at
`K₀`. -/
@[simp]
theorem goeProjKernel_one (N : ℕ) (K₀ : Matrix (Fin N) (Fin N) ℝ) :
    goeProjKernel N 1 K₀ = Measure.dirac K₀ := by
  rw [goeProjKernel_def, show (fun W : Matrix (Fin N) (Fin N) ℝ ↦
      K₀ + (1 - (1 : Matrix (Fin N) (Fin N) ℝ)) * ((1 / Real.sqrt (N : ℝ)) • W) *
        (1 - (1 : Matrix (Fin N) (Fin N) ℝ))) = fun _ ↦ K₀ from by funext W; simp,
    Measure.map_const, measure_univ, one_smul]

private lemma measurable_goeProjMap (N : ℕ) :
    Measurable (fun p : (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) ×
        Matrix (Fin N) (Fin N) ℝ ↦
      p.1.2 + (1 - p.1.1) * ((1 / Real.sqrt (N : ℝ)) • p.2) * (1 - p.1.1)) :=
  have h1P := measurable_mat_one_sub (measurable_fst.comp measurable_fst)
  measurable_mat_add (measurable_snd.comp measurable_fst)
    (measurable_mat_mul (measurable_mat_mul h1P (measurable_mat_smul _ measurable_snd)) h1P)

private lemma measurable_goeProjSlice {N : ℕ} (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (fun W : Matrix (Fin N) (Fin N) ℝ ↦
      K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀)) :=
  (measurable_goeProjMap N).comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)

instance isProbabilityMeasure_goeProjKernel (N : ℕ) (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsProbabilityMeasure (goeProjKernel N P₀ K₀) := by
  rw [goeProjKernel_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_goeProjSlice P₀ K₀).aemeasurable).mpr inferInstance

/-- Lebesgue integral against `PaperLib.ProbabilityTheory.goeProjKernel`. -/
theorem lintegral_goeProjKernel (N : ℕ) (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ)
    {g : Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ M, g M ∂(goeProjKernel N P₀ K₀) =
      ∫⁻ W, g (K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀))
        ∂(goeMatrixMeasure N) := by
  rw [goeProjKernel_def, lintegral_map hg (measurable_goeProjSlice P₀ K₀)]

/-- Kernel measurability of `ω ↦ goeProjKernel N (P₀ ω) (K₀ ω) T` for `m`-measurable `P₀`,
`K₀`. -/
theorem measurable_goeProjKernel_apply {Ω : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    {P₀ K₀ : Ω → Matrix (Fin N) (Fin N) ℝ} (hP₀ : Measurable[m] P₀) (hK₀ : Measurable[m] K₀)
    {T : Set (Matrix (Fin N) (Fin N) ℝ)} (hT : MeasurableSet T) :
    Measurable[m] (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω) T) := by
  have hTi : Measurable (T.indicator (1 : Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hT
  have hmap : ∀ ω, goeProjKernel N (P₀ ω) (K₀ ω) T = ∫⁻ W, T.indicator 1
      (K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀ ω))
      ∂(goeMatrixMeasure N) := fun ω ↦ by
    rw [← lintegral_indicator_one hT, lintegral_goeProjKernel N (P₀ ω) (K₀ ω) hTi]
  simp_rw [hmap]
  exact (Measurable.lintegral_prod_right' (hTi.comp (measurable_goeProjMap N))).comp
    (hP₀.prodMk hK₀)

/-- Updated orthogonal projection `P₀ + Matrix.orthColProjMatrix ((1 - P₀) * V)`. -/
def updatedProj {N : ℕ} {p : Type*} [Fintype p]
    (P₀ : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) p ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  P₀ + Matrix.orthColProjMatrix ((1 - P₀) * V)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.updatedProj`. -/
theorem updatedProj_def {N : ℕ} {p : Type*} [Fintype p]
    (P₀ : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) p ℝ) :
    updatedProj P₀ V = P₀ + Matrix.orthColProjMatrix ((1 - P₀) * V) := by rfl

/-- Updating a projector with the zero direction matrix leaves `P₀` unchanged. -/
@[simp]
theorem updatedProj_zero {N : ℕ} {p : Type*} [Fintype p] (P₀ : Matrix (Fin N) (Fin N) ℝ) :
    updatedProj P₀ (0 : Matrix (Fin N) p ℝ) = P₀ := by
  rw [updatedProj_def, Matrix.mul_zero, Matrix.orthColProjMatrix_def, Matrix.zero_mul, add_zero]

/-- Updating the identity projector leaves it equal to `1`. -/
@[simp]
theorem updatedProj_one {N : ℕ} {p : Type*} [Fintype p] (V : Matrix (Fin N) p ℝ) :
    updatedProj (1 : Matrix (Fin N) (Fin N) ℝ) V = 1 := by
  rw [updatedProj_def, sub_self, Matrix.zero_mul, Matrix.orthColProjMatrix_def,
    Matrix.zero_mul, add_zero]

/-- `PaperLib.ProbabilityTheory.updatedProj P₀ V` is symmetric whenever `P₀` is symmetric. -/
theorem isSymm_updatedProj {N : ℕ} {p : Type*} [Fintype p]
    {P₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀ : P₀.IsSymm) (V : Matrix (Fin N) p ℝ) :
    (updatedProj P₀ V).IsSymm := by
  rw [updatedProj_def]
  exact isSymm_proj_extend hP₀ (Matrix.isSymm_orthColProjMatrix _)

/-- `PaperLib.ProbabilityTheory.updatedProj P₀ V` is idempotent whenever `P₀` is symmetric
idempotent. -/
theorem updatedProj_mul_self {N : ℕ} {p : Type*} [Fintype p]
    {P₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (V : Matrix (Fin N) p ℝ) : updatedProj P₀ V * updatedProj P₀ V = updatedProj P₀ V := by
  rw [updatedProj_def]
  exact proj_extend_mul_self hP₀_symm hP₀_idem (Matrix.isSymm_orthColProjMatrix _)
    (Matrix.orthColProjMatrix_mul_self _) (mul_orthColProjMatrix_one_sub_mul_eq_zero hP₀_idem V)

private lemma measurable_updatedProj_of {Ω : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    {p : Type*} [Fintype p] {P₀ : Ω → Matrix (Fin N) (Fin N) ℝ} {V : Ω → Matrix (Fin N) p ℝ}
    (hP₀ : Measurable[m] P₀) (hV : Measurable[m] V) :
    Measurable[m] (fun ω ↦ updatedProj (P₀ ω) (V ω)) := by
  simp_rw [updatedProj_def, Matrix.orthColProjMatrix_def]
  have hU := measurable_mat_mul (mΩ := m) (measurable_mat_one_sub hP₀) hV
  exact measurable_mat_add (mΩ := m) hP₀ (measurable_mat_mul (mΩ := m) hU
    (measurable_pinv_real.comp hU))

/-- Measurability of `PaperLib.ProbabilityTheory.updatedProj` in `(P₀, V)`. -/
theorem measurable_updatedProj {N : ℕ} {p : Type*} [Fintype p] :
    Measurable (fun x : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) p ℝ ↦
      updatedProj x.1 x.2) :=
  measurable_updatedProj_of measurable_fst measurable_snd

/-- Explicit updated known matrix block `updatedKnownPart P₀ K₀ V Y` determined by `(P₀, K₀, V)`
and the observed matrix product `Y = J * V`. -/
def updatedKnownPart {N : ℕ} {p : Type*} [Fintype p]
    (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) (V Y : Matrix (Fin N) p ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let U := (1 - P₀) * V
  let P₁ := updatedProj P₀ V
  let A₁ := P₀ * K₀ + U * (Uᵀ * U).pinv * (Y - K₀ * P₀ * V)ᵀ
  (1 / 2 : ℝ) • (P₁ * A₁ * P₁ + P₁ * A₁ᵀ * P₁) + P₁ * A₁ * (1 - P₁) + (1 - P₁) * A₁ᵀ * P₁

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.updatedKnownPart`. -/
theorem updatedKnownPart_def {N : ℕ} {p : Type*} [Fintype p]
    (P₀ K₀ : Matrix (Fin N) (Fin N) ℝ) (V Y : Matrix (Fin N) p ℝ) :
    updatedKnownPart P₀ K₀ V Y =
      let U := (1 - P₀) * V
      let P₁ := updatedProj P₀ V
      let A₁ := P₀ * K₀ + U * (Uᵀ * U).pinv * (Y - K₀ * P₀ * V)ᵀ
      (1 / 2 : ℝ) • (P₁ * A₁ * P₁ + P₁ * A₁ᵀ * P₁) +
        P₁ * A₁ * (1 - P₁) + (1 - P₁) * A₁ᵀ * P₁ := by rfl

/-- Updating with zero initial projector and zero direction matrix yields `0`. -/
@[simp]
theorem updatedKnownPart_zero {N : ℕ} {p : Type*} [Fintype p]
    (K₀ : Matrix (Fin N) (Fin N) ℝ) (Y : Matrix (Fin N) p ℝ) :
    updatedKnownPart (0 : Matrix (Fin N) (Fin N) ℝ) K₀ (0 : Matrix (Fin N) p ℝ) Y = 0 := by
  rw [updatedKnownPart_def]; dsimp only; simp

/-- `PaperLib.ProbabilityTheory.updatedKnownPart P₀ K₀ V Y` is symmetric whenever `P₀` is
symmetric. -/
theorem isSymm_updatedKnownPart {N : ℕ} {p : Type*} [Fintype p]
    {P₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀ : P₀.IsSymm) (K₀ : Matrix (Fin N) (Fin N) ℝ)
    (V Y : Matrix (Fin N) p ℝ) : (updatedKnownPart P₀ K₀ V Y).IsSymm := by
  rw [updatedKnownPart_def]; dsimp only
  have hP₁ : (updatedProj P₀ V).IsSymm := isSymm_updatedProj hP₀ V
  have h1P₁ : (1 - updatedProj P₀ V).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hP₁.eq]
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_add]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP₁.eq, h1P₁.eq, Matrix.mul_assoc]
  abel_nf

/-- `PaperLib.ProbabilityTheory.updatedKnownPart P₀ K₀ V Y` vanishes on both sides of
`1 - updatedProj P₀ V`
whenever `P₀` is symmetric idempotent. -/
theorem one_sub_mul_updatedKnownPart_mul_one_sub {N : ℕ} {p : Type*} [Fintype p]
    {P₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (K₀ : Matrix (Fin N) (Fin N) ℝ) (V Y : Matrix (Fin N) p ℝ) :
    (1 - updatedProj P₀ V) * updatedKnownPart P₀ K₀ V Y * (1 - updatedProj P₀ V) = 0 := by
  rw [updatedKnownPart_def]; dsimp only
  have hP₁ := updatedProj_mul_self hP₀_symm hP₀_idem V
  have h0L : (1 - updatedProj P₀ V) * updatedProj P₀ V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP₁, sub_self]
  have h0R : updatedProj P₀ V * (1 - updatedProj P₀ V) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP₁, sub_self]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, h0L,
    Matrix.zero_mul, smul_zero, zero_add]
  simp only [Matrix.mul_assoc, h0R, Matrix.mul_zero]

private lemma measurable_updatedKnownPart_of {Ω : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    {p : Type*} [Fintype p] {P₀ K₀ : Ω → Matrix (Fin N) (Fin N) ℝ}
    {V Y : Ω → Matrix (Fin N) p ℝ} (hP₀ : Measurable[m] P₀) (hK₀ : Measurable[m] K₀)
    (hV : Measurable[m] V) (hY : Measurable[m] Y) :
    Measurable[m] (fun ω ↦ updatedKnownPart (P₀ ω) (K₀ ω) (V ω) (Y ω)) := by
  simp_rw [updatedKnownPart_def]
  have hU := measurable_mat_mul (mΩ := m) (measurable_mat_one_sub hP₀) hV
  have hP₁ := measurable_updatedProj_of hP₀ hV
  have hA₁ := measurable_mat_add (mΩ := m) (measurable_mat_mul (mΩ := m) hP₀ hK₀)
    (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) hU (measurable_pinv_real.comp
      (measurable_mat_mul (mΩ := m) (measurable_mat_transpose (mΩ := m) hU) hU)))
      (measurable_mat_transpose (mΩ := m) (measurable_mat_sub (mΩ := m) hY
        (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) hK₀ hP₀) hV))))
  have h1P₁ := measurable_mat_one_sub hP₁
  exact measurable_mat_add (mΩ := m)
    (measurable_mat_add (mΩ := m) (measurable_mat_smul (mΩ := m) _ (measurable_mat_add (mΩ := m)
      (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) hP₁ hA₁) hP₁)
      (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) hP₁
        (measurable_mat_transpose (mΩ := m) hA₁)) hP₁)))
      (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) hP₁ hA₁) h1P₁))
    (measurable_mat_mul (mΩ := m) (measurable_mat_mul (mΩ := m) h1P₁
      (measurable_mat_transpose (mΩ := m) hA₁)) hP₁)

/-- Measurability of `PaperLib.ProbabilityTheory.updatedKnownPart` in `((P₀, K₀), (V, Y))`. -/
theorem measurable_updatedKnownPart {N : ℕ} {p : Type*} [Fintype p] :
    Measurable (fun x : (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) ×
        (Matrix (Fin N) p ℝ × Matrix (Fin N) p ℝ) ↦
      updatedKnownPart x.1.1 x.1.2 x.2.1 x.2.2) :=
  measurable_updatedKnownPart_of (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

/-- Explicit formula for `updatedProj P₀ V * J` when `J.IsSymm` and `P₀ * J = P₀ * K₀`. -/
theorem updatedProj_mul_eq_of_proj_eq {N : ℕ} {p : Type*} [Fintype p]
    {P₀ K₀ J : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hK₀_symm : K₀.IsSymm)
    (hJ_symm : J.IsSymm) (hPJ : P₀ * J = P₀ * K₀) (V : Matrix (Fin N) p ℝ) :
    updatedProj P₀ V * J =
      P₀ * K₀ + ((1 - P₀) * V) * (((1 - P₀) * V)ᵀ * ((1 - P₀) * V)).pinv *
        (J * V - K₀ * P₀ * V)ᵀ := by
  have hJP₀ : J * P₀ = K₀ * P₀ := by
    have ht := congrArg Matrix.transpose hPJ
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hJ_symm.eq, hP₀_symm.eq, hK₀_symm.eq] at ht
  have hJU : J * ((1 - P₀) * V) = J * V - K₀ * P₀ * V := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc J P₀ V, hJP₀]
  rw [updatedProj_def, Matrix.add_mul, hPJ, orthColProjMatrix_mul_of_isSymm hJ_symm, hJU]

/-- Algebraic identification of
`updatedProj P₀ V * J + (1 - updatedProj P₀ V) * J * updatedProj P₀ V` with
`updatedKnownPart P₀ K₀ V (J * V)`. -/
theorem proj_knownPart_eq_updatedKnownPart {N : ℕ} {p : Type*} [Fintype p]
    {P₀ K₀ J : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (hK₀_symm : K₀.IsSymm) (hJ_symm : J.IsSymm) (hPJ : P₀ * J = P₀ * K₀)
    (V : Matrix (Fin N) p ℝ) :
    updatedProj P₀ V * J + (1 - updatedProj P₀ V) * J * updatedProj P₀ V =
      updatedKnownPart P₀ K₀ V (J * V) := by
  let P₁ := updatedProj P₀ V
  let A₁ := P₀ * K₀ + ((1 - P₀) * V) * (((1 - P₀) * V)ᵀ * ((1 - P₀) * V)).pinv *
    (J * V - K₀ * P₀ * V)ᵀ
  have hP₁J : P₁ * J = A₁ := updatedProj_mul_eq_of_proj_eq hP₀_symm hK₀_symm hJ_symm hPJ V
  have hP₁_symm : P₁.IsSymm := isSymm_updatedProj hP₀_symm V
  have hP₁_idem : P₁ * P₁ = P₁ := updatedProj_mul_self hP₀_symm hP₀_idem V
  have hP₁A₁ : P₁ * A₁ = A₁ := by rw [← hP₁J, ← Matrix.mul_assoc P₁ P₁ J, hP₁_idem]
  have hsymm_avg : (1 / 2 : ℝ) • (P₁ * A₁ * P₁ + P₁ * A₁ᵀ * P₁) = P₁ * A₁ * P₁ := by
    have hP₁A₁_symm : (P₁ * A₁ * P₁).IsSymm := by
      rw [← hP₁J, ← Matrix.mul_assoc P₁ P₁ J, hP₁_idem, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_mul, hP₁_symm.eq, hJ_symm.eq]
      simp only [Matrix.mul_assoc]
    have h12 : P₁ * A₁ᵀ * P₁ = P₁ * A₁ * P₁ := by
      have ht := hP₁A₁_symm.eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hP₁_symm.eq] at ht
      simpa only [Matrix.mul_assoc] using ht
    rw [h12, ← two_smul ℝ (P₁ * A₁ * P₁), smul_smul]; norm_num
  have hP₁_off : (1 - P₁) * J * P₁ = (1 - P₁) * A₁ᵀ * P₁ := by
    rw [goe_cond_proj_off_diag_eq hJ_symm hP₁_symm, hP₁J]
    have ht := congrArg Matrix.transpose hP₁A₁
    rw [Matrix.transpose_mul, hP₁_symm.eq] at ht
    conv_lhs => rw [← ht, ← Matrix.mul_assoc]
  rw [updatedKnownPart_def]
  change P₁ * J + (1 - P₁) * J * P₁ =
    (1 / 2 : ℝ) • (P₁ * A₁ * P₁ + P₁ * A₁ᵀ * P₁) + P₁ * A₁ * (1 - P₁) + (1 - P₁) * A₁ᵀ * P₁
  rw [hP₁J, hP₁_off, hsymm_avg]
  conv_lhs => lhs; rw [← hP₁A₁, ← Matrix.mul_one (P₁ * A₁), ← add_sub_cancel P₁ 1, Matrix.mul_add]

/-- Deterministic known-part identity for `J_W = K₀ + (1 - P₀) * ((1 / √N) • W) * (1 - P₀)`. -/
theorem goeProj_det_knownPart_eq {N : ℕ} {p : Type*} [Fintype p]
    {P₀ K₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (hK₀_symm : K₀.IsSymm) (V : Matrix (Fin N) p ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) :
    let J_W := K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀)
    updatedProj P₀ V * J_W + (1 - updatedProj P₀ V) * J_W * updatedProj P₀ V =
      updatedKnownPart P₀ K₀ V (J_W * V) := by
  intro J_W
  have h1P₀_symm : (1 - P₀).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hP₀_symm.eq]
  have hJ_symm : J_W.IsSymm := by
    dsimp only [J_W]
    rw [Matrix.IsSymm, Matrix.transpose_add, hK₀_symm.eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_smul, hW.eq, h1P₀_symm.eq]
    simp only [Matrix.mul_assoc]
  have hPJ : P₀ * J_W = P₀ * K₀ := by
    have hP01 : P₀ * (1 - P₀) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₀_idem, sub_self]
    simp only [J_W, Matrix.mul_add, ← Matrix.mul_assoc, hP01, Matrix.zero_mul, add_zero]
  exact proj_knownPart_eq_updatedKnownPart hP₀_symm hP₀_idem hK₀_symm hJ_symm hPJ V

/-- Deterministic residual projection identity for `J_W` when `(1 - P₀) * K₀ * (1 - P₀) = 0`. -/
theorem goeProj_det_residual_eq {N : ℕ} {p : Type*} [Fintype p]
    {P₀ K₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (hK₀_orth : (1 - P₀) * K₀ * (1 - P₀) = 0) (W : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) p ℝ) :
    (1 - updatedProj P₀ V) * (K₀ + (1 - P₀) * W * (1 - P₀)) * (1 - updatedProj P₀ V) =
      (1 - updatedProj P₀ V) * W * (1 - updatedProj P₀ V) := by
  have hPQ := mul_orthColProjMatrix_one_sub_mul_eq_zero hP₀_idem V
  have hL := one_sub_proj_extend_mul_one_sub hP₀_symm hP₀_idem
    (Matrix.isSymm_orthColProjMatrix _) hPQ
  have hR := one_sub_mul_one_sub_proj_extend hP₀_idem hPQ
  simp only [← updatedProj_def] at hL hR
  have hK : (1 - updatedProj P₀ V) * K₀ * (1 - updatedProj P₀ V) = 0 := by
    calc (1 - updatedProj P₀ V) * K₀ * (1 - updatedProj P₀ V)
        = (1 - updatedProj P₀ V) * ((1 - P₀) * K₀ * (1 - P₀)) * (1 - updatedProj P₀ V) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 - updatedProj P₀ V) (1 - P₀), hL, hR]
      _ = 0 := by rw [hK₀_orth, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.mul_add, Matrix.add_mul, hK, zero_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 - updatedProj P₀ V) (1 - P₀), hL, hR]

/-- Deterministic one-step conditioning independence for any GOE matrix `G`:
`(1 - P₁) * J_G * (1 - P₁)` is independent of `J_G * V`. -/
theorem indepFun_goeProj_residual_mul {Ω' : Type*} [MeasurableSpace Ω'] {N : ℕ}
    {p : Type*} [Fintype p] {G : Ω' → Matrix (Fin N) (Fin N) ℝ} {P' : Measure Ω'}
    (hG : IsGOEMatrix G P') {P₀ K₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm)
    (hP₀_idem : P₀ * P₀ = P₀) (hK₀_orth : (1 - P₀) * K₀ * (1 - P₀) = 0)
    (V : Matrix (Fin N) p ℝ) :
    IndepFun
      (fun ω ↦ (1 - updatedProj P₀ V) *
        (K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • G ω) * (1 - P₀)) * (1 - updatedProj P₀ V))
      (fun ω ↦ (K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • G ω) * (1 - P₀)) * V) P' := by
  let P₁ := updatedProj P₀ V
  let V' : Matrix (Fin N) (Fin N) ℝ := 1 - P₁
  have hV'_symm : V'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
      (isSymm_updatedProj hP₀_symm V).eq]
  have hVU : V'ᵀ * ((1 - P₀) * V) = 0 := by
    rw [hV'_symm.eq]; exact one_sub_proj_extend_orthColProj_mul_eq_zero hP₀_idem V
  let ψ : Matrix (Fin N) p ℝ → Matrix (Fin N) p ℝ := fun X ↦ K₀ * V + (1 - P₀) * X
  have hψ : Measurable ψ :=
    measurable_mat_add measurable_const (measurable_mat_mul measurable_const measurable_id)
  have hind := (hG.indepFun_inv_sqrt_smul_mul_mul_of_transpose_mul_eq_zero hVU).comp
    measurable_id hψ
  have h1 : (fun ω ↦ id (V'ᵀ * ((1 / Real.sqrt (N : ℝ)) • G ω) * V')) = fun ω ↦ (1 - P₁) *
      (K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • G ω) * (1 - P₀)) * (1 - P₁) := by
    funext ω; dsimp only [id_eq]; rw [hV'_symm.eq]
    exact (goeProj_det_residual_eq hP₀_symm hP₀_idem hK₀_orth
      ((1 / Real.sqrt (N : ℝ)) • G ω) V).symm
  have h2 : (fun ω ↦ ψ (((1 / Real.sqrt (N : ℝ)) • G ω) * ((1 - P₀) * V))) =
      fun ω ↦ (K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • G ω) * (1 - P₀)) * V := by
    funext ω; simp only [ψ, Matrix.add_mul, Matrix.mul_assoc]
  exact h1 ▸ h2 ▸ hind

/-- Deterministic Lebesgue disintegration of `goeProjKernel N P₀ K₀` along `M ↦ M * V`. -/
theorem goeProjKernel_lintegral_disintegration {N : ℕ} {p : Type*} [Fintype p]
    {P₀ K₀ : Matrix (Fin N) (Fin N) ℝ} (hP₀_symm : P₀.IsSymm) (hP₀_idem : P₀ * P₀ = P₀)
    (hK₀_symm : K₀.IsSymm) (hK₀_orth : (1 - P₀) * K₀ * (1 - P₀) = 0)
    (V : Matrix (Fin N) p ℝ) {h : Matrix (Fin N) p ℝ × Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ M, h (M * V, M) ∂(goeProjKernel N P₀ K₀) =
      ∫⁻ M, ∫⁻ M', h (M * V, M')
        ∂(goeProjKernel N (updatedProj P₀ V) (updatedKnownPart P₀ K₀ V (M * V)))
        ∂(goeProjKernel N P₀ K₀) := by
  let P₁ := updatedProj P₀ V
  let J_W : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun W ↦ K₀ + (1 - P₀) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀)
  let Y_W : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) p ℝ := fun W ↦ J_W W * V
  let R_W : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun W ↦ (1 - P₁) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₁)
  have hYW_meas : Measurable Y_W :=
    measurable_mat_mul (measurable_goeProjSlice P₀ K₀) measurable_const
  have hRW_meas : Measurable R_W := measurable_mat_mul (measurable_mat_mul measurable_const
    (measurable_mat_smul _ measurable_id)) measurable_const
  have hG : IsGOEMatrix id (goeMatrixMeasure N) := isGOEMatrix_id_goeMatrixMeasure N
  have hreq : (fun W ↦ (1 - P₁) * J_W W * (1 - P₁)) = R_W := by
    funext W; exact goeProj_det_residual_eq hP₀_symm hP₀_idem hK₀_orth
      ((1 / Real.sqrt (N : ℝ)) • W) V
  have hind : IndepFun R_W Y_W (goeMatrixMeasure N) :=
    hreq ▸ indepFun_goeProj_residual_mul hG hP₀_symm hP₀_idem hK₀_orth V
  have hmap_prod : (goeMatrixMeasure N).map (fun W ↦ (Y_W W, R_W W)) =
      ((goeMatrixMeasure N).map Y_W).prod ((goeMatrixMeasure N).map R_W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYW_meas.aemeasurable hRW_meas.aemeasurable).mp hind.symm
  have hdecomp_ae : ∀ᵐ W ∂(goeMatrixMeasure N), J_W W =
    updatedKnownPart P₀ K₀ V (Y_W W) + R_W W := by
    refine hG.ae_isHermitian.mono fun W hW ↦ ?_
    have hWsym : W.IsSymm := by
      rw [Matrix.IsSymm]; simpa only [id_eq,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
    calc J_W W = P₁ * J_W W + (1 - P₁) * J_W W * P₁ + (1 - P₁) * J_W W * (1 - P₁) :=
          goe_cond_proj_decomposition (J_W W) P₁
      _ = updatedKnownPart P₀ K₀ V (Y_W W) + R_W W := by
          rw [goeProj_det_knownPart_eq hP₀_symm hP₀_idem hK₀_symm V hWsym,
            goeProj_det_residual_eq hP₀_symm hP₀_idem hK₀_orth ((1 / Real.sqrt (N : ℝ)) • W) V]
  have hK1_meas : Measurable (updatedKnownPart P₀ K₀ V) :=
    measurable_updatedKnownPart_of measurable_const measurable_const measurable_const measurable_id
  let g : Matrix (Fin N) p ℝ × Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞ :=
    fun q ↦ h (q.1, updatedKnownPart P₀ K₀ V q.1 + q.2)
  have hg : Measurable g :=
    hh.comp (measurable_fst.prodMk
      (measurable_mat_add (hK1_meas.comp measurable_fst) measurable_snd))
  have hinner : ∀ y : Matrix (Fin N) p ℝ, ∫⁻ r, g (y, r) ∂((goeMatrixMeasure N).map R_W) =
      ∫⁻ M', h (y, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y)) := fun y ↦ by
    have hy : Measurable (fun M' : Matrix (Fin N) (Fin N) ℝ ↦ h (y, M')) :=
      hh.comp measurable_prodMk_left
    have hadd : Measurable (fun r : Matrix (Fin N) (Fin N) ℝ ↦
        h (y, updatedKnownPart P₀ K₀ V y + r)) :=
      hy.comp (measurable_mat_add measurable_const measurable_id)
    dsimp only [g]
    rw [lintegral_map hadd hRW_meas,
      lintegral_goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y) hy]
  have houter_meas : Measurable (fun y : Matrix (Fin N) p ℝ ↦
      ∫⁻ M', h (y, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y))) := by
    have hmap_eq : ∀ y, ∫⁻ M', h (y, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y)) =
        ∫⁻ W', h (y, updatedKnownPart P₀ K₀ V y +
          (1 - P₁) * ((1 / Real.sqrt (N : ℝ)) • W') * (1 - P₁)) ∂(goeMatrixMeasure N) := fun y ↦
      lintegral_goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y) (hh.comp measurable_prodMk_left)
    simp_rw [hmap_eq]
    exact Measurable.lintegral_prod_right' (hh.comp (measurable_fst.prodMk
      (measurable_mat_add (hK1_meas.comp measurable_fst) (measurable_mat_mul
        (measurable_mat_mul measurable_const (measurable_mat_smul _ measurable_snd))
        measurable_const))))
  calc ∫⁻ M, h (M * V, M) ∂(goeProjKernel N P₀ K₀)
      = ∫⁻ W, h (Y_W W, J_W W) ∂(goeMatrixMeasure N) :=
        lintegral_goeProjKernel N P₀ K₀
          (hh.comp ((measurable_mat_mul measurable_id measurable_const).prodMk measurable_id))
    _ = ∫⁻ W, g (Y_W W, R_W W) ∂(goeMatrixMeasure N) :=
        lintegral_congr_ae (hdecomp_ae.mono fun W hW ↦ congrArg (fun M ↦ h (Y_W W, M)) hW)
    _ = ∫⁻ y, ∫⁻ r, g (y, r) ∂((goeMatrixMeasure N).map R_W) ∂((goeMatrixMeasure N).map Y_W) := by
        rw [← lintegral_map hg (hYW_meas.prodMk hRW_meas), hmap_prod,
          lintegral_prod _ hg.aemeasurable]
    _ = ∫⁻ y, ∫⁻ M', h (y, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V y))
          ∂((goeMatrixMeasure N).map Y_W) := by simp_rw [hinner]
    _ = ∫⁻ W, ∫⁻ M', h (Y_W W, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V (Y_W W)))
          ∂(goeMatrixMeasure N) := lintegral_map houter_meas hYW_meas
    _ = ∫⁻ M, ∫⁻ M', h (M * V, M') ∂(goeProjKernel N P₁ (updatedKnownPart P₀ K₀ V (M * V)))
          ∂(goeProjKernel N P₀ K₀) :=
        (lintegral_goeProjKernel N P₀ K₀
          (houter_meas.comp (measurable_mat_mul measurable_id measurable_const))).symm

/-- Under `HasCondLawAlong m P J (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω))`, `J ω` is
`P`-a.s. symmetric and satisfies `P₀ ω * J ω = P₀ ω * K₀ ω`. -/
theorem HasCondLawAlong.ae_isSymm_and_proj_mul_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : @Measure Ω mΩ} {N : ℕ} (hm : m ≤ mΩ)
    {P₀ K₀ J : Ω → Matrix (Fin N) (Fin N) ℝ} (hJ : AEMeasurable J P)
    (hP₀_meas : Measurable[m] P₀) (hP₀_symm : ∀ ω, (P₀ ω).IsSymm)
    (hP₀_idem : ∀ ω, P₀ ω * P₀ ω = P₀ ω) (hK₀_meas : Measurable[m] K₀)
    (hK₀_symm : ∀ ω, (K₀ ω).IsSymm)
    (h_cond : HasCondLawAlong m P J (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω))) :
    ∀ᵐ ω ∂P, (J ω).IsSymm ∧ P₀ ω * J ω = P₀ ω * K₀ ω := by
  let X := Matrix (Fin N) (Fin N) ℝ × (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ)
  let S : Set X := {x | x.2.2.IsSymm ∧ x.1 * x.2.2 = x.1 * x.2.1}
  have hS_meas : MeasurableSet S := by
    have heq : S = (⋂ i : Fin N, ⋂ j : Fin N, {x : X | x.2.2 j i = x.2.2 i j}) ∩
        (⋂ i : Fin N, ⋂ j : Fin N, {x : X | (x.1 * x.2.2) i j = (x.1 * x.2.1) i j}) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.IsSymm]
      exact and_congr
        ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
        ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
    rw [heq]
    have hx1 : Measurable (fun x : X ↦ x.1) := measurable_fst
    have hx21 : Measurable (fun x : X ↦ x.2.1) := measurable_fst.comp measurable_snd
    have hx22 : Measurable (fun x : X ↦ x.2.2) := measurable_snd.comp measurable_snd
    exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_mat_entry hx22 j i) (measurable_mat_entry hx22 i j)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (measurable_mat_entry (measurable_mat_mul hx1 hx22) i j)
          (measurable_mat_entry (measurable_mat_mul hx1 hx21) i j))
  let g : (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) ×
      Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞ := fun q ↦ Sᶜ.indicator 1 (q.1.1, (q.1.2, q.2))
  have hg : Measurable g := (measurable_const.indicator hS_meas.compl).comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  have hZ : Measurable[m] (fun ω ↦ (P₀ ω, K₀ ω)) := hP₀_meas.prodMk hK₀_meas
  have hinner : ∀ ω, ∫⁻ M, g ((P₀ ω, K₀ ω), M) ∂(goeProjKernel N (P₀ ω) (K₀ ω)) = 0 := by
    intro ω
    have hslice : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ g ((P₀ ω, K₀ ω), M)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_goeProjKernel N (P₀ ω) (K₀ ω) hslice]
    have hae : ∀ᵐ W ∂(goeMatrixMeasure N),
        g ((P₀ ω, K₀ ω), K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀ ω)) = 0 := by
      refine (isGOEMatrix_id_goeMatrixMeasure N).ae_isHermitian.mono fun W hW ↦ ?_
      have hWsym : W.IsSymm := by
        rw [Matrix.IsSymm]; simpa only [id_eq,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
      have h1P₀ : (1 - P₀ ω).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, (hP₀_symm ω).eq]
      have hJW_symm : (K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀ ω)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, (hK₀_symm ω).eq, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_smul, hWsym.eq, h1P₀.eq]
        simp only [Matrix.mul_assoc]
      have hPJW : P₀ ω * (K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W) * (1 - P₀ ω)) =
          P₀ ω * K₀ ω := by
        have hP01 : P₀ ω * (1 - P₀ ω) = 0 := by
          rw [Matrix.mul_sub, Matrix.mul_one, hP₀_idem ω, sub_self]
        simp only [Matrix.mul_add, ← Matrix.mul_assoc, hP01, Matrix.zero_mul, add_zero]
      have hmem : (P₀ ω, (K₀ ω, K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W) *
          (1 - P₀ ω))) ∈ S := ⟨hJW_symm, hPJW⟩
      simp only [g, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hlint : ∫⁻ ω, g ((P₀ ω, K₀ ω), J ω) ∂P = 0 := by
    rw [h_cond.lintegral_comp hZ hg]; simp_rw [hinner, lintegral_zero]
  have hnull := (lintegral_eq_zero_iff' (hg.comp_aemeasurable
    (((hZ.mono hm le_rfl).aemeasurable).prodMk hJ))).mp hlint
  refine hnull.mono fun ω hω ↦ ?_
  by_contra hnot
  have hmem : (P₀ ω, (K₀ ω, J ω)) ∈ Sᶜ := hnot
  simp [g, hmem] at hω

/-- Inductive one-step GOE conditioning theorem: enlarging `m` by `J * V` preserves regular
conditional GOE structure with `updatedProj` and `updatedKnownPart`. -/
theorem HasCondLawAlong.goeProjKernel_update {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {N : ℕ} {p : Type*}
    [Fintype p] (hm : m ≤ mΩ) {P₀ K₀ J : Ω → Matrix (Fin N) (Fin N) ℝ}
    {V : Ω → Matrix (Fin N) p ℝ} (hP₀_meas : Measurable[m] P₀) (hP₀_symm : ∀ ω, (P₀ ω).IsSymm)
    (hP₀_idem : ∀ ω, P₀ ω * P₀ ω = P₀ ω) (hK₀_meas : Measurable[m] K₀)
    (hK₀_symm : ∀ ω, (K₀ ω).IsSymm) (hK₀_orth : ∀ ω, (1 - P₀ ω) * K₀ ω * (1 - P₀ ω) = 0)
    (hV_meas : Measurable[m] V) (hJ_meas : Measurable J)
    (h_cond : HasCondLawAlong m P J (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω))) :
    HasCondLawAlong (m ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V ω) inferInstance) P J
      (fun ω ↦ goeProjKernel N (updatedProj (P₀ ω) (V ω))
        (updatedKnownPart (P₀ ω) (K₀ ω) (V ω) (J ω * V ω))) := by
  let mProd := m.prod (inferInstance : MeasurableSpace (Matrix (Fin N) (Fin N) ℝ))
  let φ : Ω → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) p ℝ := fun ω M ↦ M * V ω
  have hφ : Measurable[m.prod inferInstance] (Function.uncurry φ) :=
    measurable_mat_mul (mΩ := mProd) (@measurable_snd Ω (Matrix (Fin N) (Fin N) ℝ) m inferInstance)
      (hV_meas.comp (@measurable_fst Ω (Matrix (Fin N) (Fin N) ℝ) m inferInstance))
  let κ' : Ω × Matrix (Fin N) p ℝ → Measure (Matrix (Fin N) (Fin N) ℝ) := fun q ↦
    goeProjKernel N (updatedProj (P₀ q.1) (V q.1)) (updatedKnownPart (P₀ q.1) (K₀ q.1) (V q.1) q.2)
  have hκ'_meas : ∀ T : Set (Matrix (Fin N) (Fin N) ℝ), MeasurableSet T →
      Measurable[m.prod inferInstance] (fun q : Ω × Matrix (Fin N) p ℝ ↦ κ' q T) := by
    intro T hT
    let mQ := m.prod (inferInstance : MeasurableSpace (Matrix (Fin N) p ℝ))
    have hP₀q : Measurable[mQ] (fun q : Ω × Matrix (Fin N) p ℝ ↦ P₀ q.1) :=
      hP₀_meas.comp (@measurable_fst Ω (Matrix (Fin N) p ℝ) m inferInstance)
    have hK₀q : Measurable[mQ] (fun q : Ω × Matrix (Fin N) p ℝ ↦ K₀ q.1) :=
      hK₀_meas.comp (@measurable_fst Ω (Matrix (Fin N) p ℝ) m inferInstance)
    have hVq : Measurable[mQ] (fun q : Ω × Matrix (Fin N) p ℝ ↦ V q.1) :=
      hV_meas.comp (@measurable_fst Ω (Matrix (Fin N) p ℝ) m inferInstance)
    have hYq : Measurable[mQ] (fun q : Ω × Matrix (Fin N) p ℝ ↦ q.2) :=
      @measurable_snd Ω (Matrix (Fin N) p ℝ) m inferInstance
    exact measurable_goeProjKernel_apply (measurable_updatedProj_of hP₀q hVq)
      (measurable_updatedKnownPart_of hP₀q hK₀q hVq hYq) hT
  refine h_cond.sup_comap_of_map hm hφ hJ_meas hκ'_meas (fun _ ↦ inferInstance)
    (Filter.Eventually.of_forall fun ω B hB T hT ↦ ?_)
  let h : Matrix (Fin N) p ℝ × Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞ :=
    fun r ↦ B.indicator 1 r.1 * T.indicator 1 r.2
  have hTi : Measurable (T.indicator (1 : Matrix (Fin N) (Fin N) ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hT
  have hh : Measurable h := ((measurable_const.indicator hB).comp measurable_fst).mul
    (hTi.comp measurable_snd)
  have hφω : Measurable (φ ω) := measurable_mat_mul measurable_id measurable_const
  have hLHS : goeProjKernel N (P₀ ω) (K₀ ω) (φ ω ⁻¹' B ∩ T) =
      ∫⁻ M, h (M * V ω, M) ∂(goeProjKernel N (P₀ ω) (K₀ ω)) := by
    rw [← lintegral_indicator_one ((hφω hB).inter hT)]
    congr 1 with M; by_cases hb : M * V ω ∈ B <;> by_cases ht : M ∈ T <;> simp [h, φ, hb, ht]
  have hRHS : ∫⁻ M in φ ω ⁻¹' B, κ' (ω, φ ω M) T ∂(goeProjKernel N (P₀ ω) (K₀ ω)) =
      ∫⁻ M, ∫⁻ M', h (M * V ω, M') ∂(κ' (ω, M * V ω)) ∂(goeProjKernel N (P₀ ω) (K₀ ω)) := by
    rw [← lintegral_indicator (hφω hB)]
    congr 1 with M
    have hinter : ∫⁻ M', h (M * V ω, M') ∂(κ' (ω, M * V ω)) =
        B.indicator 1 (M * V ω) * κ' (ω, M * V ω) T := by
      simp only [h]; rw [lintegral_const_mul _ hTi, lintegral_indicator_one hT]
    rw [hinter]; by_cases hb : M * V ω ∈ B <;> simp [φ, hb]
  rw [hLHS, goeProjKernel_lintegral_disintegration (hP₀_symm ω) (hP₀_idem ω)
    (hK₀_symm ω) (hK₀_orth ω) (V ω) hh, ← hRHS]

/-- Measurability of `updatedProj (P₀ ω) (V ω) * J ω` along `m ⊔ comap (J * V)`. -/
theorem goeProj_updatedProj_mul_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {N : ℕ} {p : Type*} [Fintype p] {P₀ K₀ J : Ω → Matrix (Fin N) (Fin N) ℝ}
    {V : Ω → Matrix (Fin N) p ℝ} (hP₀_meas : Measurable[m] P₀)
    (hP₀_symm : ∀ ω, (P₀ ω).IsSymm) (hK₀_meas : Measurable[m] K₀)
    (hK₀_symm : ∀ ω, (K₀ ω).IsSymm) (hV_meas : Measurable[m] V)
    (hJ_symm : ∀ ω, (J ω).IsSymm) (hPJ : ∀ ω, P₀ ω * J ω = P₀ ω * K₀ ω) :
    Measurable[m ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V ω) inferInstance]
      (fun ω ↦ updatedProj (P₀ ω) (V ω) * J ω) := by
  let m₁ : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V ω) inferInstance
  have hP₀₁ : Measurable[m₁] P₀ := hP₀_meas.mono (le_sup_left : m ≤ m₁) le_rfl
  have hK₀₁ : Measurable[m₁] K₀ := hK₀_meas.mono (le_sup_left : m ≤ m₁) le_rfl
  have hV₁ : Measurable[m₁] V := hV_meas.mono (le_sup_left : m ≤ m₁) le_rfl
  have hJV₁ : Measurable[m₁] (fun ω ↦ J ω * V ω) :=
    (measurable_iff_comap_le.mpr le_rfl).mono (le_sup_right : _ ≤ m₁) le_rfl
  have hU := measurable_mat_mul (mΩ := m₁) (measurable_mat_one_sub hP₀₁) hV₁
  have heq : (fun ω ↦ updatedProj (P₀ ω) (V ω) * J ω) = fun ω ↦
      P₀ ω * K₀ ω + ((1 - P₀ ω) * V ω) * (((1 - P₀ ω) * V ω)ᵀ * ((1 - P₀ ω) * V ω)).pinv *
        (J ω * V ω - K₀ ω * P₀ ω * V ω)ᵀ := by
    funext ω; exact updatedProj_mul_eq_of_proj_eq (hP₀_symm ω) (hK₀_symm ω) (hJ_symm ω) (hPJ ω)
      (V ω)
  rw [heq]
  exact measurable_mat_add (mΩ := m₁) (measurable_mat_mul (mΩ := m₁) hP₀₁ hK₀₁)
    (measurable_mat_mul (mΩ := m₁) (measurable_mat_mul (mΩ := m₁) hU
      (measurable_pinv_real.comp (measurable_mat_mul (mΩ := m₁)
        (measurable_mat_transpose (mΩ := m₁) hU) hU)))
      (measurable_mat_transpose (mΩ := m₁) (measurable_mat_sub (mΩ := m₁) hJV₁
        (measurable_mat_mul (mΩ := m₁) (measurable_mat_mul (mΩ := m₁) hK₀₁ hP₀₁) hV₁))))

/-- Measurability of `(1 - updatedProj (P₀ ω) (V ω)) * J ω * updatedProj (P₀ ω) (V ω)` along
`m ⊔ comap (J * V)`. -/
theorem goeProj_offDiag_mul_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {N : ℕ} {p : Type*} [Fintype p] {P₀ K₀ J : Ω → Matrix (Fin N) (Fin N) ℝ}
    {V : Ω → Matrix (Fin N) p ℝ} (hP₀_meas : Measurable[m] P₀)
    (hP₀_symm : ∀ ω, (P₀ ω).IsSymm) (hK₀_meas : Measurable[m] K₀)
    (hK₀_symm : ∀ ω, (K₀ ω).IsSymm) (hV_meas : Measurable[m] V)
    (hJ_symm : ∀ ω, (J ω).IsSymm) (hPJ : ∀ ω, P₀ ω * J ω = P₀ ω * K₀ ω) :
    Measurable[m ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V ω) inferInstance]
      (fun ω ↦ (1 - updatedProj (P₀ ω) (V ω)) * J ω * updatedProj (P₀ ω) (V ω)) := by
  let m₁ : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V ω) inferInstance
  have hP₁ : Measurable[m₁] (fun ω ↦ updatedProj (P₀ ω) (V ω)) :=
    measurable_updatedProj_of (hP₀_meas.mono (le_sup_left : m ≤ m₁) le_rfl)
      (hV_meas.mono (le_sup_left : m ≤ m₁) le_rfl)
  have hP₁J := goeProj_updatedProj_mul_measurable hP₀_meas hP₀_symm hK₀_meas hK₀_symm hV_meas
    hJ_symm hPJ
  have heq : (fun ω ↦ (1 - updatedProj (P₀ ω) (V ω)) * J ω * updatedProj (P₀ ω) (V ω)) =
      fun ω ↦ (1 - updatedProj (P₀ ω) (V ω)) * (updatedProj (P₀ ω) (V ω) * J ω)ᵀ := by
    funext ω; exact goe_cond_proj_off_diag_eq (hJ_symm ω) (isSymm_updatedProj (hP₀_symm ω) (V ω))
  rw [heq]
  exact measurable_mat_mul (mΩ := m₁) (measurable_mat_one_sub hP₁)
    (measurable_mat_transpose (mΩ := m₁) hP₁J)

/-- Fresh-matrix replacement: if `W ~ GOE(N)` is independent of `m`, then
`K₀ + (1 - P₀) * ((1 / √N) • W) * (1 - P₀)` has conditional law `goeProjKernel N (P₀ ω) (K₀ ω)`. -/
theorem goe_proj_cond_law_of_indep {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {N : ℕ} (hm : m ≤ mΩ)
    {P₀ K₀ W : Ω → Matrix (Fin N) (Fin N) ℝ} (hP₀ : Measurable[m] P₀) (hK₀ : Measurable[m] K₀)
    (hW : HasLaw W (goeMatrixMeasure N) P)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P) :
    HasCondLawAlong m P
      (fun ω ↦ K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W ω) * (1 - P₀ ω))
      (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω)) := by
  let Φ : Ω → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun ω W' ↦ K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W') * (1 - P₀ ω)
  have hΦ : Measurable[m.prod inferInstance] (Function.uncurry Φ) :=
    @Measurable.comp (Ω × Matrix (Fin N) (Fin N) ℝ) _ _ (m.prod inferInstance) _ _ _ _
      (measurable_goeProjMap N) (((hP₀.comp (@measurable_fst Ω (Matrix (Fin N) (Fin N) ℝ) m
        inferInstance)).prodMk (hK₀.comp (@measurable_fst Ω (Matrix (Fin N) (Fin N) ℝ) m
        inferInstance))).prodMk (@measurable_snd Ω (Matrix (Fin N) (Fin N) ℝ) m inferInstance))
  simpa only [Φ, goeProjKernel_def] using HasCondLawAlong.of_indep hm hW hind hΦ

/-- Joint law equality on `(Ω, m) × Matrix (Fin N) (Fin N) ℝ` between `J` and a fresh-GOE
replacement `K₀ + (1 - P₀) * ((1 / √N) • W) * (1 - P₀)`. -/
theorem goe_proj_joint_law_eq_of_indep {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {N : ℕ} (hm : m ≤ mΩ)
    {P₀ K₀ J W : Ω → Matrix (Fin N) (Fin N) ℝ} (hP₀ : Measurable[m] P₀)
    (hK₀ : Measurable[m] K₀) (hJ : Measurable J) (hW_meas : Measurable W)
    (h_cond : HasCondLawAlong m P J (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω)))
    (hW : HasLaw W (goeMatrixMeasure N) P)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P) :
    @Measure.map Ω (Ω × Matrix (Fin N) (Fin N) ℝ) mΩ (m.prod inferInstance) (fun ω ↦ (ω, J ω)) P =
      @Measure.map Ω (Ω × Matrix (Fin N) (Fin N) ℝ) mΩ (m.prod inferInstance)
        (fun ω ↦ (ω, K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W ω) * (1 - P₀ ω))) P :=
  h_cond.map_pair_eq hm (goe_proj_cond_law_of_indep hm hP₀ hK₀ hW hind) hJ
    ((measurable_goeProjMap N).comp (((hP₀.mono hm le_rfl).prodMk (hK₀.mono hm le_rfl)).prodMk
      hW_meas))

/-- `IdentDistrib` joint law replacement with any `m`-measurable summary `Z : Ω → β`. -/
theorem goe_proj_identDistrib_of_indep {Ω β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {N : ℕ} (hm : m ≤ mΩ) {P₀ K₀ J W : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hP₀ : Measurable[m] P₀) (hK₀ : Measurable[m] K₀) (hJ : AEMeasurable J P)
    (h_cond : HasCondLawAlong m P J (fun ω ↦ goeProjKernel N (P₀ ω) (K₀ ω)))
    (hW : HasLaw W (goeMatrixMeasure N) P)
    (hind : Indep m (MeasurableSpace.comap W inferInstance) P)
    {Z : Ω → β} (hZ : Measurable[m] Z) :
    IdentDistrib (fun ω ↦ (Z ω, J ω))
      (fun ω ↦ (Z ω, K₀ ω + (1 - P₀ ω) * ((1 / Real.sqrt (N : ℝ)) • W ω) * (1 - P₀ ω))) P P :=
  h_cond.identDistrib_pair hm (goe_proj_cond_law_of_indep hm hP₀ hK₀ hW hind) hJ
    ((measurable_goeProjMap N).comp_aemeasurable (((hP₀.mono hm le_rfl).aemeasurable.prodMk
      (hK₀.mono hm le_rfl).aemeasurable).prodMk hW.aemeasurable)) hZ

/-- Concrete two-dimensional (`N = 2`, `p = 1`) witness exercising non-trivial projectors,
random `K₀`, the inductive `HasCondLawAlong` update, measurability, and fresh-GOE replacement. -/
private theorem exists_nontrivial_hasCondLawAlong_goe_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (mSub : MeasurableSpace Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P) (_ : mSub ≤ mΩ)
      (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (K₀ J W : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      P₀ ≠ 0 ∧ P₀ ≠ 1 ∧ Matrix.orthColProjMatrix ((1 - P₀) * V) ≠ 0 ∧
      HasCondLawAlong mSub P J (fun ω ↦ goeProjKernel 2 P₀ (K₀ ω)) ∧
      HasCondLawAlong (mSub ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V) inferInstance) P J
        (fun ω ↦ goeProjKernel 2 (updatedProj P₀ V) (updatedKnownPart P₀ (K₀ ω) V (J ω * V))) ∧
      Measurable[mSub ⊔ MeasurableSpace.comap (fun ω ↦ J ω * V) inferInstance]
        (fun ω ↦ updatedProj P₀ V * J ω) ∧
      @Measure.map Ω (Ω × Matrix (Fin 2) (Fin 2) ℝ) mΩ (mSub.prod inferInstance)
          (fun ω ↦ (ω, J ω)) P =
        @Measure.map Ω (Ω × Matrix (Fin 2) (Fin 2) ℝ) mΩ (mSub.prod inferInstance)
          (fun ω ↦ (ω, K₀ ω + (1 - P₀) * ((1 / Real.sqrt 2) • W ω) * (1 - P₀))) P := by
  let Ω := Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ
  let P : Measure Ω := (goeMatrixMeasure 2).prod (goeMatrixMeasure 2)
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let symW : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun M ↦ goeMatrixFromUpper (fun u ↦ M u.1.1 u.1.2)
  let W : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ symW ω.2
  have hsymW_meas : Measurable symW := measurable_goeMatrixFromUpper.comp
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1.2).comp (measurable_pi_apply u.1.1))
  have hW_meas : Measurable W := hsymW_meas.comp measurable_snd
  have hW_ae : W =ᵐ[P] Prod.snd := measurePreserving_snd.quasiMeasurePreserving.ae
    ((isGOEMatrix_id_goeMatrixMeasure 2).ae_isHermitian.mono fun M hM ↦
      goeMatrixFromUpper_eq_self hM)
  have hW_law : HasLaw W (goeMatrixMeasure 2) P := measurePreserving_snd.hasLaw.congr hW_ae
  let mSub : MeasurableSpace Ω := MeasurableSpace.comap Prod.fst Matrix.instMeasurableSpace
  let mΩ : MeasurableSpace Ω := Prod.instMeasurableSpace
  have hm : mSub ≤ mΩ :=
    (@measurable_fst (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
      Matrix.instMeasurableSpace Matrix.instMeasurableSpace).comap_le
  let K₀ : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ (ω.1 0 0) • P₀
  let J : Ω → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ K₀ ω + (1 - P₀) * ((1 / Real.sqrt 2) • W ω) * (1 - P₀)
  have hP₀_ne0 : P₀ ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [P₀] at this
  have hP₀_ne1 : P₀ ≠ 1 := fun h ↦ by have := congrFun (congrFun h 1) 1; norm_num [P₀] at this
  have hP₀_symm : P₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [P₀]
  have hP₀_idem : P₀ * P₀ = P₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_ne0 : Matrix.orthColProjMatrix ((1 - P₀) * V) ≠ 0 := by
    intro h0; have hmul := Matrix.orthColProjMatrix_mul_self_right ((1 - P₀) * V)
    rw [h0, Matrix.zero_mul] at hmul
    have h10 := congrFun (congrFun hmul 1) 0
    simp [P₀, V, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have hK₀_meas : Measurable[mSub] K₀ :=
    (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
      (measurable_iff_comap_le.mpr le_rfl : Measurable[mSub] Prod.fst)).smul measurable_const
  have hK₀_symm : ∀ ω, (K₀ ω).IsSymm := fun ω ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hP₀_symm.eq]
  have hK₀_orth : ∀ ω, (1 - P₀) * K₀ ω * (1 - P₀) = 0 := fun ω ↦ by
    have h10 : (1 - P₀) * P₀ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP₀_idem, sub_self]
    simp [K₀, h10]
  have hind_fst_snd : Indep mSub (MeasurableSpace.comap Prod.snd inferInstance) P := by
    rw [Indep_iff]; rintro _ _ ⟨s, _, rfl⟩ ⟨t, _, rfl⟩
    change P (s ×ˢ t) = P (Prod.fst ⁻¹' s) * P (Prod.snd ⁻¹' t)
    rw [Measure.prod_prod, ← Set.prod_univ, Measure.prod_prod, ← Set.univ_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hW_le : MeasurableSpace.comap W inferInstance ≤
    MeasurableSpace.comap Prod.snd inferInstance := by
    rw [show W = symW ∘ Prod.snd from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hsymW_meas.comap_le
  have hind_W : Indep mSub (MeasurableSpace.comap W inferInstance) P :=
    indep_of_indep_of_le_right hind_fst_snd hW_le
  have hJ_meas : Measurable J := (measurable_goeProjMap 2).comp
    ((measurable_const.prodMk (hK₀_meas.mono hm le_rfl)).prodMk hW_meas)
  have hJ_symm : ∀ ω, (J ω).IsSymm := fun ω ↦ by
    have hWsym : (W ω).IsSymm := by
      rw [Matrix.IsSymm]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_goeMatrixFromUpper _).eq
    have h1P₀ : (1 - P₀).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hP₀_symm.eq]
    dsimp only [J]
    rw [Matrix.IsSymm, Matrix.transpose_add, (hK₀_symm ω).eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_smul, hWsym.eq, h1P₀.eq]
    simp only [Matrix.mul_assoc]
  have hPJ : ∀ ω, P₀ * J ω = P₀ * K₀ ω := fun ω ↦ by
    have hP01 : P₀ * (1 - P₀) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₀_idem, sub_self]
    simp only [J, Matrix.mul_add, ← Matrix.mul_assoc, hP01, Matrix.zero_mul, add_zero]
  have hcond0 := goe_proj_cond_law_of_indep (P₀ := fun _ ↦ P₀) hm measurable_const
    hK₀_meas hW_law hind_W
  exact ⟨Ω, mΩ, mSub, P, inferInstance, hm, P₀, V, K₀, J, W, hP₀_ne0, hP₀_ne1, hQ_ne0,
    hcond0, hcond0.goeProjKernel_update hm measurable_const (fun _ ↦ hP₀_symm) (fun _ ↦ hP₀_idem)
      hK₀_meas hK₀_symm hK₀_orth measurable_const hJ_meas,
    goeProj_updatedProj_mul_measurable measurable_const (fun _ ↦ hP₀_symm) hK₀_meas hK₀_symm
      measurable_const hJ_symm hPJ,
    goe_proj_joint_law_eq_of_indep hm measurable_const hK₀_meas hJ_meas hW_meas
      hcond0 hW_law hind_W⟩

end BlockGoeConditioning

end PaperLib.ProbabilityTheory
