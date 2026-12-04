module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Independence.Conditional

/-!
# Model-X Knockoffs, Antisymmetric Statistics, and Conditional Rademacher Exchangeability

Reusable multiple testing infrastructure for Model-X knockoffs (Candès--Fan--Janson--Lv 2018) and
the Knockoff+ threshold filter (Barber--Candès 2015):

1. **Coordinate-pair swaps and Model-X knockoffs**: `Statistics.swapCoordPair`,
   `Statistics.IsModelXKnockoff`, and `Statistics.map_swapCoordPair_prod_eq_of_isModelXKnockoff`.
2. **Antisymmetric knockoff statistics and Knockoff+ selection**: `Statistics.IsKnockoffStat`,
   `Statistics.knockoffPositiveMags`, `Statistics.knockoffRatio`, `Statistics.knockoffThreshold`,
   `Statistics.knockoffSelection`, `Statistics.mem_knockoffSelection_iff_exists`,
   `Statistics.measurable_knockoffRatio`, and `Statistics.measurable_knockoffSelection`.
3. **Null sign-flip invariance and conditional Rademacher exchangeability**:
   `Statistics.flipSignSubset`, `Statistics.IsNullSignFlipInvariant`,
   `Statistics.isNullSignFlipInvariant_of_isModelXKnockoff`,
   `Statistics.exists_rademacher_coupling_of_isNullSignFlipInvariant`,
   `Statistics.condDistrib_sign_eq_of_isNullSignFlipInvariant`,
   `Statistics.condDistrib_coord_sign_eq_of_isNullSignFlipInvariant`, and
   `Statistics.isNullSignFlipInvariant_of_rademacher_coupling`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal ProbabilityTheory

namespace Statistics

universe u v

/-! ### Coordinate-pair swaps and Model-X knockoffs -/

section ModelXKnockoffs

/-- Swaps the coordinates in `s : Finset ι` between two vectors `x, xTilde : ι → α`, leaving all
coordinates outside `s` unchanged. -/
def swapCoordPair {ι α : Type*} [DecidableEq ι] (s : Finset ι) (x xTilde : ι → α) :
    (ι → α) × (ι → α) :=
  (fun j ↦ if j ∈ s then xTilde j else x j, fun j ↦ if j ∈ s then x j else xTilde j)

/-- Definitional equality for `swapCoordPair`. -/
theorem swapCoordPair_def {ι α : Type*} [DecidableEq ι] (s : Finset ι) (x xTilde : ι → α) :
    swapCoordPair s x xTilde =
      (fun j ↦ if j ∈ s then xTilde j else x j, fun j ↦ if j ∈ s then x j else xTilde j) := by
  rfl

/-- First coordinate evaluation of `swapCoordPair`. -/
@[simp, grind =]
theorem swapCoordPair_fst_apply {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (x xTilde : ι → α) (j : ι) :
    (swapCoordPair s x xTilde).1 j = if j ∈ s then xTilde j else x j := by rfl

/-- Second coordinate evaluation of `swapCoordPair`. -/
@[simp, grind =]
theorem swapCoordPair_snd_apply {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (x xTilde : ι → α) (j : ι) :
    (swapCoordPair s x xTilde).2 j = if j ∈ s then x j else xTilde j := by rfl

/-- Swapping on the empty subset returns the original pair `(x, xTilde)`. -/
@[simp]
theorem swapCoordPair_empty {ι α : Type*} [DecidableEq ι] (x xTilde : ι → α) :
    swapCoordPair ∅ x xTilde = (x, xTilde) := by ext j <;> simp

/-- Swapping identical vectors returns `(x, x)`. -/
@[simp]
theorem swapCoordPair_self {ι α : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → α) :
    swapCoordPair s x x = (x, x) := by ext j <;> simp

/-- Applying `swapCoordPair s` twice restores `(x, xTilde)`. -/
@[simp]
theorem swapCoordPair_swap {ι α : Type*} [DecidableEq ι] (s : Finset ι) (x xTilde : ι → α) :
    swapCoordPair s (swapCoordPair s x xTilde).1 (swapCoordPair s x xTilde).2 = (x, xTilde) := by
  ext j <;> by_cases hj : j ∈ s <;> simp [hj]

/-- `swapCoordPair` is independent of the `DecidableEq ι` instance. -/
theorem swapCoordPair_congr_decidableEq {ι α : Type*} (d₁ d₂ : DecidableEq ι)
    (s : Finset ι) (x xTilde : ι → α) :
    @swapCoordPair ι α d₁ s x xTilde = @swapCoordPair ι α d₂ s x xTilde := by
  rw [Subsingleton.elim d₁ d₂]

/-- Swapping a subset `s` of coordinates is measurable on `(ι → α) × (ι → α)`. -/
@[fun_prop]
theorem measurable_swapCoordPair {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (s : Finset ι) :
    Measurable fun p : (ι → α) × (ι → α) ↦ swapCoordPair s p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun j ↦ ?_) (Measurable.of_eval fun j ↦ ?_)
  · by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte]
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact (measurable_pi_apply j).comp measurable_fst
  · by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte]
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd

/-- A random vector `XTilde : Ω → ι → α` is a Model-X knockoff for `X : Ω → ι → α` with respect
to response `Y : Ω → β` under `μ` if `(X, XTilde)` is invariant in distribution under swapping any
finite coordinate subset `s` and `XTilde` is conditionally independent of `Y` given `X`. -/
def IsModelXKnockoff {Ω ι α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (X XTilde : Ω → ι → α) (Y : Ω → β) (hX : Measurable X)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  (∀ s : Finset ι,
    Measure.map (fun ω ↦ let _ := Classical.decEq ι; swapCoordPair s (X ω) (XTilde ω)) μ =
      Measure.map (fun ω ↦ (X ω, XTilde ω)) μ) ∧
  (XTilde ⟂ᵢ[X, hX; μ] Y)

/-- Definitional equality for `IsModelXKnockoff`. -/
theorem isModelXKnockoff_def {Ω ι α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (X XTilde : Ω → ι → α) (Y : Ω → β) (hX : Measurable X)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsModelXKnockoff X XTilde Y hX μ =
      ((∀ s : Finset ι,
        Measure.map (fun ω ↦ let _ := Classical.decEq ι; swapCoordPair s (X ω) (XTilde ω)) μ =
          Measure.map (fun ω ↦ (X ω, XTilde ω)) μ) ∧
      (XTilde ⟂ᵢ[X, hX; μ] Y)) := by rfl

/-- Pairwise coordinate-swap invariance extracted from `IsModelXKnockoff`. -/
theorem IsModelXKnockoff.map_swapCoordPair {Ω ι α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [DecidableEq ι]
    {X XTilde : Ω → ι → α} {Y : Ω → β} {hX : Measurable X} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsModelXKnockoff X XTilde Y hX μ) (s : Finset ι) :
    Measure.map (fun ω ↦ swapCoordPair s (X ω) (XTilde ω)) μ =
      Measure.map (fun ω ↦ (X ω, XTilde ω)) μ := by
  simpa [swapCoordPair_congr_decidableEq (inferInstance : DecidableEq ι) (Classical.decEq ι)]
    using h.1 s

/-- Conditional independence of `XTilde` and `Y` given `X` extracted from `IsModelXKnockoff`. -/
theorem IsModelXKnockoff.condIndepFun {Ω ι α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {X XTilde : Ω → ι → α} {Y : Ω → β} {hX : Measurable X} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsModelXKnockoff X XTilde Y hX μ) :
    XTilde ⟂ᵢ[X, hX; μ] Y :=
  h.2

private theorem single_swapCoordPair_prod_eq_of_isModelXKnockoff
    {Ω ι α β : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {X XTilde : Ω → ι → α} {Y : Ω → β}
    (hX : Measurable X) (hXTilde : Measurable XTilde) (hY : Measurable Y)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (h_mk : IsModelXKnockoff X XTilde Y hX μ) (j : ι)
    (hj : (fun ω ↦ X ω j) ⟂ᵢ[(fun ω (k : {k : ι // k ≠ j}) ↦ X ω k.1),
      Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX; μ] Y) :
    Measure.map (fun ω ↦ (swapCoordPair {j} (X ω) (XTilde ω), Y ω)) μ =
      Measure.map (fun ω ↦ ((X ω, XTilde ω), Y ω)) μ := by
  let Z : Ω → (ι → α) × (ι → α) := fun ω ↦ (X ω, XTilde ω)
  have hZ : Measurable Z := hX.prodMk hXTilde
  let Xneg : Ω → {k : ι // k ≠ j} → α := fun ω k ↦ X ω k.1
  have hXneg : Measurable Xneg := Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX
  let Xj : Ω → α := fun ω ↦ X ω j
  have hXj : Measurable Xj := (measurable_pi_apply j).comp hX
  have hmZ_eq : MeasurableSpace.comap Z inferInstance =
      MeasurableSpace.comap XTilde inferInstance ⊔ MeasurableSpace.comap X inferInstance :=
    le_antisymm (measurable_iff_comap_le.mp
        ((Measurable.of_comap_le le_sup_right).prodMk (Measurable.of_comap_le le_sup_left)))
      (sup_le (measurable_iff_comap_le.mp (measurable_snd.comp (Measurable.of_comap_le
          (m₁ := MeasurableSpace.comap Z inferInstance) le_rfl)))
        (measurable_iff_comap_le.mp (measurable_fst.comp (Measurable.of_comap_le
          (m₁ := MeasurableSpace.comap Z inferInstance) le_rfl))))
  have hmNeg_le_X : MeasurableSpace.comap Xneg inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
    change MeasurableSpace.comap ((fun x : ι → α ↦ fun k : {k : ι // k ≠ j} ↦ x k.1) ∘ X)
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun k ↦ measurable_pi_apply k.1).comap_le
  have hmX_le_sup : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap Xj inferInstance ⊔ MeasurableSpace.comap Xneg inferInstance := by
    let recon : α × ({k : ι // k ≠ j} → α) → ι → α :=
      fun p k ↦ if hk : k = j then p.1 else p.2 ⟨k, hk⟩
    have hrecon : Measurable recon := Measurable.of_eval fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [recon] using measurable_fst
      · simp only [recon, dite_eq_right hk]; exact (measurable_pi_apply _).comp measurable_snd
    have hX_eq : X = recon ∘ (fun ω ↦ (Xj ω, Xneg ω)) := by
      ext ω k; by_cases hk : k = j <;> simp [recon, hk, Xj, Xneg]
    rw [hX_eq]
    exact measurable_iff_comap_le.mp (hrecon.comp
      ((Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le le_sup_right)))
  have hZY : Z ⟂ᵢ[Xneg, hXneg; μ] Y := by
    rw [condIndepFun_iff_condIndep]
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hZ.comap_le hXneg.comap_le
      hY.comap_le fun H hH ↦ ?_
    have hsupZ : MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap Xneg inferInstance =
        MeasurableSpace.comap XTilde inferInstance ⊔ MeasurableSpace.comap X inferInstance := by
      rw [hmZ_eq, sup_assoc, sup_of_le_left hmNeg_le_X]
    have h1 := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hXTilde.comap_le hX.comap_le hY.comap_le
      ((condIndepFun_iff_condIndep _ _ XTilde Y μ).mp h_mk.condIndepFun) hH
    have h2 := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hXj.comap_le hXneg.comap_le hY.comap_le
      ((condIndepFun_iff_condIndep _ _ Xj Y μ).mp hj) hH
    have h3 : μ[H.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[H.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Xneg inferInstance] :=
      (condExp_condExp_of_le hmX_le_sup (sup_le hXj.comap_le hXneg.comap_le)).symm.trans
        ((condExp_congr_ae h2).trans (Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable hX.comap_le
            (stronglyMeasurable_condExp.mono hmNeg_le_X) integrable_condExp)))
    exact (hsupZ ▸ h1).trans h3
  let τ : (ι → α) × (ι → α) → (ι → α) × (ι → α) := fun p ↦ swapCoordPair {j} p.1 p.2
  have hτ : Measurable τ := measurable_swapCoordPair {j}
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have h_ce_eq : μ[((τ ∘ Z) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Xneg inferInstance] =ᵐ[μ]
      μ[(Z ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Xneg inferInstance] := by
    let πneg : (ι → α) × (ι → α) → {k : ι // k ≠ j} → α := fun p k ↦ p.1 k.1
    have hπneg : Measurable πneg :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp measurable_fst
    have hπneg_τ : ∀ p, πneg (τ p) = πneg p := fun p ↦ by ext k; simp [πneg, τ, k.2]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hXneg.comap_le
      (Integrable.indicator (integrable_const 1) ((hτ.comp hZ) hA))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun C hC _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable).symm
    rcases hC with ⟨D, hD, rfl⟩
    rw [setIntegral_condExp hXneg.comap_le
      (Integrable.indicator (integrable_const 1) (hZ hA)) ⟨D, hD, rfl⟩,
      setIntegral_indicator (hZ hA), setIntegral_indicator ((hτ.comp hZ) hA),
      setIntegral_const, setIntegral_const]
    congr 1
    have hpre1 : Xneg ⁻¹' D ∩ Z ⁻¹' A = Z ⁻¹' (A ∩ πneg ⁻¹' D) := by
      ext ω; simp [πneg, Xneg, Z, and_comm]
    have hpre2 : Xneg ⁻¹' D ∩ (τ ∘ Z) ⁻¹' A = (τ ∘ Z) ⁻¹' (A ∩ πneg ⁻¹' D) := by
      ext ω; simp [πneg, hπneg_τ, Xneg, Z, and_comm]
    rw [hpre1, hpre2, Measure.real_def, Measure.real_def,
      ← Measure.map_apply hZ (hA.inter (hπneg hD)),
      ← Measure.map_apply (hτ.comp hZ) (hA.inter (hπneg hD))]
    change ((Measure.map Z μ) (A ∩ πneg ⁻¹' D)).toReal =
      ((Measure.map (fun ω ↦ swapCoordPair {j} (X ω) (XTilde ω)) μ) (A ∩ πneg ⁻¹' D)).toReal
    rw [h_mk.map_swapCoordPair {j}]
  have hint_eq : ∫ ω, μ[((τ ∘ Z) ⁻¹' A ∩ Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Xneg inferInstance] ω ∂μ =
      ∫ ω, μ[(Z ⁻¹' A ∩ Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Xneg inferInstance] ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(condIndepFun_iff_condExp_inter_preimage_eq_mul (hτ.comp hZ) hY).mp
      (hZY.comp hτ measurable_id) A B hA hB,
      (condIndepFun_iff_condExp_inter_preimage_eq_mul hZ hY).mp hZY A B hA hB, h_ce_eq] with
      ω h1 h2 h3
    rw [h1, h2, h3]
  rw [integral_condExp hXneg.comap_le, integral_condExp hXneg.comap_le,
    integral_indicator ((hτ.comp hZ hA).inter (hY hB)),
    integral_indicator ((hZ hA).inter (hY hB)), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, Measure.real_def, Measure.real_def] at hint_eq
  change (Measure.map (fun ω ↦ ((τ ∘ Z) ω, Y ω)) μ) (A ×ˢ B) =
    (Measure.map (fun ω ↦ (Z ω, Y ω)) μ) (A ×ˢ B)
  rw [Measure.map_apply ((hτ.comp hZ).prodMk hY) (hA.prod hB),
    Measure.map_apply (hZ.prodMk hY) (hA.prod hB)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp hint_eq

/-- **Model-X knockoffs joint null-swap invariance**: if `XTilde` is a Model-X knockoff for `X`
with respect to `Y` and `X j` is conditionally independent of `Y` given `X_{-j}` for every
`j ∈ I₀`, then swapping any subset `s ⊆ I₀` of coordinates between `X` and `XTilde` preserves the
joint distribution of `((X, XTilde), Y)`. -/
theorem map_swapCoordPair_prod_eq_of_isModelXKnockoff
    {Ω ι α β : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {X XTilde : Ω → ι → α} {Y : Ω → β}
    (hX : Measurable X) (hXTilde : Measurable XTilde) (hY : Measurable Y)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (h_mk : IsModelXKnockoff X XTilde Y hX μ)
    (I₀ : Finset ι)
    (h_null : ∀ j ∈ I₀,
      (fun ω ↦ X ω j) ⟂ᵢ[(fun ω (k : {k : ι // k ≠ j}) ↦ X ω k.1),
        Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX; μ] Y) :
    ∀ s : Finset ι, s ⊆ I₀ →
      Measure.map (fun ω ↦ (swapCoordPair s (X ω) (XTilde ω), Y ω)) μ =
        Measure.map (fun ω ↦ ((X ω, XTilde ω), Y ω)) μ := by
  intro s hs
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj_notMem ih =>
    let Φ : ((ι → α) × (ι → α)) × β → ((ι → α) × (ι → α)) × β :=
      fun p ↦ (swapCoordPair {j} p.1.1 p.1.2, p.2)
    have hΦ : Measurable Φ :=
      (measurable_swapCoordPair {j}).comp measurable_fst |>.prodMk measurable_snd
    have hcomp : (fun ω ↦ (swapCoordPair (insert j s) (X ω) (XTilde ω), Y ω)) =
        Φ ∘ (fun ω ↦ (swapCoordPair s (X ω) (XTilde ω), Y ω)) := by
      funext ω
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl <;>
        by_cases hkj : k = j <;> simp [Φ, hkj, hj_notMem]
    have hms : Measurable fun ω ↦ (swapCoordPair s (X ω) (XTilde ω), Y ω) :=
      ((measurable_swapCoordPair s).comp (hX.prodMk hXTilde)).prodMk hY
    change Measure.map (fun ω ↦ (swapCoordPair (insert j s) (X ω) (XTilde ω), Y ω)) μ = _
    rw [hcomp, ← Measure.map_map hΦ hms, ih ((Finset.subset_insert j s).trans hs),
      Measure.map_map hΦ ((hX.prodMk hXTilde).prodMk hY)]
    exact single_swapCoordPair_prod_eq_of_isModelXKnockoff hX hXTilde hY μ h_mk j
      (h_null j (hs (Finset.mem_insert_self j s)))

end ModelXKnockoffs

/-! ### Knockoff statistics and Knockoff+ threshold selection -/

section KnockoffSelection

/-- A statistic `w : (ι → α) × (ι → α) → β → ι → ℝ` satisfies knockoff flip-sign
antisymmetry if swapping coordinate `j` between `x` and `xTilde` negates `w (x, xTilde) y j`
while leaving coordinates outside the swapped subset unchanged. -/
def IsKnockoffStat {ι α β : Type*} (w : (ι → α) × (ι → α) → β → ι → ℝ) : Prop :=
  ∀ (s : Finset ι) (x xTilde : ι → α) (y : β) (j : ι),
    let _ := Classical.decEq ι
    w (swapCoordPair s x xTilde) y j = if j ∈ s then -w (x, xTilde) y j else w (x, xTilde) y j

/-- Definitional equality for `IsKnockoffStat`. -/
theorem isKnockoffStat_def {ι α β : Type*} (w : (ι → α) × (ι → α) → β → ι → ℝ) :
    IsKnockoffStat w =
      (∀ (s : Finset ι) (x xTilde : ι → α) (y : β) (j : ι),
        let _ := Classical.decEq ι
        w (swapCoordPair s x xTilde) y j =
          if j ∈ s then -w (x, xTilde) y j else w (x, xTilde) y j) := by rfl

/-- Coordinate evaluation of a knockoff statistic under `swapCoordPair`. -/
theorem IsKnockoffStat.apply {ι α β : Type*} [DecidableEq ι]
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw : IsKnockoffStat w)
    (s : Finset ι) (x xTilde : ι → α) (y : β) (j : ι) :
    w (swapCoordPair s x xTilde) y j = if j ∈ s then -w (x, xTilde) y j else w (x, xTilde) y j := by
  have h := hw s x xTilde y j
  dsimp only at h
  rwa [swapCoordPair_congr_decidableEq (Classical.decEq ι) (inferInstance : DecidableEq ι),
    Subsingleton.elim (@Finset.decidableMem ι (Classical.decEq ι) j s)
      (@Finset.decidableMem ι (inferInstance : DecidableEq ι) j s)] at h

/-- Swapping coordinates preserves absolute values of a knockoff statistic. -/
theorem IsKnockoffStat.abs_apply {ι α β : Type*} [DecidableEq ι]
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw : IsKnockoffStat w)
    (s : Finset ι) (x xTilde : ι → α) (y : β) (j : ι) :
    |w (swapCoordPair s x xTilde) y j| = |w (x, xTilde) y j| := by
  rw [hw.apply]; split_ifs <;> simp

/-- Evaluating a knockoff statistic on identical feature-knockoff vectors gives zero. -/
theorem IsKnockoffStat.apply_self {ι α β : Type*}
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw : IsKnockoffStat w)
    (x : ι → α) (y : β) (j : ι) :
    w (x, x) y j = 0 := by
  classical
  have h := hw.apply {j} x x y j
  simp only [swapCoordPair_self, Finset.mem_singleton, ↓reduceIte] at h
  linarith

/-- Any coordinatewise antisymmetric difference `f (x j) y - f (xTilde j) y` is a valid knockoff
statistic. -/
theorem isKnockoffStat_sub {ι α β : Type*} (f : α → β → ℝ) :
    IsKnockoffStat fun (p : (ι → α) × (ι → α)) (y : β) (j : ι) ↦ f (p.1 j) y - f (p.2 j) y := by
  intro s x xTilde y j
  let _ := Classical.decEq ι
  by_cases hj : j ∈ s <;> simp [hj]

/-- The finite set of strictly positive magnitudes `{|W j| : j ∈ ι, 0 < |W j|}`. -/
def knockoffPositiveMags {ι : Type*} [Fintype ι] (W : ι → ℝ) : Finset ℝ :=
  (Finset.univ.image fun j ↦ |W j|).filter (0 < ·)

/-- Definitional equality for `knockoffPositiveMags`. -/
theorem knockoffPositiveMags_def {ι : Type*} [Fintype ι] (W : ι → ℝ) :
    knockoffPositiveMags W = (Finset.univ.image fun j ↦ |W j|).filter (0 < ·) := by rfl

/-- Membership characterization for `knockoffPositiveMags`. -/
@[simp, grind =]
theorem mem_knockoffPositiveMags_iff {ι : Type*} [Fintype ι] (W : ι → ℝ) (t : ℝ) :
    t ∈ knockoffPositiveMags W ↔ 0 < t ∧ ∃ j : ι, |W j| = t := by
  simp only [knockoffPositiveMags_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨⟨j, hj⟩, ht⟩ ↦ ⟨ht, j, hj⟩, fun ⟨ht, j, hj⟩ ↦ ⟨⟨j, hj⟩, ht⟩⟩

/-- Every element of `knockoffPositiveMags W` is strictly positive. -/
theorem pos_of_mem_knockoffPositiveMags {ι : Type*} [Fintype ι] {W : ι → ℝ} {t : ℝ}
    (ht : t ∈ knockoffPositiveMags W) : 0 < t :=
  ((mem_knockoffPositiveMags_iff W t).mp ht).1

/-- The Knockoff+ empirical false-discovery ratio `(1 + #{j | W j ≤ -t}) / max #{j | t ≤ W j} 1`
at threshold `t : ℝ`. -/
noncomputable def knockoffRatio {ι : Type*} [Fintype ι] (W : ι → ℝ) (t : ℝ) : ℝ :=
  (1 + (#(Finset.univ.filter fun j ↦ W j ≤ -t) : ℝ)) /
    max (#(Finset.univ.filter fun j ↦ t ≤ W j) : ℝ) 1

/-- Definitional equality for `knockoffRatio`. -/
theorem knockoffRatio_def {ι : Type*} [Fintype ι] (W : ι → ℝ) (t : ℝ) :
    knockoffRatio W t =
      (1 + (#(Finset.univ.filter fun j ↦ W j ≤ -t) : ℝ)) /
        max (#(Finset.univ.filter fun j ↦ t ≤ W j) : ℝ) 1 := by rfl

/-- The Knockoff+ ratio is always nonnegative. -/
theorem knockoffRatio_nonneg {ι : Type*} [Fintype ι] (W : ι → ℝ) (t : ℝ) :
    0 ≤ knockoffRatio W t := by
  rw [knockoffRatio_def]; positivity

/-- Measurability of `ω ↦ knockoffRatio (W ω) (T ω)` for measurable `W` and `T`. -/
@[fun_prop]
theorem measurable_knockoffRatio {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {W : Ω → ι → ℝ} (hW : Measurable W) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ knockoffRatio (W ω) (T ω) := by
  have hWi : ∀ j : ι, Measurable fun ω ↦ W ω j := fun j ↦ (measurable_pi_apply j).comp hW
  have h_eq : (fun ω ↦ knockoffRatio (W ω) (T ω)) = fun ω ↦
      (1 + ∑ j : ι, if W ω j ≤ -T ω then (1 : ℝ) else 0) /
        max (∑ j : ι, if T ω ≤ W ω j then (1 : ℝ) else 0) 1 := by
    ext ω; rw [knockoffRatio_def, Finset.card_filter, Finset.card_filter]; push_cast; rfl
  rw [h_eq]
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le (hWi j) hT.neg) measurable_const measurable_const)).div
    ((Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le hT (hWi j)) measurable_const measurable_const).max
      measurable_const)

/-- The Knockoff+ threshold `T ∈ WithTop ℝ`: the minimum positive magnitude in
`knockoffPositiveMags W` achieving `knockoffRatio W t ≤ q`, or `⊤` if no such magnitude exists. -/
noncomputable def knockoffThreshold {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) : WithTop ℝ :=
  ((knockoffPositiveMags W).filter fun t ↦ knockoffRatio W t ≤ q).min

/-- Definitional equality for `knockoffThreshold`. -/
theorem knockoffThreshold_def {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) :
    knockoffThreshold q W =
      ((knockoffPositiveMags W).filter fun t ↦ knockoffRatio W t ≤ q).min := by rfl

/-- The Knockoff+ threshold is strictly positive in `WithTop ℝ`. -/
theorem knockoffThreshold_pos {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) :
    (0 : WithTop ℝ) < knockoffThreshold q W := by
  rw [knockoffThreshold_def]
  set S := (knockoffPositiveMags W).filter fun t ↦ knockoffRatio W t ≤ q
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · obtain ⟨t, ht⟩ := Finset.min_of_nonempty hS
    rw [ht]
    exact WithTop.coe_lt_coe.mpr (pos_of_mem_knockoffPositiveMags (Finset.mem_filter.mp
      (Finset.mem_of_min ht)).1)

/-- Whenever `knockoffThreshold q W` is finite (`= (t : WithTop ℝ)`), `t` achieves
`knockoffRatio W t ≤ q`. -/
theorem knockoffRatio_le_of_knockoffThreshold_eq_coe {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ)
    {t : ℝ} (ht : knockoffThreshold q W = (t : WithTop ℝ)) :
    knockoffRatio W t ≤ q :=
  (Finset.mem_filter.mp (Finset.mem_of_min ht)).2

/-- Any positive magnitude `t ∈ knockoffPositiveMags W` with `knockoffRatio W t ≤ q` is an upper
bound for `knockoffThreshold q W`. -/
theorem knockoffThreshold_le_of_le {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) {t : ℝ}
    (ht_mag : t ∈ knockoffPositiveMags W) (ht_ratio : knockoffRatio W t ≤ q) :
    knockoffThreshold q W ≤ (t : WithTop ℝ) :=
  Finset.min_le (Finset.mem_filter.mpr ⟨ht_mag, ht_ratio⟩)

/-- The Knockoff+ selected feature set `{j : ι | knockoffThreshold q W ≤ (W j : WithTop ℝ)}`. -/
noncomputable def knockoffSelection {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun j ↦ knockoffThreshold q W ≤ (W j : WithTop ℝ)

/-- Definitional equality for `knockoffSelection`. -/
theorem knockoffSelection_def {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) :
    knockoffSelection q W =
      Finset.univ.filter fun j ↦ knockoffThreshold q W ≤ (W j : WithTop ℝ) := by rfl

/-- Membership characterization for `knockoffSelection`. -/
@[simp, grind =]
theorem mem_knockoffSelection_iff {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ) (j : ι) :
    j ∈ knockoffSelection q W ↔ knockoffThreshold q W ≤ (W j : WithTop ℝ) := by
  simp [knockoffSelection_def]

/-- Every selected feature has strictly positive knockoff statistic `0 < W j`. -/
theorem pos_of_mem_knockoffSelection {ι : Type*} [Fintype ι] {q : ℝ} {W : ι → ℝ} {j : ι}
    (hj : j ∈ knockoffSelection q W) : 0 < W j :=
  WithTop.coe_lt_coe.mp ((knockoffThreshold_pos q W).trans_le
    ((mem_knockoffSelection_iff q W j).mp hj))

/-- When `knockoffThreshold q W = ⊤`, the selected set is empty. -/
@[simp]
theorem knockoffSelection_empty_of_eq_top {ι : Type*} [Fintype ι] {q : ℝ} {W : ι → ℝ}
    (hT : knockoffThreshold q W = ⊤) : knockoffSelection q W = ∅ := by
  ext j; simp [hT]

/-- Explicit threshold-witness characterization of membership in `knockoffSelection`. -/
theorem mem_knockoffSelection_iff_exists {ι : Type*} [Fintype ι] (q : ℝ) (W : ι → ℝ)
    (j : ι) :
    j ∈ knockoffSelection q W ↔
      ∃ k : ι, 0 < |W k| ∧ knockoffRatio W |W k| ≤ q ∧ |W k| ≤ W j := by
  rw [mem_knockoffSelection_iff]
  constructor
  · intro hle
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
      (fun h : knockoffThreshold q W = ⊤ ↦ by
        rw [h, top_le_iff] at hle; exact WithTop.coe_ne_top hle)
    have ht_mem := Finset.mem_of_min ht.symm
    rw [Finset.mem_filter, mem_knockoffPositiveMags_iff] at ht_mem
    rcases ht_mem with ⟨⟨ht_pos, k, rfl⟩, hratio⟩
    exact ⟨k, ht_pos, hratio, WithTop.coe_le_coe.mp (ht ▸ hle)⟩
  · rintro ⟨k, hk_pos, hratio, hle⟩
    exact (knockoffThreshold_le_of_le q W ((mem_knockoffPositiveMags_iff W |W k|).mpr
      ⟨hk_pos, k, rfl⟩) hratio).trans (WithTop.coe_le_coe.mpr hle)

/-- The Knockoff+ selection map `ω ↦ knockoffSelection q (W ω)` is measurable whenever `W` is
measurable. -/
@[fun_prop]
theorem measurable_knockoffSelection {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (q : ℝ) {W : Ω → ι → ℝ} (hW : Measurable W) :
    Measurable fun ω ↦ knockoffSelection q (W ω) := by
  rw [measurable_finset_iff]
  intro j
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {ω | j ∈ knockoffSelection q (W ω)} =
      ⋃ k : ι, ({ω | 0 < |W ω k|} ∩ {ω | knockoffRatio (W ω) |W ω k| ≤ q} ∩
        {ω | |W ω k| ≤ W ω j}) := by
    ext ω
    simp only [mem_knockoffSelection_iff_exists, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, ⟨h1, h2⟩, h3⟩, fun ⟨k, ⟨h1, h2⟩, h3⟩ ↦ ⟨k, h1, h2, h3⟩⟩
  rw [h_eq]
  have hWi : ∀ i : ι, Measurable fun ω ↦ W ω i := fun i ↦ (measurable_pi_apply i).comp hW
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp (hWi k))).inter
      (measurableSet_le (measurable_knockoffRatio hW
        (continuous_abs.measurable.comp (hWi k))) measurable_const)).inter
      (measurableSet_le (continuous_abs.measurable.comp (hWi k)) (hWi j))

end KnockoffSelection

/-! ### Null sign-flip invariance and conditional Rademacher exchangeability -/

section SignFlipExchangeability

private lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- Flips the signs of coordinates `j ∈ s` of a vector `w : ι → ℝ`, leaving coordinates outside
`s` unchanged. -/
def flipSignSubset {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) : ι → ℝ :=
  fun j ↦ if j ∈ s then -w j else w j

/-- Definitional equality for `flipSignSubset`. -/
theorem flipSignSubset_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    flipSignSubset s w = fun j ↦ if j ∈ s then -w j else w j := by rfl

/-- Coordinate evaluation of `flipSignSubset`. -/
@[simp, grind =]
theorem flipSignSubset_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) (j : ι) :
    flipSignSubset s w j = if j ∈ s then -w j else w j := by rfl

/-- Flipping signs on the empty subset returns `w`. -/
@[simp]
theorem flipSignSubset_empty {ι : Type*} [DecidableEq ι] (w : ι → ℝ) :
    flipSignSubset ∅ w = w := by ext j; simp

/-- Flipping signs twice on the same subset `s` restores `w`. -/
@[simp]
theorem flipSignSubset_self {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    flipSignSubset s (flipSignSubset s w) = w := by ext j; by_cases hj : j ∈ s <;> simp [hj]

/-- Flipping signs preserves coordinatewise absolute values. -/
theorem abs_flipSignSubset {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) (j : ι) :
    |flipSignSubset s w j| = |w j| := by by_cases hj : j ∈ s <;> simp [hj]

/-- `flipSignSubset` is independent of the `DecidableEq ι` instance. -/
theorem flipSignSubset_congr_decidableEq {ι : Type*} (d₁ d₂ : DecidableEq ι)
    (s : Finset ι) (w : ι → ℝ) :
    @flipSignSubset ι d₁ s w = @flipSignSubset ι d₂ s w := by rw [Subsingleton.elim d₁ d₂]

/-- Flipping signs preserves `knockoffPositiveMags`. -/
@[simp]
theorem knockoffPositiveMags_flipSignSubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) :
    knockoffPositiveMags (flipSignSubset s w) = knockoffPositiveMags w := by
  ext t; simp only [mem_knockoffPositiveMags_iff, abs_flipSignSubset]

/-- Flipping signs on a subset `s` is measurable on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_flipSignSubset {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Measurable (flipSignSubset s : (ι → ℝ) → ι → ℝ) :=
  Measurable.of_eval fun j ↦ by
    by_cases hj : j ∈ s <;> simp only [flipSignSubset_apply, hj, ↓reduceIte]
    · exact (measurable_pi_apply j).neg
    · exact measurable_pi_apply j

/-- A knockoff statistic applied to `swapCoordPair s x xTilde` equals `flipSignSubset s` applied
to the original statistic vector. -/
theorem IsKnockoffStat.comp_swapCoordPair {ι α β : Type*} [DecidableEq ι]
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw : IsKnockoffStat w)
    (s : Finset ι) (x xTilde : ι → α) (y : β) :
    w (swapCoordPair s x xTilde) y = flipSignSubset s (w (x, xTilde) y) := by
  ext j; exact hw.apply s x xTilde y j

/-- A random vector `W : Ω → ι → ℝ` is invariant in distribution under null sign flips on
`I₀ : Finset ι` if flipping signs on any subset `s ⊆ I₀` preserves the pushforward law `μ.map W`.
-/
def IsNullSignFlipInvariant {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (μ : Measure Ω) : Prop :=
  ∀ s : Finset ι, s ⊆ I₀ →
    Measure.map (fun ω ↦ let _ := Classical.decEq ι; flipSignSubset s (W ω)) μ =
      Measure.map W μ

/-- Definitional equality for `IsNullSignFlipInvariant`. -/
theorem isNullSignFlipInvariant_def {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (μ : Measure Ω) :
    IsNullSignFlipInvariant I₀ W μ =
      (∀ s : Finset ι, s ⊆ I₀ →
        Measure.map (fun ω ↦ let _ := Classical.decEq ι; flipSignSubset s (W ω)) μ =
          Measure.map W μ) := by rfl

/-- Law invariance under `flipSignSubset s` extracted from `IsNullSignFlipInvariant`. -/
theorem IsNullSignFlipInvariant.map_flipSignSubset {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {I₀ : Finset ι} {W : Ω → ι → ℝ} {μ : Measure Ω}
    (h : IsNullSignFlipInvariant I₀ W μ) {s : Finset ι} (hs : s ⊆ I₀) :
    Measure.map (fun ω ↦ flipSignSubset s (W ω)) μ = Measure.map W μ := by
  simpa [flipSignSubset_congr_decidableEq (inferInstance : DecidableEq ι) (Classical.decEq ι)]
    using h s hs

/-- Equivalence characterization for `IsNullSignFlipInvariant` with an explicit `[DecidableEq ι]`
instance. -/
theorem isNullSignFlipInvariant_iff {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (μ : Measure Ω) :
    IsNullSignFlipInvariant I₀ W μ ↔
      ∀ s : Finset ι, s ⊆ I₀ →
        Measure.map (fun ω ↦ flipSignSubset s (W ω)) μ = Measure.map W μ :=
  ⟨fun h _ hs ↦ h.map_flipSignSubset hs, fun h s hs ↦ by
    simpa [flipSignSubset_congr_decidableEq (Classical.decEq ι) (inferInstance : DecidableEq ι)]
      using h s hs⟩

/-- A measurable knockoff statistic applied to a Model-X knockoff pair `(X, XTilde)` and response
`Y` satisfies `IsNullSignFlipInvariant` on any null subset `I₀`. -/
theorem isNullSignFlipInvariant_of_isModelXKnockoff
    {Ω ι α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {X XTilde : Ω → ι → α} {Y : Ω → β}
    (hX : Measurable X) (hXTilde : Measurable XTilde) (hY : Measurable Y)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (h_mk : IsModelXKnockoff X XTilde Y hX μ)
    (I₀ : Finset ι)
    (h_null : ∀ j ∈ I₀,
      (fun ω ↦ X ω j) ⟂ᵢ[(fun ω (k : {k : ι // k ≠ j}) ↦ X ω k.1),
        Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX; μ] Y)
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw_stat : IsKnockoffStat w)
    (hw_meas : Measurable fun p : ((ι → α) × (ι → α)) × β ↦ w p.1 p.2) :
    IsNullSignFlipInvariant I₀ (fun ω ↦ w (X ω, XTilde ω) (Y ω)) μ := by
  classical
  rw [isNullSignFlipInvariant_iff]
  intro s hs
  have h_eq : (fun ω ↦ flipSignSubset s (w (X ω, XTilde ω) (Y ω))) =
      (fun p : ((ι → α) × (ι → α)) × β ↦ w p.1 p.2) ∘
        (fun ω ↦ (swapCoordPair s (X ω) (XTilde ω), Y ω)) := by
    ext ω j; exact (hw_stat.apply s (X ω) (XTilde ω) (Y ω) j).symm
  have hms : Measurable fun ω ↦ (swapCoordPair s (X ω) (XTilde ω), Y ω) :=
    ((measurable_swapCoordPair s).comp (hX.prodMk hXTilde)).prodMk hY
  rw [h_eq, ← Measure.map_map hw_meas hms,
    map_swapCoordPair_prod_eq_of_isModelXKnockoff hX hXTilde hY μ h_mk I₀ h_null s hs,
    Measure.map_map hw_meas ((hX.prodMk hXTilde).prodMk hY)]
  rfl

private theorem ae_rademacherMeasure_eq_one_or_neg_one :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (by simp)

private noncomputable def signVec {ι : Type*} [DecidableEq ι] (I₀ : Finset ι)
    (s : Finset ι) : ↥I₀ → ℝ :=
  fun j ↦ if j.1 ∈ s then -1 else 1

private theorem signVec_injective_on_powerset {ι : Type*} [DecidableEq ι] (I₀ : Finset ι) :
    ∀ s₁ ∈ I₀.powerset, ∀ s₂ ∈ I₀.powerset, signVec I₀ s₁ = signVec I₀ s₂ → s₁ = s₂ := by
  intro s₁ hs₁ s₂ hs₂ h
  rw [Finset.mem_powerset] at hs₁ hs₂
  ext j
  by_cases hj : j ∈ I₀
  · have hj_eq := congr_fun h ⟨j, hj⟩
    simp only [signVec] at hj_eq
    by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂ <;> simp [h1, h2] at hj_eq ⊢
    · norm_num at hj_eq
    · norm_num at hj_eq
  · exact ⟨fun h1 ↦ (hj (hs₁ h1)).elim, fun h2 ↦ (hj (hs₂ h2)).elim⟩

private theorem mem_range_signVec_iff {ι : Type*} [DecidableEq ι] (I₀ : Finset ι)
    (e : ↥I₀ → ℝ) :
    (∃ s ∈ I₀.powerset, signVec I₀ s = e) ↔ ∀ j : ↥I₀, e j = 1 ∨ e j = -1 := by
  constructor
  · rintro ⟨s, _, rfl⟩ j
    by_cases hj : j.1 ∈ s <;> simp [signVec, hj]
  · intro he
    refine ⟨I₀.filter fun j ↦ ∃ hj : j ∈ I₀, e ⟨j, hj⟩ = -1,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext j
    simp only [signVec, Finset.mem_filter, j.2, exists_true_left, true_and]
    rcases he j with hj1 | hjneg
    · simp only [hj1]
      rw [ite_eq_right_iff]; intro h; norm_num at h
    · simp only [hjneg, ↓reduceIte]

private def absCompl {ι : Type*} (I₀ : Finset ι) (w : ι → ℝ) :
    (ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ) :=
  (fun j ↦ |w j|, fun j ↦ w j.1)

@[fun_prop]
private theorem measurable_absCompl {ι : Type*} (I₀ : Finset ι) :
    Measurable (absCompl I₀) :=
  (Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)

private theorem measure_eq_inter_of_diff_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {B S : Set α} (h_null : μ (B \ S) = 0) :
    μ B = μ (B ∩ S) := by
  classical
  have hsub : B ⊆ (B ∩ S) ∪ (B \ S) := fun x hx ↦
    if h : x ∈ S then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩
  exact le_antisymm ((measure_mono hsub).trans
    ((measure_union_le _ _).trans_eq (by rw [h_null, add_zero])))
    (measure_mono Set.inter_subset_left)

private theorem map_prod_eq_prod_pi_rademacher
    {Ω γ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (I₀ : Finset ι) (Z : Ω → γ) (hZ : Measurable Z)
    (ε : Ω → ↥I₀ → ℝ) (hε : Measurable ε)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_ae : ∀ᵐ ω ∂μ, ∀ j : ↥I₀, ε ω j = 1 ∨ ε ω j = -1)
    (h_flip : ∀ s : Finset ι, s ⊆ I₀ →
      Measure.map (fun ω ↦ (Z ω, fun j : ↥I₀ ↦
        let _ := Classical.decEq ι
        if j.1 ∈ s then -ε ω j else ε ω j)) μ =
        Measure.map (fun ω ↦ (Z ω, ε ω)) μ) :
    Measure.map (fun ω ↦ (Z ω, ε ω)) μ =
      (Measure.map Z μ).prod (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  let ν : Measure (↥I₀ → ℝ) := Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure
  let μZε : Measure (γ × (↥I₀ → ℝ)) := Measure.map (fun ω ↦ (Z ω, ε ω)) μ
  have hZε : Measurable fun ω ↦ (Z ω, ε ω) := hZ.prodMk hε
  have hν_singleton : ∀ s : Finset ι, ν {signVec I₀ s} = (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥I₀ := by
    intro s; rw [Measure.pi_singleton]
    refine Finset.prod_eq_pow_card fun j _ ↦ ?_
    by_cases hj : j.1 ∈ s <;> simp [signVec, hj]
  have h_atom : ∀ (A : Set γ), MeasurableSet A → ∀ s ∈ I₀.powerset,
      μZε (A ×ˢ {signVec I₀ s}) = μZε (A ×ˢ {signVec I₀ ∅}) := by
    intro A hA s hs
    rw [Finset.mem_powerset] at hs
    let flipS : (↥I₀ → ℝ) → (↥I₀ → ℝ) := fun e j ↦ if j.1 ∈ s then -e j else e j
    have hflipS : Measurable flipS := Measurable.of_eval fun j ↦ by
      by_cases hj : j.1 ∈ s <;> simp only [flipS, hj, ↓reduceIte]
      · exact (measurable_pi_apply j).neg
      · exact measurable_pi_apply j
    have hpre : Prod.map id flipS ⁻¹' (A ×ˢ {signVec I₀ ∅}) = A ×ˢ {signVec I₀ s} := by
      ext ⟨z, e⟩
      simp only [Set.mem_preimage, Prod.map_apply, id_eq, Set.mem_prod, Set.mem_singleton_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [funext_iff, funext_iff]
      refine forall_congr' fun j ↦ ?_
      by_cases hj : j.1 ∈ s <;> simp [flipS, signVec, hj, neg_eq_iff_eq_neg]
    have hmap : Measure.map (Prod.map id flipS) μZε = μZε :=
      (Measure.map_map (measurable_id.prodMap hflipS) hZε).trans (h_flip s hs)
    rw [← hpre, ← Measure.map_apply (measurable_id.prodMap hflipS)
      (hA.prod (measurableSet_singleton _)), hmap]
  let S_supp : Set (↥I₀ → ℝ) := ⋃ s ∈ I₀.powerset, {signVec I₀ s}
  have hS_supp_meas : MeasurableSet S_supp :=
    Finset.measurableSet_biUnion _ fun s _ ↦ measurableSet_singleton _
  have hS_supp_eq : S_supp = {e : ↥I₀ → ℝ | ∀ j : ↥I₀, e j = 1 ∨ e j = -1} := by
    ext e; simp only [S_supp, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Set.mem_ofPred_eq]
    rw [← mem_range_signVec_iff]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩⟩
  have hμZε_compl : ∀ A : Set γ, MeasurableSet A → μZε (A ×ˢ S_suppᶜ) = 0 := fun A hA ↦ by
    rw [Measure.map_apply hZε (hA.prod hS_supp_meas.compl)]
    refine measure_mono_null (fun ω hω ↦ ?_) h_ae
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, hS_supp_eq,
      Set.mem_ofPred_eq] at hω
    exact hω.2
  have hν_compl : ν S_suppᶜ = 0 := by
    rw [hS_supp_eq]
    exact ae_iff.mp (ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure)
        j).quasiMeasurePreserving.ae ae_rademacherMeasure_eq_one_or_neg_one)
  have h_atom_val : ∀ A : Set γ, MeasurableSet A → ∀ s ∈ I₀.powerset,
      μZε (A ×ˢ {signVec I₀ s}) = (Measure.map Z μ) A * ν {signVec I₀ s} := by
    intro A hA s hs
    have hpre : (fun ω ↦ (Z ω, ε ω)) ⁻¹' (A ×ˢ Set.univ) = Z ⁻¹' A := by ext ω; simp
    have hdisj : Disjoint (A ×ˢ S_supp) (A ×ˢ S_suppᶜ) :=
      Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
    have h_eq_bi : A ×ˢ S_supp = ⋃ t ∈ I₀.powerset, (A ×ˢ {signVec I₀ t}) := by
      ext ⟨z, e⟩; simp [S_supp]
    have h2 : (2 : ℝ≥0∞) ^ Fintype.card ↥I₀ * (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥I₀ = 1 := by
      rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    rw [Measure.map_apply hZ hA, ← hpre, ← Measure.map_apply hZε (hA.prod MeasurableSet.univ),
      ← Set.union_compl_self S_supp, Set.prod_union,
      measure_union hdisj (hA.prod hS_supp_meas.compl), hμZε_compl A hA, add_zero, h_eq_bi,
      measure_biUnion_finset (fun t₁ ht₁ t₂ ht₂ hne ↦ Set.disjoint_prod.mpr
        (Or.inr (Set.disjoint_singleton.mpr fun heq ↦
          hne (signVec_injective_on_powerset I₀ t₁ ht₁ t₂ ht₂ heq))))
        (fun t _ ↦ hA.prod (measurableSet_singleton _)),
      Finset.sum_congr rfl (fun t ht ↦ h_atom A hA t ht), Finset.sum_const, nsmul_eq_mul,
      Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← Fintype.card_coe I₀, h_atom A hA s hs,
      hν_singleton s, mul_comm ((2 : ℝ≥0∞) ^ Fintype.card ↥I₀), mul_assoc, h2, mul_one]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hB_split1 : μZε (A ×ˢ B) = μZε (A ×ˢ (B ∩ S_supp)) := by
    have hsub : (A ×ˢ B) \ (A ×ˢ S_supp) ⊆ A ×ˢ S_suppᶜ := by
      rintro ⟨z, e⟩ ⟨⟨hz, _⟩, hnot⟩; exact ⟨hz, fun hes ↦ hnot ⟨hz, hes⟩⟩
    exact (measure_eq_inter_of_diff_null μZε (measure_mono_null hsub (hμZε_compl A hA))).trans
      (congrArg μZε (by rw [Set.prod_inter_prod, Set.inter_self]))
  have hB_split2 : ν B = ν (B ∩ S_supp) :=
    measure_eq_inter_of_diff_null ν (measure_mono_null (fun _ h ↦ h.2) hν_compl)
  let P_B : Finset (Finset ι) := I₀.powerset.filter fun s ↦ signVec I₀ s ∈ B
  have hinj : ∀ s₁ ∈ P_B, ∀ s₂ ∈ P_B, s₁ ≠ s₂ → signVec I₀ s₁ ≠ signVec I₀ s₂ :=
    fun s₁ hs₁ s₂ hs₂ hne heq ↦ hne (signVec_injective_on_powerset I₀
      s₁ (Finset.mem_filter.mp hs₁).1 s₂ (Finset.mem_filter.mp hs₂).1 heq)
  have h_eq1 : A ×ˢ (B ∩ S_supp) = ⋃ s ∈ P_B, A ×ˢ {signVec I₀ s} := by
    ext ⟨z, e⟩; simp [P_B, S_supp]; aesop
  have h_eq2 : B ∩ S_supp = ⋃ s ∈ P_B, {signVec I₀ s} := by
    ext e; simp [P_B, S_supp]; aesop
  rw [Measure.prod_prod, hB_split1, hB_split2, h_eq1, h_eq2,
    measure_biUnion_finset (fun s₁ hs₁ s₂ hs₂ hne ↦ Set.disjoint_prod.mpr
      (Or.inr (Set.disjoint_singleton.mpr (hinj s₁ hs₁ s₂ hs₂ hne))))
      (fun _ _ ↦ hA.prod (measurableSet_singleton _)),
    measure_biUnion_finset (fun s₁ hs₁ s₂ hs₂ hne ↦
      Set.disjoint_singleton.mpr (hinj s₁ hs₁ s₂ hs₂ hne))
      (fun _ _ ↦ measurableSet_singleton _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ h_atom_val A hA s (Finset.mem_filter.mp hs).1

private def flipPiCoord {ι : Type*} [DecidableEq ι] (I₀ s : Finset ι)
    (e : ↥I₀ → ℝ) : ↥I₀ → ℝ :=
  fun j ↦ if j.1 ∈ s then -e j else e j

@[fun_prop]
private theorem measurable_flipPiCoord {ι : Type*} [DecidableEq ι] (I₀ s : Finset ι) :
    Measurable (flipPiCoord I₀ s) :=
  Measurable.of_eval fun j ↦ by
    by_cases hj : j.1 ∈ s <;> simp only [flipPiCoord, hj, ↓reduceIte]
    · exact (measurable_pi_apply j).neg
    · exact measurable_pi_apply j

private theorem map_flipPiCoord_pi {ι : Type*} [DecidableEq ι] (I₀ s : Finset ι) :
    Measure.map (flipPiCoord I₀ s)
        (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) =
      Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure := by
  let f : ↥I₀ → ℝ → ℝ := fun j x ↦ if j.1 ∈ s then -x else x
  have hf : ∀ j, Measurable (f j) := fun j ↦ by
    by_cases hj : j.1 ∈ s <;> simp only [f, hj, ↓reduceIte]
    · exact measurable_neg
    · exact measurable_id
  have h1 : ∀ j : ↥I₀, Measure.map (f j) TauCeti.Probability.rademacherMeasure =
      TauCeti.Probability.rademacherMeasure := fun j ↦ by
    by_cases hj : j.1 ∈ s <;> simp [f, hj]
  exact (Measure.pi_map_pi fun j ↦ (hf j).aemeasurable).trans (by simp_rw [h1])

private theorem map_absCompl_prod_eq_of_odd
    {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_inv : IsNullSignFlipInvariant I₀ W μ)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_odd : ∀ x y : ℝ, g (-x) (-y) = -g x y)
    (h_ae : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure)),
      ∀ j : ↥I₀, g (W p.1 j.1) (p.2 j) = 1 ∨ g (W p.1 j.1) (p.2 j) = -1) :
    Measure.map (fun p : Ω × (↥I₀ → ℝ) ↦
        (absCompl I₀ (W p.1), fun j : ↥I₀ ↦ g (W p.1 j.1) (p.2 j)))
        (μ.prod (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure)) =
      (Measure.map (absCompl I₀ ∘ W) μ).prod
        (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  let ν : Measure (↥I₀ → ℝ) := Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure
  let μ' : Measure (Ω × (↥I₀ → ℝ)) := μ.prod ν
  let Z : Ω × (↥I₀ → ℝ) → (ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ) := fun p ↦ absCompl I₀ (W p.1)
  have hZ : Measurable Z := (measurable_absCompl I₀).comp (hW.comp measurable_fst)
  let E : Ω × (↥I₀ → ℝ) → ↥I₀ → ℝ := fun p j ↦ g (W p.1 j.1) (p.2 j)
  have hE : Measurable E := Measurable.of_eval fun j ↦
    hg_meas.comp (((measurable_pi_apply j.1).comp (hW.comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hZ_law : Measure.map Z μ' = Measure.map (absCompl I₀ ∘ W) μ := by
    change Measure.map ((absCompl I₀ ∘ W) ∘ Prod.fst) μ' = _
    rw [← Measure.map_map ((measurable_absCompl I₀).comp hW) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hZ_law]
  refine map_prod_eq_prod_pi_rademacher I₀ Z hZ E hE μ' h_ae fun s hs ↦ ?_
  let G : (ι → ℝ) × (↥I₀ → ℝ) →
      ((ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ)) × (↥I₀ → ℝ) :=
    fun q ↦ (absCompl I₀ q.1, fun j ↦ g (q.1 j.1) (q.2 j))
  have hG : Measurable G := by
    refine ((measurable_absCompl I₀).comp measurable_fst).prodMk (Measurable.of_eval fun j ↦ ?_)
    have hpair : Measurable fun q : (ι → ℝ) × (↥I₀ → ℝ) ↦ (q.1 j.1, q.2 j) :=
      ((measurable_pi_apply j.1).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact hg_meas.comp hpair
  have h_law_Weta :
      Measure.map (fun p : Ω × (↥I₀ → ℝ) ↦ (flipSignSubset s (W p.1), flipPiCoord I₀ s p.2)) μ' =
        Measure.map (fun p : Ω × (↥I₀ → ℝ) ↦ (W p.1, p.2)) μ' := by
    change Measure.map (Prod.map (flipSignSubset s ∘ W) (flipPiCoord I₀ s)) (μ.prod ν) =
      Measure.map (Prod.map W id) (μ.prod ν)
    rw [← Measure.map_prod_map μ ν ((measurable_flipSignSubset s).comp hW)
        (measurable_flipPiCoord I₀ s),
      ← Measure.map_prod_map μ ν hW measurable_id, Measure.map_id, map_flipPiCoord_pi]
    exact congrArg (·.prod ν) (h_inv.map_flipSignSubset hs)
  have hcomp1 : (fun p ↦ (Z p, fun j : ↥I₀ ↦ if j.1 ∈ s then -E p j else E p j)) =
      G ∘ (fun p ↦ (flipSignSubset s (W p.1), flipPiCoord I₀ s p.2)) := by
    funext p
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) (funext fun j ↦ ?_)
    · dsimp only [G, Z, absCompl]; by_cases hjs : j ∈ s <;> simp [hjs]
    · have hj_not : j.1 ∉ s := fun hjs ↦ j.2 (hs hjs)
      simp [G, Z, absCompl, hj_not]
    · dsimp only [Function.comp_apply, G, E, flipPiCoord]
      rw [flipSignSubset_apply]
      by_cases hjs : j.1 ∈ s <;> simp only [hjs, ↓reduceIte]
      exact (hg_odd _ _).symm
  have hWeta_meas :
      Measurable fun p : Ω × (↥I₀ → ℝ) ↦ (flipSignSubset s (W p.1), flipPiCoord I₀ s p.2) :=
    ((measurable_flipSignSubset s).comp (hW.comp measurable_fst)).prodMk
      ((measurable_flipPiCoord I₀ s).comp measurable_snd)
  have hW_id_meas : Measurable fun p : Ω × (↥I₀ → ℝ) ↦ (W p.1, p.2) :=
    (hW.comp measurable_fst).prodMk measurable_snd
  have hcomp2 : (fun p ↦ (Z p, E p)) = G ∘ (fun p ↦ (W p.1, p.2)) := rfl
  rw [hcomp1, hcomp2, ← Measure.map_map hG hWeta_meas, ← Measure.map_map hG hW_id_meas, h_law_Weta]

/-- **Explicit Rademacher product coupling under null sign-flip invariance**: if
`IsNullSignFlipInvariant I₀ W μ` holds on a probability space, there exists an explicit coupling
`(Ω', μ', W', ε)` with `W' =ᵈ W` and i.i.d. Rademacher coin flips `(ε j)_{j ∈ I₀}` independent of
`(|W'|, W'|_{I₀ᶜ})` such that `W' p j.1 = ε j p * |W' p j.1|` everywhere on `I₀`. -/
theorem exists_rademacher_coupling_of_isNullSignFlipInvariant
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_inv : IsNullSignFlipInvariant I₀ W μ) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (μ' : Measure Ω')
      (W' : Ω' → ι → ℝ) (ε : ↥I₀ → Ω' → ℝ),
      IsProbabilityMeasure μ' ∧
      Measurable W' ∧
      (∀ j, Measurable (ε j)) ∧
      Measure.map W' μ' = Measure.map W μ ∧
      (∀ j, μ'.map (ε j) = TauCeti.Probability.rademacherMeasure) ∧
      iIndepFun ε μ' ∧
      IndepFun (fun p ↦ (fun j ↦ |W' p j|, fun j : {j : ι // j ∉ I₀} ↦ W' p j.1))
        (fun p j ↦ ε j p) μ' ∧
      (∀ p (j : ↥I₀), W' p j.1 = ε j p * |W' p j.1|) := by
  classical
  let ν : Measure (↥I₀ → ℝ) := Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure
  let Ω' : Type (max u v) := Ω × (↥I₀ → ℝ)
  let μ' : Measure Ω' := μ.prod ν
  let g : ℝ → ℝ → ℝ := fun x y ↦ if x = 0 then y else Real.sign x
  have hg_meas : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd
      (TauCeti.measurable_real_sign.comp measurable_fst)
  have hg_odd : ∀ x y : ℝ, g (-x) (-y) = -g x y := fun x y ↦ by
    by_cases hx : x = 0 <;> simp [g, hx, Real.sign_neg]
  let W' : Ω' → ι → ℝ := fun p ↦ W p.1
  let ε : ↥I₀ → Ω' → ℝ := fun j p ↦ g (W p.1 j.1) (p.2 j)
  have hW' : Measurable W' := hW.comp measurable_fst
  have hε : ∀ j, Measurable (ε j) := fun j ↦
    hg_meas.comp (((measurable_pi_apply j.1).comp hW').prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hW'_law : Measure.map W' μ' = Measure.map W μ := by
    change Measure.map (W ∘ Prod.fst) μ' = Measure.map W μ
    rw [← Measure.map_map hW measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h_ae : ∀ᵐ p ∂μ', ∀ j : ↥I₀, g (W p.1 j.1) (p.2 j) = 1 ∨ g (W p.1 j.1) (p.2 j) = -1 := by
    have hsnd_mp : MeasurePreserving (Prod.snd : Ω' → ↥I₀ → ℝ) μ' ν :=
      ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    filter_upwards [ae_all_iff.mpr fun j ↦
      ((measurePreserving_eval (fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) j).comp
        hsnd_mp).quasiMeasurePreserving.ae ae_rademacherMeasure_eq_one_or_neg_one] with p hp j
    by_cases h0 : W p.1 j.1 = 0
    · simpa [g, h0] using hp j
    · simp only [g, h0, ↓reduceIte]
      exact (Real.sign_apply_eq_of_ne_zero _ h0).symm
  have hprod_eq := map_absCompl_prod_eq_of_odd I₀ W hW μ h_inv g hg_meas hg_odd h_ae
  let Z : Ω' → (ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ) := fun p ↦ absCompl I₀ (W' p)
  have hZ : Measurable Z := (measurable_absCompl I₀).comp hW'
  let E : Ω' → ↥I₀ → ℝ := fun p j ↦ ε j p
  have hE : Measurable E := Measurable.of_eval hε
  have hε_pi : Measure.map E μ' = ν := by
    have h := congrArg (Measure.map Prod.snd) hprod_eq
    rwa [Measure.map_map measurable_snd (hZ.prodMk hE),
      Measure.map_snd_prod, measure_univ, one_smul] at h
  have hε_marg : ∀ j : ↥I₀, μ'.map (ε j) = TauCeti.Probability.rademacherMeasure := fun j ↦ by
    have h := congrArg (Measure.map (Function.eval j)) hε_pi
    rwa [Measure.map_map (measurable_pi_apply j) hE,
      (measurePreserving_eval (fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) j).map_eq] at h
  have hiIndep : iIndepFun ε μ' := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hε j).aemeasurable]
    simp_rw [hε_marg]; exact hε_pi
  have hIndepZ : IndepFun Z E μ' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hE.aemeasurable, hε_pi]
    change Measure.map (fun p ↦ (Z p, E p)) μ' = (Measure.map Z μ').prod ν
    rw [show Measure.map Z μ' = Measure.map (absCompl I₀ ∘ W) μ by
      change Measure.map ((absCompl I₀ ∘ W) ∘ Prod.fst) μ' = _
      rw [← Measure.map_map ((measurable_absCompl I₀).comp hW) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]]
    exact hprod_eq
  refine ⟨Ω', inferInstance, μ', W', ε, inferInstance, hW', hε, hW'_law, hε_marg, hiIndep,
    hIndepZ, fun p j ↦ ?_⟩
  dsimp only [ε, W', g]
  by_cases h0 : W p.1 j.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; exact (real_sign_mul_abs (W p.1 j.1)).symm

/-- **Conditional coin-flip exchangeability (joint vector form)**: under
`IsNullSignFlipInvariant I₀ W μ` on a probability space with a.e. nonzero null statistics,
conditional on `(|W|, W|_{I₀ᶜ})`, the null sign vector `(Real.sign (W j))_{j ∈ I₀}` has the
i.i.d. Rademacher product distribution. -/
theorem condDistrib_sign_eq_of_isNullSignFlipInvariant
    {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_inv : IsNullSignFlipInvariant I₀ W μ)
    (h_nz : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, W ω j ≠ 0) :
    condDistrib (fun ω (j : ↥I₀) ↦ Real.sign (W ω j.1))
        (fun ω ↦ (fun j ↦ |W ω j|, fun j : {j : ι // j ∉ I₀} ↦ W ω j.1)) μ =ᵐ[
          Measure.map (fun ω ↦ (fun j ↦ |W ω j|, fun j : {j : ι // j ∉ I₀} ↦ W ω j.1)) μ]
      Kernel.const _ (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  let Z : Ω → (ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ) := fun ω ↦ absCompl I₀ (W ω)
  have hZ : Measurable Z := (measurable_absCompl I₀).comp hW
  let S₀ : Ω → ↥I₀ → ℝ := fun ω j ↦ Real.sign (W ω j.1)
  have hS₀ : Measurable S₀ :=
    Measurable.of_eval fun j ↦ TauCeti.measurable_real_sign.comp ((measurable_pi_apply j.1).comp hW)
  refine condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hS₀.aemeasurable ?_
  rw [Measure.compProd_const]
  let ν : Measure (↥I₀ → ℝ) := Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure
  have h_ae : ∀ᵐ p ∂(μ.prod ν),
      ∀ j : ↥I₀, Real.sign (W p.1 j.1) = 1 ∨ Real.sign (W p.1 j.1) = -1 := by
    have hfst : MeasurePreserving (Prod.fst : Ω × (↥I₀ → ℝ) → Ω) (μ.prod ν) μ :=
      ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    exact hfst.quasiMeasurePreserving.ae (ae_all_iff.mpr fun j : ↥I₀ ↦ by
      filter_upwards [h_nz j.1 j.2] with ω hω
      exact (Real.sign_apply_eq_of_ne_zero _ hω).symm)
  have hfac : Measure.map (fun p : Ω × (↥I₀ → ℝ) ↦
        (absCompl I₀ (W p.1), fun j : ↥I₀ ↦ Real.sign (W p.1 j.1))) (μ.prod ν) =
      Measure.map (fun ω ↦ (Z ω, S₀ ω)) μ := by
    change Measure.map ((fun ω ↦ (Z ω, S₀ ω)) ∘ Prod.fst) (μ.prod ν) = _
    rw [← Measure.map_map (hZ.prodMk hS₀) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  exact hfac.symm.trans (map_absCompl_prod_eq_of_odd I₀ W hW μ h_inv (fun x _ ↦ Real.sign x)
    (TauCeti.measurable_real_sign.comp measurable_fst) (fun x _ ↦ Real.sign_neg) h_ae)

/-- **Conditional coin-flip exchangeability (single-coordinate form)**: under
`IsNullSignFlipInvariant I₀ W μ` on a probability space with a.e. nonzero null statistics, for each
`j : ↥I₀`, the conditional distribution of `Real.sign (W j.1)` given `(|W|, W|_{I₀ᶜ})` is
`TauCeti.Probability.rademacherMeasure` a.e. -/
theorem condDistrib_coord_sign_eq_of_isNullSignFlipInvariant
    {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) (W : Ω → ι → ℝ) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_inv : IsNullSignFlipInvariant I₀ W μ)
    (h_nz : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, W ω j ≠ 0) (j : ↥I₀) :
    condDistrib (fun ω ↦ Real.sign (W ω j.1))
        (fun ω ↦ (fun k ↦ |W ω k|, fun k : {k : ι // k ∉ I₀} ↦ W ω k.1)) μ =ᵐ[
          Measure.map (fun ω ↦ (fun k ↦ |W ω k|, fun k : {k : ι // k ∉ I₀} ↦ W ω k.1)) μ]
      Kernel.const _ TauCeti.Probability.rademacherMeasure := by
  classical
  let Z : Ω → (ι → ℝ) × ({k : ι // k ∉ I₀} → ℝ) := fun ω ↦ absCompl I₀ (W ω)
  have hZ : Measurable Z := (measurable_absCompl I₀).comp hW
  let S₀ : Ω → ↥I₀ → ℝ := fun ω k ↦ Real.sign (W ω k.1)
  have hS₀ : Measurable S₀ :=
    Measurable.of_eval fun k ↦ TauCeti.measurable_real_sign.comp ((measurable_pi_apply k.1).comp hW)
  have hjoint : condDistrib S₀ Z μ =ᵐ[Measure.map Z μ]
      Kernel.const _ (Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) :=
    condDistrib_sign_eq_of_isNullSignFlipInvariant I₀ W hW μ h_inv h_nz
  refine (condDistrib_comp (μ := μ) hZ.aemeasurable hS₀.aemeasurable
    (measurable_pi_apply j)).trans ?_
  filter_upwards [hjoint] with z hz
  rw [Kernel.map_apply _ (measurable_pi_apply j), hz, Kernel.const_apply, Kernel.const_apply,
    (measurePreserving_eval (fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure) j).map_eq]

/-- **Converse of conditional Rademacher exchangeability**: if `W' : Ω' → ι → ℝ` factors on `I₀` as
`W' p j.1 = ε j p * |W' p j.1|` where `(ε j)_{j ∈ I₀}` are mutually independent Rademacher random
variables independent of `(|W'|, W'|_{I₀ᶜ})`, then `IsNullSignFlipInvariant I₀ W' μ'`. -/
theorem isNullSignFlipInvariant_of_rademacher_coupling
    {Ω' ι : Type*} [MeasurableSpace Ω']
    (I₀ : Finset ι) (W' : Ω' → ι → ℝ) (hW' : Measurable W')
    (ε : ↥I₀ → Ω' → ℝ) (hε : ∀ j, Measurable (ε j))
    (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (h_marg : ∀ j, μ'.map (ε j) = TauCeti.Probability.rademacherMeasure)
    (h_indep : iIndepFun ε μ')
    (h_indepZ : IndepFun (fun p ↦ (fun j ↦ |W' p j|, fun j : {j : ι // j ∉ I₀} ↦ W' p j.1))
      (fun p j ↦ ε j p) μ')
    (h_recon : ∀ p (j : ↥I₀), W' p j.1 = ε j p * |W' p j.1|) :
    IsNullSignFlipInvariant I₀ W' μ' := by
  classical
  rw [isNullSignFlipInvariant_iff]
  intro s hs
  let Z : Ω' → (ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ) := fun p ↦ absCompl I₀ (W' p)
  have hZ : Measurable Z := (measurable_absCompl I₀).comp hW'
  let E : Ω' → ↥I₀ → ℝ := fun p j ↦ ε j p
  have hE : Measurable E := Measurable.of_eval hε
  have hE_law : Measure.map E μ' =
      Measure.pi fun _ : ↥I₀ ↦ TauCeti.Probability.rademacherMeasure := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hε j).aemeasurable).mp h_indep]
    simp_rw [h_marg]
  have h_joint_eq : Measure.map (fun p ↦ (Z p, (flipPiCoord I₀ s ∘ E) p)) μ' =
      Measure.map (fun p ↦ (Z p, E p)) μ' := by
    have hflipE : Measure.map (flipPiCoord I₀ s ∘ E) μ' = Measure.map E μ' := by
      rw [← Measure.map_map (measurable_flipPiCoord I₀ s) hE, hE_law, map_flipPiCoord_pi]
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable
      ((measurable_flipPiCoord I₀ s).comp hE).aemeasurable).mp
      (h_indepZ.comp measurable_id (measurable_flipPiCoord I₀ s))
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hE.aemeasurable).mp h_indepZ
    exact h1.trans (hflipE ▸ h2.symm)
  let Φ : ((ι → ℝ) × ({j : ι // j ∉ I₀} → ℝ)) × (↥I₀ → ℝ) → ι → ℝ :=
    fun q j ↦ if hj : j ∈ I₀ then q.2 ⟨j, hj⟩ * q.1.1 j else q.1.2 ⟨j, hj⟩
  have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ by
    by_cases hj : j ∈ I₀
    · simp only [Φ, dite_eq_left hj]
      exact ((measurable_pi_apply (⟨j, hj⟩ : ↥I₀)).comp measurable_snd).mul
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    · simp only [Φ, dite_eq_right hj]
      exact (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ∉ I₀})).comp
        (measurable_snd.comp measurable_fst)
  have hcomp1 : (fun p ↦ flipSignSubset s (W' p)) =
      Φ ∘ (fun p ↦ (Z p, (flipPiCoord I₀ s ∘ E) p)) := by
    funext p j
    dsimp only [Function.comp_apply, Φ, Z, E, flipPiCoord, absCompl]
    rw [flipSignSubset_apply]
    by_cases hj : j ∈ I₀
    · rw [dite_eq_left hj]
      by_cases hjs : j ∈ s
      · simp only [hjs, ↓reduceIte]; conv_lhs => rw [h_recon p ⟨j, hj⟩]
        exact (neg_mul (ε ⟨j, hj⟩ p) |W' p j|).symm
      · simp only [hjs, ↓reduceIte]; conv_lhs => rw [h_recon p ⟨j, hj⟩]
    · have hns : j ∉ s := fun h ↦ hj (hs h)
      rw [dite_eq_right hj]; simp only [hns, ↓reduceIte]
  have hcomp2 : (Φ ∘ fun p ↦ (Z p, E p)) = W' := by
    funext p j
    dsimp only [Function.comp_apply, Φ, Z, E, absCompl]
    by_cases hj : j ∈ I₀
    · rw [dite_eq_left hj]; conv_rhs => rw [h_recon p ⟨j, hj⟩]
    · rw [dite_eq_right hj]
  change Measure.map (fun p ↦ flipSignSubset s (W' p)) μ' = Measure.map W' μ'
  rw [hcomp1, ← Measure.map_map hΦ (hZ.prodMk ((measurable_flipPiCoord I₀ s).comp hE)), h_joint_eq,
    Measure.map_map hΦ (hZ.prodMk hE)]
  exact congrArg (fun f ↦ Measure.map f μ') hcomp2

end SignFlipExchangeability

end Statistics
end
